/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctValidHistory
public import CslibFrontier.DataStructure.HashFamily.WordRAM.ReducedKWise
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Tactic.WramOmega

/-!
# Quotient Hashing, `DictStateInv`, and Feistel-Dispatched `Memory.Prog` Operations

This module couples the bucket-level `Memory.Prog` operations of the fixed-capacity succinct
dictionary with the two-stage universe-reduced 3-wise independent hash family
(`Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise`) and proves the full dictionary-level state
transition, space, initialization, and expected probe-excess bounds.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.qBits`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.hashB`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.hashSpace`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.space`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.initSteps`:
  hash parameter instantiation, total Word-RAM footprint, and initialization instruction budget.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.bucketMapOfState`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DictStateInv`:
  coupling between `Dictionary.State U` and `BucketStateInv` via one-round Feistel reconstruction
  `feistelReconstruct`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.HashKeyArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.HashInsertArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DeleteFinishHashArgs`:
  argument records and `word_enc_structure` register encodings (`hashKeyArgsWords`,
  `hashInsertArgsWords`, `deleteFinishHashArgsWords`) for the Feistel-dispatched operations.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.extractQuotProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.queryWithHashProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.insertWithHashProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deletePrepWithHashProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deleteFinishWithHashProg`:
  `Memory.Prog` operations performing Feistel bit extraction and bucket dispatch, realized to
  native Word-RAM code via `realize`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.initSteps_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.space_le_succinctWords`:
  linear initialization instruction bound and succinct word-space bound.
* `tsum_uniform_probeExcess_reducedPolyHash_le_five`:
  expected combined probe excess `≤ 5` under a uniformly sampled `ReducedPolySeed`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.queryWithHashProg_dict_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.insertWithHashProg_dict_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.deleteWithHashProg_dict_spec`:
  dictionary-level functional correctness and amortized `memoryCost` bounds for `query`, `insert`,
  and two-phase `delete`.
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
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Hash parameters, `space_le_succinctWords`, and `initSteps_le` -/

/-- Effective quotient bit-width `max (quotientBits U n_max) 1 ≥ 1` passed to `ReducedKWise`. -/
@[expose]
def qBits (U n_max : ℕ) : ℕ :=
  max (quotientBits U n_max) 1

/-- Reduction target bit-width parameter `totalMicroBits n_max + 1 = ⌊log₂ n_max⌋ + 1` passed to
`ReducedKWise`, ensuring `n_max + 1 ≤ 2 ^ hashB n_max`. -/
@[expose, wram_arith]
def hashB (n_max : ℕ) : ℕ :=
  totalMicroBits n_max + 1

/-- Word-RAM footprint of the 3-wise independent quotient hash family (`ReducedKWise.space`). -/
@[expose]
def hashSpace (U w n_max : ℕ) : ℕ :=
  ReducedKWise.space w (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3

/-- Total Word-RAM footprint `totalSpace U V w n_max (hashSpace U w n_max)` of the succinct
dictionary in `w`-bit words. -/
@[expose, wram_arith]
def space (U V w n_max : ℕ) : ℕ :=
  totalSpace U V w n_max (hashSpace U w n_max)

/-- Initialization instruction budget (`2` plus `ReducedKWise.initTableSteps` and
`ReducedKWise.resampleSteps`; with `3` allocation instructions in `allocSpan`, the total
initialization time is `initTime = initSteps U n_max + 1`). -/
@[expose, wram_arith]
def initSteps (U n_max : ℕ) : ℕ :=
  2 + ReducedKWise.initTableSteps (qBits U n_max) (hashB n_max) (totalMicroBits n_max) +
    ReducedKWise.resampleSteps (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3

theorem qBits_pos (U n_max : ℕ) : 0 < qBits U n_max :=
  lt_max_of_lt_right Nat.one_pos

theorem quotientBits_le_qBits (U n_max : ℕ) : quotientBits U n_max ≤ qBits U n_max :=
  le_max_left _ _

theorem two_pow_quotientBits_le_two_pow_qBits (U n_max : ℕ) :
    2 ^ quotientBits U n_max ≤ 2 ^ qBits U n_max :=
  Nat.pow_le_pow_right two_pos (quotientBits_le_qBits U n_max)

theorem qBits_le_of_le_pow {U w n_max : ℕ} (hw : 0 < w) (hU : U ≤ 2 ^ w) :
    qBits U n_max ≤ w :=
  max_le (quotientBits_le_of_le_pow hU) hw

theorem totalMicroBits_le_three_mul_hashB (n_max : ℕ) :
    totalMicroBits n_max ≤ 3 * hashB n_max := by wram_omega

theorem hashB_div_two_le_log (n_max : ℕ) :
    hashB n_max / 2 ≤ Nat.log 2 n_max := by
  wram_omega [totalMicroBits_eq_log n_max]

theorem two_pow_hashB_div_two_le (n_max : ℕ) :
    2 ^ (hashB n_max / 2) ≤ max n_max 1 :=
  (Nat.pow_le_pow_right two_pos (hashB_div_two_le_log n_max)).trans
    (by simpa [totalMicroBuckets, totalMicroBits_eq_log] using totalMicroBuckets_le n_max)

theorem max_eight_two_pow_hashB_div_two_le (n_max : ℕ) :
    max 8 (2 ^ (hashB n_max / 2)) ≤ 8 + n_max :=
  max_le (by omega) ((two_pow_hashB_div_two_le n_max).trans (by omega))

theorem reducedTableBits_hash_le (U n_max : ℕ) :
    reducedTableBits (reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max)) ≤
      8 + n_max :=
  (reducedTableBits_le (w₀ := qBits U n_max) (totalMicroBits_le_three_mul_hashB n_max)).trans
    (max_eight_two_pow_hashB_div_two_le n_max)

theorem two_pow_two_mul_reducedChunkBits_hash_le (U n_max : ℕ) :
    2 ^ (2 * reducedChunkBits
      (reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max))) ≤ 8 + n_max :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos (reducedChunkBits_pos _))).trans
    (reducedTableBits_hash_le U n_max)

/-- Explicit linear bound on `initSteps U n_max`: `initSteps U n_max ≤ 31 * n_max + 1091`. -/
theorem initSteps_le (U n_max : ℕ) :
    initSteps U n_max ≤ 31 * n_max + 1091 := by
  unfold initSteps ReducedKWise.initTableSteps ReducedKWise.resampleSteps
  linarith [two_pow_two_mul_reducedChunkBits_hash_le U n_max,
    ReducedKWise.seedWords_le (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3]

/-- Multiplicative form of `initSteps_le`: `initSteps U n_max ≤ 1091 * (n_max + 1)`. -/
theorem initSteps_le_mul (U n_max : ℕ) :
    initSteps U n_max ≤ 1091 * (n_max + 1) :=
  (initSteps_le U n_max).trans (by omega)

theorem eight_le_hashSpace (U w n_max : ℕ) : 8 ≤ hashSpace U w n_max := by
  unfold hashSpace ReducedKWise.space ReducedKWise.seedWords ReducedKWise.tableWords
    reducedLimbCount reducedHalfLimbs reducedTableWords
  set t := reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max)
  linarith [Nat.one_le_pow (min t 3) 3 (by decide),
    Nat.one_le_two_pow (n := 2 * reducedChunkBits t - reducedPackShift t w)]

theorem two_le_w_of_fits_space {U V w n_max base : ℕ}
    (hfit : Fits w (base + space U V w n_max)) : 2 ≤ w :=
  (Nat.pow_lt_pow_iff_right (n := 1) one_lt_two).mp
    (lt_of_le_of_lt (by wram_omega [eight_le_hashSpace U w n_max]) hfit)

theorem two_mul_reducedChunkBits_hash_le {U w n_max : ℕ}
    (hw2 : 2 ≤ w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) :
    2 * reducedChunkBits
      (reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max)) ≤ w :=
  two_mul_reducedChunkBits_le (qBits_le_of_le_pow (by omega) hU)
    (totalMicroBits_le_of_le_pow hnU hU) hw2

theorem two_mul_reducedChunkBits_hash_lt {U V w n_max base : ℕ}
    (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + space U V w n_max)) :
    2 * reducedChunkBits
      (reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max)) < w :=
  ReducedKWise.two_mul_reducedChunkBits_lt_of_fits_space
    (two_mul_reducedChunkBits_hash_le (two_le_w_of_fits_space hfit) hnU hU)
    (show Fits w (base + hashSpace U w n_max) from hfit.of_le (by wram_omega))

theorem tableWords_hash_le {U w n_max : ℕ} (hw : 0 < w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) :
    ReducedKWise.tableWords w (qBits U n_max) (hashB n_max) (totalMicroBits n_max) ≤
      12 + packedWords (2 * n_max) 1 w := by
  by_cases hw2 : 2 ≤ w
  · simp only [packedWords, Nat.mul_one]
    linarith [ReducedKWise.tableWords_le (w₀ := qBits U n_max) (b := hashB n_max)
        (qBits_le_of_le_pow hw hU) (totalMicroBits_le_three_mul_hashB n_max)
        (totalMicroBits_le_of_le_pow hnU hU) hw2,
      (Nat.div_le_div_right (c := w) (by wram_omega [max_eight_two_pow_hashB_div_two_le n_max] :
          2 * max 8 (2 ^ (hashB n_max / 2)) ≤ 2 * n_max + w - 1 + w * 8)).trans
        (by rw [Nat.add_mul_div_left _ _ hw, Nat.add_comm])]
  · obtain rfl : w = 1 := by omega
    rw [ReducedKWise.tableWords, show reducedTrinomialStep (qBits U n_max) (hashB n_max)
        (totalMicroBits n_max) = 0 by
      simp [reducedTrinomialStep, trinomialStepAux, reducedTargetBits,
        le_antisymm (qBits_le_of_le_pow hw hU) (qBits_pos U n_max),
        show totalMicroBits n_max ≤ 1 by wram_omega [totalMicroBits_le_of_le_pow hnU hU]]]
    exact (by decide : reducedTableWords 0 1 ≤ 4).trans (by omega)

theorem hashSpace_le {U w n_max : ℕ} (hw : 0 < w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) :
    hashSpace U w n_max ≤ 175 + packedWords (2 * n_max) 1 w := by
  unfold hashSpace ReducedKWise.space
  linarith [ReducedKWise.seedWords_le (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3,
    tableWords_hash_le hw hnU hU]

/-- **Succinct word-space bound (`space_le_succinctWords`):**
for every `0 < w`, `n_max ≤ U`, and `U ≤ 2 ^ w` (including `Fits w U`), the total space
`space U V w n_max` is at most `Dynamic.succinctWords 81 213 U V w n_max`. -/
theorem space_le_succinctWords {U V w n_max : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U ≤ 2 ^ w) :
    space U V w n_max ≤ Dynamic.succinctWords 81 213 U V w n_max := by
  have hdiv := Nat.div_le_div_right (c := w) (Nat.sub_le_sub_right
    (by nlinarith [Dynamic.one_le_logLogFactor n_max] :
      Dynamic.optBits U V n_max + 79 * n_max * Dynamic.logLogFactor n_max + 2 * n_max * 1 + w ≤
      Dynamic.optBits U V n_max + 81 * n_max * Dynamic.logLogFactor n_max + w) 1)
  wram_omega [div_add_packedWords_le
      (Dynamic.optBits U V n_max + 79 * n_max * Dynamic.logLogFactor n_max) 35 (2 * n_max) 1 w,
    totalSpace_le_succinctWords (U := U) (V := V) (w := w) (n_max := n_max)
      (h_space := hashSpace U w n_max), hashSpace_le hw hnU hU]

/-! ## Section 2: Expected `probeExcess` bound (`≤ 5`) under `ReducedPolySeed` -/

/-- Seed space `ReducedPolySeed (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3` of the
two-stage quotient hash family. -/
abbrev QuotHashSeed (U n_max : ℕ) : Type :=
  ReducedPolySeed (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3

/-- Stage 1 multiply-shift reduction mapping `u : Fin U` via `quotientFin U n_max u` into
`Fin (2 ^ min (qBits U n_max) (3 * hashB n_max))`. -/
@[expose]
def qStage1 (U n_max : ℕ) (α : ReducedTopSeed (qBits U n_max)) (u : Fin U) :
    Fin (2 ^ min (qBits U n_max) (3 * hashB n_max)) :=
  multiplyShiftReduced (2 ^ quotientBits U n_max) (qBits U n_max) (3 * hashB n_max) α
    (quotientFin U n_max u)

/-- Stage 2 degree-`< 3` trinomial polynomial hash mapping reduced quotients into
`Fin (2 ^ totalMicroBits n_max)`. -/
@[expose]
noncomputable def polyStage2 (U n_max : ℕ) :
    ReducedBotSeed (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3 →
      Fin (2 ^ min (qBits U n_max) (3 * hashB n_max)) →
        Fin (2 ^ totalMicroBits n_max) :=
  trinomialPolyHash
    (reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max))
    3
    (2 ^ min (qBits U n_max) (3 * hashB n_max))
    (totalMicroBits n_max)

theorem isKWiseIndependentHash_polyStage2 (U n_max : ℕ) :
    IsKWiseIndependentHash 3 (polyStage2 U n_max) :=
  isKWiseIndependentHash_trinomialPolyHash
    (two_pow_min_le_two_pow_reducedTrinomialDeg ..) (le_reducedTrinomialDeg ..)

/-- **Two-stage expected `probeExcess` bound (`≤ 5`):**
for any `S : Finset (Fin U)` and `u : Fin U` with `#(S.erase u) ≤ n_max ≤ U`, the expected
`probeExcess` under a uniformly chosen `θ : QuotHashSeed U n_max` is at most `5`. -/
theorem tsum_uniform_probeExcess_reducedPolyHash_le_five {U n_max : ℕ} (hnU : n_max ≤ U)
    (S : Finset (Fin U)) (u : Fin U) (hS : #(S.erase u) ≤ n_max) :
    (∑' θ : QuotHashSeed U n_max,
      (PMF.uniformOfFintype (QuotHashSeed U n_max)) θ *
        (probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot S u : ℝ≥0∞)) ≤ 5 := by
  classical
  let S_Q := (insert u (S.erase u)).image (quotientFin U n_max)
  let G := reducedGoodTop (2 ^ quotientBits U n_max) (qBits U n_max) (3 * hashB n_max) S_Q
  have hbad : #(univ \ G) * (2 * #(S.erase u)) ≤
      2 * Fintype.card (ReducedTopSeed (qBits U n_max)) := by
    have hpow : n_max + 1 ≤ 2 ^ hashB n_max := by
      simpa [hashB, totalMicroBits_eq_log] using Nat.lt_pow_succ_log_self one_lt_two n_max
    have h1 : #S_Q ≤ n_max + 1 := (card_image_le.trans (card_insert_le ..)).trans (by omega)
    have hmul : #(univ \ G) * (2 * #(S.erase u)) * 2 ^ (3 * hashB n_max) ≤
        2 * 2 ^ (qBits U n_max - 1) * 2 ^ (3 * hashB n_max) := calc
      _ = #(univ \ G) * 2 ^ (3 * hashB n_max) * (2 * #(S.erase u)) := by ring
      _ ≤ #S_Q * (#S_Q - 1) * 2 ^ (qBits U n_max - 1) * (2 * #(S.erase u)) :=
        Nat.mul_le_mul_right _ (card_not_injOn_multiplyShiftReduced_le (qBits_pos ..)
          (two_pow_quotientBits_le_two_pow_qBits ..) S_Q)
      _ = 2 * 2 ^ (qBits U n_max - 1) * (#S_Q * (#S_Q - 1) * #(S.erase u)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        rw [show 3 * hashB n_max = hashB n_max + hashB n_max + hashB n_max by omega,
          Nat.pow_add, Nat.pow_add]
        gcongr <;> omega)
    simpa [ReducedTopSeed] using Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)
  have hle := tsum_uniform_probeExcess_twoStage_le (qOf := qStage1 U n_max)
    (H := polyStage2 U n_max) (C_bad := 2) (isKWiseIndependentHash_polyStage2 U n_max) S u hS G
    (fun _ hα u₁ hu₁ u₂ hu₂ hcoll => keyQuotient_eq_of_quotientFin_eq hnU u₁ u₂
      (mem_reducedGoodTop.mp hα (mem_image_of_mem _ hu₁) (mem_image_of_mem _ hu₂) hcoll)) hbad
  rw [← Equiv.tsum_eq ReducedPolySeed.equivProd] at hle
  simpa only [ReducedPolySeed.equivProd, Equiv.coe_fn_mk, PMF.uniformOfFintype_apply,
    Fintype.card_congr ReducedPolySeed.equivProd] using hle.trans_eq (by norm_num)

/-! ## Section 3: `bucketMapOfState`, `DictStateInv`, and probe-excess cardinality bounds -/

/-- Evaluate the two-stage quotient hash on an arbitrary natural-number quotient `q`. -/
@[expose]
noncomputable def evalQuotHash (U n_max : ℕ) (θ : QuotHashSeed U n_max) (q : ℕ) :
    Fin (2 ^ totalMicroBits n_max) :=
  reducedPolyHash (2 ^ quotientBits U n_max) (qBits U n_max) (hashB n_max) (totalMicroBits n_max)
    3 θ ⟨q % 2 ^ quotientBits U n_max, Nat.mod_lt _ (by positivity)⟩

/-- Integer value `(evalQuotHash U n_max θ q).val < 2 ^ totalMicroBits n_max`. -/
@[expose]
noncomputable def hValOfSeed (U n_max : ℕ) (θ : QuotHashSeed U n_max) (q : ℕ) : ℕ :=
  (evalQuotHash U n_max θ q).val

/-- Local micro-bucket index `hValOfSeed U n_max θ q >>> bucketBits n_max < numMicroPerBucket n_max`
associated with quotient `q`. -/
@[expose]
noncomputable def mOfSeed (U n_max : ℕ) (θ : QuotHashSeed U n_max) (q : ℕ) : ℕ :=
  hValOfSeed U n_max θ q >>> bucketBits n_max

theorem hValOfSeed_lt (U n_max : ℕ) (θ : QuotHashSeed U n_max) (q : ℕ) :
    hValOfSeed U n_max θ q < 2 ^ totalMicroBits n_max :=
  (evalQuotHash U n_max θ q).isLt

theorem mOfSeed_lt (U n_max : ℕ) (θ : QuotHashSeed U n_max) (q : ℕ) :
    mOfSeed U n_max θ q < numMicroPerBucket n_max := by
  rw [mOfSeed, numMicroPerBucket, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (Nat.pow_add 2 _ _ ▸ hValOfSeed_lt U n_max θ q)

theorem evalQuotHash_keyQuotient_eq (U n_max : ℕ) (θ : QuotHashSeed U n_max) (u : Fin U) :
    evalQuotHash U n_max θ (keyQuotient (bucketBits n_max) u.val) =
      polyStage2 U n_max θ.bot (qStage1 U n_max θ.top u) :=
  rfl

theorem feistelBucketHash_val_eq_hValOfSeed (U n_max : ℕ) (θ : QuotHashSeed U n_max) (u : Fin U) :
    (feistelBucketHash n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot u).val =
      feistelBucket (bucketBits n_max) (hValOfSeed U n_max θ) u.val := by
  rw [feistelBucketHash_val_eq_feistelBucket, feistelBucket, feistelBucket,
    hValOfSeed, evalQuotHash_keyQuotient_eq]

theorem feistelLocalMicro_val_eq_mOfSeed (U n_max : ℕ) (θ : QuotHashSeed U n_max) (u : Fin U) :
    (feistelLocalMicro n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot u).val =
      mOfSeed U n_max θ (keyQuotient (bucketBits n_max) u.val) := by
  rw [feistelLocalMicro, mOfSeed, hValOfSeed, evalQuotHash_keyQuotient_eq,
    Nat.shiftRight_eq_div_pow]

/-- Per-bucket quotient-to-value map induced by an abstract dictionary state
`s_abs : Dictionary.State U` via `feistelReconstruct`. -/
@[expose]
def bucketMapOfState (U n_max : ℕ) (h1 : ℕ → ℕ) (s_abs : Dictionary.State U) (b q : ℕ) :
    Option ℕ :=
  if h : feistelReconstruct (bucketBits n_max) h1 b q < U ∧
      b < numBuckets n_max ∧ q < 2 ^ quotientBits U n_max then
    s_abs ⟨feistelReconstruct (bucketBits n_max) h1 b q, h.1⟩
  else
    none

@[simp]
theorem bucketMapOfState_empty (U n_max : ℕ) (h1 : ℕ → ℕ) :
    bucketMapOfState U n_max h1 (Dictionary.empty U) = fun _ _ => none :=
  funext fun _ => funext fun _ => by simp [bucketMapOfState, Dictionary.empty]

theorem bucketMapOfState_feistelBucket {U n_max : ℕ} (hnU : n_max ≤ U) (h1 : ℕ → ℕ)
    (s_abs : Dictionary.State U) (u : Fin U) :
    bucketMapOfState U n_max h1 s_abs
      (feistelBucket (bucketBits n_max) h1 u.val)
      (keyQuotient (bucketBits n_max) u.val) = s_abs u := by
  simp [bucketMapOfState, numBuckets, feistelReconstruct_feistelBucket, u.isLt, feistelBucket_lt,
    keyQuotient_lt_two_pow_quotientBits hnU u.isLt]

theorem bucketMapOfState_update {U n_max : ℕ} (hnU : n_max ≤ U) (h1 : ℕ → ℕ)
    (s_abs : Dictionary.State U) (u : Fin U) (v_opt : Option ℕ) :
    let b := feistelBucket (bucketBits n_max) h1 u.val
    let q := keyQuotient (bucketBits n_max) u.val
    Function.update (bucketMapOfState U n_max h1 s_abs) b
      (Function.update (bucketMapOfState U n_max h1 s_abs b) q v_opt) =
    bucketMapOfState U n_max h1 (Function.update s_abs u v_opt) := by
  intro b q
  funext b' q'
  by_cases hbq : b' = b ∧ q' = q
  · rcases hbq with ⟨rfl, rfl⟩
    simp [b, q, bucketMapOfState_feistelBucket hnU h1 _ u]
  · rw [show Function.update (bucketMapOfState U n_max h1 s_abs) b
        (Function.update (bucketMapOfState U n_max h1 s_abs b) q v_opt) b' q' =
        bucketMapOfState U n_max h1 s_abs b' q' by by_cases h : b' = b <;> simp_all]
    simp only [bucketMapOfState]
    split_ifs with hc
    · rw [Function.update_of_ne fun heq => hbq (by
        have hval : feistelReconstruct (bucketBits n_max) h1 b' q' = u.val := congrArg Fin.val heq
        have hr := hval ▸ feistelBucket_feistelReconstruct h1 hc.2.1 q'
        exact ⟨hr.1.symm, hr.2.symm⟩)]
    · rfl

/-- Full dictionary state invariant coupling `s_abs : Dictionary.State U` with `BucketStateInv` at
`base` under quotient hash seed `θ`. -/
structure DictStateInv (U V w₀ n_max base : ℕ) (θ : QuotHashSeed U n_max)
    (s_abs : Dictionary.State U) (s : Memory.State) : Prop where
  hbucket : ∃ L, BucketStateInv U V w₀ n_max (hashSpace U w₀ n_max) base
    (mOfSeed U n_max θ) L (bucketMapOfState U n_max (hValOfSeed U n_max θ) s_abs) s
  htot : totalSlots n_max (gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem) =
    (Dictionary.dom s_abs).card

/-- An all-zero dictionary memory region satisfies `DictStateInv` for `Dictionary.empty U` with
zero `slotPotential`. -/
theorem dictStateInv_of_zero {U V w₀ n_max base : ℕ} (θ : QuotHashSeed U n_max)
    {s : Memory.State}
    (hgm0 : ∀ i, gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem i = 0)
    (hlm0 : ∀ p, lmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem p = 0) :
    DictStateInv U V w₀ n_max base θ (Dictionary.empty U) s ∧
    slotPotential n_max (gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem) = 0 := by
  obtain ⟨hinv, htot0, hpot0⟩ := bucketStateInv_of_zero (mOfSeed U n_max θ) hgm0 hlm0
  exact ⟨⟨⟨fun _ _ => [], by rwa [bucketMapOfState_empty]⟩,
    by simp [htot0, Dictionary.dom_empty]⟩, hpot0⟩

/-- Under `BucketStateInv ... (bucketMapOfState U n_max (hValOfSeed U n_max θ) s_abs)`, the length
of the micro-chain `L b m` for key `u` is at most `1 + microCollCount` and the bucket overflow
`bCount b - effBucketCap n_max` is at most `1 + bucketOvfCount`. -/
theorem chain_and_overflow_le_probeExcess {U V w₀ n_max base : ℕ}
    (θ : QuotHashSeed U n_max) {L : ℕ → ℕ → List ℕ}
    {s_abs : Dictionary.State U} {s : Memory.State}
    (hinv : BucketStateInv U V w₀ n_max (hashSpace U w₀ n_max) base
      (mOfSeed U n_max θ) L (bucketMapOfState U n_max (hValOfSeed U n_max θ) s_abs) s)
    (u : Fin U) :
    let h1 := hValOfSeed U n_max θ
    let b := feistelBucket (bucketBits n_max) h1 u.val
    let q := keyQuotient (bucketBits n_max) u.val
    let m := mOfSeed U n_max θ q
    let gm := gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem
    (L b m).length ≤
      1 + microCollCount n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
        (Dictionary.dom s_abs) u ∧
    bCount n_max gm b - effBucketCap n_max ≤
      1 + bucketOvfCount n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
        (Dictionary.dom s_abs) u ∧
    8 * (L b m).length + 6 * (bCount n_max gm b - effBucketCap n_max) ≤
      14 + 8 * probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
        (Dictionary.dom s_abs) u := by
  classical
  intro h1 b q m gm
  have hb := feistelBucket_lt (bucketBits n_max) h1 u.val
  have hm := mOfSeed_lt U n_max θ q
  let qSlot (j : ℕ) := quotAt base U w₀ n_max (hashSpace U w₀ n_max) s.mem (slotOf n_max gm b j)
  have hslot_dom {j} (hj : j < bCount n_max gm b) :=
    Option.dite_none_right_eq_some.mp (hinv.hmap_some b hb j hj)
  let keyAt (j : ℕ) : Fin U := if hj : j < bCount n_max gm b then ⟨_, (hslot_dom hj).1.1⟩ else u
  have hk {j} (hj : j < bCount n_max gm b) : keyAt j ∈ Dictionary.dom s_abs ∧
      feistelBucketHash n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot (keyAt j) =
        feistelBucketHash n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot u ∧
      keyQuotient (bucketBits n_max) (keyAt j).val = qSlot j :=
    ⟨by simp [keyAt, hj, Dictionary.mem_dom_iff_isSome, (hslot_dom hj).2],
      Fin.ext (by simpa [feistelBucketHash_val_eq_hValOfSeed, keyAt, hj, b, h1] using
        (feistelBucket_feistelReconstruct _ hb _).1),
      by simpa [keyAt, hj, qSlot, gm] using (feistelBucket_feistelReconstruct _ hb _).2⟩
  have hinj {j₁ j₂} hj₁ hj₂ (heq : keyAt j₁ = keyAt j₂) :=
    hinv.hnodup_q b hb j₁ hj₁ j₂ hj₂ ((hk hj₁).2.2.symm.trans (heq ▸ (hk hj₂).2.2))
  have hmem {j} (hj : j ∈ (L b m).toFinset) :=
    (hinv.hchain_mem b hb m hm j).mp (List.mem_toFinset.mp hj)
  have hlen := (List.toFinset_card_of_nodup (hinv.hchains.1 b hb m hm).nodup).symm.trans_le <|
    card_microSlots_le _ _ θ.bot (Dictionary.dom s_abs) u (L b m).toFinset keyAt
      (fun _ hj₁ _ hj₂ => hinj (hmem hj₁).1 (hmem hj₂).1)
      (fun j hj => ⟨(hk (hmem hj).1).1, (feistelMicroHash_eq_iff n_max _ _ θ.bot _ _).mpr
        ⟨(hk (hmem hj).1).2.1, Fin.ext (by
          simpa [feistelLocalMicro_val_eq_mOfSeed, (hk (hmem hj).1).2.2] using (hmem hj).2.2)⟩⟩)
  have hovf := bucketOverflow_le _ _ θ.bot (Dictionary.dom s_abs) u
    (fun j : Fin (bCount n_max gm b) => keyAt j.val)
    (fun j₁ j₂ h => Fin.ext (hinj j₁.isLt j₂.isLt h)) (fun j => ⟨(hk j.isLt).1, (hk j.isLt).2.1⟩)
  refine ⟨hlen, hovf, ?_⟩
  rw [probeExcess]
  omega

/-! ## Section 4: Feistel-dispatched `Memory.Prog` operations realized via `realize` -/

/-- Well-formedness condition `0 < w₀ ∧ n_max ≤ U ∧ U < 2 ^ w₀ ∧ V ≤ 2 ^ w₀` on the dictionary
parameters `(U, V, w₀, n_max)`. -/
@[expose]
def DictParamsWf (U V w₀ n_max : ℕ) : Prop :=
  0 < w₀ ∧ n_max ≤ U ∧ U < 2 ^ w₀ ∧ V ≤ 2 ^ w₀

/-- Parameter-free pure `Memory.Prog` extracting the key quotient `keyQuotient (bucketBits n_max) u`
via right shift `d.2 >>> dpBucketBits d.1`. -/
@[expose]
def extractQuotGenProg (d : DictParams × ℕ) : Memory.Prog ℕ :=
  pure (d.2 >>> dpBucketBits d.1)

/-- Pure `Memory.Prog` extracting the key quotient `keyQuotient (bucketBits n_max) u` via right
shift `u >>> bucketBits n_max`. -/
@[expose]
def extractQuotProg (n_max : ℕ) (u : ℕ) : Memory.Prog ℕ :=
  pure (u >>> bucketBits n_max)

@[simp]
theorem extractQuotGenProg_mk (U V w n_max h_space u : ℕ) :
    extractQuotGenProg (mkDictParams U V w n_max h_space, u) = extractQuotProg n_max u := rfl

/-- Precondition for `extractQuotProg`. -/
@[expose]
def ExtractQuotPre (n_max w u : ℕ) (_s : Memory.State) : Prop :=
  Fits w u ∧ Fits w (bucketBits n_max)

/-- Parameter-free precondition for `extractQuotGenProg`. -/
@[expose]
def ExtractQuotGenPre (w : ℕ) (d : DictParams × ℕ) (s : Memory.State) : Prop :=
  ExtractQuotPre (dpNMax d.1) w d.2 s

@[simp]
theorem extractQuotGenPre_mk (U V w₀ n_max h_space w u : ℕ) (s : Memory.State) :
    ExtractQuotGenPre w (mkDictParams U V w₀ n_max h_space, u) s ↔
      ExtractQuotPre n_max w u s := Iff.rfl

theorem realizes_extractQuotGen :
    Realizes .exact extractQuotGenProg
      (WordEncoding.encode (α := DictParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      ExtractQuotGenPre
      (fun _ _ => 0) := by
  realize

/-- Helper lemma: `(h_q &&& (2 ^ b - 1)) ^^^ (u &&& (2 ^ b - 1)) = (h_q % 2 ^ b) ^^^ keyLow b u`. -/
theorem and_mask_xor_eq_feistelBucket (b u h_q : ℕ) :
    (h_q &&& (2 ^ b - 1)) ^^^ (u &&& (2 ^ b - 1)) = (h_q % 2 ^ b) ^^^ keyLow b u := by
  simp only [Nat.and_two_pow_sub_one_eq_mod, keyLow]

/-- Helper lemma: `Fits w (bucketBits n_max)` and `Fits w (2 ^ bucketBits n_max - 1)` from
`DictEnvGen`. -/
theorem fits_bucketBits_and_mask {U V w₀ n_max h_space w base : ℕ}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base) :
    Fits w (bucketBits n_max) ∧ Fits w (2 ^ bucketBits n_max - 1) := by
  have hfit_2b := fits_of_le_max_n_one henv ((Nat.pow_le_pow_right two_pos
    (bucketBits_le_totalMicroBits n_max)).trans (totalMicroBuckets_le n_max))
  exact ⟨hfit_2b.of_le Nat.lt_two_pow_self.le, hfit_2b.of_le (Nat.sub_le _ _)⟩

private theorem fits_and_mask_xor {U V w₀ n_max h_space w base : ℕ}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base) (h_q u : ℕ) :
    Fits w ((h_q &&& (2 ^ bucketBits n_max - 1)) ^^^ (u &&& (2 ^ bucketBits n_max - 1))) := by
  rw [and_mask_xor_eq_feistelBucket]
  exact (fits_bucketBits_and_mask henv).2.of_le
    (Nat.le_sub_one_of_lt (feistelBucket_lt (bucketBits n_max) (fun _ => h_q) u))

/-- Input arguments `(base, key, hashVal)` for Feistel-dispatched query and delete preparation. -/
structure HashKeyArgs where
  /-- Dictionary base address in memory. -/
  base : ℕ
  /-- Key `u < U` being queried or deleted. -/
  key : ℕ
  /-- Pre-evaluated quotient hash `h(keyQuotient u) < 2 ^ totalMicroBits n_max`. -/
  hashVal : ℕ

/-- 3-word register encoding `[base, key, hashVal]` of `HashKeyArgs`, preserving the former
`(ℕ × ℕ) × ℕ` word layout. -/
word_enc_structure hashKeyArgsWords : HashKeyArgs where
  base : wordWords,
  key : wordWords,
  hashVal : wordWords

/-- Input arguments `(base, key, val, hashVal)` for Feistel-dispatched insertion. -/
structure HashInsertArgs where
  /-- Dictionary base address in memory. -/
  base : ℕ
  /-- Key `u < U` being inserted. -/
  key : ℕ
  /-- Value `v < V` to associate with `key`. -/
  val : ℕ
  /-- Pre-evaluated quotient hash `h(keyQuotient u) < 2 ^ totalMicroBits n_max`. -/
  hashVal : ℕ

/-- 4-word register encoding `[base, key, val, hashVal]` of `HashInsertArgs`, preserving the former
`((ℕ × ℕ) × ℕ) × ℕ` word layout. -/
word_enc_structure hashInsertArgsWords : HashInsertArgs where
  base : wordWords,
  key : wordWords,
  val : wordWords,
  hashVal : wordWords

/-- Input arguments for Phase 2 (`deleteFinish`) of Feistel-dispatched deletion. -/
structure DeleteFinishHashArgs where
  /-- Dictionary base address in memory. -/
  base : ℕ
  /-- Key `u < U` being deleted. -/
  key : ℕ
  /-- Pre-evaluated quotient hash `h(keyQuotient u)` of `key`. -/
  hashVal : ℕ
  /-- Presence flag (`1` if `key` was found in Phase 1, `0` otherwise). -/
  found : ℕ
  /-- Bucket-local logical slot index `j_del` of `key` when `found = 1`. -/
  delIdx : ℕ
  /-- Physical slot index `phys_del` of `key` when `found = 1`. -/
  delPhys : ℕ
  /-- Pre-evaluated quotient hash `h(q_last)` of the last slot's quotient `q_last`. -/
  lastHashVal : ℕ

/-- 7-word register encoding `[base, key, hashVal, found, delIdx, delPhys, lastHashVal]` of
`DeleteFinishHashArgs`, preserving the former `(((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ` word
layout. -/
word_enc_structure deleteFinishHashArgsWords : DeleteFinishHashArgs where
  base : wordWords,
  key : wordWords,
  hashVal : wordWords,
  found : wordWords,
  delIdx : wordWords,
  delPhys : wordWords,
  lastHashVal : wordWords

/-- Parameter-free Feistel-dispatched `query` in `Memory.Prog`. -/
@[expose]
def queryWithHashGenProg (d : DictParams × HashKeyArgs) : Memory.Prog (Option ℕ) := do
  let b_bits ← pure (dpBucketBits d.1)
  let b_mask ← pure (dpBucketMask d.1)
  let u_low ← pure (d.2.key &&& b_mask)
  let h_low ← pure (d.2.hashVal &&& b_mask)
  let b ← pure (h_low ^^^ u_low)
  let q ← pure (d.2.key >>> b_bits)
  let m ← pure (d.2.hashVal >>> b_bits)
  queryBodyGenProg (d.1, (((d.2.base, b), q), m))

/-- Feistel-dispatched `query` in `Memory.Prog`: computes
`b = (d.hashVal &&& (2 ^ b_bits - 1)) ^^^ (d.key &&& (2 ^ b_bits - 1))`, `q = d.key >>> b_bits`,
and `m = d.hashVal >>> b_bits`, then runs `queryBodyProg`. -/
@[expose]
def queryWithHashProg (U V w₀ n_max : ℕ) (d : HashKeyArgs) : Memory.Prog (Option ℕ) :=
  queryWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d)

@[simp]
theorem queryWithHashGenProg_mk (U V w₀ n_max : ℕ) (d : HashKeyArgs) :
    queryWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) =
      queryWithHashProg U V w₀ n_max d := rfl

/-- Parameter-free precondition for `queryWithHashGenProg` in `Realizes`. -/
@[expose]
def QueryWithHashGenPre (w : ℕ) (d : DictParams × HashKeyArgs) (s : Memory.State) : Prop :=
  let b := (d.2.hashVal &&& dpBucketMask d.1) ^^^ (d.2.key &&& dpBucketMask d.1)
  let q := d.2.key >>> dpBucketBits d.1
  let m := d.2.hashVal >>> dpBucketBits d.1
  DictParamsWf (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) ∧
  d.2.key < dpU d.1 ∧
  d.2.hashVal < 2 ^ totalMicroBits (dpNMax d.1) ∧
  SearchMicroChainGenPre w (d.1, (((d.2.base, b), q), m)) s

/-- Precondition for `queryWithHashProg` in `Realizes`. -/
@[expose]
def QueryWithHashPre (U V w₀ n_max w : ℕ) (d : HashKeyArgs) (s : Memory.State) : Prop :=
  QueryWithHashGenPre w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) s

@[simp]
theorem queryWithHashGenPre_mk (U V w₀ n_max w : ℕ) (d : HashKeyArgs) (s : Memory.State) :
    QueryWithHashGenPre w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) s ↔
      QueryWithHashPre U V w₀ n_max w d s := Iff.rfl

/-- Parameter-free `Realizes .exact` certificate for `queryWithHashGenProg`. -/
theorem realizes_queryWithHashGen :
    Realizes .exact queryWithHashGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) hashKeyArgsWords)
      (WordEncoding.encode (α := Option ℕ))
      QueryWithHashGenPre
      (fun _ _ => 0) := by
  realizeDictWith [QueryWithHashGenPre, searchMicroChainGenPre_mk, queryBodyGenProg_mk]
    using [realizes_queryBodyGen] cases ⟨dp, d⟩ from h.2.2.2.1
  exacts [fits_and_mask_xor h.2.2.2.env d.hashVal d.key, h.2.2.2]

/-- Parameter-free Feistel-dispatched `insert` in `Memory.Prog`. -/
@[expose]
def insertWithHashGenProg (d : DictParams × HashInsertArgs) : Memory.Prog Unit := do
  let b_bits ← pure (dpBucketBits d.1)
  let b_mask ← pure (dpBucketMask d.1)
  let u_low ← pure (d.2.key &&& b_mask)
  let h_low ← pure (d.2.hashVal &&& b_mask)
  let b ← pure (h_low ^^^ u_low)
  let q ← pure (d.2.key >>> b_bits)
  let m ← pure (d.2.hashVal >>> b_bits)
  insertBodyGenProg (d.1, ((((d.2.base, b), q), d.2.val), m))

/-- Feistel-dispatched `insert` in `Memory.Prog`. -/
@[expose]
def insertWithHashProg (U V w₀ n_max : ℕ) (d : HashInsertArgs) : Memory.Prog Unit :=
  insertWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d)

@[simp]
theorem insertWithHashGenProg_mk (U V w₀ n_max : ℕ) (d : HashInsertArgs) :
    insertWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) =
      insertWithHashProg U V w₀ n_max d := rfl

/-- Parameter-free precondition for `insertWithHashGenProg` in `Realizes`. -/
@[expose]
def InsertWithHashGenPre (w : ℕ) (d : DictParams × HashInsertArgs) (s : Memory.State) : Prop :=
  let b := (d.2.hashVal &&& dpBucketMask d.1) ^^^ (d.2.key &&& dpBucketMask d.1)
  let q := d.2.key >>> dpBucketBits d.1
  let m := d.2.hashVal >>> dpBucketBits d.1
  DictParamsWf (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) ∧
  d.2.key < dpU d.1 ∧
  d.2.hashVal < 2 ^ totalMicroBits (dpNMax d.1) ∧
  InsertBodyGenPre w (d.1, ((((d.2.base, b), q), d.2.val), m)) s

/-- Precondition for `insertWithHashProg` in `Realizes`. -/
@[expose]
def InsertWithHashPre (U V w₀ n_max w : ℕ) (d : HashInsertArgs) (s : Memory.State) : Prop :=
  InsertWithHashGenPre w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) s

@[simp]
theorem insertWithHashGenPre_mk (U V w₀ n_max w : ℕ) (d : HashInsertArgs) (s : Memory.State) :
    InsertWithHashGenPre w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) s ↔
      InsertWithHashPre U V w₀ n_max w d s := Iff.rfl

/-- Parameter-free `Realizes .exact` certificate for `insertWithHashGenProg`. -/
theorem realizes_insertWithHashGen :
    Realizes .exact insertWithHashGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) hashInsertArgsWords)
      (WordEncoding.encode (α := Unit))
      InsertWithHashGenPre
      (fun _ _ => 0) := by
  realizeDictWith [InsertWithHashGenPre, insertBodyGenPre_mk, InsertBodyPre, insertBodyGenProg_mk]
    using [realizes_insertBodyGen] cases ⟨dp, d⟩ from h.2.2.2.1
  exacts [fits_and_mask_xor h.2.2.2.1.env d.hashVal d.key, h.2.2.2]

/-- Parameter-free Phase 1 of Feistel-dispatched `delete` in `Memory.Prog`. -/
@[expose]
def deletePrepWithHashGenProg (d : DictParams × HashKeyArgs) :
    Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) := do
  let b_bits ← pure (dpBucketBits d.1)
  let b_mask ← pure (dpBucketMask d.1)
  let u_low ← pure (d.2.key &&& b_mask)
  let h_low ← pure (d.2.hashVal &&& b_mask)
  let b ← pure (h_low ^^^ u_low)
  let q ← pure (d.2.key >>> b_bits)
  let m ← pure (d.2.hashVal >>> b_bits)
  deletePrepGenProg (d.1, (((d.2.base, b), q), m))

/-- Phase 1 of Feistel-dispatched `delete` in `Memory.Prog`: computes `(b, q, m)` from
`(d.key, d.hashVal)` and runs `deletePrepProg`. -/
@[expose]
def deletePrepWithHashProg (U V w₀ n_max : ℕ) (d : HashKeyArgs) :
    Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  deletePrepWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d)

@[simp]
theorem deletePrepWithHashGenProg_mk (U V w₀ n_max : ℕ) (d : HashKeyArgs) :
    deletePrepWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) =
      deletePrepWithHashProg U V w₀ n_max d := rfl

/-- Parameter-free `Realizes .exact` certificate for `deletePrepWithHashGenProg`. -/
theorem realizes_deletePrepWithHashGen :
    Realizes .exact deletePrepWithHashGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) hashKeyArgsWords)
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      QueryWithHashGenPre
      (fun _ _ => 0) := by
  realizeDictWith [QueryWithHashGenPre, searchMicroChainGenPre_mk, deletePrepGenProg_mk]
    using [realizes_deletePrepGen] cases ⟨dp, d⟩ from h.2.2.2.1
  exacts [fits_and_mask_xor h.2.2.2.env d.hashVal d.key, h.2.2.2]

/-- Parameter-free Phase 2 of Feistel-dispatched `delete` in `Memory.Prog`. -/
@[expose]
def deleteFinishWithHashGenProg
    (d : DictParams × DeleteFinishHashArgs) : Memory.Prog Unit := do
  let b_bits ← pure (dpBucketBits d.1)
  let b_mask ← pure (dpBucketMask d.1)
  let u_low ← pure (d.2.key &&& b_mask)
  let h_low ← pure (d.2.hashVal &&& b_mask)
  let b ← pure (h_low ^^^ u_low)
  let m ← pure (d.2.hashVal >>> b_bits)
  let m_last ← pure (d.2.lastHashVal >>> b_bits)
  deleteFinishGenProg
    (d.1,
      { base := d.2.base, bucket := b, found := d.2.found, idx := d.2.delIdx,
        phys := d.2.delPhys, micro := m, microLast := m_last })

/-- Phase 2 of Feistel-dispatched `delete` in `Memory.Prog`: computes `(b, m)` from
`(d.key, d.hashVal)` and `m_last = d.lastHashVal >>> bucketBits n_max`, then runs
`deleteFinishProg`. -/
@[expose]
def deleteFinishWithHashProg (U V w₀ n_max : ℕ)
    (d : DeleteFinishHashArgs) : Memory.Prog Unit :=
  deleteFinishWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d)

@[simp]
theorem deleteFinishWithHashGenProg_mk (U V w₀ n_max : ℕ)
    (d : DeleteFinishHashArgs) :
    deleteFinishWithHashGenProg (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) =
      deleteFinishWithHashProg U V w₀ n_max d := rfl

/-- Parameter-free precondition for `deleteFinishWithHashGenProg` in `Realizes`. -/
@[expose]
def DeleteFinishWithHashGenPre (w : ℕ)
    (d : DictParams × DeleteFinishHashArgs) (s : Memory.State) : Prop :=
  let b := (d.2.hashVal &&& dpBucketMask d.1) ^^^ (d.2.key &&& dpBucketMask d.1)
  let m := d.2.hashVal >>> dpBucketBits d.1
  let m_last := d.2.lastHashVal >>> dpBucketBits d.1
  DictParamsWf (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) ∧
  d.2.hashVal < 2 ^ totalMicroBits (dpNMax d.1) ∧
  d.2.lastHashVal < 2 ^ totalMicroBits (dpNMax d.1) ∧
  DeleteFinishGenPre w
    (d.1,
      { base := d.2.base, bucket := b, found := d.2.found, idx := d.2.delIdx,
        phys := d.2.delPhys, micro := m, microLast := m_last }) s

/-- Precondition for `deleteFinishWithHashProg` in `Realizes`. -/
@[expose]
def DeleteFinishWithHashPre (U V w₀ n_max w : ℕ)
    (d : DeleteFinishHashArgs) (s : Memory.State) : Prop :=
  DeleteFinishWithHashGenPre w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) s

@[simp]
theorem deleteFinishWithHashGenPre_mk (U V w₀ n_max w : ℕ)
    (d : DeleteFinishHashArgs) (s : Memory.State) :
    DeleteFinishWithHashGenPre w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max), d) s ↔
      DeleteFinishWithHashPre U V w₀ n_max w d s := Iff.rfl

/-- Parameter-free `Realizes .exact` certificate for `deleteFinishWithHashGenProg`. -/
theorem realizes_deleteFinishWithHashGen :
    Realizes .exact deleteFinishWithHashGenProg
      (appendWords (WordEncoding.encode (α := DictParams)) deleteFinishHashArgsWords)
      (WordEncoding.encode (α := Unit))
      DeleteFinishWithHashGenPre
      (fun _ _ => 0) := by
  realizeDictWith [DeleteFinishWithHashGenPre, deleteFinishGenPre_mk, DeleteFinishPre,
    deleteFinishGenProg_mk] using [realizes_deleteFinishGen] cases ⟨dp, d⟩ from h.2.2.2.1
  exacts [fits_and_mask_xor h.2.2.2.1 d.hashVal d.key, h.2.2.2]

section

attribute [local irreducible] mkDictParams

/-- Unfold Feistel-dispatched wrapper preconditions and programs in both `hpre` and the goal
(safe when `mkDictParams` is `local irreducible`). -/
local macro "unfoldHashPre" h:ident : tactic =>
  `(tactic| simp only [succinct_param_simps, pure_bind,
    QueryWithHashPre, QueryWithHashGenPre, queryWithHashProg, queryWithHashGenProg,
    InsertWithHashPre, InsertWithHashGenPre, insertWithHashProg, insertWithHashGenProg,
    deletePrepWithHashProg, deletePrepWithHashGenProg,
    DeleteFinishWithHashPre, DeleteFinishWithHashGenPre,
    deleteFinishWithHashProg, deleteFinishWithHashGenProg,
    searchMicroChainGenPre_mk, queryBodyGenProg_mk, insertBodyGenPre_mk, insertBodyGenProg_mk,
    deletePrepGenProg_mk, deleteFinishGenPre_mk, deleteFinishGenProg_mk] at $h:ident ⊢)

theorem validProg_queryWithHash {U V w n_max : ℕ}
    {d : HashKeyArgs} {s : Memory.State}
    (hpre : QueryWithHashPre U V w n_max w d s) :
    ValidProg w (dictFrontier U V w n_max (hashSpace U w n_max) d.base) s
      (queryWithHashProg U V w n_max d) := by
  unfoldHashPre hpre
  exact validProg_queryBody hpre.1.1 hpre.2.2.2

theorem validProg_insertWithHash {U V w n_max : ℕ}
    {d : HashInsertArgs} {s : Memory.State}
    (hpre : InsertWithHashPre U V w n_max w d s) :
    ValidProg w (dictFrontier U V w n_max (hashSpace U w n_max) d.base) s
      (insertWithHashProg U V w n_max d) := by
  unfoldHashPre hpre
  exact validProg_insertBody hpre.1.1 hpre.1.2.1 hpre.1.2.2.1 hpre.1.2.2.2 hpre.2.2.2

theorem validProg_deletePrepWithHash {U V w n_max : ℕ}
    {d : HashKeyArgs} {s : Memory.State}
    (hpre : QueryWithHashPre U V w n_max w d s) :
    ValidProg w (dictFrontier U V w n_max (hashSpace U w n_max) d.base) s
      (deletePrepWithHashProg U V w n_max d) := by
  unfoldHashPre hpre
  exact validProg_deletePrep hpre.1.1 hpre.2.2.2

theorem validProg_deleteFinishWithHash {U V w n_max : ℕ}
    {d : DeleteFinishHashArgs} {s : Memory.State}
    (hpre : DeleteFinishWithHashPre U V w n_max w d s) :
    ValidProg w (dictFrontier U V w n_max (hashSpace U w n_max) d.base) s
      (deleteFinishWithHashProg U V w n_max d) := by
  unfoldHashPre hpre
  exact validProg_deleteFinish hpre.2.2.2

end

section

-- Keep the packed layout abstract when comparing dispatched programs and execution states.
attribute [local irreducible] mkDictParams

/-- Goal-only unfolding of Feistel-dispatched `*WithHashProg` wrappers and preconditions. -/
local macro "unfoldHashProg" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$extra,*, succinct_param_simps, pure_bind,
    queryWithHashProg, queryWithHashGenProg,
    insertWithHashProg, insertWithHashGenProg, InsertWithHashPre, InsertWithHashGenPre,
    deletePrepWithHashProg, deletePrepWithHashGenProg,
    deleteFinishWithHashProg, deleteFinishWithHashGenProg,
    DeleteFinishWithHashPre, DeleteFinishWithHashGenPre,
    queryBodyGenProg_mk, searchMicroChainGenPre_mk,
    insertBodyGenProg_mk, insertBodyGenPre_mk, InsertBodyPre,
    deletePrepGenProg_mk, deleteFinishGenProg_mk, deleteFinishGenPre_mk])

/-! ## Section 5: Dictionary-level `DictStateInv` + `probeExcess` transition specifications -/

/-- The Feistel dispatch shared by the dictionary-level specifications. The masks and shifts of the
`*WithHashProg` programs recover the bucket, quotient and micro-bucket of key `u`, the bucket and
micro-bucket are in range, and under `DictStateInv` the dispatched query precondition holds (it is
also the precondition of the first phase of `delete`). -/
private theorem dispatch_spec {U V w₀ n_max w base : ℕ}
    (hwf : DictParamsWf U V w₀ n_max)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max)) base)
    (θ : QuotHashSeed U n_max) {L : ℕ → ℕ → List ℕ} {s_abs : Dictionary.State U} {s : Memory.State}
    (hb_inv : BucketStateInv U V w₀ n_max (hashSpace U w₀ n_max) base (mOfSeed U n_max θ) L
      (bucketMapOfState U n_max (hValOfSeed U n_max θ) s_abs) s)
    (u : Fin U) :
    let q := keyQuotient (bucketBits n_max) u.val
    let h_q := hValOfSeed U n_max θ q
    let b := feistelBucket (bucketBits n_max) (hValOfSeed U n_max θ) u.val
    let m := mOfSeed U n_max θ q
    let gm := gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem
    (h_q &&& (2 ^ bucketBits n_max - 1)) ^^^ (u.val &&& (2 ^ bucketBits n_max - 1)) = b ∧
      u.val >>> bucketBits n_max = q ∧ h_q >>> bucketBits n_max = m ∧
      b < numBuckets n_max ∧ m < numMicroPerBucket n_max ∧
      QueryWithHashPre U V w₀ n_max w ⟨base, u.val, h_q⟩ s ∧
      bucketMapOfState U n_max (hValOfSeed U n_max θ) s_abs b q = s_abs u ∧
      8 * (L b m).length + 6 * (bCount n_max gm b - effBucketCap n_max) ≤
        14 + 8 * probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
          (Dictionary.dom s_abs) u := by
  intro q h_q b m gm
  have hb_eq := and_mask_xor_eq_feistelBucket (bucketBits n_max) u.val h_q
  have hb_lt := feistelBucket_lt (bucketBits n_max) (hValOfSeed U n_max θ) u.val
  have hm_lt := mOfSeed_lt U n_max θ q
  refine ⟨hb_eq, Nat.shiftRight_eq_div_pow u.val (bucketBits n_max), rfl, hb_lt, hm_lt, ?_,
    bucketMapOfState_feistelBucket hwf.2.1 _ s_abs u,
    (chain_and_overflow_le_probeExcess θ hb_inv u).2.2⟩
  unfoldHashProg [QueryWithHashPre, QueryWithHashGenPre]
  exact ⟨hwf, u.isLt, hValOfSeed_lt U n_max θ _,
    hb_eq.symm ▸ hb_inv.searchMicroChainPre henv hb_lt hm_lt⟩

/-- Dictionary-level specification of `queryWithHashProg`: establishes `QueryWithHashPre`, leaves
`s` unchanged, returns `s_abs u`, and uses at most `26 + 8 * probeExcess` memory cost. -/
theorem queryWithHashProg_dict_spec {U V w₀ n_max w base : ℕ}
    (hwf : DictParamsWf U V w₀ n_max)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max)) base)
    (θ : QuotHashSeed U n_max) {s_abs : Dictionary.State U} {s : Memory.State}
    (hinv : DictStateInv U V w₀ n_max base θ s_abs s) (u : Fin U) :
    let h_q := hValOfSeed U n_max θ (keyQuotient (bucketBits n_max) u.val)
    let d : HashKeyArgs := ⟨base, u.val, h_q⟩
    let prog := queryWithHashProg U V w₀ n_max d
    QueryWithHashPre U V w₀ n_max w d s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = s_abs u ∧
    memoryCost prog s ≤
      26 + 8 * probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
        (Dictionary.dom s_abs) u := by
  obtain ⟨L, hb_inv⟩ := hinv.hbucket
  obtain ⟨hb_eq, hq_eq, hm_eq, hb_lt, hm_lt, hpre, hB_eq, hprobe⟩ :=
    dispatch_spec (w := w) hwf henv θ hb_inv u
  have hspec := queryBodyProg_bucket_spec hb_inv henv hb_lt rfl hm_lt
  unfoldHashProg [hb_eq, hq_eq, hm_eq]
  exact ⟨hpre, hspec.1, hspec.2.2.trans hB_eq, by wram_omega [hspec.2.1]⟩

/-- Dictionary-level specification of `insertWithHashProg`: establishes `InsertWithHashPre`,
preserves `DictStateInv` for `Function.update s_abs u (some v)`, preserves memory outside the
dictionary table arrays, and satisfies the amortized `memoryCost + 66 * slotPotential` bound. -/
theorem insertWithHashProg_dict_spec {U V w₀ n_max w base : ℕ}
    (hwf : DictParamsWf U V w₀ n_max)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max)) base)
    (θ : QuotHashSeed U n_max) {s_abs : Dictionary.State U} {s : Memory.State}
    (hinv : DictStateInv U V w₀ n_max base θ s_abs s)
    (u : Fin U) (v : ℕ)
    (hval : (Dynamic.spec U V n_max).valid s_abs (.insert u v)) :
    let h_q := hValOfSeed U n_max θ (keyQuotient (bucketBits n_max) u.val)
    let d : HashInsertArgs := ⟨base, u.val, v, h_q⟩
    let prog := insertWithHashProg U V w₀ n_max d
    let s' := (Memory.spec 0).clientState s prog
    let gm₀ := gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem
    let gm' := gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s'.mem
    InsertWithHashPre U V w₀ n_max w d s ∧
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot (hashSpace U w₀ n_max) ≤ a ∧
        a < base + space U V w₀ n_max) → s'.mem a = s.mem a) ∧
    DictStateInv U V w₀ n_max base θ (Function.update s_abs u (some v)) s' ∧
    memoryCost prog s + 66 * slotPotential n_max gm' ≤
      66 * slotPotential n_max gm₀ + 184 +
        8 * probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
          (Dictionary.dom s_abs) u := by
  obtain ⟨L, hb_inv⟩ := hinv.hbucket
  obtain ⟨hb_eq, hq_eq, hm_eq, hb_lt, hm_lt, _, hB_eq, hprobe⟩ :=
    dispatch_spec (w := w) hwf henv θ hb_inv u
  have hq_lt := keyQuotient_lt_two_pow_quotientBits hwf.2.1 u.isLt
  have hv_lt : v < 2 ^ valBits V := hval.2.trans_le (Nat.le_pow_clog (by decide) V)
  obtain ⟨hf, hout, ⟨L', hinv'⟩, htot', hcost⟩ := insertBodyProg_bucket_spec hwf.1 hb_inv henv hb_lt
    (v_new := v) rfl hm_lt hq_lt hv_lt (by simpa [hB_eq, hinv.htot] using hval.1.symm)
  rw [bucketMapOfState_update hwf.2.1 _ s_abs u (some v)] at hinv'
  unfoldHashProg [hb_eq, hq_eq, hm_eq]
  refine ⟨⟨hwf, u.isLt, hValOfSeed_lt U n_max θ _, hb_inv.searchMicroChainPre henv hb_lt hm_lt,
      hq_lt, hv_lt⟩, hf, hout, ⟨⟨L', hinv'⟩, ?_⟩, by wram_omega⟩
  rw [htot', hB_eq, hinv.htot]
  split_ifs with his
  exacts [(Dictionary.card_dom_insert_eq_of_isSome his v).symm,
    (Dictionary.card_dom_insert_eq_of_eq_none (Option.not_isSome_iff_eq_none.mp his) v).symm]

/-- Dictionary-level specification of the two-phase `delete` (`deletePrepWithHashProg` followed by
`deleteFinishWithHashProg`): establishes both preconditions, preserves `DictStateInv` for
`Function.update s_abs u none`, preserves memory outside the dictionary table arrays, and bounds the
combined amortized `memoryCost` by `270 + 8 * probeExcess`. -/
theorem deleteWithHashProg_dict_spec {U V w₀ n_max w base : ℕ}
    (hwf : DictParamsWf U V w₀ n_max)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max (hashSpace U w₀ n_max)) base)
    (θ : QuotHashSeed U n_max) {s_abs : Dictionary.State U} {s : Memory.State}
    (hinv : DictStateInv U V w₀ n_max base θ s_abs s) (u : Fin U) :
    let h_q := hValOfSeed U n_max θ (keyQuotient (bucketBits n_max) u.val)
    let d_prep : HashKeyArgs := ⟨base, u.val, h_q⟩
    let prog_prep := deletePrepWithHashProg U V w₀ n_max d_prep
    ∃ found j_del phys_del q_last : ℕ,
      let prep := (((found, j_del), phys_del), q_last)
      let h_q_last := hValOfSeed U n_max θ q_last
      let d_fin : DeleteFinishHashArgs := ⟨base, u.val, h_q, found, j_del, phys_del, h_q_last⟩
      let prog_fin := deleteFinishWithHashProg U V w₀ n_max d_fin
      let s' := (Memory.spec 0).clientState s prog_fin
      let gm₀ := gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s.mem
      let gm' := gmAt base U V w₀ n_max (hashSpace U w₀ n_max) s'.mem
      (Memory.spec 0).clientResult s prog_prep = prep ∧
      QueryWithHashPre U V w₀ n_max w d_prep s ∧
      (Memory.spec 0).clientState s prog_prep = s ∧
      q_last < 2 ^ quotientBits U n_max ∧
      DeleteFinishWithHashPre U V w₀ n_max w d_fin s ∧
      s'.frontier = s.frontier ∧
      (∀ a, ¬(base + offQuot (hashSpace U w₀ n_max) ≤ a ∧
          a < base + space U V w₀ n_max) → s'.mem a = s.mem a) ∧
      DictStateInv U V w₀ n_max base θ (Function.update s_abs u none) s' ∧
      memoryCost prog_prep s + memoryCost prog_fin s + 66 * slotPotential n_max gm' ≤
        66 * slotPotential n_max gm₀ + 270 +
          8 * probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
            (Dictionary.dom s_abs) u := by
  obtain ⟨L, hb_inv⟩ := hinv.hbucket
  obtain ⟨hb_eq, hq_eq, hm_eq, hb_lt, hm_lt, hpre_prep, hB_eq, hprobe⟩ :=
    dispatch_spec (w := w) hwf henv θ hb_inv u
  obtain ⟨found, j_del, phys_del, q_last, hprep_val, hprep_st, hcost_prep, hq_last_lt, _⟩ :=
    deletePrepProg_bucket_spec hb_inv henv hb_lt rfl hm_lt
  obtain ⟨hpre_fin_inner, hf, hout, ⟨L', hinv'⟩, htot', hcost_fin⟩ :=
    deleteFinishProg_bucket_spec hb_inv henv hb_lt rfl hm_lt
      (fun q' _ => mOfSeed_lt U n_max θ q') hprep_val
  refine ⟨found, j_del, phys_del, q_last, ?_⟩
  rw [bucketMapOfState_update hwf.2.1 _ s_abs u none] at hinv'
  have hm_last : hValOfSeed U n_max θ q_last >>> bucketBits n_max = mOfSeed U n_max θ q_last := rfl
  unfoldHashProg [hb_eq, hq_eq, hm_eq, hm_last]
  refine ⟨hprep_val, hpre_prep, hprep_st, hq_last_lt,
    ⟨hwf, hValOfSeed_lt U n_max θ _, hValOfSeed_lt U n_max θ q_last, hpre_fin_inner⟩,
    hf, hout, ⟨⟨L', hinv'⟩, ?_⟩, by wram_omega⟩
  rw [htot', hB_eq, hinv.htot]
  split_ifs with his
  exacts [(Dynamic.card_dom_delete_eq_of_isSome his).symm,
    (Dynamic.card_dom_delete_eq_of_eq_none (Option.not_isSome_iff_eq_none.mp his)).symm]

end

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
