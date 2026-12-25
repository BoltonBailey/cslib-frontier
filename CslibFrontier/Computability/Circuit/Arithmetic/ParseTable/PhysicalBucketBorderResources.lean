/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyCapacity
public import CslibFrontier.Computability.WordRAM.Trace.ProgramTapeWords
public import CslibFrontier.Computability.WordRAM.Trace.RowClock
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordWidth
import CslibFrontier.Computability.WordRAM.Trace.PublicGraphSize
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The private bucket verifier at a local clock

In the proof of Theorem 14.1(2) of [OpenAI2026HamiltonianPermanent], the larger public clock
`U` is routed on a butterfly whose rows are grouped into buckets of `2 ^ low` rows, and a
logarithmic number `depth` of compressor blocks shrinks the positions. A fixed private program,
the bucket verifier of the linked coefficient program, checks each final position within `n ^ 2`
cells and ticks, on a word of `2 * w + 16` bits.

This file fixes the depth and checks every dimension of that private program. The
reservation `R = 2 ^ ⌈n ^ ρ⌉`, the word width `w = ⌈20 log₂ (n R)⌉` and the clock `U` stay at the
ambient order `n`. The bucket size `low = log₂ m / 20`, the depth and the private budgets move to
any local clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n`. Taking `ε = 1` and `m = n` gives the
ambient bounds; `floor_rpow_localClock` shows that `⌊n ^ ε⌋` is such a clock.

## Main definitions

* `BorderBucketBounds`: the word, address, time and space bounds that the private bucket
  verifier needs at a clock.

## Main results

* `exists_borderBucketBounds`: for every amplification and lane bits per level there is a depth
  divisor such that, for small enough reservation exponents and large `n`, the depth fits the
  lanes and the bucket, and `BorderBucketBounds` holds at every local clock.
* `floor_rpow_localClock`: `⌊n ^ ε⌋₊` is a local clock when `ε ≠ 0` and `ε ≤ 1`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows”, “Choosing the shared bits” and
  “Checking the private counts” (pp. 61–63)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Filter Real Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.PhysicalBucket Butterfly.Chronological.Fetch

/-- The dimensions that the private bucket verifier of the fixed linked coefficient program
needs at clock `n`, for a grid with `h` lane bits and `2 ^ low` rows per bucket, a row bus of
`k` bits and a public word of `w` bits. -/
structure BorderBucketBounds (n h low k w : ℕ) : Prop where
  /-- The port buffers and cursor temporaries fit the public word. -/
  geometry : Fits w (8 * inputPortSize h low 115 k w + 2 * (h + low))
  /-- The physical clock index is at most one bit wider than the public word. -/
  clockWidth : h + low ≤ w + 1
  /-- The physical row bus uses at most five extra bits. -/
  busWidth : k ≤ w + 5
  /-- The expanded entry header fits. -/
  inputBase_le : inputBase ≤ 2 ^ w
  /-- The serialized instruction array fits. -/
  programLength : 4 * (program.map Jobs.Instruction.native).length ≤ 2 ^ w
  /-- Every opcode and operand fits the private word. -/
  opcodes : ∀ ins ∈ program.map Jobs.Instruction.native,
    FitsFields (2 * w + 16) (fields (some ins))
  /-- The expanded header, ports, clipped advice and code fit the native budget. -/
  cells : inputBase + 6 * inputPortSize h low 115 k w +
      4 * (program.map Jobs.Instruction.native).length ≤ n ^ 2
  /-- The uniform bucket verification clock fits the native budget. -/
  ticks : 3878 + 3000 * (117 * inputPortSize h low 115 k w) ≤ n ^ 2
  /-- The private word width plus one bit is at most the clock. -/
  wordWidth : 2 * w + 17 ≤ n

/-- A depth `⌈log₂ n / divisor⌉` with a fixed divisor: the power `base ^ depth` fits in one
bucket of `2 ^ (log₂ n / 20)` rows, `lanes` lane bits per level plus the bucket bits fit in
`log₂ n`, and the depth is positive and saves the power `n ^ (1 / divisor)`. -/
private theorem exists_depth_divisor (base lanes : ℕ) :
    ∃ divisor : ℕ, 0 < divisor ∧ ∀ᶠ n : ℕ in atTop,
      let low := n.log2 / 20
      let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
      0 < depth ∧ base ^ depth ≤ 2 ^ low ∧ depth * lanes + low ≤ n.log2 ∧
        (n : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth := by
  let scale := max 1 (max (Nat.clog 2 base) lanes)
  have hScale : 1 ≤ scale := le_max_left ..
  refine ⟨40 * scale, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ (40 * scale))] with n large
  intro low depth
  have hn : 2 ≤ n := (Nat.one_lt_two_pow (by omega)).trans_le large
  have hl : 40 * scale ≤ n.log2 := (Nat.le_log2 (by omega)).mpr large
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDepth : depth ≤ n.log2 / (40 * scale) + 1 := by
    have h := Nat.ceil_le_floor_add_one (logb 2 (n : ℝ) / ((40 * scale : ℕ) : ℝ))
    rwa [Nat.floor_div_natCast, show ⌊logb 2 (n : ℝ)⌋₊ = n.log2 by
      simpa [Nat.log2_eq_log_two] using natFloor_logb_natCast 2 n] at h
  have hScaleDepth : scale * depth ≤ low := by
    have := Nat.mul_le_mul_right (40 * scale) hDepth
    have := Nat.div_mul_le_self n.log2 (40 * scale)
    ring_nf at *
    omega
  have hLanes : depth * lanes ≤ scale * depth :=
    (Nat.mul_le_mul_left _ ((le_max_right ..).trans (le_max_right ..))).trans_eq (Nat.mul_comm ..)
  have hBase : base ≤ 2 ^ scale := (Nat.le_pow_clog (by decide) base).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans (le_max_right ..)))
  refine ⟨Nat.ceil_pos.mpr (div_pos (logb_pos (by norm_num) (by exact_mod_cast hn))
    (Nat.cast_pos.mpr (by omega))), ?_, by omega, ?_⟩
  · exact (Nat.pow_le_pow_left hBase _).trans
      ((pow_mul ..).symm.trans_le (Nat.pow_le_pow_right (by decide) hScaleDepth))
  · rw [← rpow_natCast]
    refine le_of_eq_of_le ?_ (rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    rw [div_eq_mul_inv, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hnR]

/-- The border grid at a local clock `m ≤ n`: the word has at least `40` bits and holds `10 * n`,
the clock index and the row bus fit the word, and `log₂ m` fits the clock index. -/
private theorem local_grid_bounds {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {n R m : ℕ} (aux : ℕ)
    (hn : 4 ≤ n) (hR : 0 < R) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let low := m.log2 / 20
    let h := laneBits (2 * U) low
    40 ≤ w ∧ Fits w (10 * n) ∧ h + low ≤ w + 1 ∧
      RowAdjacency.busWidth 115 w 0 (U - aux) ≤ w + 5 ∧ m.log2 ≤ h + low := by
  intro U w low h
  have hu : Fits w U := NativeVerifier.fits_border_clock (by omega) hb'
  have hnR : n ≤ n * R := Nat.le_mul_of_pos_right n hR
  obtain ⟨hw, -, -, hX⟩ := NativeVerifier.border_word_estimates (hn.trans hnR)
  have hnU : n ≤ U := Nat.cast_le.mp ((self_le_rpow_of_one_le (by exact_mod_cast (by omega : 1 ≤ n))
    (by linarith : (1 : ℝ) ≤ 1 + b)).trans ((le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast hR)).trans (Nat.le_ceil _)))
  have hmLog : 2 ^ m.log2 ≤ U := (Nat.log2_self_le (by omega)).trans (hmn.trans hnU)
  have capacity : 2 * U ≤ 2 ^ (h + low) := (capacity_laneBits (2 * U) low).1
  have hSquare := Nat.le_self_pow two_ne_zero (n * R)
  refine ⟨hw, hX.of_le (by omega), (position_budget hu.le ((Nat.pow_le_pow_right (by decide)
      (Nat.div_le_self ..)).trans hmLog)).1, PublicCount.busWidth_le_word 115 w 0 _
      ((by decide : 115 < 2 ^ 40).trans_le (Nat.pow_le_pow_right (by decide) hw)) (fits_zero _)
      (hu.of_le (Nat.sub_le ..)), ?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hmLog.trans ((by omega : U ≤ 2 * U).trans capacity))

/-- A port with at most `256 * 2 ^ low * (w + 6) ^ 3` bits, for the bucket bits
`low = log₂ m / 20`, has fewer than `m ^ (1 / 8)` bits once `257 * (w + 6) ^ 3 ≤ m ^ (3 / 40)`. -/
private theorem port_le_rpow {m w D : ℕ} (hm : 1 ≤ m)
    (hD : D ≤ 256 * 2 ^ (m.log2 / 20) * (w + 6) ^ 3)
    (hCost : ((257 * (w + 6) ^ 3 : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 / 40 : ℝ)) :
    ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ := by
  have := Nat.mul_pos (Nat.two_pow_pos (m.log2 / 20)) (by positivity : 0 < (w + 6) ^ 3)
  calc
    _ ≤ ((2 ^ (m.log2 / 20) : ℕ) : ℝ) * ((257 * (w + 6) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast (show D + 1 ≤ 2 ^ (m.log2 / 20) * (257 * (w + 6) ^ 3) by nlinarith)
    _ ≤ (m : ℝ) ^ (20 : ℝ)⁻¹ * (m : ℝ) ^ (3 / 40 : ℝ) :=
      mul_le_mul (by simpa [Nat.log2_eq_log_two, one_div] using
        Nat.two_pow_log_div_le_rpow (by omega : m ≠ 0) 20) hCost (by positivity) (by positivity)
    _ = _ := by
      rw [← rpow_add (by exact_mod_cast hm)]
      norm_num

/-- `n ^ (ε / 2)` is at most a local clock `m` with `n ^ ε ≤ m + 1` once it is at least `2`. -/
private theorem rpow_half_le_localClock {ε : ℝ} {n m : ℕ} (large : 2 ≤ (n : ℝ) ^ (ε / 2))
    (hm : (n : ℝ) ^ ε ≤ m + 1) : (n : ℝ) ^ (ε / 2) ≤ m := by
  have hsq : (n : ℝ) ^ ε = ((n : ℝ) ^ (ε / 2)) ^ 2 := by
    rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  nlinarith

/-- **The private bucket at a local clock.** Fix an amplification `amplification`, `lanes` lane
bits per compressor level, a `threshold`, a multiplier `mult` and `0 < ε`. There is a depth
divisor such that, for every small enough reservation exponent `ρ` and large `n`, every local
clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n` satisfies:

* `threshold ≤ m`, the depth is positive and its lanes fit the `h` lane bits;
* `amplification ^ (mult * depth)` fits in one bucket of `2 ^ low` rows;
* the depth saves the power `m ^ (1 / divisor)`;
* a port of the bucket clock has fewer than `m ^ (1 / 8)` bits;
* `BorderBucketBounds` holds at clock `m`. -/
theorem exists_borderBucketBounds (amplification lanes threshold mult : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ divisor : ℕ, 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        ∀ m : ℕ, (n : ℝ) ^ ε ≤ m + 1 → m ≤ n →
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := laneBits (2 * U) low
          let k := RowAdjacency.busWidth 115 w 0 (U - aux)
          let D := inputPortSize h low 115 k w
          threshold ≤ m ∧ 0 < depth ∧ depth * lanes ≤ h ∧ amplification ^ (mult * depth) ≤ 2 ^ low ∧
            (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ ∧ BorderBucketBounds m h low k w := by
  obtain ⟨divisor, positiveDivisor, depthBound⟩ := exists_depth_divisor (amplification ^ mult) lanes
  let p := program.map Jobs.Instruction.native
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (depthBound.and
    (eventually_ge_atTop (max threshold (355000 + 4 * p.length))))
  obtain ⟨η, hη, wordCost⟩ := exists_word_cost_threshold (b := 3 * ε / 80) (by positivity)
    (cost := fun w => 257 * (w + 6) ^ 3) (by fun_prop)
  refine ⟨divisor, positiveDivisor, η, hη, fun ρ hρ hρη => ?_⟩
  filter_upwards [wordCost ρ hρ hρη, ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 2 (M₀ : ℝ)),
    eventually_ge_atTop (4 + 4 * p.length + maxOperand p)] with n hWordCost hLarge hn
  intro R w m hm hmn low depth b hb hb' aux U h k D
  have hxm := rpow_half_le_localClock ((le_max_left ..).trans hLarge) hm
  obtain ⟨⟨hDepth, hAmplification, (hLanes : depth * lanes + low ≤ m.log2), hSaving⟩, hmBig⟩ :=
    hM₀ m (by exact_mod_cast ((le_max_right ..).trans hLarge).trans hxm)
  have hBig : 355000 + 4 * p.length ≤ m := (le_max_right ..).trans hmBig
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨(hw : 40 ≤ w), (hFits : Fits w (10 * n)), (hClockWidth : h + low ≤ w + 1),
    (hk : k ≤ w + 5), (hLog : m.log2 ≤ h + low)⟩ :=
    local_grid_bounds hb hb' aux (by omega) (Nat.two_pow_pos _) (by omega) hmn
  have hCost : ((257 * (w + 6) ^ 3 : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 / 40 : ℝ) := by
    refine hWordCost.trans (le_of_eq_of_le ?_ (rpow_le_rpow (by positivity) hxm (by norm_num)))
    rw [← rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  have hPort := port_le_rpow (by omega) (inputPortSize_le hClockWidth hk) hCost
  have hDm : D + 1 ≤ m := by exact_mod_cast hPort.trans (rpow_le_self_of_one_le hm1 (by norm_num))
  have hWordWidth : 2 * w + 17 ≤ m := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (w + 6)
    have := hCost.trans (rpow_le_self_of_one_le hm1 (by norm_num))
    norm_cast at this
    omega
  refine ⟨(le_max_left ..).trans hmBig, hDepth, by omega, (pow_mul ..).trans_le hAmplification,
    hSaving, hPort, by fits, hClockWidth, hk,
    (by decide : inputBase ≤ 2 ^ 40).trans (Nat.pow_le_pow_right (by decide) hw),
    (hFits.of_le (show 4 * p.length ≤ 10 * n by omega)).le,
    fitsFields_of_maxOperand (by omega)
      ((hFits.of_le (show maxOperand p ≤ 10 * n by omega)).mono (by omega)), ?_, ?_, hWordWidth⟩
  · change inputBase + 6 * D + 4 * p.length ≤ m ^ 2
    nlinarith
  · change 3878 + 3000 * (117 * D) ≤ m ^ 2
    nlinarith [Nat.mul_le_mul hBig hDm]

/-- The floor of `n ^ ε` is a local clock for `ε ≠ 0` and `ε ≤ 1`: `n ^ ε ≤ ⌊n ^ ε⌋₊ + 1` and
`⌊n ^ ε⌋₊ ≤ n`. The first bound needs neither hypothesis; the pair is exactly the clock
condition of `exists_borderBucketBounds`. -/
theorem floor_rpow_localClock {ε : ℝ} (hε : ε ≠ 0) (hε1 : ε ≤ 1) (n : ℕ) :
    (n : ℝ) ^ ε ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) + 1 ∧ ⌊(n : ℝ) ^ ε⌋₊ ≤ n := by
  refine ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le_of_le ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_rpow hε]
  · exact rpow_le_self_of_one_le (by exact_mod_cast hn) hε1

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
