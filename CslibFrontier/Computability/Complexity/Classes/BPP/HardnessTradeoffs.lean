/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.CanonicalDerandomizer
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.GeneralTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.GreedyDesignSize
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Hardness-versus-randomness tradeoffs (`QP`, `SUBEXP`, and `i.o.-P` / `i.o.-NP`)

This module formalizes Impagliazzo–Wigderson [ImpagliazzoWigderson1997] / Sudan–Trevisan–Vadhan
[SudanTrevisanVadhan2001] worst-case hardness-versus-randomness tradeoffs from `E` circuit lower
bounds beyond the eventual exponential `P = BPP` endpoint in
`CslibFrontier.Computability.Complexity.Classes.BPP.WorstCaseHardness`:

1. **General- and quadratic-seed Nisan–Wigderson `ExponentialTimePRG` constructors
   (`Cslib.Complexity.exists_scheduled_exponentialTimePRG_of_isAverageCaseHard`,
   `Cslib.Complexity.exists_exponentialTimePRG_of_isAverageCaseHard`) and variable-block STV
   amplification (`Cslib.Complexity.exists_mem_E_isAverageCaseHard_of_block_schedule`):** any
   language `H ∈ E`
   whose slices are average-case hard for size `2 ^ σ(n)` (for a monotone polynomial-time
   `σ(n) ≤ n` tending to `∞`) yields an `ExponentialTimePRG` in the quadratic-seed regime
   `ℓ = Θ(n²)` with stretch `S(ℓ) = 2 ^ (σ(⌊√(ℓ / 11)⌋) / 5)` via the greedy design of
   `Cslib.Crypto.PRG.NisanWigderson.two_pow_succ_le_length_greedyMasks`
   [NisanWigderson1994]. (For linear hardness `σ(n) = Ω(n)`, the linear-seed
   `S(ℓ) = 2 ^ Ω(ℓ)` regime is already formalized in
   `CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization`.)
2. **Subexponential `E` hardness gives `BPP ⊆ QP`
   (`Cslib.Complexity.BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity`):** if some
   `L ∈ E` requires De Morgan circuits of size `2 ^ (n ^ ε)` (`ε > 0`) at all large lengths, then
   `BPP enc ⊆ ⋃ c, DTIME enc (fun n => 2 ^ (Nat.log 2 n) ^ c)` for every encoding `enc`.
3. **Superpolynomial `E` hardness gives `BPP ⊆ SUBEXP`
   (`Cslib.Complexity.BPP_subset_subexp_of_forall_poly_le_complexity`):** if some `L ∈ E` escapes
   every fixed polynomial circuit size `(n + 1) ^ k` at all large lengths, then
   `BPP enc ⊆ SUBEXP enc` for every encoding `enc`.
4. **Infinitely-often exponential `E` hardness gives `i.o.-PromiseP`, `i.o.-P`, and `i.o.-NP`
   (`Cslib.Complexity.PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity`,
   `Cslib.Complexity.BPP_subset_ioP_of_frequently_two_pow_le_complexity`,
   `Cslib.Complexity.MA_subset_ioNP_of_frequently_two_pow_le_complexity`):** if some `L ∈ E`
   requires `2 ^ (γ n)` gates (`γ > 0`) at infinitely many lengths `n`, then every problem in
   `PromiseBPP`, `BPP`, or `MA` (whose promise / encoding slices are eventually nonempty) agrees on
   all instances of length `N` for infinitely many nonempty slices `N` with a deterministic
   polynomial-time algorithm or `NP` verifier.

## Scope

* All tradeoffs in this file assume worst-case circuit lower bounds for a language `L ∈ E`
  (`DTIME(2 ^ O(n))`).
* The Babai–Fortnow–Nisan–Wigderson `EXP ⊄ P/poly → BPP ⊆ i.o.-SUBEXP` endpoint
  [BabaiFortnowNisanWigderson1993] is outside scope here.
* `exists_exponentialTimePRG_of_isAverageCaseHard` fixes the block size `n = ⌊√(ℓ / 11)⌋`
  (quadratic seed `ℓ = Θ(n²)`, stretch capped at `2 ^ O(√ℓ)`), which suffices for the `QP` and
  `SUBEXP` tradeoffs; the optimal linear-seed `2 ^ Ω(ℓ)` stretch for `σ(n) = Ω(n)` lives in
  `CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization`.

## Main results

* `Cslib.Complexity.exists_exponentialTimePRG_of_isAverageCaseHard`
* `Cslib.Complexity.BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity`
* `Cslib.Complexity.BPP_subset_subexp_of_forall_poly_le_complexity`
* `Cslib.Complexity.exists_io_nw_generator`
* `Cslib.Complexity.PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity`
* `Cslib.Complexity.BPP_subset_ioP_of_frequently_two_pow_le_complexity`
* `Cslib.Complexity.MA_subset_ioNP_of_frequently_two_pow_le_complexity`

## References

* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: Exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Filter Finset Turing.MultiTapeTM Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson Cslib.HardnessEncoding

/-! ### 1. Generalized variable-block hardness encoding in `E` -/

section GeneralizedEncoding

/-- Guarded block length: returns `b N` when `8 * b N ≤ N` and `0` otherwise, ensuring at least one
block and fitting `(m + 1) * (4 * b)` within `N`. -/
private def safeB (b : ℕ → ℕ) (N : ℕ) : ℕ :=
  if 8 * b N ≤ N then b N else 0

/-- Number of blocks `m = ⌊N / (4 * safeB b N)⌋ - 1` (or `0` when `safeB b N = 0`). -/
private def genBlockCount (b : ℕ → ℕ) (N : ℕ) : ℕ :=
  if safeB b N = 0 then 0 else N / (4 * safeB b N) - 1

private theorem safeB_eq_of_le {b : ℕ → ℕ} {N : ℕ} (h : 8 * b N ≤ N) : safeB b N = b N := by
  simp only [safeB, h, ↓reduceIte]

private theorem eight_mul_safeB_le (b : ℕ → ℕ) (N : ℕ) : 8 * safeB b N ≤ N := by
  unfold safeB
  split_ifs <;> omega

private theorem genEncodedLength_le (b : ℕ → ℕ) (N : ℕ) :
    genBlockCount b N * (4 * safeB b N) + 4 * safeB b N ≤ N := by
  by_cases h0 : safeB b N = 0
  · simp [genBlockCount, h0]
  · have h8 := eight_mul_safeB_le b N
    have hq : 1 ≤ N / (4 * safeB b N) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [genBlockCount, ite_eq_right h0, ← Nat.add_one_mul, Nat.sub_add_cancel hq]
    exact Nat.div_mul_le_self N (4 * safeB b N)

private theorem genBlockCount_pos {b : ℕ → ℕ} {N : ℕ} (h0 : safeB b N ≠ 0) :
    1 ≤ genBlockCount b N := by
  have h8 := eight_mul_safeB_le b N
  have hq2 : 2 ≤ N / (4 * safeB b N) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  rw [genBlockCount, ite_eq_right h0]
  omega

private theorem genBlockCount_le (b : ℕ → ℕ) (N : ℕ) : genBlockCount b N ≤ N := by
  by_cases h0 : safeB b N = 0
  · simp [genBlockCount, h0]
  · rw [genBlockCount, ite_eq_right h0]
    exact (Nat.sub_le _ 1).trans (Nat.div_le_self _ _)

private theorem genBlockCount_mul_safeB_bounds {b : ℕ → ℕ} {N : ℕ}
    (hb : 1 ≤ b N) (h16 : 16 * b N ≤ N) :
    N ≤ 8 * (genBlockCount b N * safeB b N) ∧ 4 * (genBlockCount b N * safeB b N) ≤ N := by
  have hsafe : safeB b N = b N := safeB_eq_of_le (by omega)
  set q := N / (4 * b N)
  have hq4 : 4 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hlt : N < (q + 1) * (4 * b N) := by
    have : N < q * (4 * b N) + 4 * b N := Nat.lt_div_mul_add (a := N) (b := 4 * b N) (by omega)
    nlinarith
  have hle : q * (4 * b N) ≤ N := Nat.div_mul_le_self N (4 * b N)
  rw [genBlockCount, ite_eq_right (by omega : safeB b N ≠ 0), hsafe]
  have hq_sub : q + 1 ≤ 2 * (q - 1) := by omega
  have hsub : (q - 1) * (4 * b N) ≤ q * (4 * b N) := Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
  exact ⟨hlt.le.trans ((Nat.mul_le_mul_right _ hq_sub).trans_eq (by ring)), by linarith⟩

/-- Variable-block encoded slice at length `N` reading `m = genBlockCount b N` blocks of
`w = 4 * safeB b N` bits over `BinaryField w`. -/
private noncomputable def genEncodedSlice (L : Language Bool) (b : ℕ → ℕ) (N : ℕ) :
    BooleanFunction N :=
  if hb : safeB b N = 0 then fun _ => false else
    fun y => hardnessEncode (BinaryField.equivBits (w := 4 * safeB b N) (by omega)).toEquiv
      (BinaryField.embed (by omega) (by omega))
      (L.slice (genBlockCount b N * safeB b N))
      (fun i => y (Fin.castLE (genEncodedLength_le b N) i))

private noncomputable def genEncodedLanguage (L : Language Bool) (b : ℕ → ℕ) : Language Bool :=
  Language.ofSlices (genEncodedSlice L b)

private theorem encodedSlice_at_exact (L : Language Bool) (m b' : ℕ) (hb : b' ≠ 0) :
    encodedSlice L m (m * (4 * b') + 4 * b') =
      hardnessEncode (BinaryField.equivBits (w := 4 * b') (by omega)).toEquiv
        (BinaryField.embed (by omega) (by omega)) (L.slice (m * b')) := by
  have hbl : blockLength m (m * (4 * b') + 4 * b') = b' := by
    rw [blockLength, show m * (4 * b') + 4 * b' = 4 * (m + 1) * b' by ring,
      Nat.mul_div_cancel_left _ (by positivity)]
  funext z
  rw [encodedSlice, dite_eq_right (by omega)]
  have aux : ∀ (b₀ : ℕ) (_ : b₀ = b') (hle : m * (4 * b₀) + 4 * b₀ ≤ m * (4 * b') + 4 * b')
      (_ : b₀ ≠ 0),
      hardnessEncode (BinaryField.equivBits (w := 4 * b₀) (by omega)).toEquiv
        (BinaryField.embed (by omega) (by omega)) (L.slice (m * b₀))
        (fun i => z (Fin.castLE hle i)) =
      hardnessEncode (BinaryField.equivBits (w := 4 * b') (by omega)).toEquiv
        (BinaryField.embed (by omega) (by omega)) (L.slice (m * b')) z := by
    rintro _ rfl _ _
    rfl
  exact aux _ hbl (encodedLength_le m _) (by omega)

private theorem genEncodedSlice_eq_encodedSlice_prefix (L : Language Bool) (b : ℕ → ℕ) {N : ℕ}
    (hb : safeB b N ≠ 0) (y : BitString N) :
    genEncodedSlice L b N y =
      encodedSlice L (genBlockCount b N)
        (genBlockCount b N * (4 * safeB b N) + 4 * safeB b N)
        (fun i => y (Fin.castLE (genEncodedLength_le b N) i)) := by
  rw [genEncodedSlice, dite_eq_right hb,
    encodedSlice_at_exact L (genBlockCount b N) (safeB b N) hb]

/-- Variable-block average-case hardness at a single length `N`, proved directly by prefix
restriction and `HardnessEncoding.isAverageCaseHard_encodedSlice_of`. -/
private theorem isAverageCaseHard_genEncodedSlice_of {L : Language Bool} {b : ℕ → ℕ} {N σ : ℕ}
    (hb : 1 ≤ safeB b N)
    (hev : (2 ^ 27 * genBlockCount b N ^ 3 + 4608 * genBlockCount b N + 128) * safeB b N ^ 6 ≤
      2 ^ (safeB b N / 4))
    (hσ : 50 * (σ + 2) ≤ safeB b N + 1)
    (hhard : 2 ^ (40 * safeB b N) ≤
      complexity interpretation (single (L.slice (genBlockCount b N * safeB b N)))) :
    IsAverageCaseHard (genEncodedSlice L b N) (2 ^ σ) := by
  classical
  set m := genBlockCount b N
  set b' := safeB b N
  set N₀ := m * (4 * b') + 4 * b'
  have hb0 : b' ≠ 0 := by omega
  have hN₀_le : N₀ ≤ N := genEncodedLength_le b N
  have hbl : blockLength m N₀ = b' := by
    rw [blockLength, show N₀ = 4 * (m + 1) * b' by dsimp only [N₀]; ring,
      Nat.mul_div_cancel_left _ (by positivity)]
  have hbase : IsAverageCaseHard (encodedSlice L m N₀) (2 ^ (σ + 2)) :=
    isAverageCaseHard_encodedSlice_of (genBlockCount_pos hb0) (by rwa [hbl]) (by rwa [hbl])
      (by rwa [hbl]) (by rwa [hbl])
  rw [isAverageCaseHard_iff_of_pos (Nat.two_pow_pos _)] at hbase ⊢
  intro g hg
  by_contra! hcon
  rw [lt_div_iff₀ (by positivity)] at hcon
  have hagree : (1 / 2 + 1 / ((2 ^ σ : ℕ) : ℝ)) * 2 ^ N <
      #{y : BitString N | g y = encodedSlice L m N₀ (fun i => y (Fin.castLE hN₀_le i))} := by
    have hcard : #{y : BitString N | g y = genEncodedSlice L b N y} =
        #{y : BitString N | g y = encodedSlice L m N₀ (fun i => y (Fin.castLE hN₀_le i))} :=
      congrArg Finset.card (Finset.filter_congr fun y _ => by
        rw [genEncodedSlice_eq_encodedSlice_prefix L b hb0 y])
    rwa [← hcard]
  obtain ⟨C, hC_comp, hC_agree⟩ := exists_complexity_le_of_agree_prefix hN₀_le _ g hagree
  have hC_sz : complexity interpretation (single C) ≤ 2 ^ (σ + 2) := by
    have := Nat.one_le_two_pow (n := σ)
    have : 2 ^ (σ + 2) = 4 * 2 ^ σ := by ring
    omega
  have hle_base := (div_le_iff₀ (by positivity)).1 (hbase C hC_sz)
  have hstep : (1 / 2 + 1 / ((2 ^ (σ + 2) : ℕ) : ℝ)) * 2 ^ N₀ ≤
      (1 / 2 + 1 / ((2 ^ σ : ℕ) : ℝ)) * 2 ^ N₀ := by
    gcongr
    omega
  linarith

/-- Congruence for `encodedSlice` along a length equality `N₁ = N₂`. -/
private theorem encodedSlice_congr_len {L : Language Bool} {m N₁ N₂ : ℕ} (h : N₁ = N₂)
    (z₁ : BitString N₁) (z₂ : BitString N₂) (hz : ∀ i, z₁ i = z₂ (i.cast h)) :
    encodedSlice L m N₁ z₁ = encodedSlice L m N₂ z₂ := by
  subst h
  congr 1
  funext i
  exact hz i

private theorem encodedProgramAt_gen_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (b : ℕ → ℕ) (y : List Bool) :
    encodedProgramAt (genBlockCount b y.length) gL y (safeB b y.length) =
      genEncodedSlice L b y.length fun i => y[i] := by
  set m := genBlockCount b y.length
  set b' := safeB b y.length
  by_cases hb : b' = 0
  · rw [encodedProgramAt, encodedProgramFromPts, genEncodedSlice, ite_eq_left hb, dite_eq_left hb]
  · set N₀ := m * (4 * b') + 4 * b'
    have htake_len : (y.take N₀).length = N₀ := List.length_take_of_le (genEncodedLength_le b _)
    have hbl' : blockLength m (y.take N₀).length = b' := by
      have hN₀_eq : N₀ = 4 * (m + 1) * b' := by
        dsimp only [N₀]
        ring
      rw [htake_len, blockLength, hN₀_eq, Nat.mul_div_cancel_left _ (by positivity)]
    have hprog := encodedProgram_eq (L := L) hgL m (y.take N₀)
    rw [encodedProgram, hbl'] at hprog
    have hdrop_take (k : ℕ) (hk : k + 4 * b' ≤ N₀) :
        ((y.take N₀).drop k).take (4 * b') = (y.drop k).take (4 * b') := by
      rw [List.drop_take, List.take_take, min_eq_left (by omega)]
    have hsame : encodedProgramAt m gL (y.take N₀) b' = encodedProgramAt m gL y b' := by
      unfold encodedProgramAt encodedProgramFromPts
      rw [ite_eq_right hb, ite_eq_right hb, hdrop_take (m * (4 * b')) le_rfl]
      have h2 : ((List.range m).map fun i => ((y.take N₀).drop (i * (4 * b'))).take (4 * b')) =
          (List.range m).map fun i => (y.drop (i * (4 * b'))).take (4 * b') := by
        refine List.map_congr_left fun i hi => hdrop_take _ ?_
        have : i + 1 ≤ m := List.mem_range.1 hi
        dsimp only [N₀]
        nlinarith
      rw [h2]
    rw [← hsame, hprog, genEncodedSlice_eq_encodedSlice_prefix L b hb]
    exact encodedSlice_congr_len htake_len _ _ fun i => List.getElem_take

private theorem computableInPolyTime_encodedProgramAt
    {m b : List Bool × ℕ → ℕ} {gL : List Bool → Bool} {k : ℕ}
    (hm : ComputableInPolyTime m (encProd encBits encUnary) encUnary)
    (hb : ComputableInPolyTime b (encProd encBits encUnary) encUnary)
    (h4b_le : ∀ x, 4 * b x ≤ padLength x)
    (hmb_le : ∀ x, m x * b x ≤ padLength x)
    (hgL : ComputableInOWithOutput gL encBits encBool (fun y => 2 ^ (k * y.length))
      fun y => 2 ^ (k * y.length)) :
    ComputableInPolyTime (fun x : List Bool × ℕ => encodedProgramAt (m x) gL x.1 (b x))
      (encProd encBits encUnary) encBool := by
  have h2pad : PolyBounded (fun x : List Bool × ℕ => (encProd encBits encUnary x).length)
      (fun x => 2 ^ padLength x) := by
    unfold padLength
    growth_poly
  have hb_le (x : List Bool × ℕ) : b x ≤ padLength x := by
    have := h4b_le x
    omega
  have h4b : ComputableInPolyTime (fun x => 4 * b x) (encProd encBits encUnary) encUnary := by
    fun_prop
  have hMb : ComputableInPolyTime (fun x => m x * b x) (encProd encBits encUnary) encUnary := by
    fun_prop
  have hE := ComputableInPolyTime.bitsEnumList_of_polyBounded hb (by growth_poly [hb_le])
  have hEn := ComputableInPolyTime.bitsEnumList_of_polyBounded hMb (by growth_poly [hmb_le])
  have htest := ComputableInOWithOutput.computableInPolyTime_take
    (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k h)) hgL hMb
    (by growth_poly [hmb_le])
  have hpts : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        (BitString.enumList (m x * b x)).filter fun z => gL (z.take (m x * b x)))
      (encProd encBits encUnary) (encList encBits) :=
    ComputableInPolyTime.filterWithInput hEn htest
  have htab := BinaryField.computableInPolyTime_fieldTable h4b (by growth_poly [hb_le])
  have hxs : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        (List.range (m x)).map fun i => (x.1.drop (i * (4 * b x))).take (4 * b x))
      (encProd encBits encUnary) (encList encBits) := by polytime
  have hlde := computableInPolyTime_ldeVal' htab h4b hb hm hE hpts hxs
  have helse := ComputableInPolyTime.bitsListDot (by polytime) hlde
  polytime [encodedProgramAt, encodedProgramFromPts]

private theorem computableInPolyTime_genPaddedProgram {b : ℕ → ℕ}
    (hb_pt : ComputableInPolyTime b encUnary encUnary)
    {gL : List Bool → Bool} {k : ℕ}
    (hgL : ComputableInOWithOutput gL encBits encBool (fun y => 2 ^ (k * y.length))
      fun y => 2 ^ (k * y.length)) :
    ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        encodedProgramAt (genBlockCount b (padLength x)) gL x.1 (safeB b (padLength x)))
      (encProd encBits encUnary) encBool := by
  have _ := computableInPolyTime_padLength
  have hsb : ComputableInPolyTime (fun x => safeB b (padLength x))
      (encProd encBits encUnary) encUnary := by polytime [safeB]
  have hm : ComputableInPolyTime (fun x => genBlockCount b (padLength x))
      (encProd encBits encUnary) encUnary := by polytime [genBlockCount]
  exact computableInPolyTime_encodedProgramAt hm hsb
    (fun x => (Nat.le_add_left _ _).trans (genEncodedLength_le b (padLength x)))
    (fun x => by nlinarith [genEncodedLength_le b (padLength x)]) hgL

/-- For any `L ∈ E` and any polynomial-time unary block-length schedule `b`, the variable-block
encoded language `genEncodedLanguage L b` lies in `E`. -/
private theorem genEncodedLanguage_mem_E {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ E encBits) {b : ℕ → ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary) :
    (genEncodedLanguage L b : Set (List Bool)) ∈ E encBits := by
  obtain ⟨k, hk⟩ := mem_E_iff.1 hL
  obtain ⟨gL, hgL, hgLO⟩ := exists_computableInO_of_mem_DTIME hk
  have h := setOf_mem_E_of_computableInPolyTime_pad
    (computableInPolyTime_genPaddedProgram hb hgLO)
  suffices (genEncodedLanguage L b : Set (List Bool)) =
      {y | encodedProgramAt (genBlockCount b (padLength (y, 2 ^ y.length))) gL y
        (safeB b (padLength (y, 2 ^ y.length))) = true} by
    rwa [this]
  ext y
  change y ∈ genEncodedLanguage L b ↔
    encodedProgramAt (genBlockCount b (padLength (y, 2 ^ y.length))) gL y
      (safeB b (padLength (y, 2 ^ y.length))) = true
  have hpl : padLength (y, 2 ^ y.length) = y.length := by
    simp only [padLength, Nat.log_pow one_lt_two, min_self]
  rw [hpl, encodedProgramAt_gen_eq (L := L) hgL]
  rfl

end GeneralizedEncoding

/-! ### 3. Quadratic-seed Nisan–Wigderson `ExponentialTimePRG` constructor -/

section NWExponentialPRG

private theorem tendsto_nthRoot_atTop (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (Nat.nthRoot r) atTop atTop :=
  tendsto_atTop_atTop.2 fun M => ⟨M ^ r, fun _ hn => (Nat.le_nthRoot_iff (by omega)).2 hn⟩

private theorem advantage_zero_lt (G : List Bool → List Bool) (S : ℕ → ℕ) {ℓ : ℕ}
    (hS0 : S ℓ = 0) (test : BooleanFunction (S ℓ)) :
    (wordFamily G S ℓ).advantage (fun y => PMF.pure (test y)) < 1 / 10 := by
  rw [Generator.advantage_pure_eq]
  have hsub : Subsingleton (BitString (S ℓ)) := ⟨fun _ _ => funext fun i => by
    have := i.isLt
    omega⟩
  have hconst : ∀ y : BitString (S ℓ), test y = test (fun _ => false) :=
    fun y => congrArg test (Subsingleton.elim _ _)
  cases hb : test (fun _ => false) <;> simp [hconst, hb]

private theorem complexity_cast_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : BooleanFunction m₁) :
    complexity interpretation (single (fun y : BitString m₂ => f (fun i => y (i.cast h)))) =
      complexity interpretation (single f) := by
  subst h; rfl

private theorem card_filter_cast_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : BooleanFunction m₁) :
    #{y : BitString m₂ | f (fun i => y (i.cast h)) = true} = #{y : BitString m₁ | f y = true} := by
  subst h; rfl

private theorem card_filter_bitString_cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (P : List Bool → Prop) [DecidablePred P] :
    #{z : BitString k₁ | P (List.ofFn z)} = #{z : BitString k₂ | P (List.ofFn z)} := by
  subst h; rfl

private theorem computableInO_scheduled_nwGenerator
    {gH : List Bool → Bool} {kH ℓ₀ : ℕ} {σ nwB : ℕ → ℕ}
    (hgHO : ComputableInOWithOutput gH encBits encBool (fun y => 2 ^ (kH * y.length))
      fun y => 2 ^ (kH * y.length))
    (hσ_pt : ComputableInPolyTime σ encUnary encUnary)
    (hσ_le : ∀ n, σ n ≤ n)
    (hb_pt : ComputableInPolyTime nwB encUnary encUnary)
    (hb_le : ∀ ℓ, nwB ℓ ≤ ℓ) :
    let nwA := fun ℓ => σ (nwB ℓ) / 5
    let G := fun z : List Bool =>
      if z.length < ℓ₀ then []
      else listGenerator gH (nwB z.length)
        ((greedyMasks z.length (nwB z.length) (nwA z.length)).take (2 ^ nwA z.length)) z
    ∃ c : ℕ, ComputableInOWithOutput G encBits encBits
      (fun z => 2 ^ (c * z.length)) (fun z => 2 ^ (c * z.length)) := by
  intro nwA G
  let Gpad (p : List Bool × ℕ) : List Bool :=
    let ℓ := padLength p
    if ℓ < ℓ₀ then []
    else listGenerator gH (nwB ℓ) ((greedyMasks ℓ (nwB ℓ) (nwA ℓ)).take (2 ^ nwA ℓ)) p.1
  have hpad := computableInPolyTime_padLength
  have hnwB_pt : ComputableInPolyTime (fun p => nwB (padLength p))
      (encProd encBits encUnary) encUnary := by polytime
  have hnwA_pt : ComputableInPolyTime (fun p => nwA (padLength p))
      (encProd encBits encUnary) encUnary := by polytime [nwA]
  have h2pad (p : List Bool × ℕ) : 2 ^ padLength p ≤ p.2 + 1 :=
    (Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans (Nat.pow_log_le_add_one 2 p.2)
  have h2A_pt : ComputableInPolyTime (fun p => 2 ^ nwA (padLength p))
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded (by polytime)
      (bound := fun p => p.2 + 1) (by polytime) fun p =>
        (Nat.pow_le_pow_right two_pos
          (((Nat.div_le_self _ 5).trans (hσ_le _)).trans (hb_le (padLength p)))).trans (h2pad p)
  have hgen_pt : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        listGenerator gH (nwB (padLength p))
          ((greedyMasks (padLength p) (nwB (padLength p)) (nwA (padLength p))).take
            (2 ^ nwA (padLength p))) p.1)
      (encProd encBits encUnary) encBits :=
    computableInPolyTime_listGenerator
      (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left kH h)) hgHO hnwB_pt
      (ComputableInPolyTime.listTakeWithInput
        (computableInPolyTime_greedyMasks hpad hnwB_pt hnwA_pt (by growth_poly [h2pad]))
        h2A_pt)
      (by polytime) (by growth_poly [h2pad, hb_le])
  have hGpad_pt : ComputableInPolyTime Gpad (encProd encBits encUnary) encBits := by
    polytime [Gpad]
  obtain ⟨C, D, hO⟩ := hGpad_pt.exists_computableInO_pad (ν := List.length)
    ComputableInPolyTime.length_bits
  have heq : (fun z : List Bool => Gpad (z, 2 ^ z.length)) = G := funext fun z => by
    simp only [Gpad, G, padLength, Nat.log_pow one_lt_two, min_self]
  rw [heq] at hO
  obtain ⟨K, hK, hKpos⟩ := hO
  have hstep (z : List Bool) :
      K * (C * 2 ^ (D * z.length) * (z.length + 1) ^ D + 1) ≤
        K * (C + 1) * (2 ^ ((2 * D + 1) * z.length) + 1) := by
    have h2 : (z.length + 1) ^ D ≤ 2 ^ (D * z.length) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self D).trans_eq (by rw [← pow_mul, mul_comm])
    have hbound : C * 2 ^ (D * z.length) * (z.length + 1) ^ D ≤
        (C + 1) * 2 ^ ((2 * D + 1) * z.length) := by
      calc C * 2 ^ (D * z.length) * (z.length + 1) ^ D
          ≤ C * (2 ^ (D * z.length) * 2 ^ (D * z.length)) := by
            rw [mul_assoc]
            gcongr
        _ = C * 2 ^ (2 * D * z.length) := by
            rw [← pow_add, show D * z.length + D * z.length = 2 * D * z.length by ring]
        _ ≤ (C + 1) * 2 ^ ((2 * D + 1) * z.length) :=
            Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_right two_pos (by nlinarith))
    nlinarith
  exact ⟨2 * D + 1, ComputableInOWithOutput.of_bounds hK (K * (C + 1)) hstep hstep fun z =>
    (hKpos z).trans (hstep z)⟩

private theorem scheduled_nwGenerator_advantage_lt
    {H : Language Bool} {gH : List Bool → Bool} {ℓ n a sN : ℕ}
    {G : List Bool → List Bool} {S : ℕ → ℕ}
    (hslice : (fun y : BitString n => gH (List.ofFn y)) = H.slice n)
    (hhard_n : IsAverageCaseHard (H.slice n) (2 ^ sN))
    (ha10 : 10 ≤ a) (h5a : 5 * a ≤ sN)
    (hS_eq : S ℓ = 2 ^ a)
    (hlen : 2 ^ a ≤ (greedyMasks ℓ n a).length)
    (hG_eq : ∀ z : BitString ℓ,
      G (List.ofFn z) = listGenerator gH n ((greedyMasks ℓ n a).take (2 ^ a)) (List.ofFn z))
    {test : BooleanFunction (S ℓ)}
    (htest : complexity interpretation (single test) ≤ (S ℓ) ^ 3) :
    (wordFamily G S ℓ).advantage (fun y => PMF.pure (test y)) < 1 / 10 := by
  have hsz : (2 ^ a) ^ 3 + 1 + 2 ^ a * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ 2 ^ sN := by
    have hlt := Nat.lt_two_pow_self (n := a - 2)
    have hpow : 4 * 2 ^ (a - 2) = 2 ^ a := by
      conv_rhs => rw [show a = a - 2 + 2 by omega]
      ring
    have h2a : 2 * a + 4 ≤ 2 ^ a := by omega
    have h1 : 2 ^ a * (2 * a + 3) + 1 ≤ 2 ^ a * 2 ^ a := by
      have := Nat.one_le_two_pow (n := a)
      nlinarith
    have hterm : 2 ^ a * (2 ^ a * (2 * a + 3) + 1) ≤ (2 ^ a) ^ 3 :=
      (Nat.mul_le_mul_left _ h1).trans_eq (by ring)
    have h4 : 4 * (2 ^ a) ^ 3 ≤ 2 ^ sN := by
      rw [← pow_mul]
      exact (show 4 * 2 ^ (a * 3) = 2 ^ (a * 3 + 2) by ring).trans_le
        (Nat.pow_le_pow_right two_pos (by omega))
    have := Nat.one_le_two_pow (n := a)
    nlinarith
  have hslack : ((2 ^ a : ℕ) : ℝ) < 1 / 10 * ((2 ^ sN : ℕ) : ℝ) := by
    have h16 : 16 * 2 ^ a ≤ 2 ^ sN :=
      (show 16 * 2 ^ a = 2 ^ (a + 4) by ring).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have := Nat.one_le_two_pow (n := a)
    cast_linarith
  let test' : BooleanFunction (2 ^ a) := fun y => test (fun i => y (i.cast hS_eq))
  have htest' : complexity interpretation (single test') ≤ (2 ^ a) ^ 3 := by
    rw [complexity_cast_eq hS_eq test]
    exact htest.trans_eq (by rw [hS_eq])
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy ℓ n a (2 ^ a) hlen)
    hhard_n hsz hslack test' htest'
  rw [Generator.advantage_pure_eq]
  have h1 : #{z : BitString ℓ | test (wordFamily G S ℓ z) = true} =
      #{z : BitString ℓ | test' (generator (Design.greedy ℓ n a (2 ^ a) hlen)
        (H.slice n) z) = true} := by
    refine congrArg Finset.card (Finset.filter_congr fun z _ =>
      Eq.to_iff (congrArg (fun b => b = true) (congrArg test ?_)))
    funext i
    change (G (List.ofFn z)).getD i false = _
    rw [hG_eq z, listGenerator_take_greedyMasks hlen gH z, hslice,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (i.cast hS_eq).isLt),
      Option.getD_some, List.getElem_ofFn]
    rfl
  have h2 : (#{y : BitString (S ℓ) | test y = true} : ℝ) / 2 ^ S ℓ =
      (#{r : BitString (2 ^ a) | test' r = true} : ℝ) / 2 ^ (2 ^ a) :=
    congrArg₂ (· / ·) (by exact_mod_cast (card_filter_cast_eq hS_eq test).symm)
      (by rw [hS_eq])
  rw [h1, h2]
  exact hgap

/-- **General-schedule Nisan–Wigderson `ExponentialTimePRG` constructor**
[NisanWigderson1994], [AroraBarak09]: if `H ∈ E` has slices
average-case hard for size `2 ^ σ(n)` at all large lengths `n` (where `σ : ℕ → ℕ` is monotone,
polynomial-time in unary, `σ n ≤ n`, and `σ n → ∞`), then any monotone unary-poly-time block
schedule `nwB ℓ ≤ ℓ` with `nwB → ∞` and eventually `10 * (nwB ℓ) ^ 2 < ℓ * (σ (nwB ℓ) / 5)`
yields an `ExponentialTimePRG G S` with stretch `S ℓ = 2 ^ (σ (nwB ℓ) / 5)` eventually. -/
theorem exists_scheduled_exponentialTimePRG_of_isAverageCaseHard
    {H : Language Bool} (hH : (H : Set (List Bool)) ∈ E encBits)
    {σ nwB : ℕ → ℕ} (hσ_mono : Monotone σ)
    (hσ_pt : ComputableInPolyTime σ encUnary encUnary)
    (hσ_le : ∀ n, σ n ≤ n) (hσ_top : Tendsto σ atTop atTop)
    (hnwB_mono : Monotone nwB)
    (hb_pt : ComputableInPolyTime nwB encUnary encUnary)
    (hb_le : ∀ ℓ, nwB ℓ ≤ ℓ) (hnwB_top : Tendsto nwB atTop atTop)
    (h10_ev : ∀ᶠ ℓ : ℕ in atTop, 10 * (nwB ℓ) ^ 2 < ℓ * (σ (nwB ℓ) / 5))
    (hhard : ∀ᶠ n : ℕ in atTop, IsAverageCaseHard (H.slice n) (2 ^ σ n)) :
    ∃ (G : List Bool → List Bool) (S : ℕ → ℕ),
      ExponentialTimePRG G S ∧
      ∀ᶠ ℓ : ℕ in atTop, S ℓ = 2 ^ (σ (nwB ℓ) / 5) := by
  obtain ⟨kH, hHk⟩ := mem_E_iff.1 hH
  obtain ⟨gH, hgH, hgHO⟩ := exists_computableInO_of_mem_DTIME hHk
  have hslice (n : ℕ) : (fun y : BitString n => gH (List.ofFn y)) = H.slice n :=
    funext fun y => Bool.eq_iff_iff.2 ((hgH _).symm.trans Language.slice_eq_true_iff.symm)
  let nwA (ℓ : ℕ) : ℕ := σ (nwB ℓ) / 5
  have hnwA_mono : Monotone nwA := fun _ _ h => Nat.div_le_div_right (hσ_mono (hnwB_mono h))
  have hnwA_top : Tendsto nwA atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide)).comp (hσ_top.comp hnwB_top)
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1
    (((hnwB_top.eventually (hhard.and (eventually_ge_atTop 1))).and
      (hnwA_top.eventually (eventually_ge_atTop 10))).and h10_ev)
  let S (ℓ : ℕ) : ℕ := if ℓ < ℓ₀ then 0 else 2 ^ nwA ℓ
  let G (z : List Bool) : List Bool :=
    if z.length < ℓ₀ then []
    else listGenerator gH (nwB z.length)
      ((greedyMasks z.length (nwB z.length) (nwA z.length)).take (2 ^ nwA z.length)) z
  have hmasks_len {ℓ : ℕ} (hℓ : ℓ₀ ≤ ℓ) :
      2 ^ nwA ℓ ≤ (greedyMasks ℓ (nwB ℓ) (nwA ℓ)).length := by
    obtain ⟨⟨⟨_, hB_pos⟩, _⟩, h10⟩ := hℓ₀ ℓ hℓ
    have := hσ_le (nwB ℓ)
    exact (Nat.pow_le_pow_right two_pos (Nat.le_succ _)).trans
      (two_pow_succ_le_length_greedyMasks (by dsimp only [nwA]; omega) h10)
  have hG_time := computableInO_scheduled_nwGenerator (ℓ₀ := ℓ₀) hgHO hσ_pt hσ_le hb_pt hb_le
  refine ⟨G, S, ⟨?_, ?_, hG_time, ?_⟩,
    eventually_atTop.2 ⟨ℓ₀, fun ℓ hℓ => ite_eq_right (not_lt.2 hℓ)⟩⟩
  · intro ℓ₁ ℓ₂ hle
    dsimp only [S]
    split_ifs <;> first
      | exact Nat.zero_le _
      | omega
      | exact Nat.pow_le_pow_right two_pos (hnwA_mono hle)
  · intro z
    dsimp only [G, S]
    split_ifs with hlt
    · rfl
    · simp only [listGenerator, List.length_map, List.length_take]
      exact min_eq_left (hmasks_len (not_lt.1 hlt))
  · rintro ℓ _ ⟨test, htest, rfl⟩
    by_cases hlt : ℓ < ℓ₀
    · exact advantage_zero_lt G S (by simp only [S, hlt, ↓reduceIte]) test
    · obtain ⟨⟨⟨hhard_n, _⟩, ha10⟩, _⟩ := hℓ₀ ℓ (not_lt.1 hlt)
      exact scheduled_nwGenerator_advantage_lt (hslice (nwB ℓ)) hhard_n ha10
        (Nat.mul_div_le (σ (nwB ℓ)) 5) (by simp only [S, hlt, ↓reduceIte])
        (hmasks_len (not_lt.1 hlt))
        (fun z => by simp only [G, List.length_ofFn, hlt, ↓reduceIte]) htest

/-- **Quadratic-seed Nisan–Wigderson `ExponentialTimePRG` constructor** specializing
`exists_scheduled_exponentialTimePRG_of_isAverageCaseHard` to `nwB ℓ = ⌊√(ℓ / 11)⌋`. -/
theorem exists_exponentialTimePRG_of_isAverageCaseHard
    {H : Language Bool} (hH : (H : Set (List Bool)) ∈ E encBits)
    {σ : ℕ → ℕ} (hσ_mono : Monotone σ)
    (hσ_pt : ComputableInPolyTime σ encUnary encUnary)
    (hσ_le : ∀ n, σ n ≤ n)
    (hσ_top : Tendsto σ atTop atTop)
    (hhard : ∀ᶠ n : ℕ in atTop, IsAverageCaseHard (H.slice n) (2 ^ σ n)) :
    ∃ (G : List Bool → List Bool) (S : ℕ → ℕ),
      ExponentialTimePRG G S ∧
      ∀ᶠ ℓ : ℕ in atTop, S ℓ = 2 ^ (σ (Nat.nthRoot 2 (ℓ / 11)) / 5) := by
  let nwB (ℓ : ℕ) : ℕ := Nat.nthRoot 2 (ℓ / 11)
  have hnwB_top : Tendsto nwB atTop atTop :=
    (tendsto_nthRoot_atTop 2 (by decide)).comp (Nat.tendsto_div_const_atTop (by decide))
  refine exists_scheduled_exponentialTimePRG_of_isAverageCaseHard hH hσ_mono hσ_pt hσ_le hσ_top
    (fun _ _ h => Nat.nthRoot_mono (by decide) (Nat.div_le_div_right h)) (by polytime)
    (fun ℓ => ((Nat.le_self_pow (by decide) _).trans
        (Nat.pow_nthRoot_le (Or.inl (by decide)))).trans
      (Nat.div_le_self _ 11))
    hnwB_top ?_ hhard
  filter_upwards [((Nat.tendsto_div_const_atTop (by decide : 5 ≠ 0)).comp
      (hσ_top.comp hnwB_top)).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 121] with ℓ ha1 h121
  have hsq : (nwB ℓ) ^ 2 ≤ ℓ / 11 := Nat.pow_nthRoot_le (Or.inl (by decide))
  exact (by omega : 10 * (nwB ℓ) ^ 2 < ℓ).trans_le (Nat.le_mul_of_pos_right ℓ ha1)

end NWExponentialPRG

/-! ### 4. Subexponential and superpolynomial `E` hardness (`QP` and `SUBEXP`) -/

section QPAndSubexp

private theorem tendsto_genBlockCount_mul_safeB {b : ℕ → ℕ}
    (hb_top : Tendsto b atTop atTop) (h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N) :
    Tendsto (fun N => genBlockCount b N * safeB b N) atTop atTop :=
  tendsto_atTop_atTop.2 fun M => by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hb_top.eventually (eventually_ge_atTop 1)).and h16b)
    refine ⟨max N₀ (8 * M), fun N hN => ?_⟩
    obtain ⟨hb1, h16⟩ := hN₀ N (le_of_max_le_left hN)
    have := (genBlockCount_mul_safeB_bounds hb1 h16).1
    have := le_of_max_le_right hN
    omega

/-- Core variable-block STV worst-case-to-average-case amplification using the internal
`(genBlockCount b N, safeB b N)` schedule. -/
private theorem exists_mem_E_isAverageCaseHard_of_block_schedule_core
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {b : ℕ → ℕ} (hb_mono : Monotone b)
    (hb_pt : ComputableInPolyTime b encUnary encUnary)
    (hb_top : Tendsto b atTop atTop)
    (h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N)
    (hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ (b N / 20))
    (h40b : ∀ᶠ N : ℕ in atTop,
      2 ^ (40 * safeB b N) ≤
        complexity interpretation (single (L.slice (genBlockCount b N * safeB b N)))) :
    ∃ (H : Language Bool) (σ : ℕ → ℕ),
      (H : Set (List Bool)) ∈ E encBits ∧
      Monotone σ ∧ ComputableInPolyTime σ encUnary encUnary ∧
      (∀ N, σ N ≤ N) ∧ Tendsto σ atTop atTop ∧
      (∀ᶠ N : ℕ in atTop, IsAverageCaseHard (H.slice N) (2 ^ σ N)) ∧
      (∀ᶠ N : ℕ in atTop, σ N = b N / 50 - 2) := by
  let σ (N : ℕ) : ℕ := min N (b N / 50 - 2)
  have hσ_mono : Monotone σ := fun _ _ hxy =>
    min_le_min hxy (Nat.sub_le_sub_right (Nat.div_le_div_right (hb_mono hxy)) 2)
  have hσ_pt : ComputableInPolyTime σ encUnary encUnary := by polytime
  have hσ_top : Tendsto σ atTop atTop :=
    tendsto_atTop.2 fun M =>
      ((eventually_ge_atTop M).and (((tendsto_sub_atTop_nat 2).comp
        ((Nat.tendsto_div_const_atTop (by decide)).comp hb_top)).eventually_ge_atTop M)).mono
        fun _ h => le_min h.1 h.2
  have hsched : ∀ᶠ N : ℕ in atTop,
      (2 ^ 27 * genBlockCount b N ^ 3 + 4608 * genBlockCount b N + 128) * safeB b N ^ 6 ≤
        2 ^ (safeB b N / 4) := by
    have hev := Nat.eventually_mul_pow_le_pow_div (2 ^ 27 + 4608 + 128) 6 20 one_lt_two (by decide)
    filter_upwards [hb_top.eventually hev, h16b, hN_exp] with N hb_ev h16 hN_le
    rw [safeB_eq_of_le (by omega)]
    set P := 2 ^ (b N / 20)
    have hm_le : genBlockCount b N ≤ P := (genBlockCount_le b N).trans hN_le
    have hm3 : genBlockCount b N ^ 3 ≤ P ^ 3 := by gcongr
    have hm1 : genBlockCount b N ≤ P ^ 3 := hm_le.trans (Nat.le_self_pow (by decide) P)
    have h1 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P Nat.one_le_two_pow
    have hsum : 2 ^ 27 * genBlockCount b N ^ 3 + 4608 * genBlockCount b N + 128 ≤
        (2 ^ 27 + 4608 + 128) * P ^ 3 := by nlinarith
    calc (2 ^ 27 * genBlockCount b N ^ 3 + 4608 * genBlockCount b N + 128) * b N ^ 6
        ≤ ((2 ^ 27 + 4608 + 128) * b N ^ 6) * P ^ 3 :=
          (Nat.mul_le_mul_right _ hsum).trans_eq (by ring)
      _ ≤ P * P ^ 3 := by gcongr
      _ = 2 ^ (4 * (b N / 20)) := by
          dsimp only [P]
          rw [← pow_succ', ← pow_mul, mul_comm]
      _ ≤ 2 ^ (b N / 4) := Nat.pow_le_pow_right two_pos (by omega)
  have havg : ∀ᶠ N : ℕ in atTop,
      IsAverageCaseHard ((genEncodedLanguage L b).slice N) (2 ^ σ N) := by
    filter_upwards [hb_top.eventually (eventually_ge_atTop 100), h16b, hsched, h40b] with
      N hb100 h16 hsc hh
    rw [genEncodedLanguage, Language.slice_ofSlices]
    have hsafe : safeB b N = b N := safeB_eq_of_le (by omega)
    have hσ_le_b : σ N ≤ b N / 50 - 2 := min_le_right _ _
    refine isAverageCaseHard_genEncodedSlice_of (by omega) hsc ?_ hh
    rw [hsafe]
    omega
  exact ⟨genEncodedLanguage L b, σ, genEncodedLanguage_mem_E hL hb_pt, hσ_mono, hσ_pt,
    fun _ => min_le_left _ _, hσ_top, havg,
    h16b.mono fun N h16 =>
      min_eq_right ((Nat.sub_le _ 2).trans ((Nat.div_le_self _ 50).trans (by omega)))⟩

/-- **Variable-block STV worst-case-to-average-case amplification in `E`**
[SudanTrevisanVadhan2001], [AroraBarak09]: given `L ∈ E` and a monotone
unary polynomial-time block-length schedule `b` with `b N → ∞`, eventually
`16 * b N ≤ N ≤ 2 ^ (b N / 20)`, and eventually `2 ^ (40 * b N) ≤ complexity(L.slice n)` for every
`n` satisfying `N ≤ 8 * n` and `4 * n ≤ N`, yields `H ∈ E` and a monotone unary polynomial-time
exponent schedule `σ N ≤ N` (`σ N → ∞`, eventually `σ N = b N / 50 - 2`) whose slices `H.slice N`
are eventually average-case hard for size `2 ^ σ N`. -/
theorem exists_mem_E_isAverageCaseHard_of_block_schedule
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {b : ℕ → ℕ} (hb_mono : Monotone b)
    (hb_pt : ComputableInPolyTime b encUnary encUnary)
    (hb_top : Tendsto b atTop atTop)
    (h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N)
    (hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ (b N / 20))
    (h40b : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ 8 * n → 4 * n ≤ N →
      2 ^ (40 * b N) ≤ complexity interpretation (single (L.slice n))) :
    ∃ (H : Language Bool) (σ : ℕ → ℕ),
      (H : Set (List Bool)) ∈ E encBits ∧
      Monotone σ ∧ ComputableInPolyTime σ encUnary encUnary ∧
      (∀ N, σ N ≤ N) ∧ Tendsto σ atTop atTop ∧
      (∀ᶠ N : ℕ in atTop, IsAverageCaseHard (H.slice N) (2 ^ σ N)) ∧
      (∀ᶠ N : ℕ in atTop, σ N = b N / 50 - 2) := by
  refine exists_mem_E_isAverageCaseHard_of_block_schedule_core
    hL hb_mono hb_pt hb_top h16b hN_exp ?_
  filter_upwards [hb_top.eventually (eventually_ge_atTop 1), h16b, h40b] with N hb1 h16 h40
  obtain ⟨h8, h4⟩ := genBlockCount_mul_safeB_bounds hb1 h16
  rw [safeB_eq_of_le (by omega)] at h8 h4 ⊢
  exact h40 (genBlockCount b N * b N) h8 h4

/-- Shared Nisan–Wigderson + STV block-length schedule verification for the `QP` and `SUBEXP`
tradeoffs: any monotone unary polynomial-time block schedule `b` with `b N → ∞`, eventually
`16 * b N ≤ N ≤ 2 ^ (b N / 20)`, and `2 ^ (40 * safeB b N) ≤ complexity(L.slice(m * b))` yields an
`ExponentialTimePRG` with stretch `2 ^ ((b ⌊√(ℓ / 11)⌋ / 50 - 2) / 5)`. -/
private theorem nw_block_schedule_props
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {b : ℕ → ℕ} (hb_mono : Monotone b)
    (hb_pt : ComputableInPolyTime b encUnary encUnary)
    (hb_top : Tendsto b atTop atTop)
    (h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N)
    (hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ (b N / 20))
    (h40b : ∀ᶠ N : ℕ in atTop,
      2 ^ (40 * safeB b N) ≤
        complexity interpretation (single (L.slice (genBlockCount b N * safeB b N)))) :
    ∃ (G : List Bool → List Bool) (S : ℕ → ℕ),
      ExponentialTimePRG G S ∧
      ∀ᶠ ℓ : ℕ in atTop, S ℓ = 2 ^ ((b (Nat.nthRoot 2 (ℓ / 11)) / 50 - 2) / 5) := by
  obtain ⟨H, σ, hH_E, hσ_mono, hσ_pt, hσ_le, hσ_top, havg, hσ_eq⟩ :=
    exists_mem_E_isAverageCaseHard_of_block_schedule_core hL hb_mono hb_pt hb_top h16b hN_exp h40b
  obtain ⟨G, S, hG, hS_eq⟩ :=
    exists_exponentialTimePRG_of_isAverageCaseHard hH_E hσ_mono hσ_pt hσ_le hσ_top havg
  have hnwB_top : Tendsto (fun ℓ => Nat.nthRoot 2 (ℓ / 11)) atTop atTop :=
    (tendsto_nthRoot_atTop 2 (by decide)).comp (Nat.tendsto_div_const_atTop (by decide))
  refine ⟨G, S, hG, ?_⟩
  filter_upwards [hS_eq, hnwB_top.eventually hσ_eq] with ℓ hS hσ
  rw [hS, hσ]

private theorem eventually_nthRoot_stretch_ge {r : ℕ} (hr3 : 3 ≤ r) :
    ∀ᶠ ℓ : ℕ in atTop,
      (2 : ℝ) ^ ((ℓ : ℝ) ^ ((3 * r : ℝ)⁻¹)) ≤
        ((2 ^ ((Nat.nthRoot r (Nat.nthRoot 2 (ℓ / 11)) / 50 - 2) / 5) : ℕ) : ℝ) := by
  have hlt_exp : ((3 * r : ℝ)⁻¹) < ((2 * r : ℝ)⁻¹) :=
    inv_strictAnti₀ (by positivity) (by cast_linarith)
  have hdom := Cslib.eventually_mul_rpow_le_rpow hlt_exp (2000 * (12 : ℝ) ^ ((2 * r : ℝ)⁻¹))
  filter_upwards [hdom, eventually_ge_atTop (12 * (2 ^ (2 * r)))] with ℓ hdom_ℓ hℓ_big
  let σ_val := Nat.nthRoot r (Nat.nthRoot 2 (ℓ / 11)) / 50 - 2
  set k := Nat.nthRoot (2 * r) (ℓ / 11)
  have hk_le : k ≤ Nat.nthRoot r (Nat.nthRoot 2 (ℓ / 11)) := by
    refine (Nat.le_nthRoot_iff (by omega)).2 ?_
    dsimp only [k]
    rw [mul_comm 2 r]
    exact Nat.nthRoot_pow_le_nthRoot (by omega) (by decide) (ℓ / 11)
  have hℓ11 : (ℓ : ℝ) / 12 ≤ ((ℓ / 11 : ℕ) : ℝ) := by
    have : 2 ^ 6 ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right two_pos (by omega)
    have : ℓ ≤ 12 * (ℓ / 11) := by omega
    cast_linarith
  have h2000 : 2000 * (ℓ : ℝ) ^ ((3 * r : ℝ)⁻¹) < (k : ℝ) + 1 := by
    have hnr : ((ℓ / 11 : ℕ) : ℝ) ^ ((2 * r : ℝ)⁻¹) < (k : ℝ) + 1 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Real.rpow_lt_natCast_nthRoot_add_one (2 * r) (ℓ / 11) (by omega)
    calc 2000 * (ℓ : ℝ) ^ ((3 * r : ℝ)⁻¹)
        ≤ (ℓ : ℝ) ^ ((2 * r : ℝ)⁻¹) / (12 : ℝ) ^ ((2 * r : ℝ)⁻¹) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ = ((ℓ : ℝ) / 12) ^ ((2 * r : ℝ)⁻¹) :=
          (Real.div_rpow (Nat.cast_nonneg ℓ) (by norm_num) _).symm
      _ ≤ ((ℓ / 11 : ℕ) : ℝ) ^ ((2 * r : ℝ)⁻¹) := by gcongr
      _ < (k : ℝ) + 1 := hnr
  have hℓ_rpow_ge : 1 ≤ (ℓ : ℝ) ^ ((3 * r : ℝ)⁻¹) :=
    Real.one_le_rpow (by cast_linarith [Nat.one_le_two_pow (n := 2 * r)]) (by positivity)
  have hnat : k ≤ 250 * (σ_val / 5) + 400 := by
    dsimp only [σ_val]
    omega
  have hexp_le : (ℓ : ℝ) ^ ((3 * r : ℝ)⁻¹) ≤ ((σ_val / 5 : ℕ) : ℝ) := by cast_linarith
  exact_mod_cast (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le).trans_eq
    (Real.rpow_natCast 2 (σ_val / 5))

/-- **Quasipolynomial derandomization from subexponential worst-case hardness in `E`**
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak09]: if some problem `L ∈ E`
requires De Morgan circuits
of size `2 ^ (n ^ ε)` (`ε > 0`) at all large lengths `n`, then `BPP ⊆ QP` for every encoding `enc`
of instances. (Note: instances with `ε ≥ 1` are vacuous since every `n`-bit Boolean function has
De Morgan circuit size `O(2 ^ n / n)`; the non-vacuous regime is `0 < ε < 1`.) -/
theorem BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits) {ε : ℝ} (hε : 0 < ε)
    (hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ complexity interpretation (single (L.slice n)))
    {α : Type} (enc : α ↪ List Bool) :
    BPP enc ⊆ ⋃ c : ℕ, DTIME enc fun n => 2 ^ Nat.log 2 n ^ c := by
  set r : ℕ := ⌈2 / ε⌉₊ + 2
  have hr3 : 3 ≤ r := by
    have : 1 ≤ ⌈2 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  have hr_inv : (1 : ℝ) / r < ε / 2 := by
    have hlt : 2 / ε < (r : ℝ) := by
      dsimp only [r]
      cast_linarith [Nat.le_ceil (2 / ε)]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  let b (N : ℕ) : ℕ := Nat.nthRoot r N
  have hb_top : Tendsto b atTop atTop := tendsto_nthRoot_atTop r (by omega)
  have h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N := by
    have hdom := Cslib.eventually_mul_rpow_le_rpow (a := (r : ℝ)⁻¹) (b := 1)
      (inv_lt_one_of_one_lt₀ (by cast_linarith)) 16
    filter_upwards [hdom] with N hN
    rw [Real.rpow_one] at hN
    have hb_le : (b N : ℝ) ≤ (N : ℝ) ^ ((r : ℝ)⁻¹) := Nat.cast_nthRoot_le_rpow r N (by omega)
    exact_mod_cast (by linarith : (16 : ℝ) * b N ≤ N)
  have hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ (b N / 20) := by
    have hev := Nat.eventually_mul_pow_le_pow_div (2 ^ r) r 20 one_lt_two (by positivity)
    filter_upwards [hb_top.eventually (hev.and (eventually_ge_atTop 1))] with N ⟨hb_ev, hb1⟩
    calc N ≤ (b N + 1) ^ r := (Nat.lt_pow_nthRoot_add_one (by omega) N).le
      _ ≤ (2 * b N) ^ r := Nat.pow_le_pow_left (by omega) r
      _ = 2 ^ r * b N ^ r := mul_pow 2 (b N) r
      _ ≤ 2 ^ (b N / 20) := hb_ev
  have hmb_top := tendsto_genBlockCount_mul_safeB hb_top h16b
  have h40b : ∀ᶠ N : ℕ in atTop,
      2 ^ (40 * safeB b N) ≤
        complexity interpretation (single (L.slice (genBlockCount b N * safeB b N))) := by
    have hdom := Cslib.eventually_mul_rpow_le_rpow (a := (r : ℝ)⁻¹) (b := ε)
      (by linarith [one_div (r : ℝ)]) (40 * (8 : ℝ) ^ ε)
    filter_upwards [hmb_top.eventually hard, hb_top.eventually (eventually_ge_atTop 1),
      h16b, hdom] with N hhardN hb1 h16 hN
    have hsafe : safeB b N = b N := safeB_eq_of_le (by omega)
    have h8N : (N : ℝ) / 8 ≤ ((genBlockCount b N * safeB b N : ℕ) : ℝ) := by
      cast_linarith [(genBlockCount_mul_safeB_bounds hb1 h16).1]
    have hN_pow : (N : ℝ) ^ ε / (8 : ℝ) ^ ε ≤ ((genBlockCount b N * safeB b N : ℕ) : ℝ) ^ ε := by
      rw [← Real.div_rpow (Nat.cast_nonneg N) (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) h8N hε.le
    have hb_le : (b N : ℝ) ≤ (N : ℝ) ^ ((r : ℝ)⁻¹) := Nat.cast_nthRoot_le_rpow r N (by omega)
    have h1 : 40 * (b N : ℝ) ≤ (N : ℝ) ^ ε / (8 : ℝ) ^ ε :=
      (le_div_iff₀ (by positivity)).2
        (by nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) ε])
    have hexp : ((40 * safeB b N : ℕ) : ℝ) ≤ ((genBlockCount b N * safeB b N : ℕ) : ℝ) ^ ε := by
      have h40 : ((40 * safeB b N : ℕ) : ℝ) = 40 * (b N : ℝ) := by
        rw [hsafe, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast (Real.rpow_natCast 2 (40 * safeB b N)).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans hhardN)
  obtain ⟨G, S, hG, hS_eq⟩ := nw_block_schedule_props hL
    (fun _ _ h => Nat.nthRoot_mono (by omega) h) (by polytime) hb_top h16b hN_exp h40b
  refine BPP_subset_quasiPoly_of_exponentialTimePRG hG ⟨(3 * r : ℝ)⁻¹, by positivity, ?_⟩ enc
  filter_upwards [hS_eq, eventually_nthRoot_stretch_ge hr3] with ℓ hS hge
  rwa [hS]

/-- From superpolynomial worst-case `E` hardness, every fixed polynomial stretch `ℓ ^ a` is
realized by an `ExponentialTimePRG`. -/
private theorem exists_polyStretch_exponentialTimePRG_of_forall_poly
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) ^ k : ℝ) ≤ complexity interpretation (single (L.slice n)))
    (a_target : ℕ) :
    ∃ (G : List Bool → List Bool) (S : ℕ → ℕ),
      ExponentialTimePRG G S ∧ ∀ᶠ ℓ : ℕ in atTop, ℓ ^ a_target ≤ S ℓ := by
  set c_b : ℕ := 50 * (20 * a_target + 20)
  let b (N : ℕ) : ℕ := c_b * Nat.log 2 (N + 2)
  have hb_mono : Monotone b := fun _ _ hxy =>
    Nat.mul_le_mul_left c_b (Nat.log_mono_right (by omega))
  have hb_pt : ComputableInPolyTime b encUnary encUnary := by polytime
  have hlog_top : Tendsto (fun N : ℕ => Nat.log 2 (N + 2)) atTop atTop :=
    (Nat.tendsto_log_atTop one_lt_two).comp (tendsto_add_atTop_nat 2)
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by dsimp only [c_b]; omega)) hlog_top
  have h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N :=
    (Nat.eventually_add_mul_log_add_le 0 (16 * c_b) 2 one_lt_two).mono fun N hN => by
      simpa only [zero_add, mul_assoc] using hN
  have hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ (b N / 20) := by
    filter_upwards [hlog_top.eventually (eventually_ge_atTop 1)] with N hlg1
    have hdiv : Nat.log 2 (N + 2) + 1 ≤ b N / 20 := (Nat.le_div_iff_mul_le (by decide)).2 (by
      dsimp only [b, c_b]
      nlinarith)
    nat_log
  have hmb_top := tendsto_genBlockCount_mul_safeB hb_top h16b
  have h40b : ∀ᶠ N : ℕ in atTop,
      2 ^ (40 * safeB b N) ≤
        complexity interpretation (single (L.slice (genBlockCount b N * safeB b N))) := by
    filter_upwards [hmb_top.eventually ((hard (2 * (40 * c_b))).and (eventually_ge_atTop 10)),
      hlog_top.eventually (eventually_ge_atTop 1), h16b] with N ⟨hhardN, hmb10⟩ hlg1 h16
    have hb1 : 1 ≤ b N := Nat.mul_pos (by dsimp only [c_b]; omega) hlg1
    have hsafe : safeB b N = b N := safeB_eq_of_le (by omega)
    have hN_le : N + 2 ≤ (genBlockCount b N * safeB b N + 1) ^ 2 := by
      nlinarith only [(genBlockCount_mul_safeB_bounds hb1 h16).1, hmb10]
    have h2pow : 2 ^ (40 * safeB b N) ≤
        (genBlockCount b N * safeB b N + 1) ^ (2 * (40 * c_b)) := by
      calc 2 ^ (40 * safeB b N) = (2 ^ Nat.log 2 (N + 2)) ^ (40 * c_b) := by
            rw [hsafe, ← pow_mul]
            congr 1
            dsimp only [b]
            ring
        _ ≤ (N + 2) ^ (40 * c_b) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
        _ ≤ ((genBlockCount b N * safeB b N + 1) ^ 2) ^ (40 * c_b) := by gcongr
        _ = (genBlockCount b N * safeB b N + 1) ^ (2 * (40 * c_b)) := by rw [← pow_mul]
    exact_mod_cast (by exact_mod_cast h2pow : ((2 ^ (40 * safeB b N) : ℕ) : ℝ) ≤ _).trans hhardN
  obtain ⟨G, S, hG, hS_eq⟩ := nw_block_schedule_props hL hb_mono hb_pt hb_top h16b hN_exp h40b
  refine ⟨G, S, hG, ?_⟩
  filter_upwards [hS_eq, ((tendsto_nthRoot_atTop 2 (by decide)).comp
      (Nat.tendsto_div_const_atTop (by decide : 11 ≠ 0))).eventually (eventually_ge_atTop 100),
    eventually_ge_atTop 1] with ℓ hS hn100 hℓ1
  rw [hS]
  set n := Nat.nthRoot 2 (ℓ / 11)
  have hn100 : 100 ≤ n := hn100
  have hℓ_le_n3 : ℓ ≤ (n + 2) ^ 3 := by
    have hlt : ℓ / 11 < (n + 1) ^ 2 := Nat.lt_pow_nthRoot_add_one (by decide : 2 ≠ 0) (ℓ / 11)
    nlinarith only [hlt, hn100, Nat.lt_div_mul_add (a := ℓ) (b := 11) (by decide)]
  have hlog_ℓ : Nat.log 2 ℓ + 1 ≤ 3 * (Nat.log 2 (n + 2) + 1) := by
    have : Nat.log 2 ℓ < 3 * (Nat.log 2 (n + 2) + 1) := by nat_log
    omega
  have hlog_n6 : 6 ≤ Nat.log 2 (n + 2) := by nat_log
  have hexp : a_target * (Nat.log 2 ℓ + 1) ≤ (b n / 50 - 2) / 5 := by
    have hdiv : b n / 50 = (20 * a_target + 20) * Nat.log 2 (n + 2) := by
      dsimp only [b, c_b]
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv]
    have h5 : a_target * (Nat.log 2 ℓ + 1) * 5 + 2 ≤
        (20 * a_target + 20) * Nat.log 2 (n + 2) := by nlinarith only [hlog_ℓ, hlog_n6]
    omega
  have : ℓ ≤ 2 ^ (Nat.log 2 ℓ + 1) := by nat_log
  nat_log

/-- **Subexponential derandomization from superpolynomial worst-case hardness in `E`**
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak09]: if some problem `L ∈ E`
escapes every fixed
polynomial De Morgan circuit size `(n + 1) ^ k` at all large lengths `n`, then
`BPP ⊆ SUBEXP = ⋂ δ > 0, DTIME(2 ^ ⌈n ^ δ⌉)` for every encoding `enc` of instances. -/
theorem BPP_subset_subexp_of_forall_poly_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) ^ k : ℝ) ≤ complexity interpretation (single (L.slice n)))
    {α : Type} (enc : α ↪ List Bool) :
    BPP enc ⊆ SUBEXP enc := by
  intro A hA
  obtain ⟨a, hA⟩ := mem_BPP_iff_exists_mem_BPTIME.1 hA
  rw [mem_SUBEXP_iff]
  intro δ hδ
  obtain ⟨d, r, hd, hr, hroot, hsub⟩ := exists_rootSeed_DTIME_subset hδ
  obtain ⟨G, S, hG, hS⟩ :=
    exists_polyStretch_exponentialTimePRG_of_forall_poly hL hard (d * (a + 1) + 1)
  obtain ⟨c, hc⟩ := hG.canonicalDerandomizer.exists_mem_DTIME_of_mem_BPTIME hA
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hS
  set K := K₀ + 3 * c + 1
  obtain ⟨D, hD⟩ := hc (fun n => r n + K) (by fun_prop) fun n => by
    have h1 : n + 1 ≤ (r n + K) ^ d := (hroot n).trans (Nat.pow_le_pow_left (by omega) d)
    have ha1 : n ^ a ≤ (n + 1) ^ (a + 1) :=
      (Nat.pow_le_pow_left (Nat.le_succ n) a).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
    have ha2 : n + 1 ≤ (n + 1) ^ (a + 1) := Nat.le_self_pow (Nat.succ_ne_zero a) _
    have h2 : c * (n ^ a + n + 1) ≤ 3 * c * (n + 1) ^ (a + 1) := by nlinarith
    exact h2.trans (((Nat.mul_le_mul (by omega : 3 * c ≤ r n + K)
      (Nat.pow_le_pow_left h1 _)).trans_eq (by rw [← pow_mul, pow_succ, mul_comm])).trans
        (hK₀ _ (by omega)))
  exact hsub enc 1 D K (DTIME_mono (fun n => by rw [one_mul]) hD)

end QPAndSubexp

/-! ### 5. Infinitely-often derandomization (`i.o.-PromiseP`, `i.o.-P`, `i.o.-NP`) -/

section InfinitelyOften

/-- Language obtained by dropping `s` leading dummy bits: shifts hard slices by `+ s`. -/
private def shiftLanguage (L : Language Bool) (s : ℕ) : Language Bool :=
  {y | y.drop s ∈ L}

private theorem shiftLanguage_mem_E {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ E encBits) (s : ℕ) :
    (shiftLanguage L s : Set (List Bool)) ∈ E encBits := by
  obtain ⟨k, hk⟩ := mem_E_iff.1 hL
  obtain ⟨gL, hgL, hgLO⟩ := exists_computableInO_of_mem_DTIME hk
  have hlog : ComputableInPolyTime (fun x : List Bool × ℕ => Nat.log 2 x.2)
      (encProd encBits encUnary) encUnary := by polytime
  have htake := ComputableInOWithOutput.computableInPolyTime_take
    (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k h)) hgLO hlog
    (by growth_poly)
  have hpad : ComputableInPolyTime
      (fun x : List Bool × ℕ => gL ((x.1.drop s).take (Nat.log 2 x.2)))
      (encProd encBits encUnary) encBool := by polytime
  have hE := setOf_mem_E_of_computableInPolyTime_pad hpad
  suffices (shiftLanguage L s : Set (List Bool)) =
      {y | gL ((y.drop s).take (Nat.log 2 (2 ^ y.length))) = true} by
    rwa [this]
  ext y
  change y.drop s ∈ L ↔ gL ((y.drop s).take (Nat.log 2 (2 ^ y.length))) = true
  rw [Nat.log_pow one_lt_two, List.take_of_length_le (by simp)]
  exact hgL (y.drop s)

private theorem complexity_le_shiftLanguage (L : Language Bool) (s n : ℕ) :
    complexity interpretation (single (L.slice n)) ≤
      complexity interpretation (single ((shiftLanguage L s).slice (s + n))) + 2 := by
  have h := complexity_le_of_append_take (shiftLanguage L s) (List.replicate s false) le_rfl
    (f := L.slice n) fun y => by
      simp only [Language.slice_eq_true_iff]
      change List.ofFn y ∈ L ↔ (List.replicate s false ++ (List.ofFn y).take n).drop s ∈ L
      simp [List.take_of_length_le]
  rwa [List.length_replicate] at h

/-- Shifting `L` by a fixed `s < M` yields `L' ∈ E` hard at infinitely many multiples `M * b`. -/
private theorem exists_shift_frequently_hard_mul {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n))) :
    ∃ (L' : Language Bool), (L' : Set (List Bool)) ∈ E encBits ∧
      ∃ᶠ b : ℕ in atTop,
        2 ^ (40 * b) ≤ complexity interpretation (single (L'.slice (blockFactor (γ / 2) * b))) := by
  set M := blockFactor (γ / 2) with hM_def
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hγM : 40 ≤ (γ / 2) * M := by
    have h : 40 / (γ / 2) ≤ M := by
      simpa only [hM_def, blockFactor, Nat.cast_add, Nat.cast_one] using
        (Nat.le_ceil (40 / (γ / 2))).trans (le_add_of_nonneg_right zero_le_one)
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  obtain ⟨r, hr⟩ := (Filter.frequently_exists (ι := Fin M)
    (p := fun r n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M) = r ∧
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n)))).1
    (hard.mono fun n h => ⟨_, rfl, h⟩)
  set s : ℕ := (M - r.val) % M
  have hs_lt : s < M := Nat.mod_lt _ (by omega)
  refine ⟨shiftLanguage L s, shiftLanguage_mem_E hL s, Filter.frequently_atTop.2 fun B₀ => ?_⟩
  obtain ⟨n, hn_ge, hmod, hhard_n⟩ :=
    Filter.frequently_atTop.1 hr (max (M * (B₀ + 1) + 2 * M) (2 * M + ⌈2 / γ⌉₊ + 10))
  have hmod_val : n % M = r.val := congrArg Fin.val hmod
  have hdiv : M ∣ s + n := Nat.dvd_of_mod_eq_zero (by
    dsimp only [s]
    rw [Nat.add_mod, Nat.mod_mod, hmod_val, Nat.mod_add_mod,
      Nat.sub_add_cancel r.isLt.le, Nat.mod_self])
  obtain ⟨b, hb⟩ := hdiv
  have hb_ge1 : B₀ + 1 ≤ b := Nat.le_of_mul_le_mul_left (by omega : M * (B₀ + 1) ≤ M * b) (by omega)
  refine ⟨b, by omega, ?_⟩
  have hcomp := complexity_le_shiftLanguage L s n
  rw [hb] at hcomp
  have h40_le : (40 * b : ℝ) + 1 ≤ γ * n := by
    have hMb : (M * b : ℝ) = (s : ℝ) + (n : ℝ) := by exact_mod_cast hb.symm
    have h1 : 2 * M + ⌈2 / γ⌉₊ ≤ n := by omega
    have hn_real : (2 * M : ℝ) + 2 / γ ≤ n := by cast_linarith [h1, Nat.le_ceil (2 / γ)]
    have hmul : (γ / 2) * (2 * (M : ℝ) + 2 / γ) = γ * M + 1 := by field_simp
    have hstep := mul_le_mul_of_nonneg_left hn_real (by positivity : (0 : ℝ) ≤ γ / 2)
    have hγs : (γ / 2) * (s : ℝ) ≤ (γ / 2) * (M : ℝ) := by gcongr
    nlinarith
  have h2nat : 2 ^ (40 * b + 1) ≤ complexity interpretation (single (L.slice n)) := by
    have h2pow : ((2 ^ (40 * b + 1) : ℕ) : ℝ) ≤ complexity interpretation (single (L.slice n)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith)).trans hhard_n
    exact_mod_cast h2pow
  have h2ge : 2 ≤ 2 ^ (40 * b) := Nat.le_self_pow (by omega) 2
  rw [pow_succ'] at h2nat
  omega

/-- Surjectivity of `N ↦ K * (Nat.log 2 N + 1) + N % K` onto every large `b : ℕ`, with `N → ∞`. -/
private theorem exists_len_bOf_eq {K b : ℕ} (hK : 1 ≤ K) (hb : K * (K + 2) ≤ b) :
    ∃ N : ℕ, 2 ^ (b / K - 1) ≤ N ∧ K * (Nat.log 2 N + 1) + N % K = b := by
  set q := b / K
  set r := b % K
  have hq : K + 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hr : r < K := Nat.mod_lt b (by omega)
  set P := 2 ^ (q - 1)
  have hKP : K < P :=
    (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  set d := (r + K - P % K) % K
  have hd : d < K := Nat.mod_lt _ (by omega)
  refine ⟨P + d, Nat.le_add_right P d, ?_⟩
  have hlog : Nat.log 2 (P + d) = q - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
    refine ⟨Nat.le_add_right P d, ?_⟩
    rw [show q - 1 + 1 = q - 1 + 1 from rfl, pow_succ']
    omega
  have hmod : (P + d) % K = r := by
    have hPmod : P % K < K := Nat.mod_lt P (by omega)
    rw [Nat.add_mod, show d % K = (r + K - P % K) % K from Nat.mod_mod _ _, Nat.add_mod_mod,
      show P % K + (r + K - P % K) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [hlog, show q - 1 + 1 = q by omega, hmod]
  exact Nat.div_add_mod b K

private theorem computableInPolyTime_io_nw_gen
    {β : Type} {encB : β ↪ List Bool} {lenFn : β → ℕ}
    (hlen_pt : ComputableInPolyTime lenFn encB encUnary)
    {gEnc : List Bool → Bool} {k_enc M e K bDes : ℕ} (hK1 : 1 ≤ K)
    (hgEncO : ComputableInOWithOutput gEnc encBits encBool
      (fun y => 2 ^ (k_enc * y.length)) (fun y => 2 ^ (k_enc * y.length)))
    (p : Polynomial ℕ) :
    let τ (N : ℕ) : ℕ := 3 + e * (Nat.log 2 N + 1)
    let bOf (N : ℕ) : ℕ := K * (Nat.log 2 N + 1) + N % K
    let seedFn (x : β) : ℕ := (bDes + 1) * τ (lenFn x)
    let gen (x : β) (z : List Bool) : List Bool :=
      listGenerator gEnc (4 * (M + 1) * bOf (lenFn x))
        ((greedyMasks (seedFn x) (4 * (M + 1) * bOf (lenFn x)) (τ (lenFn x) - 1)).take
          (p.eval (lenFn x))) z
    ComputableInPolyTime (fun q : β × List Bool => gen q.1 q.2) (encProd encB encBits) encBits ∧
      ComputableInPolyTime seedFn encB encUnary ∧
      PolyBounded (fun x => (encB x).length) (fun x => 2 ^ seedFn x) := by
  intro τ bOf seedFn gen
  have hseed_pt : ComputableInPolyTime seedFn encB encUnary := by polytime [seedFn, τ]
  have hblock_pt : ComputableInPolyTime (fun x => 4 * (M + 1) * bOf (lenFn x)) encB encUnary := by
    polytime [bOf]
  have hoverlap_pt : ComputableInPolyTime (fun x => τ (lenFn x) - 1) encB encUnary := by
    polytime [τ]
  have hout_pt : ComputableInPolyTime (fun x => p.eval (lenFn x)) encB encUnary :=
    (ComputableInPolyTime.unary_eval p).comp hlen_pt
  have hseed_poly : PolyBounded (fun x => (encB x).length) (fun x => 2 ^ seedFn x) := by
    growth_poly
  have hblock_poly : PolyBounded (fun x => (encB x).length)
      (fun x => 2 ^ (k_enc * (4 * (M + 1) * bOf (lenFn x)))) := by
    have hmod (x : β) : lenFn x % K ≤ K := (Nat.mod_lt _ (by omega)).le
    growth_poly [hmod]
  exact ⟨computableInPolyTime_listGenerator_greedyMasks
      (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k_enc h))
      hgEncO hseed_pt hblock_pt hoverlap_pt hout_pt hseed_poly hblock_poly,
    hseed_pt, hseed_poly⟩

/-- At every input length `N`, the i.o. NW greedy design produces at least `m` masks. -/
private theorem le_length_greedyMasks_io_nw
    {M e K N m Tc : ℕ} (he1 : 1 ≤ e) (hK_eq : K = 200 * (3 + e))
    (hBt : 8 * (m + Tc + 5) ≤ 2 ^ (3 + e * (Nat.log 2 N + 1))) :
    let τ := 3 + e * (Nat.log 2 N + 1)
    let bOf := K * (Nat.log 2 N + 1) + N % K
    let bDes := 2 ^ (2 * (8 * (M + 1) * K) + 1)
    m ≤ (greedyMasks ((bDes + 1) * τ) (4 * (M + 1) * bOf) (τ - 1)).length := by
  intro τ bOf bDes
  set C₁ := 8 * (M + 1) * K
  set nNW := 4 * (M + 1) * bOf
  have h200 : 200 * τ ≤ bOf := by
    have : 200 * (3 + e * (Nat.log 2 N + 1)) ≤ K * (Nat.log 2 N + 1) := by
      rw [hK_eq]
      nlinarith only
    dsimp only [τ, bOf]
    omega
  have hmod : N % K < K := Nat.mod_lt N (by omega)
  have hb_le : bOf ≤ 2 * K * τ :=
    (show bOf ≤ 2 * K * (Nat.log 2 N + 1) by dsimp only [bOf]; nlinarith only [hmod]).trans
      (Nat.mul_le_mul_left (2 * K) (by dsimp only [τ]; nlinarith only [he1]))
  have hnNW_le : nNW ≤ C₁ * τ := by
    dsimp only [nNW, C₁]
    nlinarith only [hb_le]
  have hC1_le : C₁ ≤ bDes + 1 :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_succ _))
  have hBt' : 8 * (m + Tc + 5) ≤ 2 ^ τ := hBt
  refine le_length_greedyMasks (by dsimp only [τ]; omega)
    (by nlinarith [show bOf ≤ nNW from Nat.le_mul_of_pos_left bOf (by positivity)])
    (hnNW_le.trans (Nat.mul_le_mul_right τ hC1_le)) ?_
  calc 4 ^ nNW * m ≤ 4 ^ (C₁ * τ) * 2 ^ τ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hnNW_le) (by omega)
    _ = bDes ^ τ := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]
        congr 1
        dsimp only [C₁]
        ring

private theorem io_nw_gen_discrepancy_at_hard
    {L' : Language Bool} {gEnc : List Bool → Bool} {M e K N b : ℕ}
    (hM : 1 ≤ M) (he1 : 1 ≤ e) (hK_eq : K = 200 * (3 + e))
    (hslice : ∀ n, (fun y : BitString n => gEnc (List.ofFn y)) = encodedSlice L' M n)
    (hNb : K * (Nat.log 2 N + 1) + N % K = b)
    (hsc : (2 ^ 27 * M ^ 3 + 4608 * M + 128) * b ^ 6 ≤ 2 ^ (b / 4))
    (hhard_b : 2 ^ (40 * b) ≤ complexity interpretation (single (L'.slice (M * b))))
    {β : Type} {lenFn : β → ℕ} {p : Polynomial ℕ} {V : β × List Bool → Bool}
    {Tc : ℕ → ℕ} (hBt : 8 * (p.eval N + Tc N + 5) ≤ 2 ^ (3 + e * (Nat.log 2 N + 1)))
    {x : β} (hxN : lenFn x = N)
    (hV_comp : complexity interpretation
      (single fun r : BitString (p.eval N) => V (x, List.ofFn r)) ≤ Tc N + 2) :
    let τ (n : ℕ) : ℕ := 3 + e * (Nat.log 2 n + 1)
    let bOf (n : ℕ) : ℕ := K * (Nat.log 2 n + 1) + n % K
    let bDes : ℕ := 2 ^ (2 * (8 * (M + 1) * K) + 1)
    let seedFn (y : β) : ℕ := (bDes + 1) * τ (lenFn y)
    let gen (y : β) (z : List Bool) : List Bool :=
      listGenerator gEnc (4 * (M + 1) * bOf (lenFn y))
        ((greedyMasks (seedFn y) (4 * (M + 1) * bOf (lenFn y)) (τ (lenFn y) - 1)).take
          (p.eval (lenFn y))) z
    |(#{z : BitString (seedFn x) | V (x, gen x (List.ofFn z)) = true} : ℝ) /
      (2 : ℝ) ^ seedFn x - (acceptCount V x (p.eval N) : ℝ) / (2 : ℝ) ^ p.eval N| < 1 / 6 := by
  intro τ bOf bDes seedFn gen
  set m := p.eval N
  set tN := τ N
  set nNW := 4 * (M + 1) * bOf N
  have ht3 : 3 ≤ tN := by
    dsimp only [tN, τ]
    omega
  have h200 : 200 * tN ≤ b := by
    have : 200 * (3 + e * (Nat.log 2 N + 1)) ≤ K * (Nat.log 2 N + 1) := by
      rw [hK_eq]
      nlinarith only
    dsimp only [tN, τ]
    omega
  have hlen : m ≤ (greedyMasks ((bDes + 1) * tN) nNW (tN - 1)).length :=
    le_length_greedyMasks_io_nw he1 hK_eq hBt
  have hbl_eq : blockLength M nNW = b := by
    rw [blockLength, Nat.mul_div_cancel_left _ (by positivity)]
    exact hNb
  have hhard_slice : IsAverageCaseHard (encodedSlice L' M nNW) (2 ^ (4 * tN)) :=
    isAverageCaseHard_encodedSlice_of hM (by rw [hbl_eq]; omega)
      (by rwa [hbl_eq]) (by rw [hbl_eq]; omega) (by rwa [hbl_eq])
  obtain ⟨_, hs, hεs⟩ := nw_design_and_size_bounds (c := 1) one_pos ht3 hBt
  set test : BooleanFunction m := fun r => V (x, List.ofFn r) with htest_def
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy _ _ _ _ hlen) hhard_slice hs hεs
    test hV_comp
  have hseed_eq : seedFn x = (bDes + 1) * tN := by simp only [seedFn, hxN, tN]
  have hseeds : #{z : BitString (seedFn x) | V (x, gen x (List.ofFn z)) = true} =
      #{z : BitString ((bDes + 1) * tN) |
        test (generator (Design.greedy ((bDes + 1) * tN) nNW (tN - 1) m hlen)
          (encodedSlice L' M nNW) z) = true} := by
    rw [card_filter_bitString_cast hseed_eq (fun u => V (x, gen x u) = true)]
    refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
    simp only [gen, seedFn, hxN, tN, m, nNW, htest_def, listGenerator_take_greedyMasks hlen, hslice]
  rw [hseeds, hseed_eq]
  exact hgap

/-- **Core infinitely-often Nisan–Wigderson generator** shared across `i.o.-PromiseP`, `i.o.-P`,
`i.o.-NP`, and class-uniform `FrequentlyTargetedHSGExists`: from infinitely-often exponential
worst-case De Morgan hardness `2 ^ (γ * n)` (`0 < γ`; non-vacuous for `0 < γ < 1`) of a language
`L ∈ E`, produces a single polynomial-time generator `gen`, logarithmic seed length `seedFn`, and
infinite set of input lengths `S` (all independent of the verifier `V`) whose outputs always have
length `p(lenFn x)` and whose seed distribution simultaneously fools every test `V (x, ·)` of
circuit complexity at most `Tc N + 2` within `1 / 6` at every length `N ∈ S`. -/
theorem exists_io_nw_generator
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n)))
    {β : Type} (encB : β ↪ List Bool) (lenFn : β → ℕ)
    (hlen_pt : ComputableInPolyTime lenFn encB encUnary)
    (p : Polynomial ℕ)
    (Tc : ℕ → ℕ) (hTc_poly : PolynomiallyBounded Tc) :
    ∃ (gen : β → List Bool → List Bool) (seedFn : β → ℕ) (S : Set ℕ),
      ComputableInPolyTime (fun q : β × List Bool => gen q.1 q.2) (encProd encB encBits) encBits ∧
      ComputableInPolyTime seedFn encB encUnary ∧
      PolyBounded (fun x => (encB x).length) (fun x => 2 ^ seedFn x) ∧
      (∀ x z, (gen x z).length = p.eval (lenFn x)) ∧
      (∃ᶠ N : ℕ in atTop, N ∈ S) ∧
      ∀ N ∈ S, ∀ (V : β × List Bool → Bool) (x : β), lenFn x = N →
        complexity interpretation
          (single fun r : BitString (p.eval N) => V (x, List.ofFn r)) ≤ Tc N + 2 →
        |(#{z : BitString (seedFn x) | V (x, gen x (List.ofFn z)) = true} : ℝ) /
          (2 : ℝ) ^ seedFn x - (acceptCount V x (p.eval N) : ℝ) / (2 : ℝ) ^ p.eval N| < 1 / 6 := by
  obtain ⟨L', hL'_E, hL'_freq⟩ := exists_shift_frequently_hard_mul hL hγ hard
  set M := blockFactor (γ / 2)
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  obtain ⟨k_enc, hk_enc⟩ := mem_E_iff.1 (HardnessEncoding.encodedLanguage_mem_E hL'_E M)
  obtain ⟨gEnc, hgEnc, hgEncO⟩ := exists_computableInO_of_mem_DTIME hk_enc
  have hslice (n : ℕ) : (fun y : BitString n => gEnc (List.ofFn y)) = encodedSlice L' M n :=
    funext fun y => Bool.eq_iff_iff.2
      ((hgEnc _).symm.trans (Language.slice_eq_true_iff.symm.trans
        (by rw [slice_encodedLanguage])))
  have hBpoly : PolynomiallyBounded (fun N => p.eval N + Tc N + 5) := by fun_prop
  obtain ⟨e₀, he₀⟩ := hBpoly.exists_clog_le_mul_log
  set e := e₀ + 1
  set K := 200 * (3 + e)
  have hK1 : 1 ≤ K := by omega
  let τ (N : ℕ) : ℕ := 3 + e * (Nat.log 2 N + 1)
  let bOf (N : ℕ) : ℕ := K * (Nat.log 2 N + 1) + N % K
  let bDes : ℕ := 2 ^ (2 * (8 * (M + 1) * K) + 1)
  let seedFn (x : β) : ℕ := (bDes + 1) * τ (lenFn x)
  let gen (x : β) (z : List Bool) : List Bool :=
    listGenerator gEnc (4 * (M + 1) * bOf (lenFn x))
      ((greedyMasks (seedFn x) (4 * (M + 1) * bOf (lenFn x)) (τ (lenFn x) - 1)).take
        (p.eval (lenFn x))) z
  let S : Set ℕ := {N | ∃ b, bOf N = b ∧
    (2 ^ 27 * M ^ 3 + 4608 * M + 128) * b ^ 6 ≤ 2 ^ (b / 4) ∧
    2 ^ (40 * b) ≤ complexity interpretation (single (L'.slice (M * b)))}
  have hBt_all (N : ℕ) : 8 * (p.eval N + Tc N + 5) ≤ 2 ^ (3 + e * (Nat.log 2 N + 1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) ((Nat.le_pow_clog one_lt_two _).trans
      (Nat.pow_le_pow_right two_pos ((he₀ N).trans (Nat.mul_le_mul_right _ (by omega)))))
  obtain ⟨hgen_pt, hseed_pt, hseed_poly⟩ := computableInPolyTime_io_nw_gen hlen_pt hK1 hgEncO p
  refine ⟨gen, seedFn, S, hgen_pt, hseed_pt, hseed_poly, fun x z => ?_, ?_, ?_⟩
  · have hlen := le_length_greedyMasks_io_nw (M := M) (by omega) rfl (hBt_all (lenFn x))
    simp only [gen, listGenerator, List.length_map, List.length_take]
    exact Nat.min_eq_left hlen
  · have hev_sched := Nat.eventually_mul_pow_le_pow_div
      (2 ^ 27 * M ^ 3 + 4608 * M + 128) 6 4 one_lt_two (by positivity)
    have hgood_b := Filter.frequently_atTop.1
      (hL'_freq.and_eventually (hev_sched.and (eventually_ge_atTop (K * (K + 2)))))
    refine Filter.frequently_atTop.2 fun N₀ => ?_
    obtain ⟨b, hb_ge, hhard_b, hsc, hbk⟩ := hgood_b (K * (N₀ + 2))
    obtain ⟨N, hN_pow, hNb⟩ := exists_len_bOf_eq hK1 hbk
    refine ⟨N, ?_, b, hNb, hsc, hhard_b⟩
    have hq_ge : N₀ + 2 ≤ b / K := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith only [hb_ge])
    have := Nat.lt_two_pow_self (n := b / K - 1)
    omega
  · rintro N ⟨b, hNb, hsc, hhard_b⟩ V x hxN hV_comp
    exact io_nw_gen_discrepancy_at_hard hM (by omega) rfl hslice hNb hsc hhard_b (hBt_all N) hxN
      hV_comp

/-- Core infinitely-often Nisan–Wigderson derandomizer shared across `PromiseBPP`, `BPP`, and `MA`.
-/
private theorem exists_io_nw_decider
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n)))
    {β : Type} (encB : β ↪ List Bool) (lenFn : β → ℕ)
    (hlen_pt : ComputableInPolyTime lenFn encB encUnary)
    (Valid : β → Prop)
    (p : Polynomial ℕ) {V : β × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encB encBits) encBool)
    (Tc : ℕ → ℕ) (hTc_poly : PolynomiallyBounded Tc)
    (hV_comp : ∀ x, Valid x → complexity interpretation
      (single fun r : BitString (p.eval (lenFn x)) => V (x, List.ofFn r)) ≤ Tc (lenFn x) + 2) :
    ∃ f : β → Bool, ComputableInPolyTime f encB encBool ∧
      ∃ᶠ N : ℕ in atTop, ∀ x : β, lenFn x = N → Valid x →
        ∀ ans : Bool,
          (ans = true → 2 * 2 ^ p.eval N ≤ 3 * acceptCount V x (p.eval N)) →
          (ans = false → 3 * acceptCount V x (p.eval N) ≤ 2 ^ p.eval N) →
          f x = ans := by
  obtain ⟨gen, seedFn, S, hgen_pt, hseed_pt, hseed_poly, _, hS_freq, hS_fool⟩ :=
    exists_io_nw_generator hL hγ hard encB lenFn hlen_pt p Tc hTc_poly
  exact ⟨seedDecider V gen seedFn,
    computableInPolyTime_seedDecider hV hgen_pt hseed_pt hseed_poly,
    hS_freq.mono fun N hNS x hxN hvalid ans htrue hfalse =>
      seedDecider_eq_of_boundedError htrue hfalse gen seedFn
        (hS_fool N hNS V x hxN (hxN ▸ hV_comp x hvalid))⟩

/-- **Infinitely-often `PromiseBPP ⊆ i.o.-PromiseP` from infinitely-often exponential `E` hardness**
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak09]:
assuming `Q.yes ∪ Q.no` is nonempty at all sufficiently large encoded lengths `N`, the NW
derandomizer solves `Q` on infinitely many nonempty promise slices. (Note: instances with `γ ≥ 1`
are vacuous because every `n`-bit Boolean function has De Morgan circuit size `O(2 ^ n / n)`; the
non-vacuous regime is `0 < γ < 1`.) -/
theorem PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n)))
    {α : Type} (enc : α ↪ List Bool) (Q : PromiseProblem α) (hQ : Q ∈ PromiseBPP enc)
    (hinh : ∀ᶠ N : ℕ in atTop, ∃ a : α, (a ∈ Q.yes ∨ a ∈ Q.no) ∧ (enc a).length = N) :
    Q ∈ InfinitelyOftenPromise enc (P enc) := by
  obtain ⟨p, V, hV, hdec⟩ := hQ
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ := fun N => complexity interpretation (single (L'.slice (2 * N + 1 + p.eval N)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
  obtain ⟨f, hf, hfreq⟩ := exists_io_nw_decider hL hγ hard enc (fun x => (enc x).length)
    (ComputableInPolyTime.encoding_length enc) (fun _ => True) p hV Tc hTcpoly
    fun x _ => by
      have h := complexity_le_of_append_take L' (delimit (enc x)) le_rfl
        (f := fun r : BitString (p.eval (enc x).length) => V (x, List.ofFn r)) fun r => by
          rw [List.take_of_length_le (by simp), hVL', encProd_apply, encBits_apply]
      rwa [length_delimit] at h
  refine ⟨{a | f a = true}, ⟨f, hf, fun _ => Iff.rfl⟩,
    (hfreq.and_eventually hinh).mono fun N ⟨hN, hN_inh⟩ =>
      ⟨hN_inh, by
        rintro a rfl
        exact ⟨fun hay => hN a rfl trivial true
          (fun _ => boundedErrorAt_true_iff.1 ((hdec a).1 hay)) (by simp),
        fun han => by
          have := hN a rfl trivial false (by simp)
            (fun _ => boundedErrorAt_false_iff.1 ((hdec a).2 han))
          simp [this]⟩⟩⟩

/-- **Infinitely-often `BPP ⊆ i.o.-P` from infinitely-often exponential `E` hardness**
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak09]:
for any encoding `enc` whose length slices are eventually nonempty (`hsurj`), every `A ∈ BPP enc`
agrees with a deterministic polynomial-time decider on infinitely many nonempty slices. (Note:
instances with `γ ≥ 1` are vacuous; the non-vacuous regime is `0 < γ < 1`.) -/
theorem BPP_subset_ioP_of_frequently_two_pow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n)))
    {α : Type} (enc : α ↪ List Bool) (A : Set α) (hA : A ∈ BPP enc)
    (hsurj : ∀ᶠ N : ℕ in atTop, ∃ a : α, (enc a).length = N) :
    A ∈ InfinitelyOften enc (P enc) := by
  have hinh : ∀ᶠ N : ℕ in atTop,
      ∃ a : α, (a ∈ (PromiseProblem.ofSet A).yes ∨ a ∈ (PromiseProblem.ofSet A).no) ∧
        (enc a).length = N :=
    hsurj.mono fun N ⟨a, ha⟩ => ⟨a, Classical.em (a ∈ A), ha⟩
  exact ofSet_mem_InfinitelyOftenPromise.1
    (PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity
      hL hγ hard enc (PromiseProblem.ofSet A) (ofSet_mem_PromiseBPP.2 hA) hinh)

/-- **Infinitely-often `MA ⊆ i.o.-NP` from infinitely-often exponential `E` hardness**
(applying the Nisan–Wigderson `PromiseBPP` derandomizer to Merlin's witness
[BabaiFortnowNisanWigderson1993], [ImpagliazzoWigderson1997], [ImpagliazzoKabanetsWigderson2002]):
for any encoding `enc` whose length slices are eventually nonempty (`hsurj`), every `A ∈ MA enc`
agrees with an `NP enc` language on infinitely many nonempty slices. (Note: instances with `γ ≥ 1`
are vacuous; the non-vacuous regime is `0 < γ < 1`.) -/
theorem MA_subset_ioNP_of_frequently_two_pow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (L.slice n)))
    {α : Type} (enc : α ↪ List Bool) (A : Set α) (hA : A ∈ MA enc)
    (hsurj : ∀ᶠ N : ℕ in atTop, ∃ a : α, (enc a).length = N) :
    A ∈ InfinitelyOften enc (NP enc) := by
  obtain ⟨q, p, V, hV, hMA⟩ := hA
  let V' : (α × List Bool) × List Bool → Bool := fun z => V (z.1.1, z.1.2 ++ z.2)
  have hV' : ComputableInPolyTime V' (encProd (encProd enc encBits) encBits) encBool := by polytime
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ := fun N =>
    complexity interpretation (single (L'.slice (2 * N + 1 + q.eval N + p.eval N)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + q.eval N + p.eval N) (by fun_prop)
  have hlen_pt : ComputableInPolyTime (fun z : α × List Bool => (enc z.1).length)
      (encProd enc encBits) encUnary := by polytime
  obtain ⟨f, hf, hfreq⟩ := exists_io_nw_decider hL hγ hard (encProd enc encBits)
    (fun z => (enc z.1).length) hlen_pt
    (fun z => z.2.length = q.eval (enc z.1).length) p hV' Tc hTcpoly
    fun z hz => by
      have hlen_pre : (delimit (enc z.1) ++ z.2).length =
          2 * (enc z.1).length + 1 + q.eval (enc z.1).length := by
        rw [List.length_append, length_delimit, hz]
      have h := complexity_le_of_append_take L' (delimit (enc z.1) ++ z.2) le_rfl
        (f := fun r : BitString (p.eval (enc z.1).length) => V' (z, List.ofFn r)) fun r => by
          rw [List.take_of_length_le (by simp), List.append_assoc, hVL', encProd_apply,
            encBits_apply]
      rwa [hlen_pre] at h
  refine ⟨{a | ∃ w : List Bool, w.length = q.eval (enc a).length ∧ f (a, w) = true},
    mem_NP.2 ⟨q, f, hf, fun _ => Iff.rfl⟩,
    (hfreq.and_eventually hsurj).mono fun N ⟨hN, hN_inh⟩ =>
      ⟨hN_inh, by
        rintro a rfl
        exact ⟨fun haA => by
          obtain ⟨y, hy⟩ := (hMA a).1 haA
          exact ⟨List.ofFn y, List.length_ofFn, hN (a, List.ofFn y) rfl List.length_ofFn true
            (fun _ => boundedErrorAt_true_iff.1 hy) (by simp)⟩,
        fun ⟨w, hw, hfw⟩ => by
          by_contra hnot
          have hfn := hN (a, w) rfl hw false (by simp) fun _ => by
            have hf0 := boundedErrorAt_false_iff.1 ((hMA a).2 hnot (BitString.ofList _ w))
            rwa [BitString.ofFn_ofList hw] at hf0
          exact Bool.false_ne_true (hfn.symm.trans hfw)⟩⟩⟩

end InfinitelyOften

end Cslib.Complexity

