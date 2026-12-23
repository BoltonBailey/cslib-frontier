/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.GaussianWeight
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strict-PPT 1-D discrete Gaussian sampler (`sampleZ`)

This module constructs the finite-parameter strict probabilistic polynomial-time (`IsPPTOn`) 1-D
discrete Gaussian sampler `Cslib.Probability.sampleZ` together with explicit statistical-distance
(`CloseTo`) and support-radius certificates, without matrix or determinant dependencies.

On input `inp : SampleZInput` with rational squared width `sSq = s² > 0` and rational center `c`,
each trial draws a uniform integer proposal from the padded interval `[⌊c⌋ - R, ⌊c⌋ + R]` about
`⌊c⌋` (with `R = ⌊√⌊t² · s²⌋⌋ + 2`), containing the paper's window `ℤ ∩ [c - s · t, c + s · t]`,
and accepts via a `prec`-bit dyadic coin computed by the deterministic fixed-point Gaussian
weight primitives in `CslibFrontier.Computability.PolyTime.GaussianWeight`.
Repeating for at most `maxTrials` blocks with timeout fallback `⌊c⌋` realizes the capped-trial
variant of [GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (pp. 14–15). The asymptotic
`ω(log n)` endpoint is not formalized here (tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861) and
[#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)).

## Main definitions

* `Cslib.Probability.SampleZInput`, `Cslib.Probability.SampleZInput.enc`: input parameters and
  framing multi-tape Turing machine encoding for `sampleZ`.
* `Cslib.Probability.sampleZ`: finite-parameter strict-PPT 1-D discrete Gaussian sampler.

## Main results

* `Cslib.Probability.isPPTOn_sampleZ`: unconditional strict-PPT certificate for `sampleZ`.
* `Cslib.Probability.closeTo_eval_sampleZ_discreteGaussian`,
  `Cslib.Probability.closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le`:
  finite-parameter `CloseTo` certificates against `ZLattice.discreteGaussianInt` in dual-mass and
  smoothing-parameter forms.
* `Cslib.Probability.mem_support_sampleZ_abs_sub_le`: real distance support bound
  `|(z : ℝ) - inp.center| ≤ inp.tail * √(inp.sSq) + 3` for `0 < inp.sSq`.
* `Cslib.Probability.sampleZ_rejectBase_nonneg`: nonnegativity of the per-trial rejection base
  `1 - 1 / (16 * (2 * tail + 6))`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (full
  version of August 25, 2008, pp. 14–15).
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM ComputableInPolyTime Cslib.GaussianWeight
open Module Cslib.ProbComp ProbabilityTheory ZLattice
open scoped ENNReal RealInnerProductSpace Cslib.Probability.PMF

/-! ### 1. `SampleZInput`, search radius, weight numerator, and `sampleZ` -/

/-- Input specification for the 1-D discrete Gaussian sampler `sampleZ`. -/
structure SampleZInput where
  /-- Rational squared Gaussian width `s² > 0`. -/
  sSq : ℚ
  /-- Rational center `c`. -/
  center : ℚ
  /-- Unary tail-cutoff multiplier `t`. -/
  tail : ℕ
  /-- Unary dyadic acceptance-coin precision `prec`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace SampleZInput

/-- Framing encoding of `SampleZInput`: binary rationals `sSq` and `center`, unary `tail`,
`prec`, and `maxTrials`. -/
enc_structure enc : SampleZInput where
  sSq : encRat, center : encRat, tail : encUnary, prec : encUnary, maxTrials : encUnary

end SampleZInput

open scoped SampleZInput

private theorem two_mul_gaussianClipRadius_add_one_le (inp : SampleZInput) (hsSq : 0 < inp.sSq)
    (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ)) :
    ((2 * gaussianClipRadius inp.sSq inp.tail + 1 : ℕ) : ℝ) ≤
      (2 * (inp.tail : ℝ) + 6) * Real.sqrt (inp.sSq : ℝ) := by
  rw [add_mul]
  cast_linarith only [gaussianClipRadius_le inp.sSq hsSq inp.tail, hs1]

/-- Map a finite index `i : Fin (2 * R + 1)` to `cFloor - R + i : ℤ`. -/
private def finToInt (cFloor : ℤ) (R : ℕ) (i : Fin (2 * R + 1)) : ℤ :=
  cFloor - (R : ℤ) + (i.val : ℤ)

private theorem finToInt_injective (cFloor : ℤ) (R : ℕ) :
    Function.Injective (finToInt cFloor R) := by
  intro i j h
  unfold finToInt at h
  ext
  omega

/-- The floor `⌊c⌋` of the center satisfies `⌊c⌋ ≤ c < ⌊c⌋ + 1` over `ℝ`. -/
private theorem center_floor_bounds (inp : SampleZInput) :
    ((inp.center.floor : ℤ) : ℝ) ≤ inp.center ∧ (inp.center : ℝ) < inp.center.floor + 1 :=
  ⟨by exact_mod_cast Int.floor_le inp.center, by exact_mod_cast Int.lt_floor_add_one inp.center⟩

private theorem finToInt_abs_sub_le (inp : SampleZInput) (hsSq : 0 < inp.sSq)
    (i : Fin (2 * gaussianClipRadius inp.sSq inp.tail + 1)) :
    |(finToInt inp.center.floor (gaussianClipRadius inp.sSq inp.tail) i : ℝ) - (inp.center : ℝ)| ≤
      (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) + 3 := by
  have hR := gaussianClipRadius_le inp.sSq hsSq inp.tail
  have hfl := center_floor_bounds inp
  rw [finToInt, abs_le]
  constructor <;> cast_linarith only [hR, hfl.1, hfl.2,
    show i.val ≤ 2 * gaussianClipRadius inp.sSq inp.tail by omega]

private theorem abs_evalGaussWeight_div_sub_gaussianWeight_le
    (inp : SampleZInput) (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ))
    (i : Fin (2 * gaussianClipRadius inp.sSq inp.tail + 1)) :
    let x := finToInt (inp.center.floor) (gaussianClipRadius inp.sSq inp.tail) i
    |(evalGaussWeight inp.sSq inp.tail inp.prec ((x : ℚ) - inp.center) : ℝ) / (2 : ℝ) ^ inp.prec -
        gaussianWeight (Real.sqrt (inp.sSq : ℝ)) ((x : ℝ) - (inp.center : ℝ))| ≤
      (2 : ℝ) ^ (-(inp.prec : ℤ)) := by
  intro x
  have hx_cast : ((((x : ℚ) - inp.center : ℚ) : ℝ)) = (x : ℝ) - (inp.center : ℝ) := by
    push_cast
    rfl
  have hx_dist : |(((x : ℚ) - inp.center : ℚ) : ℝ)| ≤
      ((inp.tail : ℝ) + 3) * Real.sqrt (inp.sSq : ℝ) := by
    rw [hx_cast]
    linarith only [finToInt_abs_sub_le inp hsSq i, hs1]
  have hev := abs_evalGaussWeight_div_sub_le inp.sSq hsSq inp.tail inp.prec
    ((x : ℚ) - inp.center) hx_dist
  have hgw : gaussianWeight (Real.sqrt (inp.sSq : ℝ)) ((x : ℝ) - (inp.center : ℝ)) =
      Real.exp (-Real.pi * (((x : ℚ) - inp.center : ℚ) : ℝ) ^ 2 / (inp.sSq : ℝ)) := by
    unfold gaussianWeight
    rw [hx_cast, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by exact_mod_cast hsSq.le)]
  rwa [hgw]

/-- Non-dependent single-block rejection specification for `sampleZ` outputting `Option ℤ`. -/
private def sampleZIntSpec (inp : SampleZInput) : BlockRejectionSpec ℤ where
  width := Nat.clog 2 (2 * gaussianClipRadius inp.sSq inp.tail + 1) + inp.prec
  attempt bits :=
    let R := gaussianClipRadius inp.sSq inp.tail
    let k := Nat.clog 2 (2 * R + 1)
    let idx := Cslib.BitString.binaryValue (bits.take k)
    let coin := Cslib.BitString.binaryValue (bits.drop k)
    if idx < 2 * R + 1 then
      let x : ℤ := inp.center.floor - (R : ℤ) + (idx : ℤ)
      if coin < evalGaussWeight inp.sSq inp.tail inp.prec ((x : ℚ) - inp.center) then some x
      else none
    else none

/-- Finite-parameter strict-PPT capped-trial 1-D discrete Gaussian sampler after
[GentryPeikertVaikuntanathan2008], §4.1, Lemma 4.3 (p. 15). Proposals are drawn uniformly from the
padded integer interval `[⌊c⌋ - R, ⌊c⌋ + R]` about `⌊c⌋` (with `R = ⌊√⌊t² · s²⌋⌋ + 2`), which
contains the paper's window `ℤ ∩ [c - s · t, c + s · t]`; the asymptotic `ω(log n)` endpoint is not
formalized here (tracked in [#6861](https://github.com/cslib-community/cslib-frontier/issues/6861)
and [#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)). -/
noncomputable def sampleZ (inp : SampleZInput) : ProbComp ℤ :=
  sampleBlockCapped (sampleZIntSpec inp) (inp.center.floor) inp.maxTrials

section SampleZPolyTime
attribute [local irreducible] SampleZInput.enc encRat encIntBin encNat encUnary

@[local fun_prop]
private theorem computableInPolyTime_sampleZBitWidth :
    ComputableInPolyTime
      (fun inp : SampleZInput => Nat.clog 2 (2 * gaussianClipRadius inp.sSq inp.tail + 1))
      SampleZInput.enc encUnary := by
  have := binary_clog_two
  polytime

private theorem computableInPolyTime_sampleZAttempt :
    ComputableInPolyTime
      (fun p : SampleZInput × List Bool => (sampleZIntSpec p.1).attempt p.2)
      (encProd SampleZInput.enc encBits) (encSilentOption encIntBin) := by
  have hfst := fst SampleZInput.enc encBits
  have hk : ComputableInPolyTime
      (fun p : SampleZInput × List Bool => Nat.clog 2 (2 * gaussianClipRadius p.1.sSq p.1.tail + 1))
      (encProd SampleZInput.enc encBits) encUnary :=
    computableInPolyTime_sampleZBitWidth.comp hfst
  have hidx : ComputableInPolyTime (fun p : SampleZInput × List Bool =>
      BitString.binaryValue (p.2.take (Nat.clog 2 (2 * gaussianClipRadius p.1.sSq p.1.tail + 1))))
      (encProd SampleZInput.enc encBits) encNat :=
    bitsBinaryValue.comp (bitsTakeWithInput (snd _ _) hk)
  have hcoin : ComputableInPolyTime (fun p : SampleZInput × List Bool =>
      BitString.binaryValue (p.2.drop (Nat.clog 2 (2 * gaussianClipRadius p.1.sSq p.1.tail + 1))))
      (encProd SampleZInput.enc encBits) encNat :=
    bitsBinaryValue.comp (bitsDropWithInput (snd _ _) hk)
  have hfl : ComputableInPolyTime (fun p : SampleZInput × List Bool => p.1.center.floor)
      (encProd SampleZInput.enc encBits) encIntBin :=
    rat_floor.comp (by polytime)
  have hR : ComputableInPolyTime
      (fun p : SampleZInput × List Bool => gaussianClipRadius p.1.sSq p.1.tail)
      (encProd SampleZInput.enc encBits) encNat := by polytime
  have hx : ComputableInPolyTime (fun p : SampleZInput × List Bool =>
      p.1.center.floor - (gaussianClipRadius p.1.sSq p.1.tail : ℤ) +
        (BitString.binaryValue
          (p.2.take (Nat.clog 2 (2 * gaussianClipRadius p.1.sSq p.1.tail + 1))) : ℤ))
      (encProd SampleZInput.enc encBits) encIntBin :=
    intBin_add' (intBin_sub' hfl (intBin_natCast.comp hR)) (intBin_natCast.comp hidx)
  have hw := computableInPolyTime_evalGaussWeight
    (SampleZInput.enc_sSq_polyTime hfst)
    (SampleZInput.enc_tail_polyTime hfst)
    (SampleZInput.enc_prec_polyTime hfst)
    (rat_sub' (rat_intCast.comp hx) (SampleZInput.enc_center_polyTime hfst))
  dsimp only [sampleZIntSpec]
  exact ite_decide (binary_lt' hidx (by polytime))
    (ite_decide (binary_lt' hcoin hw) ((optionSome encIntBin).comp hx) (const none)) (const none)

/-- Strict-PPT certificate for the 1-D discrete Gaussian sampler `sampleZ`. -/
theorem isPPTOn_sampleZ : IsPPTOn SampleZInput.enc encIntBin sampleZ :=
  isPPTOn_sampleBlockCapped
    (SampleZInput.enc_maxTrials_polyTime .id')
    (unary_add' computableInPolyTime_sampleZBitWidth (SampleZInput.enc_prec_polyTime .id'))
    computableInPolyTime_sampleZAttempt
    (rat_floor.comp (SampleZInput.enc_center_polyTime .id'))

end SampleZPolyTime

/-! ### 2. Distribution analysis of `sampleZ` via `CloseTo` -/

private def sampleZFinSpec (inp : SampleZInput) :
    BlockRejectionSpec (Fin (2 * gaussianClipRadius inp.sSq inp.tail + 1)) where
  width := Nat.clog 2 (2 * gaussianClipRadius inp.sSq inp.tail + 1) + inp.prec
  attempt bits :=
    let R := gaussianClipRadius inp.sSq inp.tail
    let k := Nat.clog 2 (2 * R + 1)
    let idx := Cslib.BitString.binaryValue (bits.take k)
    let coin := Cslib.BitString.binaryValue (bits.drop k)
    if h : idx < 2 * R + 1 then
      let i : Fin (2 * R + 1) := ⟨idx, h⟩
      if coin < evalGaussWeight inp.sSq inp.tail inp.prec
          ((finToInt (inp.center.floor) R i : ℚ) - inp.center) then some i else none
    else none

private theorem eval_sampleZ_eq_map_runCapped (inp : SampleZInput) :
    ProbComp.eval (sampleZ inp) =
      ((sampleZFinSpec inp).runCapped ⟨gaussianClipRadius inp.sSq inp.tail, by omega⟩
          inp.maxTrials).map
        (finToInt (inp.center.floor) (gaussianClipRadius inp.sSq inp.tail)) := by
  have hdec := BlockRejectionSpec.decodeTrials_map (sampleZFinSpec inp)
    (finToInt (inp.center.floor) (gaussianClipRadius inp.sSq inp.tail)) (sampleZIntSpec inp) rfl
    (fun bits => by
      dsimp only [sampleZIntSpec, sampleZFinSpec, finToInt]
      split_ifs <;> simp_all [finToInt])
  rw [sampleZ, eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    BlockRejectionSpec.runCapped, BlockRejectionSpec.runTrials, BlockRejectionSpec.runTrials]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  have hw : (sampleZIntSpec inp).width = (sampleZFinSpec inp).width := rfl
  rw [hw]
  congr 1
  funext bits
  simp only [Function.comp_apply, hdec]
  cases (sampleZFinSpec inp).decodeTrials inp.maxTrials bits <;> simp [finToInt]

/-- A single trial accepts proposal `i` with probability `w_i / 2^prec / 2^k`, where `w_i` is the
dyadic weight numerator of `i` and `k` is the index width. -/
private theorem sampleZFinSpec_singleLaw_some (inp : SampleZInput)
    (i : Fin (2 * gaussianClipRadius inp.sSq inp.tail + 1)) :
    (sampleZFinSpec inp).singleLaw (some i) =
      ENNReal.ofReal
        ((evalGaussWeight inp.sSq inp.tail inp.prec
            ((finToInt inp.center.floor (gaussianClipRadius inp.sSq inp.tail) i : ℚ) -
              inp.center) : ℝ) /
          2 ^ inp.prec / 2 ^ Nat.clog 2 (2 * gaussianClipRadius inp.sSq inp.tail + 1)) := by
  classical
  let R := gaussianClipRadius inp.sSq inp.tail
  set k := Nat.clog 2 (2 * R + 1)
  set w := evalGaussWeight inp.sSq inp.tail inp.prec
    ((finToInt inp.center.floor R i : ℚ) - inp.center)
  -- The trial decodes an index value and a coin value from the two halves of its block.
  let g : ℕ → ℕ → Option (Fin (2 * R + 1)) := fun idx coin =>
    if h : idx < 2 * R + 1 then
      if coin < evalGaussWeight inp.sSq inp.tail inp.prec
          ((finToInt inp.center.floor R ⟨idx, h⟩ : ℚ) - inp.center)
      then some ⟨idx, h⟩ else none
    else none
  have hlaw : (sampleZFinSpec inp).singleLaw =
      (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun idx =>
        (PMF.uniformOfFintype (Fin (2 ^ inp.prec))).map fun coin => g idx.val coin.val := by
    rw [BlockRejectionSpec.singleLaw, show (sampleZFinSpec inp).width = k + inp.prec from rfl,
      show (sampleZFinSpec inp).attempt = fun tape =>
        g (BitString.binaryValue (tape.take k)) (BitString.binaryValue (tape.drop k)) from rfl,
      BitString.uniformList_map_split k inp.prec fun a b =>
        g (BitString.binaryValue a) (BitString.binaryValue b)]
    refine (PMF.bind_map _ BitString.binaryValue fun idx =>
      (BitString.uniformList inp.prec).map fun b => g idx (BitString.binaryValue b)).symm.trans ?_
    rw [BitString.uniformList_binaryValue, PMF.bind_map]
    congr 1 with idx : 1
    refine (PMF.map_comp BitString.binaryValue _ (g idx)).symm.trans ?_
    rw [BitString.uniformList_binaryValue, PMF.map_comp]
    rfl
  have hi_lt : i.val < 2 ^ k := i.isLt.trans_le (Nat.le_pow_clog (by omega) _)
  rw [hlaw, PMF.bind_apply_eq_of_unique _ (a₀ := ⟨i.val, hi_lt⟩) fun idx _ hne =>
    PMF.map_apply_eq_zero_of_forall_ne _ fun coin _ => by
      have hne_val : i.val ≠ idx.val := fun h => hne (Fin.ext h.symm)
      dsimp only [g]
      split_ifs
      · exact fun h => hne_val (congrArg Fin.val (Option.some.inj h)).symm
      all_goals exact (Option.some_ne_none _).symm]
  -- Only the index of `i` contributes, and its coin accepts exactly below `w`.
  have hmap : (fun coin : Fin (2 ^ inp.prec) => g i.val coin.val) =
      (fun b : Bool => if b then some i else none) ∘ fun coin => decide (coin.val < w) := by
    funext coin
    dsimp only [g, R]
    simp only [i.isLt, ↓reduceDIte, Function.comp_apply, decide_eq_true_eq]
    rfl
  have hinj : Function.Injective fun b : Bool => if b then some i else none := by
    intro a b h
    cases a <;> cases b <;> simp_all
  rw [hmap, ← PMF.map_comp]
  refine (congrArg _ (PMF.map_apply_of_injective _ hinj true)).trans ?_
  rw [uniformFin_decide_lt, min_eq_right (evalGaussWeight_le inp.sSq inp.tail inp.prec _),
    PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_eq_inv_mul]
  rfl

/-- The law on `Fin n` proportional to nonnegative real weights `w` with positive total. -/
private noncomputable def finWeightLaw {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) : PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i / ∑ j, w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hw i) hW.le, ← Finset.sum_div,
      div_self hW.ne', ENNReal.ofReal_one])

private theorem finWeightLaw_apply {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (i : Fin n) :
    finWeightLaw w hw hW i = ENNReal.ofReal (w i / ∑ j, w j) :=
  rfl

/-- Elementary `dist` bound between the normalized laws of two finite weight vectors. -/
private theorem dist_finWeightLaw_le {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hU : 0 < ∑ i, u i) (hV : 0 < ∑ i, v i) :
    dist (finWeightLaw u hu hU) (finWeightLaw v hv hV) ≤ (∑ i, |u i - v i|) / ∑ i, v i := by
  set U := ∑ i, u i
  set V := ∑ i, v i
  rw [PMF.dist_eq]
  have hterm (i : Fin n) :
      |(finWeightLaw u hu hU i).toReal - (finWeightLaw v hv hV i).toReal| ≤
        |u i - v i| / V + (u i / U) * (|V - U| / V) := by
    rw [finWeightLaw_apply, finWeightLaw_apply, ENNReal.toReal_ofReal (div_nonneg (hu i) hU.le),
      ENNReal.toReal_ofReal (div_nonneg (hv i) hV.le)]
    have hsplit : u i / U - v i / V = (u i - v i) / V + (u i / U) * ((V - U) / V) := by
      field_simp; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos hV, abs_of_nonneg (hu i), abs_of_pos hU]
  have hVU : |V - U| ≤ ∑ i, |u i - v i| := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : ∑ i, |(finWeightLaw u hu hU i).toReal - (finWeightLaw v hv hV i).toReal| ≤
      (∑ i, |u i - v i|) / V + |V - U| / V := calc
    _ ≤ ∑ i, (|u i - v i| / V + (u i / U) * (|V - U| / V)) := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |u i - v i|) / V + |V - U| / V := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hU.ne', one_mul]
  linarith only [hsum, div_le_div_of_nonneg_right hVU hV.le]

/-- Finite-parameter strict-PPT `CloseTo` step for `sampleZ` against `discreteGaussianInt` under
the 1-D dual-mass premise `ρ_{1/s}(ℤ* \ {0}) ≤ ε ≤ 1 / 2`, after
[GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (pp. 14–15); the asymptotic `ω(log n)`
endpoint is not formalized here (tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861) and
[#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)). -/
theorem closeTo_eval_sampleZ_discreteGaussian
    (inp : SampleZInput) (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ))
    (ht : 1 ≤ inp.tail) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdual : ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
      (1 / Real.sqrt (inp.sSq : ℝ)) 0 - 1 ≤ ε)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleZ inp))
      (discreteGaussianInt (Real.sqrt (inp.sSq : ℝ)) (by positivity) (inp.center : ℝ))
      (ENNReal.ofReal
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)))) := by
  set s : ℝ := Real.sqrt (inp.sSq : ℝ)
  have hs : 0 < s := by positivity
  set c : ℝ := (inp.center : ℝ)
  set cF : ℤ := inp.center.floor
  set R : ℕ := gaussianClipRadius inp.sSq inp.tail
  set k : ℕ := Nat.clog 2 (2 * R + 1)
  set T : ℝ := 2 * (inp.tail : ℝ) + 6
  set μ : PMF ℤ := discreteGaussianInt s hs c
  set M : ℝ := ZLattice.gaussianMass intLatticeReal s c
  have hM : 0 < M := ZLattice.gaussianMass_pos intLatticeReal s hs c
  have hμ (x : ℤ) : μ x = ENNReal.ofReal (gaussianWeight s ((x : ℝ) - c) / M) := by
    rw [ENNReal.ofReal_div_of_pos hM]
    exact discreteGaussianInt_apply s hs c x
  set tailErr : ℝ := (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))
  have htail := ZLattice.discreteGaussian_real_abs_sub_ge_le_of_dual_mass_le intLatticeReal
    s hs c (Nat.cast_nonneg inp.tail) ε (by linarith only [hε]) hdual
  have htailErr0 : 0 ≤ tailErr := by
    have : 0 < 1 - ε := by linarith only [hε]
    positivity
  have htailErr_le_half : tailErr ≤ 1 / 2 := by
    have hpi := mul_le_mul Real.pi_gt_three.le
      (one_le_pow₀ (by cast_linarith : (1 : ℝ) ≤ inp.tail) (n := 2)) zero_le_one Real.pi_pos.le
    have hexp : Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2) ≤ 1 / 16 := calc
      _ ≤ Real.exp (-1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by cast_linarith only [hpi])
      _ ≤ 0.3678794412 ^ 3 := by gcongr; exact Real.exp_neg_one_lt_d9.le
      _ ≤ 1 / 16 := by norm_num
    have hrat : (1 + ε) / (1 - ε) ≤ 3 :=
      (div_le_iff₀ (by linarith only [hε])).mpr (by linarith only [hε])
    calc tailErr ≤ 3 * (2 * (1 / 16)) := by dsimp only [tailErr]; gcongr
      _ ≤ 1 / 2 := by norm_num
  -- 1. The proposal window `S = image (finToInt cF R) univ` contains `{x | |x - c| < t * s}`.
  let f := finToInt cF R
  let S : Finset ℤ := Finset.univ.image f
  have hfloor := center_floor_bounds inp
  have hnotS_tail : ∀ x : ℤ, x ∉ (S : Set ℤ) → (inp.tail : ℝ) * s ≤ |(x : ℝ) - c| := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hR := lt_gaussianClipRadius_sub_one inp.sSq hsSq inp.tail
    have hlow : cF - (R : ℤ) - 1 < x := by cast_linarith only [hfloor.1, hR, (abs_lt.mp hlt).1]
    have hhigh : x < cF + (R : ℤ) + 1 := by cast_linarith only [hfloor.2, hR, (abs_lt.mp hlt).2]
    refine hx (Finset.mem_image.mpr ⟨⟨(x - (cF - (R : ℤ))).toNat, by omega⟩, Finset.mem_univ _, ?_⟩)
    dsimp only [f, finToInt]
    omega
  have hcompl_le : μ.toOuterMeasure (S : Set ℤ)ᶜ ≤ ENNReal.ofReal tailErr := by
    rw [show μ = _ from discreteGaussianInt_eq_map s hs c, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono fun z hz => ?_).trans htail
    simpa only [Set.mem_ofPred_eq, coe_intLatticeRealEquiv_symm] using hnotS_tail _ hz
  -- 2. Truncated weights `v i = ρ_s(x_i - c)` and approximate weights `u i = w_i / 2^prec`.
  let v : Fin (2 * R + 1) → ℝ := fun i => gaussianWeight s ((f i : ℝ) - c)
  let u : Fin (2 * R + 1) → ℝ := fun i =>
    (evalGaussWeight inp.sSq inp.tail inp.prec ((f i : ℚ) - inp.center) : ℝ) / 2 ^ inp.prec
  have hv (i : Fin (2 * R + 1)) : 0 ≤ v i := (gaussianWeight_pos _ _).le
  have hu (i : Fin (2 * R + 1)) : 0 ≤ u i := by positivity
  set V : ℝ := ∑ i, v i
  set U : ℝ := ∑ i, u i
  -- The window carries mass `V / M ≥ 1 - tailErr`, and `M ≥ s / 2`, so `V ≥ s / 4`.
  have hVM : 1 - tailErr ≤ V / M := by
    have hS_mass : μ.toOuterMeasure (S : Set ℤ) = ENNReal.ofReal (V / M) := by
      rw [PMF.toOuterMeasure_apply_finset, Finset.sum_image (finToInt_injective cF R).injOn,
        Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hv i) hM.le]
      exact Finset.sum_congr rfl fun i _ => hμ _
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (V / M + tailErr) := by
      rw [ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg fun i _ => hv i) hM.le) htailErr0,
        ← hS_mass, ← PMF.toOuterMeasure_add_compl_ennreal μ S]
      gcongr
    linarith only [ENNReal.one_le_ofReal.mp h1]
  have hV_ge : s / 4 ≤ V := by
    have hIcc := (ZLattice.gaussianMass_mem_Icc_of_dual_mass_le intLatticeReal s hs ε hdual c).1
    rw [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hIcc
    have := (le_div_iff₀ hM).mp (by linarith only [hVM, htailErr_le_half] : 1 / 2 ≤ V / M)
    linarith only [this, hIcc, mul_le_mul_of_nonneg_right hε hs.le]
  have hV_pos : 0 < V := by linarith only [hs, hV_ge]
  -- `∑ |u i - v i| ≤ T * s / 2^prec ≤ s / 8`, so `U ≥ s / 8`.
  have hsum_diff : ∑ i, |u i - v i| ≤ T * s / 2 ^ inp.prec := calc
    _ ≤ ∑ _i : Fin (2 * R + 1), 1 / (2 : ℝ) ^ inp.prec := Finset.sum_le_sum fun i _ => by
        simpa only [zpow_neg, zpow_natCast, ← one_div] using
          abs_evalGaussWeight_div_sub_gaussianWeight_le inp hsSq hs1 i
    _ = ((2 * R + 1 : ℕ) : ℝ) / 2 ^ inp.prec := by simp [div_eq_mul_inv]
    _ ≤ T * s / 2 ^ inp.prec := by
      gcongr
      exact two_mul_gaussianClipRadius_add_one_le inp hsSq hs1
  have hU_ge : s / 8 ≤ U := by
    have hdiff_le : T * s / 2 ^ inp.prec ≤ s / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      cast_nlinarith only [hprec, hs]
    have hsub : V - U ≤ ∑ i, |u i - v i| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_sub_comm _ _)
    linarith only [hV_ge, hsub, hsum_diff, hdiff_le]
  have hU_pos : 0 < U := by linarith only [hs, hU_ge]
  let pApprox := finWeightLaw u hu hU_pos
  let pTrunc := finWeightLaw v hv hV_pos
  -- 3. Step 1 (Timeout): a trial accepts with probability `U / 2^k ≥ 1 / (16 T)`.
  have hsingle (i : Fin (2 * R + 1)) :
      (sampleZFinSpec inp).singleLaw (some i) = ENNReal.ofReal (u i / 2 ^ k) :=
    sampleZFinSpec_singleLaw_some inp i
  have haccept_eq : (sampleZFinSpec inp).acceptProb = ENNReal.ofReal (U / 2 ^ k) := by
    rw [BlockRejectionSpec.acceptProb_eq_tsum_some, tsum_fintype, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => hsingle i
  have hsingle_factor (i : Fin (2 * R + 1)) :
      (sampleZFinSpec inp).singleLaw (some i) = (sampleZFinSpec inp).acceptProb * pApprox i := by
    rw [hsingle, haccept_eq, finWeightLaw_apply, ← ENNReal.ofReal_mul (by positivity)]
    change _ = ENNReal.ofReal (U / 2 ^ k * (u i / U))
    congr 1
    field_simp
  have h2k_lt : (2 : ℝ) ^ k < 2 * T * s := by
    have hR1 : 1 < 2 * R + 1 := by
      have := two_le_gaussianClipRadius inp.sSq inp.tail
      omega
    have hclog_lt : 2 ^ k < 2 * (2 * R + 1) := by
      have h2 : 2 ^ k.pred < 2 * R + 1 := Nat.pow_pred_clog_lt_self 2 hR1
      have hk_pos : 0 < k := Nat.clog_pos Nat.one_lt_two hR1
      rw [← Nat.succ_pred_eq_of_pos hk_pos, pow_succ]
      omega
    cast_linarith only [hclog_lt, two_mul_gaussianClipRadius_add_one_le inp hsSq hs1]
  have haccept_ge : 1 / (16 * T) ≤ U / 2 ^ k := calc
    1 / (16 * T) = (s / 8) / (2 * T * s) := by field_simp; ring
    _ ≤ U / 2 ^ k := div_le_div₀ (by positivity) hU_ge (by positivity) h2k_lt.le
  have hrej_le : ((sampleZFinSpec inp).rejectProb ^ inp.maxTrials).toReal ≤
      (1 - 1 / (16 * T)) ^ inp.maxTrials := by
    have hadd := congrArg ENNReal.toReal (sampleZFinSpec inp).acceptProb_add_rejectProb
    rw [haccept_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (BlockRejectionSpec.rejectProb_ne_top _),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hadd
    rw [ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith only [hadd, haccept_ge]) _
  have hstep1 : CloseTo ((sampleZFinSpec inp).runCapped ⟨R, by omega⟩ inp.maxTrials) pApprox
      (ENNReal.ofReal ((1 - 1 / (16 * T)) ^ inp.maxTrials)) :=
    closeTo_of_dist_le_ofReal
      ((BlockRejectionSpec.dist_runCapped_le hsingle_factor ⟨R, by omega⟩ inp.maxTrials).trans
        hrej_le)
  -- 4. Step 2 (Approximation): `pApprox` vs `pTrunc`.
  have hstep2 : CloseTo pApprox pTrunc
      (ENNReal.ofReal ((8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec)) := by
    refine closeTo_of_dist_le_ofReal ((dist_finWeightLaw_le hu hv hU_pos hV_pos).trans ?_)
    calc
      (∑ i, |u i - v i|) / V ≤ (T * s / 2 ^ inp.prec) / (s / 4) :=
        div_le_div₀ (by positivity) hsum_diff (by positivity) hV_ge
      _ = (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec := by field_simp; ring
  -- 5. Step 3 (Truncation): `pTrunc.map f` is `μ` conditioned on `S`, of mass `≥ 1 - tailErr`.
  have hstep3 : CloseTo (pTrunc.map f) μ (ENNReal.ofReal tailErr) := by
    refine (CloseTo.of_le_apply htailErr0 fun x => ?_).symm
    by_cases hx : x ∈ S
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [PMF.map_apply_of_injective _ (finToInt_injective cF R), finWeightLaw_apply, hμ,
        ← ENNReal.ofReal_mul (by linarith only [htailErr_le_half])]
      refine ENNReal.ofReal_le_ofReal (calc
        (1 - tailErr) * (v i / V) ≤ V / M * (v i / V) :=
          mul_le_mul_of_nonneg_right hVM (div_nonneg (hv i) hV_pos.le)
        _ = v i / M := by field_simp)
    · rw [show (pTrunc.map f) x = 0 from PMF.map_apply_eq_zero_of_forall_ne _ fun i _ h =>
          hx (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)), mul_zero]
      exact zero_le
  -- Combine all 3 steps via `CloseTo.map` and `CloseTo.trans`.
  rw [eval_sampleZ_eq_map_runCapped]
  have h123 := ((hstep1.trans hstep2).map f).trans hstep3
  have ht1 : 0 ≤ (1 - 1 / (16 * T)) ^ inp.maxTrials := ENNReal.toReal_nonneg.trans hrej_le
  have ht2 : 0 ≤ (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec := by positivity
  rwa [← ENNReal.ofReal_add ht1 ht2, ← ENNReal.ofReal_add (add_nonneg ht1 ht2) htailErr0] at h123

/-- Smoothing-parameter (`η_ε(ℤ) ≤ √sSq`) form of the finite-parameter strict-PPT `CloseTo` step
`closeTo_eval_sampleZ_discreteGaussian`, after [GentryPeikertVaikuntanathan2008], §4.1,
Lemmas 4.2–4.3 (pp. 14–15); the asymptotic `ω(log n)` endpoint is not formalized here (tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861) and
[#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)). -/
theorem closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le
    (inp : SampleZInput) (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ))
    (ht : 1 ≤ inp.tail) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter intLatticeReal ε ≤ Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleZ inp))
      (discreteGaussianInt (Real.sqrt (inp.sSq : ℝ)) (by positivity) (inp.center : ℝ))
      (ENNReal.ofReal
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)))) :=
  closeTo_eval_sampleZ_discreteGaussian inp hsSq hs1 ht hε.le hε_le
    ((ZLattice.smoothingParameter_le_iff intLatticeReal (by positivity) hε).mp hη) hprec

/-- Nonnegativity of the per-trial rejection-probability base `1 - 1 / (16 * (2 * tail + 6))`
appearing in `closeTo_eval_sampleZ_discreteGaussian`. -/
theorem sampleZ_rejectBase_nonneg (tail : ℕ) :
    0 ≤ 1 - 1 / (16 * (2 * (tail : ℝ) + 6)) := by
  have : (1 : ℝ) ≤ 16 * (2 * (tail : ℝ) + 6) := by
    linarith only [Nat.cast_nonneg (α := ℝ) tail]
  linarith only [div_le_one_of_le₀ this (by positivity)]

/-- Every point in the support of `sampleZ inp` lies within `(inp.tail : ℝ) * √(inp.sSq) + 3` of
`inp.center` for `0 < inp.sSq` (including the timeout fallback `inp.center.floor`). -/
theorem mem_support_sampleZ_abs_sub_le (inp : SampleZInput) (hsSq : 0 < inp.sSq) {z : ℤ}
    (hz : z ∈ (ProbComp.eval (sampleZ inp)).support) :
    |(z : ℝ) - (inp.center : ℝ)| ≤ (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) + 3 := by
  rw [eval_sampleZ_eq_map_runCapped] at hz
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact finToInt_abs_sub_le inp hsSq i

end Cslib.Probability
