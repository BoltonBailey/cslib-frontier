/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Crypto.Computational.OneWay.Amplification.Concrete
import CslibFrontier.Crypto.Computational.OneWay.Concrete
import CslibFrontier.Crypto.Computational.OneWay.BPP
import CslibFrontier.Crypto.Computational.OneWay.IterateCounterexample
import CslibFrontier.Crypto.Computational.OneWay.MCSP
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PPT

/-!
# Tests for one-way functions: amplification, normalization, metacomplexity, and iterates

Concrete evaluations, boundary witnesses, tactic checks (`fun_prop`, `polytime`, `ppt`), and
ordinary-module client instantiations for `OneWay.Amplification`,
`OneWay.Amplification.Concrete`, `OneWay.Normalize`, the `OneWay.{NP, BPP, MCSP}` metacomplexity
reductions, and `OneWay.IterateCounterexample` (Arora–Barak Chapter 10, Exercise 4).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OneWay

open Cslib Cslib.BitString Cslib.Crypto Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

section Amplification

open Cslib.Crypto.OneWayAmplification

example :
    parallelCore (fun _ => 2) (fun _ => 2) List.reverse 0 [true, false, false, true] =
      [false, true, true, false] := by
  decide

example :
    replaceRow 2 2 1 [true, true] [true, false, false, true] = [true, false, true, true] ∧
      plantedImage (fun _ => 2) (fun _ => 2) List.reverse 0
        1 (List.reverse [true, true]) [true, false, false, true] =
        parallelCore (fun _ => 2) (fun _ => 2) List.reverse 0 [true, false, true, true] := by
  decide

end Amplification

section Normalization

-- Use exactly the existing pair encoding; there is no second framing convention.
example (bound : ℕ) (word : List Bool) :
    BitString.padWord bound word =
      encProd encBits encBits (word, List.replicate (2 * (bound - word.length)) false) := rfl

example : BitString.padWord 0 [] = [false] ∧
    BitString.padWord 0 [true] = [true, true, false] ∧
    BitString.padWord 1 [] = [false, false, false] ∧
    BitString.padWord 1 [false] = [true, false, false] := by decide

example : BitString.padWord 0 [false] ≠ BitString.padWord 1 [] := by decide

-- Computed bounds work with either input encoding, including bounds too small for the word.
example : ComputableInPolyTime
    (fun word : List Bool => BitString.padWord (word.length - 3) word) encBits encBits := by
  fun_prop

example : ComputableInPolyTime
    (fun word : List Bool => BitString.padWord (word.length - 3) word)
    (encList encBool) encBits := by polytime

example : ComputableInPolyTime
    (fun word : List Bool => delimit word ++
      List.replicate (2 * ((word.length - 3) - word.length)) false) encBits encBits := by
  fun_prop

-- A function with genuinely variable output length acquires an output width depending only on n.
private def keepTrue (word : List Bool) : List Bool := word.filter id

example : ComputableInPolyTime (OneWayNormalization.normalize keepTrue id)
    encBits encBits := by
  fun_prop [keepTrue]

example : (OneWayNormalization.normalize keepTrue id [true, false]).length = 5 ∧
    (OneWayNormalization.normalize keepTrue id [false, false]).length = 5 := by decide

example (adversary : Inverter) (h : IsPPT encBits adversary) :
    IsPPT encBits (fun n image => adversary n (BitString.padWord (n ^ 2 + 3) image)) := by
  ppt

-- The security transfer is an inequality: wrong-length candidates may fail after normalization
-- even when they invert the original function.
example : Game.succProbability (ProbComp.eval (inversionGame
    (OneWayNormalization.normalize (fun _ => []) id) (fun _ _ => pure []) 1)) = 0 := by
  simp [inversionGame, inversionExperiment, OneWayNormalization.normalize, BitString.sampleList,
    BitString.padWord, Game.succProbability, delimit]

example : Game.succProbability (ProbComp.eval (inversionGame
    (fun _ => []) (fun _ _ => pure []) 1)) = 1 := by
  simp [inversionGame, inversionExperiment, Game.succProbability]

end Normalization

section Metacomplexity

-- The preimage-prefix problem of a concrete polynomial-time function is in `NP`.
example : preimagePrefix (fun x => x ++ x) ∈ NP encPreimagePrefix :=
  preimagePrefix_mem_NP (by fun_prop)

-- With an exact (classical) decider, search recovers the input of an injective function.
open Classical in
example (x : List Bool) :
    preimageSearch (fun p => decide (p ∈ preimagePrefix List.reverse)) (x.length, x.reverse) =
      x := by
  simpa using apply_preimageSearch (f := List.reverse)
    (D := fun p => decide (p ∈ preimagePrefix List.reverse)) (fun _ => decide_eq_true_iff.symm) x

example : preimageSearch (fun p => decide (p.2.2 <+: p.2.1 ∧ p.2.1.length = p.1))
    (3, [true, false, true]) = [true, false, true] := by decide

example : preimageSearch (fun _ => true) (2, [true, false]) = [false, false] :=
  by decide +kernel

example : ¬ OneWay id :=
  not_oneWay_of_lengthInverse Prod.snd (ComputableInPolyTime.snd _ _) fun _ => rfl

private theorem preimagePrefix_const_mem_P :
    preimagePrefix (fun _ => ([] : List Bool)) ∈ P encPreimagePrefix := by
  refine ⟨fun p => p.2.1.isEmpty && decide (p.2.2.length ≤ p.1), by fun_prop,
    fun ⟨n, y, u⟩ => ⟨fun ⟨x, hx, hux, hy⟩ => ?_, fun h => ?_⟩⟩
  · subst hy
    have hle : u.length ≤ n := (hux.length_le).trans_eq hx
    simpa using hle
  · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨rfl, hu⟩ := h
    refine ⟨u ++ List.replicate (n - u.length) false, ?_, List.prefix_append _ _, rfl⟩
    simp only [List.length_append, List.length_replicate]
    omega

example : ∃ inverter : Inverter, IsPPT encBits inverter ∧
    ∀ n, 1 / 2 ≤ Game.succProbability
      (ProbComp.eval (inversionGame (fun _ => ([] : List Bool)) inverter n)) :=
  exists_inverter_of_preimagePrefix_mem_BPP (P_subset_BPP preimagePrefix_const_mem_P)

example : {b : Bool | b = true} ∈ BPP encBool :=
  PolyTimeReducible.mem_BPP
    ⟨fun b => if b then (0, [], []) else (0, [true], []), ComputableInPolyTime.of_finite _,
      fun b => by cases b <;> simp [preimagePrefix]⟩
    (P_subset_BPP preimagePrefix_const_mem_P)

-- Against a deterministic oracle, `queryTable` collects the first reply bits, `false` for empty.
example : OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
    fun request => pure (List.reverse request.2))
      (KabanetsCai.queryTable [[true, false], [], [false, true]]) = pure [false, false, true] := by
  rw [KabanetsCai.interpret_queryTable]
  rfl

example : ∃ c : ℕ, ∀ (key : List Bool) (m : ℕ), m ≤ key.length →
    Circuits.complexity Circuits.Boolean.interpretation
      (Circuits.single (KabanetsCai.restriction (fun query => key ++ query) key.length m)) ≤
        c * (3 * key.length + 2) ^ c + 2 :=
  KabanetsCai.exists_complexity_restriction_le (family := fun key query => key ++ query)
    (by fun_prop)

example :
    ((PMF.uniformOfFintype (BitString 3 → BitString 3)).map
      (KabanetsCai.restrictTable 3 2 (by norm_num))) (fun _ => false) = 1 / 16 := by
  rw [KabanetsCai.uniformOfFintype_map_restrictTable _ (by norm_num)]
  simp [PMF.uniformOfFintype_apply]

example : IsOraclePPT encBool
    (KabanetsCai.mcspDistinguisher 0 (fun x => x.2.isEmpty) 3) :=
  KabanetsCai.isOraclePPT_mcspDistinguisher 3 (by fun_prop)

-- Ordinary-module certificate clients: captured input, zero-coin schedule, zero-arity table.
example : ComputableInPolyTime
    (fun y : List Bool => (preimageSearch (fun _ => y.isEmpty) (y.length, y)).isEmpty)
    encBits encBool := by
  have hsearch : ComputableInPolyTime
      (fun y : List Bool => preimageSearch (fun _ => y.isEmpty) (y.length, y))
      encBits encBits :=
    computableInPolyTime_preimageSearch_of_input (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bitsIsEmpty.comp hsearch

example : IsPPT encBits (randomizedPreimageSearch 0 (fun p => p.2.isEmpty)) :=
  isPPT_randomizedPreimageSearch (by fun_prop)

example : ComputableInPolyTime
    (fun y : List Bool =>
      (KabanetsCai.tableQueries y.length (KabanetsCai.tableArity 0 y.length)).length)
    encBits encUnary :=
  (ComputableInPolyTime.length_list encBits).comp
    ((KabanetsCai.computableInPolyTime_tableQueries 0).comp
      (ComputableInPolyTime.length_bits.prod ComputableInPolyTime.id'))

example : KabanetsCai.tableQueries 0 (KabanetsCai.tableArity 0 0) = [[]] :=
  by decide +kernel

end Metacomplexity

section IterateCounterexample

open Cslib.Crypto.IterateCounterexample

-- The exponent `c = 1 / 2`: some length-preserving one-way function has a polynomial-time
-- `⌈√|x|⌉`-fold iterate broken by a uniform strict-PPT inverter (hence not one-way).
example (h : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ (∀ x, (f x).length = x.length) ∧
      ComputableInPolyTime (fun x => f^[⌈(x.length : ℝ) ^ (1 / 2 : ℝ)⌉₊] x) encBits encBits ∧
      (∃ adversary : Inverter, IsPPT encBits adversary ∧
        ¬ Negligible fun n =>
          Game.succProbability (ProbComp.eval
            (inversionGame (fun x => f^[⌈(x.length : ℝ) ^ (1 / 2 : ℝ)⌉₊] x) adversary n))) ∧
      ¬ OneWay (fun x => f^[⌈(x.length : ℝ) ^ (1 / 2 : ℝ)⌉₊] x) := by
  obtain ⟨f, hf, hlen, hiter⟩ := exists_oneWay_not_oneWay_iterate_ceil_rpow h
  exact ⟨f, hf, hlen, hiter _ (by norm_num)⟩

-- The natural power `n ^ 2`, through the general count theorem, with length preservation,
-- polynomial-time iterate, and explicit PPT inversion break.
example (h : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ (∀ x, (f x).length = x.length) ∧
      ComputableInPolyTime (fun x => f^[x.length ^ 2] x) encBits encBits ∧
      (∃ adversary : Inverter, IsPPT encBits adversary ∧
        ¬ Negligible fun n =>
          Game.succProbability
            (ProbComp.eval (inversionGame (fun x => f^[x.length ^ 2] x) adversary n))) ∧
      ¬ OneWay (fun x => f^[x.length ^ 2] x) := by
  obtain ⟨f, hf, hlen, hiter⟩ := exists_oneWay_not_oneWay_iterate h
  refine ⟨f, hf, hlen, hiter (fun n => n ^ 2) (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)⟩
  nlinarith

-- Positive witness for `collapsePreserving`: concrete boundary evaluations at lengths 0, 1, 2,
-- 3, 4 (short inputs, low-zero vs non-low-zero, and two-step collapse to `0^|x|`), plus
-- length-preservation and polynomial-time computability of the `⌈√|x|⌉`-fold iterate.
example :
    collapsePreserving id [] = [] ∧
      collapsePreserving id [true] = [false] ∧
      collapsePreserving id [false, true] = [false, false] ∧
      collapsePreserving id [true, false] = [false, true] ∧
      collapsePreserving id [true, false, true] = [false, true, true] ∧
      (collapsePreserving id)^[2] [true, false, true] = [false, false, false] ∧
      collapsePreserving id [false, true, false, true] = [false, false, true, true] ∧
      (collapsePreserving id)^[2] [false, true, false, true] =
        [false, false, false, false] := by
  decide

example {g : List Bool → List Bool} (hg : OneWay g) (hlen : ∀ w, (g w).length = w.length) :
    OneWay (collapsePreserving g) ∧
      (∀ x, (collapsePreserving g x).length = x.length) ∧
      ComputableInPolyTime
        (fun x => (collapsePreserving g)^[⌈(x.length : ℝ) ^ (1 / 2 : ℝ)⌉₊] x) encBits encBits ∧
      ¬ OneWay (fun x => (collapsePreserving g)^[2] x) :=
  ⟨oneWay_collapsePreserving hg, length_collapsePreserving hlen,
    computableInPolyTime_iterate_collapsePreserving hlen
      (by
        filter_upwards
          [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
              tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with n hn
        exact_mod_cast hn.trans (Nat.le_ceil _)),
    not_oneWay_iterate_collapsePreserving (k := fun _ => 2) hlen
      (Filter.Eventually.of_forall fun _ => le_rfl)⟩

-- Negative boundary witness: any length-doubling map `f x = g x ++ g x` built from a
-- length-preserving `g` is excluded both by the length-preservation requirement
-- `∀ x, (f x).length = x.length` and by `ComputableInPolyTime (fun x => f^[|x|] x)`.
example (g : List Bool → List Bool) (hlen : ∀ w, (g w).length = w.length) :
    (¬ ∀ x : List Bool, (g x ++ g x).length = x.length) ∧
      ¬ ComputableInPolyTime (fun x => (fun y => g y ++ g y)^[x.length] x) encBits encBits := by
  refine ⟨fun h => by have h1 := h [false]; simp [hlen] at h1, fun hpoly => ?_⟩
  have hlen_iter :
      ∀ k (x : List Bool), ((fun y => g y ++ g y)^[k] x).length = 2 ^ k * x.length := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', List.length_append, hlen, ih]
      ring
  obtain ⟨c, d, hbound⟩ := hpoly.polyBounded_length.exists_le
  have hpb : PolynomiallyBounded fun n => c * (n + 1) ^ d := by fun_prop
  obtain ⟨n, hn1, hlt⟩ :=
    ((Filter.eventually_ge_atTop 1).and hpb.eventually_lt_two_pow).exists
  have hle := hbound (List.replicate n false)
  simp only [encBits_apply, hlen_iter, List.length_replicate] at hle
  have hpow : 2 ^ n ≤ 2 ^ n * n := Nat.le_mul_of_pos_right _ (by omega)
  omega

-- The explicit length-expanding construction: one-way, while already its two-step iterate is not.
example {g : List Bool → List Bool} {length : ℕ → ℕ} (hg : OneWay g)
    (hlen : ∀ input, (g input).length = length input.length) :
    OneWay (collapse g) ∧ ¬ OneWay (fun x => (collapse g)^[2] x) :=
  ⟨oneWay_collapse hg,
    not_oneWay_iterate_collapse (k := fun _ => 2) hlen
      (Filter.Eventually.of_forall fun _ => le_rfl)⟩

-- Two distinct inputs of the same length, one low-zero and one not, have equal output lengths
-- and equal second images.
example {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ input, (g input).length = length input.length) :
    (collapse g [false, false]).length = (collapse g [true, true]).length ∧
      (collapse g)^[2] [false, false] = (collapse g)^[2] [true, true] :=
  ⟨by rw [length_collapse, length_collapse, hlen, hlen]; rfl, iterate_collapse_eq hlen 0 rfl⟩

end IterateCounterexample

section AmplificationConcrete

open Cslib.Crypto.OneWayEasyHalf
open Cslib.Crypto.OneWayAmplification
open Cslib.Probability.ControlTime
open scoped NNReal

-- Concrete `smallWidthBlockSolver` and `unboundedBlockPreimageInverter` evaluations (`decide`),
-- plus explicit `wrapControlProfile` tail-inverter lifting with `PolynomiallyBounded` closure.
example :
    smallWidthBlockSolver List.reverse 2 2 1 [false, true, false, false] =
        pure [true, false, false, false] ∧
      OneWayReindex.unboundedBlockPreimageInverter (fun _ => 2) (fun _ => List.reverse) 0
        [false, true] = pure [true, false] ∧
      ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∃ B : ControlProfile, PolynomiallyBounded (wrapControlProfile kGlue sGlue c d B).profile ∧
          (∀ n, WithinInversionControl n (wrapControlProfile kGlue sGlue c d B)
            (OneWayEasyHalf.tailInverter (fun _ y => pure y))) := by
  have hid : IsPPT encBits (fun (_ : ℕ) (y : List Bool) => pure y) := by ppt
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hid.on
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    OneWayEasyHalf.exists_withinControlProfile_tailInverter
  refine ⟨congrArg pure (by decide), congrArg pure (by decide),
    kGlue, sGlue, c, d, hc, hd, B, polynomiallyBounded_wrapSteps hB,
    fun n => hmap n B (fun _ y => pure y) (hw (n + 1))⟩

-- Non-vacuous `∀ n ≥ 1` `1 / (n + 1) < 1` amplification bound derived from
-- `exists_controlProfile_familyInversion_parallelCore_le` (`q = 2`, `p n = n + 1`).
example {f : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (A : Inverter) (hA : IsPPT encBits A) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εWeak : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
          WithinInversionControl εWeak →
        ∀ n : ℕ, 1 ≤ n → (εWeak (n + 1) B : ℝ) ≤ 1 - 1 / 2 →
          (Game.succProbability (ProbComp.eval
            (OneWayReindex.familyInversionGame
              (fun k => (2 * 2 * (k + 1)) * (k + 1))
              (parallelCore (fun k => 2 * 2 * (k + 1)) (fun k => k + 1) f) A n)) : ℝ) ≤
            1 / ((n + 1 : ℕ) : ℝ) ∧ 1 / ((n + 1 : ℕ) : ℝ) < 1 := by
  have hq_pt : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by fun_prop
  have hp_pt : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by fun_prop
  obtain ⟨B, hB, hbound⟩ := exists_controlProfile_familyInversion_parallelCore_le
    hf hlen hq_pt (fun _ => by decide) hp_pt (fun n => Nat.succ_pos n) A hA
  refine ⟨B, hB, fun {εWeak} hweak n hn1 hn => ⟨?_, ?_⟩⟩
  · have hadd := hbound hweak n (by simpa using hn)
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      have hleR : (2 * ((n + 1 : ℕ) : ℝ)) ≤ 2 ^ (n + 1) := by
        have hNat : 2 * (n + 1) ≤ 2 ^ (n + 1) := by
          simpa [pow_succ'] using Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := n))
        exact_mod_cast hNat
      simpa [one_div, inv_pow] using one_div_le_one_div_of_le hpos hleR
    calc
      (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame (fun k => (2 * 2 * (k + 1)) * (k + 1))
            (parallelCore (fun k => 2 * 2 * (k + 1)) (fun k => k + 1) f) A n)) : ℝ)
        ≤ (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) := hadd
      _ ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ)) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) := add_le_add hpow_le le_rfl
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by ring
  · have hgt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn1
    exact (div_lt_one (by positivity)).mpr hgt

-- Concrete `WithinInversionControl` (retaining `PolynomiallyBounded B.profile`) refutations via
-- `Game.SuccWithin.not_of_lt` alongside exhaustive `BitString.enumList` break.
example :
    (∀ ε : ℕ → ControlProfile → ℝ≥0,
      (∀ B, PolynomiallyBounded B.profile → ε 1 B < 1) →
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => (idx + 1) * 2)
              (parallelCore (fun idx => idx + 1) (fun _ => 2) List.reverse) adv idx))
          (fun n B adv => PolynomiallyBounded B.profile ∧ WithinInversionControl n B adv) ε) ∧
      (∀ ε : ℕ → ControlProfile → ℝ≥0,
        (∀ B, PolynomiallyBounded B.profile → ε 2 B < ((2 : ℝ≥0)⁻¹) ^ 2) →
        ¬ Game.SuccWithin
            (fun adv idx => ProbComp.eval
              (OneWayReindex.familyInversionGame (fun idx => 2 * (idx + 1))
                (parallelCore (fun _ => 2) (fun idx => idx + 1)
                  (OneWayEasyHalf.easyHalf List.reverse)) adv idx))
            (fun n B adv => PolynomiallyBounded B.profile ∧ WithinInversionControl n B adv) ε) ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => idx + 1)
              (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse) adv idx))
          (fun (_ : ℕ) (_ : Unit) (_ : Inverter) => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsw_ppt := isPPT_smallWidthBlockSolver List.reverse 2 2
  obtain ⟨Bsw, hBswP, hBsw⟩ := exists_withinControlProfile_of_isPPTOn hsw_ppt.on
  have hid_ppt : IsPPT encBits (fun (_ : ℕ) (y : List Bool) => pure y) := by ppt
  obtain ⟨Bid, hBidP, hBid⟩ := exists_withinControlProfile_of_isPPTOn hid_ppt.on
  have hlen_rev : ∀ x : List Bool, x.length = 2 → (List.reverse x).length = 2 :=
    fun _ hx => (List.length_reverse).trans hx
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, ?_⟩
  · refine Game.SuccWithin.not_of_lt 1 Bsw
      (smallWidthBlockSolver List.reverse 2 2) ⟨hBswP, hBsw 1⟩ ?_
    rw [succProbability_familyInversion_parallelCore_constWidth_eq_one 2 2 1 hlen_rev]
    exact hε Bsw hBswP
  · refine Game.SuccWithin.not_of_lt 2 Bid (fun _ y => pure y) ⟨hBidP, hBid 2⟩ ?_
    exact lt_of_lt_of_le (hε Bid hBidP)
      (inv_two_pow_le_succProbability_familyInversion_parallelCore_easyHalf
        (fun _ => 2) (fun idx => idx + 1) List.reverse 2)
  · refine Game.SuccWithin.not_of_lt 0 ()
      (OneWayReindex.unboundedBlockPreimageInverter (fun idx => idx + 1)
        (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse)) trivial ?_
    rw [OneWayReindex.succProbability_familyInversion_unbounded_eq_one]
    exact NNReal.coe_lt_coe.mp (by norm_num)

end AmplificationConcrete

end CslibFrontierTests.OneWay
