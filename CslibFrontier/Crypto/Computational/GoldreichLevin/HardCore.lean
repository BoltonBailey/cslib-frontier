/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordReduction
public import CslibFrontier.Crypto.Computational.HardCore
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot

/-!
# The Goldreich–Levin hard-core predicate

Split a seed into two equal halves and an optional spare bit. Apply the one-way function to
the first half and retain the rest. The inner product of the two halves is a hard-core predicate.
Keeping the spare bit extends the construction to every seed length.

Two output encodings serve different roles:

* `paddedFunction` uses unframed concatenation `f (seed.take half) ++ seed.drop half`. This is
  needed by `OneWayPermutation.pseudorandomGenerator` and `Pseudouniform` clients to preserve
  seed length for one-bit stretch. For every `OneWay` function `f`, `paddedFunction f` has
  `paddedPredicate` as a `HardCore` predicate (`padded_hardCore`) and preserves fixed-length
  one-wayness (`padded_oneWayOn_length`), while arbitrary-length `OneWay` requires length
  preservation (`padded_oneWay_of_length_eq`) because unframed concatenation can otherwise admit
  cross-length preimages.
* `framedPaddedFunction` uses the framed pair `encProd encBits encBits (f (seed.take half),
  seed.drop half)` (i.e., `Cslib.Encoding.delimit (f (seed.take half)) ++ seed.drop half`), which
  uniquely recovers both components and therefore preserves both arbitrary-length `OneWay`
  (`framedPadded_oneWay`) and `HardCore` (`framedPadded_hardCore`) for every `OneWay` function `f`
  without assuming length preservation.

`OneWayPermutation.pseudorandomGenerator` completes the one-bit PRG construction, including
deterministic polynomial time and security against uniform PPT adversaries.

## Main definitions

* `paddedFunction`, `paddedPredicate`: the length-total unframed Goldreich–Levin construction.
* `framedPaddedFunction`: the framed-pair Goldreich–Levin construction preserving arbitrary-length
  `OneWay` for general one-way functions.
* `paddedInverter`, `framedPaddedInverter`, `paddedPredictor`, `framedPaddedPredictor`: explicit
  uniform PPT reductions.
* `generator`: append the hard-core bit to the unframed padded image.

## Main results

* `padded_hardCore`, `padded_oneWayOn_length`, `padded_oneWay_of_length_eq`: hard-core security,
  fixed-length one-wayness, and length-preserving arbitrary-length one-wayness for unframed
  `paddedFunction`.
* `framedPadded_oneWay`, `framedPadded_hardCore`: every `OneWay` function yields a framed padded
  `OneWay` function with `paddedPredicate` as a `HardCore` predicate.
* `OneWayPermutation.pseudorandomGenerator`: a uniform polynomial-time one-bit PRG.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 9.
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, March 2007 draft
  `r4.pdf`][Goldreich2007DraftR4], Theorem 7.7 (PDF p. 12, printed p. 276) and Proposition 8.9
  (PDF p. 66, printed p. 330).

Adapted from Crypto/Computational/GoldreichLevin/HardCore.lean on the cslib `crypto` branch
at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the shared game API and tidy TM calculus.
-/

@[expose] public section

namespace Cslib.Crypto.GoldreichLevin

open Probability BitString Turing.MultiTapeTM

/-- Apply a function to the first half of a word and retain the remaining bits by unframed
concatenation `f (seed.take half) ++ seed.drop half`. This preserves fixed-length `OneWayOn`
(`padded_oneWayOn_length`) and, when `f` is length-preserving, full `OneWay`
(`padded_oneWay_of_length_eq`); for general non-length-preserving `OneWay` functions, use
`framedPaddedFunction` to preserve arbitrary-length `OneWay`. -/
def paddedFunction (f : List Bool → List Bool) (seed : List Bool) : List Bool :=
  let half := seed.length / 2
  f (seed.take half) ++ seed.drop half

/-- Apply a function to the first half of a word and retain the remaining bits in a framed pair
`encProd encBits encBits (f (seed.take half), seed.drop half)`, i.e.,
`Cslib.Encoding.delimit (f (seed.take half)) ++ seed.drop half`. Because `encProd encBits encBits`
is injective on pairs of arbitrary-length bit strings, this preserves both arbitrary-length
`OneWay` (`framedPadded_oneWay`) and `HardCore` (`framedPadded_hardCore`) for every `OneWay`
function `f`. -/
def framedPaddedFunction (f : List Bool → List Bool) (seed : List Bool) : List Bool :=
  let half := seed.length / 2
  encProd encBits encBits (f (seed.take half), seed.drop half)

/-- The inner product of the first two equal halves, ignoring an optional final bit. -/
def paddedPredicate (seed : List Bool) : Bool :=
  let half := seed.length / 2
  listDot (seed.take half) ((seed.drop half).take half)

/-- The padded function uses ordinary slicing and one call to the supplied function. -/
@[fun_prop]
theorem polyTime_paddedFunction {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (paddedFunction f) encBits encBits := by
  realize_ppt [paddedFunction]

/-- The framed padded function slices the seed, applies `f`, and frames the pair. -/
@[fun_prop]
theorem polyTime_framedPaddedFunction {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (framedPaddedFunction f) encBits encBits := by
  unfold framedPaddedFunction
  simp only [encProd_apply, encBits_apply]
  realize_ppt

/-- The hard-core predicate is an efficient dot product of the two halves. -/
@[fun_prop]
theorem polyTime_paddedPredicate :
    ComputableInPolyTime paddedPredicate encBits encBool := by
  realize_ppt [paddedPredicate]

/-- On two equal chunks and at most one spare bit, only the first chunk is transformed. -/
theorem paddedFunction_chunks (f : List Bool → List Bool) {n : ℕ} (x r : BitString n)
    (extra : List Bool) (hextra : extra.length ≤ 1) :
    paddedFunction f (List.ofFn x ++ List.ofFn r ++ extra) =
      f (List.ofFn x) ++ List.ofFn r ++ extra := by
  simp [paddedFunction, show (n + (n + extra.length)) / 2 = n by lia, List.append_assoc]

/-- On two equal chunks and at most one spare bit, `framedPaddedFunction` frames `f x` ahead of
`r ++ extra`. -/
theorem framedPaddedFunction_chunks (f : List Bool → List Bool) {n : ℕ} (x r : BitString n)
    (extra : List Bool) (hextra : extra.length ≤ 1) :
    framedPaddedFunction f (List.ofFn x ++ List.ofFn r ++ extra) =
      encProd encBits encBits (f (List.ofFn x), List.ofFn r ++ extra) := by
  simp [framedPaddedFunction, show (n + (n + extra.length)) / 2 = n by lia, List.append_assoc]

/-- The spare bit is retained by the function but does not enter the parity. -/
theorem paddedPredicate_chunks {n : ℕ} (x r : BitString n)
    (extra : List Bool) (hextra : extra.length ≤ 1) :
    paddedPredicate (List.ofFn x ++ List.ofFn r ++ extra) = x ⬝ᵥ r := by
  simp [paddedPredicate, show (n + (n + extra.length)) / 2 = n by lia, List.append_assoc]

/-- A length-preserving function leaves the complete padded seed length unchanged. -/
theorem paddedFunction_length {f : List Bool → List Bool}
    (hlen : ∀ word, (f word).length = word.length) (seed : List Bool) :
    (paddedFunction f seed).length = seed.length := by
  simp only [paddedFunction, List.length_append, hlen, List.length_take, List.length_drop]
  lia

/-- Permuting the first half preserves uniform seeds of every length. -/
theorem paddedFunction_uniform {f : List Bool → List Bool}
    (hf : ∀ n, (uniformList n).map f = uniformList n) (n : ℕ) :
    (uniformList n).map (paddedFunction f) = uniformList n := by
  have hsplit : uniformList n = (uniformList (n / 2)).bind
      (fun left => (uniformList (n - n / 2)).map (left ++ ·)) :=
    congrArg uniformList (by lia : n = n / 2 + (n - n / 2)) ▸ uniformList_add (n / 2) (n - n / 2)
  rw [hsplit, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  trans ((uniformList (n / 2)).map f).bind
    (fun left => (uniformList (n - n / 2)).map (left ++ ·))
  · rw [PMF.bind_map]
    apply PMF.bind_congr_on_support
    intro left hleft
    simp only [PMF.map, Function.comp_def]
    apply PMF.bind_congr_on_support
    intro right hright
    have hl := length_of_mem_support_uniformList hleft
    have hr := length_of_mem_support_uniformList hright
    have hlen : (left ++ right).length = n := by
      simp only [List.length_append, hl, hr]
      lia
    exact congrArg PMF.pure (by simp [paddedFunction, hlen, ← hl])
  · rw [hf]

/-- Translate a predictor for a padded seed to a parity predictor, sampling its spare bits. -/
noncomputable def paddedPredictor (adversary : Distinguisher) (spare : ℕ) : Distinguisher :=
  fun n input => do
    let extra ← BitString.sampleList spare
    adversary (2 * n + spare) (input ++ extra)

/-- Parameter rescaling, sampling, and captured adversary calls have a uniform PPT certificate. -/
@[program_certificate]
theorem isPPT_paddedPredictor {adversary : Distinguisher}
    (hPPT : IsPPT encBool adversary) (spare : ℕ) :
    IsPPT encBool (paddedPredictor adversary spare) := by
  realize_ppt [paddedPredictor]

/-- The padded prediction experiment is the parity experiment, for either possible spare length. -/
theorem eval_paddedPrediction (f : List Bool → List Bool) (adversary : Distinguisher)
    (n spare : ℕ) (hspare : spare ≤ 1) :
    ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate adversary (2 * n + spare)) =
      ProbComp.eval (parityPredictionGame f (paddedPredictor adversary spare) n) := by
  simp only [predictionGame, predictionExperiment, parityPredictionGame, paddedPredictor,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, two_mul]
  rw [uniformList_add (n + n) spare, uniformList_add n n]
  simp only [pmf_norm, uniformList]
  congr 1 with x : 1
  congr 1 with r : 1
  congr 1 with extra : 1
  rw [paddedFunction_chunks f x r (List.ofFn extra) (by simpa using hspare),
    paddedPredicate_chunks x r (List.ofFn extra) (by simpa using hspare), listDot_ofFn]

/-- Goldreich–Levin supplies an efficient hard-core predicate for the unframed padded function.
Two fixed PPT reductions handle even and odd seed lengths; no length-dependent adversary is
chosen. Note that `HardCore` does not bundle `OneWay`: see `padded_oneWayOn_length`,
`padded_oneWay_of_length_eq`, and `framedPadded_oneWay`. -/
theorem padded_hardCore {f : List Bool → List Bool} (hf : OneWay f) :
    HardCore (paddedFunction f) paddedPredicate := by
  apply HardCore.of_unpredictable polyTime_paddedPredicate
  intro adversary hPPT
  refine negligible_of_le (((negligible_parityPrediction hf _
    (isPPT_paddedPredictor hPPT 0)).add (negligible_parityPrediction hf _
    (isPPT_paddedPredictor hPPT 1))).div_const two_pos) fun n => ?_
  have hgame := eval_paddedPrediction f adversary (n / 2) (n % 2) (by lia)
  rw [show 2 * (n / 2) + n % 2 = n by lia] at hgame
  simp only [hgame]
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rw [heven]
    exact le_add_of_nonneg_right zero_le
  · rw [hodd]
    exact le_add_of_nonneg_left zero_le

/-- Reduce fixed-length inversion of `paddedFunction f` to inverting `f`: sample the retained bits
(including any spare bit), run `adversary` on `image ++ rest`, and return the first `k` bits. -/
noncomputable def paddedInverter (adversary : Inverter) (spare : ℕ) : Inverter :=
  fun k image => do
    let rest ← BitString.sampleList (k + spare)
    let cand ← adversary (2 * k + spare) (image ++ rest)
    return cand.take k

/-- Sampling the retained suffix and taking the first `k` bits preserves uniform strict PPT. -/
@[program_certificate]
theorem isPPT_paddedInverter {adversary : Inverter} (hPPT : IsPPT encBits adversary) (spare : ℕ) :
    IsPPT encBits (paddedInverter adversary spare) := by
  realize_ppt [paddedInverter]

/-- Fixed-length inversion of `paddedFunction f` at seed length `2 * k + spare` (`spare ≤ 1`)
succeeds no more often than `paddedInverter adversary spare` inverts `f` at length `k`. -/
theorem succProbability_paddedInversionOn_le (f : List Bool → List Bool) (adversary : Inverter)
    (k spare : ℕ) (hspare : spare ≤ 1) :
    Game.succProbability (ProbComp.eval (inversionGameOn (paddedFunction f)
        (fun m w => decide (w.length = m)) adversary (2 * k + spare))) ≤
      Game.succProbability
        (ProbComp.eval (inversionGame f (paddedInverter adversary spare) k)) := by
  simp only [inversionGameOn, inversionGame, inversionExperiment, paddedInverter,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [show 2 * k + spare = k + (k + spare) by lia, uniformList_add k (k + spare)]
  simp only [PMF.bind_bind]
  refine Game.succProbability_bind_mono_on_support _ fun x hx => ?_
  have hxl := length_of_mem_support_uniformList hx
  simp only [PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_mono_on_support _ fun rest hrest => ?_
  have hrl := length_of_mem_support_uniformList hrest
  have hpad : paddedFunction f (x ++ rest) = f x ++ rest := by
    simp only [paddedFunction, List.length_append, hxl, hrl,
      show (k + (k + spare)) / 2 = k by lia, List.take_left' hxl, List.drop_left' hxl]
  rw [hpad]
  refine Game.succProbability_bind_mono_on_support _ fun cand _ => ?_
  cases hwin : (decide (cand.length = k + (k + spare)) &&
      (paddedFunction f cand == f x ++ rest))
  · simp [Game.succProbability]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwin
    obtain ⟨hclen, hceq⟩ := hwin
    have hhalf : cand.length / 2 = k := by lia
    simp only [paddedFunction, hhalf] at hceq
    have hdrop : (cand.drop k).length = rest.length := by
      simp only [List.length_drop, hclen, hrl]
      lia
    have hfx : f (cand.take k) = f x := (List.append_inj' hceq hdrop).1
    simp [hfx]

/-- For every one-way function `f`, the unframed `paddedFunction f` is one-way against inverters
restricted to returning a preimage of the challenge seed length. -/
theorem padded_oneWayOn_length {f : List Bool → List Bool} (hf : OneWay f) :
    OneWayOn (paddedFunction f) (fun n w => decide (w.length = n)) := by
  refine OneWayOn.of_negligible (polyTime_paddedFunction hf.polyTime) fun adversary hPPT => ?_
  refine negligible_of_le (((hf.inversion_negligible _
    (isPPT_paddedInverter hPPT 0)).add (hf.inversion_negligible _
    (isPPT_paddedInverter hPPT 1))).div_const two_pos) fun n => ?_
  have hle := succProbability_paddedInversionOn_le f adversary (n / 2) (n % 2) (by lia)
  rw [show 2 * (n / 2) + n % 2 = n by lia] at hle
  refine hle.trans ?_
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rw [heven]
    exact le_add_of_nonneg_right zero_le
  · rw [hodd]
    exact le_add_of_nonneg_left zero_le

/-- For a length-preserving one-way function `f`, every preimage of `paddedFunction f seed` has
the same length as `seed`, so `paddedFunction f` satisfies full arbitrary-length `OneWay`. -/
theorem padded_oneWay_of_length_eq {f : List Bool → List Bool} (hf : OneWay f)
    (hlen : ∀ word, (f word).length = word.length) :
    OneWay (paddedFunction f) := by
  refine oneWayOn_true_iff.mp <| OneWayOn.of_negligible (polyTime_paddedFunction hf.polyTime)
    fun adversary hPPT =>
      negligible_of_le ((padded_oneWayOn_length hf).negligible adversary hPPT) fun _ =>
        succProbability_inversionGameOn_le_of_imp (fun x x' hx _ hfx => ?_) adversary
  rw [decide_eq_true_eq, ← paddedFunction_length hlen x', hfx, paddedFunction_length hlen x, hx]

/-- Reduce arbitrary-length inversion of `framedPaddedFunction f` to inverting `f`: sample the
retained bits, frame `(image, rest)` via `encProd encBits encBits`, run `adversary`, and extract
the first half of its candidate. -/
noncomputable def framedPaddedInverter (adversary : Inverter) (spare : ℕ) : Inverter :=
  fun k image => do
    let rest ← BitString.sampleList (k + spare)
    let cand ← adversary (2 * k + spare) (encProd encBits encBits (image, rest))
    return cand.take (cand.length / 2)

/-- Sampling the retained suffix, framing the pair, and slicing the candidate's first half
preserves uniform strict PPT. -/
@[program_certificate]
theorem isPPT_framedPaddedInverter {adversary : Inverter} (hPPT : IsPPT encBits adversary)
    (spare : ℕ) :
    IsPPT encBits (framedPaddedInverter adversary spare) := by
  unfold framedPaddedInverter
  simp only [encProd_apply, encBits_apply]
  realize_ppt

/-- Arbitrary-length inversion of `framedPaddedFunction f` at seed length `2 * k + spare`
(`spare ≤ 1`) succeeds no more often than `framedPaddedInverter adversary spare` inverts `f` at
length `k`. -/
theorem succProbability_framedPaddedInversion_le (f : List Bool → List Bool)
    (adversary : Inverter) (k spare : ℕ) (hspare : spare ≤ 1) :
    Game.succProbability (ProbComp.eval
        (inversionGame (framedPaddedFunction f) adversary (2 * k + spare))) ≤
      Game.succProbability (ProbComp.eval
        (inversionGame f (framedPaddedInverter adversary spare) k)) := by
  simp only [inversionGame, inversionExperiment, framedPaddedInverter,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [show 2 * k + spare = k + (k + spare) by lia, uniformList_add k (k + spare)]
  simp only [PMF.bind_bind]
  refine Game.succProbability_bind_mono_on_support _ fun x hx => ?_
  have hxl := length_of_mem_support_uniformList hx
  simp only [PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_mono_on_support _ fun rest hrest => ?_
  have hrl := length_of_mem_support_uniformList hrest
  have hpad : framedPaddedFunction f (x ++ rest) = encProd encBits encBits (f x, rest) := by
    simp only [framedPaddedFunction, List.length_append, hxl, hrl,
      show (k + (k + spare)) / 2 = k by lia, List.take_left' hxl, List.drop_left' hxl]
  rw [hpad]
  refine Game.succProbability_bind_mono_on_support _ fun cand _ => ?_
  cases hwin : (framedPaddedFunction f cand == encProd encBits encBits (f x, rest))
  · simp [Game.succProbability]
  · simp only [beq_iff_eq, framedPaddedFunction] at hwin
    have hfx : f (cand.take (cand.length / 2)) = f x :=
      congrArg Prod.fst ((encProd encBits encBits).injective hwin)
    simp [hfx]

/-- Every one-way function `f` yields a framed padded function `framedPaddedFunction f` that
satisfies full arbitrary-length `OneWay`, without requiring length preservation. -/
theorem framedPadded_oneWay {f : List Bool → List Bool} (hf : OneWay f) :
    OneWay (framedPaddedFunction f) := by
  refine OneWay.of_inversion_negligible (polyTime_framedPaddedFunction hf.polyTime)
    fun adversary hPPT => ?_
  refine negligible_of_le (((hf.inversion_negligible _
    (isPPT_framedPaddedInverter hPPT 0)).add (hf.inversion_negligible _
    (isPPT_framedPaddedInverter hPPT 1))).div_const two_pos) fun n => ?_
  have hle := succProbability_framedPaddedInversion_le f adversary (n / 2) (n % 2) (by lia)
  rw [show 2 * (n / 2) + n % 2 = n by lia] at hle
  refine hle.trans ?_
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rw [heven]
    exact le_add_of_nonneg_right zero_le
  · rw [hodd]
    exact le_add_of_nonneg_left zero_le

/-- Translate a predictor for `framedPaddedFunction f` to a parity predictor by splitting the
unframed challenge `f x ++ r` at `input.length - n`, framing the image ahead of `r ++ extra`,
and sampling the spare bits. -/
noncomputable def framedPaddedPredictor (adversary : Distinguisher) (spare : ℕ) :
    Distinguisher :=
  fun n input => do
    let extra ← BitString.sampleList spare
    let split := input.length - n
    adversary (2 * n + spare)
      (encProd encBits encBits (input.take split, input.drop split ++ extra))

/-- Splitting the unframed parity challenge, framing the pair, and sampling spare bits preserves
uniform strict PPT. -/
@[program_certificate]
theorem isPPT_framedPaddedPredictor {adversary : Distinguisher}
    (hPPT : IsPPT encBool adversary) (spare : ℕ) :
    IsPPT encBool (framedPaddedPredictor adversary spare) := by
  unfold framedPaddedPredictor
  simp only [encProd_apply, encBits_apply]
  realize_ppt

/-- The framed padded prediction experiment equals the parity experiment for either possible spare
length. -/
theorem eval_framedPaddedPrediction (f : List Bool → List Bool) (adversary : Distinguisher)
    (n spare : ℕ) (hspare : spare ≤ 1) :
    ProbComp.eval
        (predictionGame (framedPaddedFunction f) paddedPredicate adversary (2 * n + spare)) =
      ProbComp.eval (parityPredictionGame f (framedPaddedPredictor adversary spare) n) := by
  simp only [predictionGame, predictionExperiment, parityPredictionGame, framedPaddedPredictor,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, two_mul]
  rw [uniformList_add (n + n) spare, uniformList_add n n]
  simp only [pmf_norm, uniformList]
  congr 1 with x : 1
  congr 1 with r : 1
  congr 1 with extra : 1
  rw [framedPaddedFunction_chunks f x r (List.ofFn extra) (by simpa using hspare),
    paddedPredicate_chunks x r (List.ofFn extra) (by simpa using hspare), listDot_ofFn]
  have hsplit : (f (List.ofFn x) ++ List.ofFn r).length - n = (f (List.ofFn x)).length := by
    simp
  simp only [hsplit, List.take_left, List.drop_left]

/-- Goldreich–Levin supplies an efficient hard-core predicate for the framed padded function of
any one-way function `f`, pairing with `framedPadded_oneWay` to produce a `OneWay` function and
its `HardCore` predicate without assuming length preservation. -/
theorem framedPadded_hardCore {f : List Bool → List Bool} (hf : OneWay f) :
    HardCore (framedPaddedFunction f) paddedPredicate := by
  apply HardCore.of_unpredictable polyTime_paddedPredicate
  intro adversary hPPT
  refine negligible_of_le (((negligible_parityPrediction hf _
    (isPPT_framedPaddedPredictor hPPT 0)).add (negligible_parityPrediction hf _
    (isPPT_framedPaddedPredictor hPPT 1))).div_const two_pos) fun n => ?_
  have hgame := eval_framedPaddedPrediction f adversary (n / 2) (n % 2) (by lia)
  rw [show 2 * (n / 2) + n % 2 = n by lia] at hgame
  simp only [hgame]
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rw [heven]
    exact le_add_of_nonneg_right zero_le
  · rw [hodd]
    exact le_add_of_nonneg_left zero_le

/-- The one-bit generator: permute the first half, retain the rest, and append the parity. -/
def generator (f : List Bool → List Bool) (seed : List Bool) : List Bool :=
  paddedFunction f seed ++ [paddedPredicate seed]

end Cslib.Crypto.GoldreichLevin

namespace Cslib.Crypto

open GoldreichLevin

/-- One-way permutations imply uniform polynomial-time pseudorandom generators with one-bit
stretch. Goldreich–Levin supplies the hard-core predicate; uniformity supplies the ideal hybrid.
This is [Goldreich2007DraftR4], Proposition 8.9 (printed p. 330), applied to the padded function,
a length-preserving permutation, with the hard-core predicate of Theorem 7.7 (printed p. 276). -/
theorem OneWayPermutation.pseudorandomGenerator {f : List Bool → List Bool}
    (hf : OneWayPermutation f) :
    PseudorandomGenerator (generator f) (fun n => n + 1) :=
  (padded_hardCore hf.oneWay).pseudorandomGenerator
    (polyTime_paddedFunction hf.oneWay.polyTime) (paddedFunction_length hf.length_eq)
    (paddedFunction_uniform hf.uniformList_map)

end Cslib.Crypto
