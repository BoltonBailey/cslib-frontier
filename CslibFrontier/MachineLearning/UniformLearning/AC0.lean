/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.MachineLearning.UniformLearning.LowDegree
import CslibFrontier.Computability.Circuit.Boolean.LMN
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sample-complexity step toward learning constant-depth circuits from random examples

This module formalizes the sample-complexity (statistical uniform-learning) step on the
noncomputable `UniformLearning.lowDegreeLearner`, with degree exponent `d + 1` inherited from the
library's fixed-size switching-lemma Fourier bound
(`Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le`), toward
[LinialMansourNisan1993] and [O'Donnell, Section 4.5, Theorem 4.31][ODonnell2014]; both
quasipolynomial machine running-time certification and the sharper source degree exponents
(`O(log (g / ε)) ^ d` in [LinialMansourNisan1993] and `O(log (g / ε)) ^ (d - 1) · log (1 / ε)` in
[O'Donnell, Theorem 4.31][ODonnell2014]) stay open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131).

By `Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le`, a function in
`UniformLearning.circuitClass n d g` (computed by a circuit of negations and unbounded fan-in
conjunctions and disjunctions with `Circuit.depth ≤ d` and `Circuit.size ≤ g`) has Fourier weight
at most `2 g / 2 ^ s` above degree `t` whenever `s ≥ 2` and `t + 1 ≥ 2 max 8 (2 s) (16 s + 1) ^ d`.
Taking `2 ^ s ≥ 4 g / ε` bounds that weight by `ε / 2`, so `UniformLearning.lowDegreeLearner_learns`
gives the sample bound `UniformLearning.lowDegreeLearner_learns_circuitClass`. Setting
`s = max 2 ⌈log₂ ⌈4 g / ε⌉⌉` yields the closed-form degree `t = UniformLearning.lmnDegree d g ε`
(`O(log (g / ε)) ^ (d + 1)` for fixed `d`) in `UniformLearning.lowDegreeLearner_learns_lmnDegree`,
with `m ≥ (4 N / ε) log (2 N / δ)` uniform random examples for `N ≤ (n + 1) ^ t` the number of sets
of at most `t` coordinates (`BitString.card_filter_card_le_le_pow`).

**Scope and deviations** (tracked on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)).
`Circuit.depth` counts every gate on a path, negations included, and the upstream Fourier bound
`Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes` applies `d` fixed-size restriction
stages each keeping a `1 / (16 s + 1)` fraction of free bits together with a hypergeometric
sampling factor of `s`, producing exponent `d + 1` rather than `d` [LinialMansourNisan1993] or
`d - 1` with `δ`-random restrictions [O'Donnell, Section 4.5][ODonnell2014]. In addition,
`lowDegreeLearner` is a `noncomputable` real-valued learner and only the number of examples, the
error and the confidence are certified here, not machine running time.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.circuitClass`: Boolean functions computed by unbounded
  fan-in AND/OR/NOT circuits of all-gate depth at most `d` and size at most `g`.
* `Cslib.MachineLearning.UniformLearning.lmnDegree`: closed-form degree bound with exponent `d + 1`
  for the sample-complexity step on `circuitClass n d g` (sharper exponents open on
  [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)).

## Main results

* `Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns_circuitClass`,
  `Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns_lmnDegree`: sample-complexity
  steps on `lowDegreeLearner` with degree exponent `d + 1` toward [LinialMansourNisan1993] and
  [O'Donnell, Theorem 4.31][ODonnell2014] (running time and sharper exponents open on
  [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)).

## References

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

@[expose] public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Circuits Circuits.Boolean

variable {n : ℕ}

/-- The functions of `n` bits computed by circuits of negations and unbounded fan-in conjunctions
and disjunctions of all-gate depth (`Circuit.depth`, counting negations) at most `d` with at most
`g` gates. -/
def circuitClass (n d g : ℕ) : ConceptClass (BitString n) Bool :=
  {f | ∃ C : Circuit Unbounded.signature n 1,
    C.Computes Unbounded.interpretation (single f) ∧ C.depth ≤ d ∧ C.size ≤ g}

/-- Sample-complexity (statistical uniform-learning) step on the noncomputable `lowDegreeLearner`,
with degree exponent `d + 1` inherited from the library's switching-lemma Fourier bound
`Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le`, toward
[LinialMansourNisan1993] and [O'Donnell, Theorem 4.31][ODonnell2014]; quasipolynomial machine
running-time certification and the sharper source degree exponents (`O(log (g / ε)) ^ d` in
[LinialMansourNisan1993] and `O(log (g / ε)) ^ (d - 1) · log (1 / ε)` in
[O'Donnell, Theorem 4.31][ODonnell2014]) are not proved here and stay open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). Let `s ≥ 2` with
`4 g ≤ ε 2 ^ s`, let `t + 1 ≥ 2 max 8 (2 s) (16 s + 1) ^ d`, and let `N` be the number of sets of
at most `t` of the `n` coordinates. From `m ≥ (4 N / ε) log (2 N / δ)` uniform random examples,
`lowDegreeLearner` of degree `t` learns `circuitClass n d g` (where `C.depth ≤ d` counts negations)
with error `ε` and confidence `1 - δ`; only the number of examples, the error and the confidence
are certified. -/
theorem lowDegreeLearner_learns_circuitClass {d g s t m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 2 ≤ s) (hsg : 4 * (g : ℝ) ≤ ε * 2 ^ s)
    (ht : 2 * max 8 (2 * s) * (16 * s + 1) ^ d ≤ t + 1)
    (hm : 4 * #{S : Finset (Fin n) | #S ≤ t} / ε *
      Real.log (2 * #{S : Finset (Fin n) | #S ≤ t} / δ) ≤ m) :
    Learns (lowDegreeLearner (Fin n) t m) (circuitClass n d g) ε δ := by
  refine lowDegreeLearner_learns hε hδ hm fun f ⟨C, hC, hd, hg⟩ =>
    (Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le hC hs hd ht).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [(mod_cast hg : (C.size : ℝ) ≤ g)]

/-- Explicit degree `2 max 8 (2 s) (16 s + 1) ^ d - 1` (with `s = max 2 ⌈log₂ ⌈4 g / ε⌉⌉`) for the
sample-complexity step on `circuitClass n d g`, inherited from
`Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le`; for fixed `d` this has
exponent `d + 1` (`O(log (g / ε)) ^ (d + 1)`), weaker than `O(log (g / ε)) ^ d` in
[LinialMansourNisan1993] and `O(log (g / ε)) ^ (d - 1) · log (1 / ε)` in
[O'Donnell, Section 4.5][ODonnell2014] (tracked on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)). -/
noncomputable def lmnDegree (d g : ℕ) (ε : ℝ) : ℕ :=
  let s := max 2 (Nat.clog 2 ⌈4 * g / ε⌉₊)
  2 * max 8 (2 * s) * (16 * s + 1) ^ d - 1

/-- Closed-form-degree sample-complexity (statistical uniform-learning) step on the noncomputable
`lowDegreeLearner` at `t = lmnDegree d g ε` (with degree exponent `d + 1` inherited from
`Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le`) toward
[LinialMansourNisan1993] and [O'Donnell, Theorem 4.31][ODonnell2014]; quasipolynomial machine
running-time certification and the sharper source degree exponents stay open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). From
`m ≥ (4 N / ε) log (2 N / δ)` uniform random examples, where `N ≤ (n + 1) ^ t` is the number of
sets of at most `t` of the `n` coordinates, `lowDegreeLearner` learns `circuitClass n d g` (with
negations counted in `d`) with error `ε` and confidence `1 - δ`; only the number of examples, the
error and the confidence are certified. -/
theorem lowDegreeLearner_learns_lmnDegree {d g m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 4 * #{S : Finset (Fin n) | #S ≤ lmnDegree d g ε} / ε *
      Real.log (2 * #{S : Finset (Fin n) | #S ≤ lmnDegree d g ε} / δ) ≤ m) :
    Learns (lowDegreeLearner (Fin n) (lmnDegree d g ε) m) (circuitClass n d g) ε δ := by
  set s := max 2 (Nat.clog 2 ⌈4 * g / ε⌉₊)
  have hsg : 4 * (g : ℝ) ≤ ε * 2 ^ s := by
    have h₁ : 4 * (g : ℝ) / ε ≤ 2 ^ s :=
      calc 4 * (g : ℝ) / ε ≤ ⌈4 * g / ε⌉₊ := Nat.le_ceil _
        _ ≤ ((2 ^ Nat.clog 2 ⌈4 * g / ε⌉₊ : ℕ) : ℝ) :=
            Nat.cast_le.2 (Nat.le_pow_clog (by norm_num) _)
        _ ≤ 2 ^ s := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [div_le_iff₀ hε] at h₁
    linarith
  have ht : 2 * max 8 (2 * s) * (16 * s + 1) ^ d ≤ lmnDegree d g ε + 1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))).ge
  exact lowDegreeLearner_learns_circuitClass hε hδ (le_max_left _ _) hsg ht hm

end Cslib.MachineLearning.UniformLearning
