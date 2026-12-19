/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt.KorseltAndFrobenius
public import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt.PrimalityAndPepin
public import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt.WolstenholmeAndMorley
public import CslibFrontier.Foundations.NumberTheory.ZsigmondyWolstenholmeAndPepinKorselt.Zsigmondy

/-!
# Lifting the Exponent, Zsigmondy–Bang, Wolstenholme–Morley, Pépin, and Korselt

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`), zero-`noncomputable` public API formalization of three classical
pillars of elementary number theory, organized into four cohesive sub-modules:

* `ZsigmondyWolstenholmeAndPepinKorselt.Zsigmondy`: finite `padicValInt` Lifting-the-Exponent
  (LTE) corollaries, complete subtractive and additive Zsigmondy–Bang primitive prime divisor
  `iff`s via a pure-`ℕ` squarefree Möbius cyclotomic engine, and infinitude of primes
  `p ≡ 1 [MOD n]`.
* `ZsigmondyWolstenholmeAndPepinKorselt.WolstenholmeAndMorley`: Wolstenholme harmonic and
  binomial congruences, Babbage (`mod p²`), uniform Ljunggren and Glaisher (`mod p³`), and
  Morley's `mod p³` central binomial congruence.
* `ZsigmondyWolstenholmeAndPepinKorselt.PrimalityAndPepin`: Pocklington–Lehmer, Proth, Pépin's
  exact Fermat primality `iff` (via `QuadraticAlgebra (ZMod p) (-1) (-1)`), `F_1..F_4` prime, and
  `641 ∣ F_5`.
* `ZsigmondyWolstenholmeAndPepinKorselt.KorseltAndFrobenius`: Korselt's Carmichael `iff`, oddness
  and `≥ 3` prime factors, `561, 1105, 1729` with strict minimality of `561`, and Sylvester's
  mirror duality, exact gap count, and computable bounded-search decidability over
  `AddSubmonoid.closure ({a, b} : Set ℕ)`.

## Main definitions

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.IsPrimitivePrimeDivisor`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.IsAddPrimitivePrimeDivisor`: primitive prime
  divisors of `a ^ n - b ^ n` and `a ^ n + b ^ n`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.fermatNum`: the `m`-th Fermat number
  `2 ^ (2 ^ m) + 1`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.IsCarmichael`: composite Fermat pseudoprimes.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.instDecidableMemClosurePair`: scoped computable
  decidability of membership in `AddSubmonoid.closure ({a, b} : Set ℕ)`.

## Main results

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_odd_prime_sub`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_odd_prime_add`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_two_odd`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_two_even`: Lifting-the-Exponent corollaries.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.zsigmondy_sub_iff`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.zsigmondy_add_iff`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one`: Zsigmondy–Bang
  `iff`s and primes `p ≡ 1 [MOD n]`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.wolstenholme_harmonic_numerator`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.ljunggren_choose_mod_prime_cube`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.glaisher_choose_pred_mod_prime_cube`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.babbage_and_wolstenholme_binomial`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.morley_congruence`: Wolstenholme, Babbage,
  Ljunggren, Glaisher, and Morley congruences.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.pocklington_primality`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.proth_primality`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.pepin_fermat_prime_iff`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.fermatNum_small_and_euler_five`: Pocklington,
  Proth, and Pépin primality results.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.korselt_carmichael_iff`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.carmichael_structure_and_witnesses`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.sylvester_frobenius_coin_theorem`: Korselt,
  Carmichael witnesses/minimality, and Sylvester–Frobenius mirror duality and gap count.

## Implementation notes

This file is a thin umbrella re-export module preserving all original public declarations under
`Cslib.NumberTheory.ZsigmondyAndWolstenholme` while allowing downstream modules to import
individual sub-modules with minimal transitive dependencies. Keeping `fermatNum`, `IsCarmichael`,
and `exists_prime_ge_and_modEq_one` self-contained preserves the pure-`ℕ`/`ℤ` dependency cone
free of `Real` and `Complex`.
-/

public section

assert_not_exists Real
assert_not_exists Complex
