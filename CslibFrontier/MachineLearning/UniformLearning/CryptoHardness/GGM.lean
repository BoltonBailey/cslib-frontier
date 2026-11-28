/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GGM.Circuit
public import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.Circuit
import Cslib.Crypto.Primitives.PRG.Basic

/-!
# Nonuniform subexponential-generator steps toward cryptographic hardness of learning

This module formalizes nonuniform subexponential-circuit corollaries and intermediate steps after
[RazborovRudich1997, Section 4], [Valiant1984], and [GGM1986] (locators for [Valiant1984] and
[GGM1986] unverified). It is **not** the cited uniform polynomial-time / polynomially-secure-PRG
unlearnability theorem of [Valiant1984] and [GGM1986], which remains open on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927).

The GGM functions built from a length-doubling generator `G` with seeds of `k` bits have circuits
of size `n (C + 4 k) + 2`, where `C` is the circuit complexity of `G`
(`Cslib.Crypto.GGM.complexity_booleanFamily_le`), and are pseudorandom against truth-table circuits
when `G` is (`Cslib.Crypto.GGM.secure_truthTableGenerator_booleanFamily`). A learner for the
functions of that circuit size yields a single-point truth-table distinguisher
(`UniformLearning.QueryLearner.Learns.le_of_secure`), giving three nonuniform circuit-model steps:

* **Concrete form** (`UniformLearning.QueryLearner.Learns.le_of_secure_generator`). If no test
  with `t + 2 ^ n (n C + 1)` gates distinguishes `G` from uniform with advantage more than `η`,
  then a learner with circuit tests of size `t` with `q` queries
  (`UniformLearning.QueryLearner.HasCircuitTests`) that learns the functions on `n` bits of
  circuit size at most `n (C + 4 k) + 2`, with error `ε ≤ 1` and confidence `1 - δ`, satisfies
  `(1 - δ) (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + (2 ^ n - 1) η`.
* **Asymptotic form** (`UniformLearning.eventually_le_of_isSubexponentiallySecure`). For a family
  of generators of polynomial circuit complexity that is subexponentially secure
  (`Cslib.Crypto.PRG.IsSubexponentiallySecure`), there is a polynomial `s` such that for every
  `c`, for all large `n`, every learner with circuit tests of size at most `2 ^ (c n)` for the
  functions on `n` bits of circuit size at most `s n` satisfies
  `(1 - δ) (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + 2 ^ (-c n)`.
* **Unlearnability step above `3 / 4`**
  (`UniformLearning.exists_eventually_not_learns_of_isSubexponentiallySecure`). With the same `s`,
  for every `c` and all `ε ≤ 1`, `δ ≥ 0` with `(1 - δ) (1 - ε) > 3 / 4`, for all large `n` no
  learner with at most `2 ^ (n - 1)` adaptive queries and circuits of at most `2 ^ (c n)` gates in
  all (`UniformLearning.QueryLearner.HasAdaptiveCircuit`) learns the functions of circuit size at
  most `s n` with error `ε` and confidence `1 - δ`; for example `ε = δ = 1 / 10`. Non-adaptive
  learners with circuits are the special case of constant queries
  (`UniformLearning.QueryLearner.HasCircuit.hasAdaptiveCircuit`).

Gaps relative to [Valiant1984] and [GGM1986], tracked on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927):
* **Subexponential assumption.** The asymptotic corollaries assume `PRG.IsSubexponentiallySecure`
  (nonuniform `2 ^ (k ^ (1 / d))` circuit security from [RazborovRudich1997, Section 4]), which is
  strictly stronger than polynomial PRG security, because the proof routes through whole-truth-table
  GGM security (`GGM.secure_truthTableGenerator_booleanFamily`).
* **Single-point testing gap.** Because
  `CslibFrontier.MachineLearning.UniformLearning.CryptoHardness` compares the hypothesis at a
  single point `z`, the bound `(1 - δ) (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + 2 ^ (-c n)` is vacuous
  for weak learners with `ε = 1 / 2 - γ` and `δ ≥ 2 γ` (and fixed-parameter regimes such as
  `ε = δ = 1 / 3`), and the unlearnability step restricts to `(1 - δ) (1 - ε) > 3 / 4`.
* **Nonuniform circuit model.** The learners are nonuniform per-seed De Morgan circuits
  (`HasAdaptiveCircuit` / `HasCircuitTests`) with fixed-seed/fixed-point nonuniform tests, as in
  `Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural_of_generator`; uniform oracle-PPT running
  time is not modelled.

## Main results

* `Cslib.MachineLearning.UniformLearning.QueryLearner.Learns.le_of_secure_generator`: concrete
  nonuniform circuit-test accuracy bound from a secure length-doubling generator.
* `Cslib.MachineLearning.UniformLearning.eventually_le_of_isSubexponentiallySecure`: asymptotic
  nonuniform circuit-test accuracy bound from a subexponentially secure generator family.
* `Cslib.MachineLearning.UniformLearning.exists_eventually_not_learns_of_isSubexponentiallySecure`:
  nonuniform circuit-learner unlearnability step above accuracy `3 / 4` from a subexponentially
  secure generator family, after [RazborovRudich1997, Section 4], [Valiant1984], and [GGM1986].

## References

* [L. G. Valiant, *A theory of the learnable*][Valiant1984]
* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
-/

public section

universe u

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.PRG Filter PACLearning
open scoped NNReal

/-- A concrete nonuniform circuit-test step after [RazborovRudich1997, Section 4], [Valiant1984],
and [GGM1986] (locators for [Valiant1984] and [GGM1986] unverified), not the cited uniform
polynomial-time theorem. Let `G` be a length-doubling generator with seeds of `k ≥ 1` bits and
circuit complexity `C`, such that no test with `t + 2 ^ n (n C + 1)` gates distinguishes its output
from uniform with advantage more than `η`. Let `A` have circuit tests of size `t` with `q` queries,
and learn, with error `ε ≤ 1` and confidence `1 - δ`, a class containing every function on `n` bits
of circuit size at most `n (C + 4 k) + 2`. Then
`(1 - δ) (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + (2 ^ n - 1) η`. Because the reduction tests a single
point and routes through whole-truth-table GGM security, the uniform polynomial-PRG objective stays
open on [#4927](https://github.com/cslib-community/cslib-frontier/issues/4927). -/
theorem QueryLearner.Learns.le_of_secure_generator {k n : ℕ} [NeZero k]
    {G : PRG.Generator (BitString k) (BitString (2 * k))} {Ω : Type*} {A : QueryLearner (Fin n) Ω}
    {μ : PMF Ω} {C : ConceptClass (BitString n) Bool} {ε δ : ℝ} {q t : ℕ} {η : ℝ≥0}
    (hL : A.Learns μ C ε δ) (hA : A.HasCircuitTests q t)
    (hC : ∀ f : BooleanFunction n,
      complexity interpretation (single f) ≤ n * (complexity interpretation ⇑G + 4 * k) + 2 →
        f ∈ C)
    (hG : G.Secure (IsCircuitTest (t + 2 ^ n * (n * complexity interpretation ⇑G + 1))) η)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) :
    (1 - δ) * (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + (2 ^ n - 1) * η := by
  have h := hL.le_of_secure hA (fun seed => hC _ (GGM.complexity_booleanFamily_le G n seed))
    (GGM.secure_truthTableGenerator_booleanFamily hG) hε hδ
  rwa [NNReal.coe_mul, NNReal.coe_sub (one_le_pow₀ one_le_two), NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_one] at h

/-- A nonuniform subexponential-generator corollary after [RazborovRudich1997, Section 4],
[Valiant1984], and [GGM1986] (locators for [Valiant1984] and [GGM1986] unverified); this is **not**
the cited Valiant/GGM polynomial-PRG, uniform polynomial-time unlearnability theorem. Let `G` be a
family of length-doubling generators of polynomial circuit complexity that is subexponentially
secure with exponent `1 / d`. Then there is a polynomially bounded `s` such that, for every `c`,
for all large `n`, every learner with circuit tests of size at most `2 ^ (c n)` with `q` queries
that learns the functions on `n` bits of circuit size at most `s n` with error `ε ≤ 1` and
confidence `1 - δ` satisfies `(1 - δ) (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + 2 ^ (-c n)`. The bound is
`s n = n (C + 4 k) + 2` for the GGM functions with keys of `k = (n + 1) ^ (2 d + 1)` bits, where
`C` is the circuit complexity of `G k`.

This rests on `PRG.IsSubexponentiallySecure` (strictly stronger than polynomial PRG security),
models nonuniform circuit tests with no running time, and is vacuous for weak learners with
`(1 - δ) (1 - ε) ≤ 1 / 2`. The uniform polynomial-PRG theorem stays open on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927). -/
theorem eventually_le_of_isSubexponentiallySecure
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : PRG.IsSubexponentiallySecure G d) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ c : ℕ, ∀ᶠ n in atTop,
      ∀ {Ω : Type u} (A : QueryLearner (Fin n) Ω) (μ : PMF Ω)
        (C : ConceptClass (BitString n) Bool) (ε δ : ℝ) (q t : ℕ), A.HasCircuitTests q t →
        t ≤ 2 ^ (c * n) → A.Learns μ C ε δ →
        (∀ f : BooleanFunction n, complexity interpretation (single f) ≤ s n → f ∈ C) →
        ε ≤ 1 → 0 ≤ δ →
        (1 - δ) * (1 - ε) ≤ 1 / 2 + q / 2 ^ (n + 1) + ((2 : ℝ) ^ (c * n))⁻¹ := by
  have hkey : PolynomiallyBounded fun n => (n + 1) ^ (2 * d + 1) := by fun_prop
  have hcomp := hsize.comp hkey
  refine ⟨fun n =>
      n * (complexity interpretation ⇑(G ((n + 1) ^ (2 * d + 1))) + 4 * (n + 1) ^ (2 * d + 1)) + 2,
    by fun_prop, fun c => ?_⟩
  filter_upwards [eventually_le_of_isExponentiallySecure.{u}
    (GGM.isExponentiallySecure_booleanFamily hsize hG) c] with n hn
  intro Ω A μ C ε δ q t hA ht hL hC hε hδ
  exact hn A μ C ε δ q t hA ht hL (fun seed => hC _ (GGM.complexity_booleanFamily_le _ n seed)) hε
    hδ

/-- The test of an adaptive learner with at most `2 ^ (n - 1)` queries and circuits of at most
`2 ^ (c n)` gates has at most `2 ^ ((c + 4) n)` gates, for `n ≥ 4`. -/
private theorem testSize_le {n c q S : ℕ} (hn : 4 ≤ n) (hq : 2 * q ≤ 2 ^ n)
    (hS : S ≤ 2 ^ (c * n)) : S + q * (2 ^ n * (2 * n + 3) + 1) + 7 ≤ 2 ^ ((c + 4) * n) := by
  have hN : 16 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  have hnN : n < 2 ^ n := Nat.lt_two_pow_self
  have hM : 1 ≤ 2 ^ (c * n) := Nat.one_le_two_pow
  rw [add_mul, pow_add, mul_comm 4 n, pow_mul 2 n 4]
  generalize 2 ^ n = N at *
  generalize 2 ^ (c * n) = M at *
  have hqX : 2 * (q * (N * (2 * n + 3) + 1)) ≤ N * (N * (2 * N + 1) + 1) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul hq (Nat.add_le_add_right (Nat.mul_le_mul_left N (by omega)) 1)
  have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N (by omega)
  nlinarith [Nat.mul_le_mul_left N hN, Nat.mul_le_mul_left (N ^ 2) hN,
    Nat.mul_le_mul_left (N ^ 3) hN]

/-- A nonuniform subexponential-generator unlearnability step after [RazborovRudich1997, Section 4],
[Valiant1984], and [GGM1986] (locators for [Valiant1984] and [GGM1986] unverified); this is **not**
the cited Valiant/GGM polynomial-PRG, uniform polynomial-time unlearnability theorem. Let `G` be a
family of length-doubling generators of polynomial circuit complexity that is subexponentially
secure. Then there is a polynomially bounded `s` with the following property. For every `c` and
every error `ε ≤ 1` and confidence `1 - δ` with `(1 - δ) (1 - ε) > 3 / 4`, for all large `n`, no
learner with at most `2 ^ (n - 1)` adaptive queries and circuits of at most `2 ^ (c n)` gates in
all learns the functions on `n` bits of circuit size at most `s n` with error `ε` and confidence
`1 - δ`. The threshold `3 / 4` is `1 / 2` for guessing an unqueried value plus `1 / 4` for the
chance that the comparison point was queried. Non-adaptive learners with circuits are the special
case of constant queries (`UniformLearning.QueryLearner.HasCircuit.hasAdaptiveCircuit`).

This step rests on `PRG.IsSubexponentiallySecure` (strictly stronger than polynomial PRG security),
restricts to `(1 - δ) (1 - ε) > 3 / 4` via single-point testing (excluding weak learning and
fixed-parameter regimes like `ε = 1 / 4, δ = 1 / 10`), and models nonuniform per-seed circuits
without running time. The uniform polynomial-PRG theorem stays open on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927). -/
theorem exists_eventually_not_learns_of_isSubexponentiallySecure
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : PRG.IsSubexponentiallySecure G d) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ (c : ℕ) (ε δ : ℝ), ε ≤ 1 → 0 ≤ δ →
      3 / 4 < (1 - δ) * (1 - ε) → ∀ᶠ n in atTop,
        ∀ {Ω : Type u} (A : QueryLearner (Fin n) Ω) (μ : PMF Ω) (q S : ℕ),
          A.HasAdaptiveCircuit q S → 2 * q ≤ 2 ^ n → S ≤ 2 ^ (c * n) →
          ¬ A.Learns μ {f | complexity interpretation (single f) ≤ s n} ε δ := by
  obtain ⟨s, hs, h⟩ := eventually_le_of_isSubexponentiallySecure.{u} hsize hG
  refine ⟨s, hs, fun c ε δ hε hδ hgap => ?_⟩
  -- the advantage of the generator eventually falls below the margin over `3 / 4`
  have hsmall : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ < (1 - δ) * (1 - ε) - 3 / 4 :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
      (gt_mem_nhds (by linarith))
  filter_upwards [h (c + 4), hsmall, eventually_ge_atTop 4] with n hn hn' hn4 Ω A μ q S hA hq hS hL
  have hb := hn A μ _ ε δ q _ hA.hasCircuitTests (testSize_le hn4 hq hS) hL (fun _ hf => hf) hε hδ
  have hq' : (q : ℝ) / 2 ^ (n + 1) ≤ 1 / 4 := by
    have : (2 * q : ℝ) ≤ 2 ^ n := by exact_mod_cast hq
    rw [div_le_iff₀ (by positivity), pow_succ]
    linarith
  have hpow : ((2 : ℝ) ^ ((c + 4) * n))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left n (by omega)))
  linarith

end Cslib.MachineLearning.UniformLearning
