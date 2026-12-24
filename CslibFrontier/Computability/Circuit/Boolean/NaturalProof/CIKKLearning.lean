/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.Razborov.MiddleSlice
public import CslibFrontier.Computability.Circuit.Boolean.Razborov.Natural
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Learner
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic

import CslibFrontier.Computability.Circuit.Boolean.Razborov.Useful
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.MachineLearning.UniformLearning.CIKK.Complexity
import CslibFrontier.MachineLearning.UniformLearning.CIKK.DenseTest
import CslibFrontier.MachineLearning.UniformLearning.CIKK.PPoly
import CslibFrontier.Tactic.LinarithCast

/-!
# Query and hypothesis-size analysis of `cikkLearner` from natural proofs

This module proves asymptotic query-count and De Morgan hypothesis-size bounds (a step of
[CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 5.1, p. 10:19], not a running-time bound) for
`cikkLearner` from arbitrary `P/poly`-natural properties
(`Cslib.Circuits.Boolean.NaturalProof.IsNatural PPoly C`), closing the asymptotic
parameter-selection step on top of `CIKK.DenseTest`, `CIKK.PPoly`, `NaturalProof.ConstDepth`, and
`Razborov.Useful`. Turing-machine running time (`IsOraclePPTOn`) and odd primes `p` remain open on
[#798](https://github.com/cslib-community/cslib-frontier/issues/798), and the abstract
property-to-learner form of Theorem 5.1 remains open on
[#4635](https://github.com/cslib-community/cslib-frontier/issues/4635). Proper learning is not
formalized here.

Reusing the repository's canonical `Cslib.MachineLearning.UniformLearning.cikkLearner`,
`learns_cikkLearner_of_hom`, `learns_cikkLearner_of_lt_complexity`,
`queriesAtMost_cikkLearner_two_pow`, and `complexity_eval_cikkLearner_le_two_pow`, we establish
both usefulness regimes:

1. **Polynomial usefulness (`IsUseful`) → subexponential query count and hypothesis size
   (`2 ^ ⌊n ^ ε⌋₊`):**
   - For any constant-depth basis `(σ, I)` containing primitive `MOD_2` gates of every arity via
     an arity-preserving, single-gate operation map `φ : Unbounded.extSignature.Hom σ` with
     `[φ.Preserves (Unbounded.extInterpretation (modGate 2)) I]` (such as `AC0Mod 2` via
     `Signature.Hom.id _` or an enlarged signature adjoining primitive `MOD_2` gates; canonical
     `TC0 = ConstDepth (Unbounded.extInterpretation majority)` and `AC0Mod (2 * q)` for `q ≥ 2`
     require an enlarged signature or constant-depth simulation bridge, and `q = 0` is excluded
     because `AC0Mod 0 = AC0`),
     any `P/poly`-natural property useful against `ConstDepth I` yields uniform-distribution
     accuracy (`.Learns`) for `cikkLearner` on depth-`d`, size-`s n` `σ`-circuits at arbitrary
     polynomially bounded inverse error `1 / invErr n` and confidence `1 - 1 / invConf n`, making
     at most `2 ^ ⌊n ^ ε⌋₊` membership queries and outputting De Morgan hypotheses of circuit
     complexity at most `2 ^ ⌊n ^ ε⌋₊` for every `ε > 0`
     (`exists_subexp_cikkLearner_constDepth_of_isNatural`).
   - For fan-in-two De Morgan circuits (`P/poly`), any `P/poly`-natural property useful against
     `PPoly` yields the same subexponential `2 ^ ⌊n ^ ε⌋₊` query-count and De Morgan
     hypothesis-size bounds for `cikkLearner` on size-`s n` De Morgan circuits
     (`exists_subexp_cikkLearner_PPoly_of_isNatural`).

2. **Subexponential usefulness (`2 ^ (ℓ ^ γ)`) → quasipolynomial query count and hypothesis size
   (`2 ^ (K * (⌊log₂(n + 2)⌋ + 1) ^ K)`):**
   - When a `P/poly`-natural property further rules out depth-`d'` `σ`-circuits of subexponential
     size `2 ^ (ℓ ^ γ)` for every depth `d'` (allowing `γ > 0` to depend on `d'`, as in
     Razborov–Smolensky's `2 ^ Ω(ℓ ^ (1 / (2 d')))` lower bound for `AC⁰[2]`), `cikkLearner`
     achieves quasipolynomial query count and De Morgan hypothesis size
     `2 ^ (K * (⌊log₂(n + 2)⌋ + 1) ^ K)` (`exists_quasipoly_cikkLearner_constDepth_of_isNatural`).
   - Under subexponential usefulness against De Morgan circuits (`2 ^ (ℓ ^ γ)`), `cikkLearner`
     learns `P/poly` with quasipolynomial queries and De Morgan hypothesis size
     (`exists_quasipoly_cikkLearner_PPoly_of_isNatural`).

3. **Unconditional `AC⁰[2]` instantiation (`subexpUseful_AC0Mod_two_rankProperty`):**
   Razborov's rank property along `sliceLevel` satisfies the depth-parametric subexponential
   usefulness hypothesis against `AC⁰[2]`, providing an unconditional non-vacuous witness for both
   the polynomial-usefulness and subexponential-usefulness theorems.

**Scope and labels.** As in `CIKK.Learner`, `CIKK.DenseTest`, `CIKK.PPoly`, and `CIKK.AC0Mod`,
these theorems certify accuracy (`.Learns`), query count (`QueryLearner.QueriesAtMost`), and De
Morgan circuit size of every output hypothesis (`Cslib.Circuits.complexity`), not Turing-machine
running time or proper learning (gaps tracked on
[#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
[#4635](https://github.com/cslib-community/cslib-frontier/issues/4635)). In these proofs,
`QueriesAtMost` holds for `cikkLearner` with any truth-table test (depending only on the parameter
schedule), and output hypothesis circuit size uses only `P/poly` constructivity of `D`, while
largeness and usefulness drive the `.Learns` accuracy guarantee of `cikkLearner`.

## Main results

* `Cslib.Circuits.Boolean.NaturalProof.exists_subexp_cikkLearner_constDepth_of_isNatural`:
  subexponential query-count and De Morgan hypothesis-size analysis of `cikkLearner` (a step of
  CIKK Theorem 5.1; no running-time bound; tracked on `#798` and `#4635`) for any constant-depth
  basis containing primitive `MOD_2` gates via `Signature.Hom`.
* `Cslib.Circuits.Boolean.NaturalProof.exists_quasipoly_cikkLearner_constDepth_of_isNatural`:
  quasipolynomial query-count and De Morgan hypothesis-size analysis of `cikkLearner` (a step of
  CIKK Theorem 5.1; no running-time bound; tracked on `#798` and `#4635`) from depth-parametric
  subexponential usefulness against a constant-depth basis containing primitive `MOD_2` gates
  via `Signature.Hom`.
* `Cslib.Circuits.Boolean.NaturalProof.exists_subexp_cikkLearner_PPoly_of_isNatural`,
  `Cslib.Circuits.Boolean.NaturalProof.exists_quasipoly_cikkLearner_PPoly_of_isNatural`:
  subexponential and quasipolynomial query-count and De Morgan hypothesis-size analysis of
  `cikkLearner` (a step of CIKK Theorem 5.1; no running-time bound; tracked on `#798` and `#4635`)
  for fan-in-two De Morgan circuits (`P/poly`) under polynomial and subexponential usefulness.
* `Cslib.Circuits.Boolean.NaturalProof.subexpUseful_AC0Mod_two_rankProperty`: unconditional
  depth-parametric subexponential usefulness of `Razborov.rankProperty sliceLevel` against
  `AC⁰[2]`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*, Theorem 5.1 (p. 10:19) and Theorem 5.3 (p. 10:19)]
  [CarmosinoImpagliazzoKabanetsKolokolova2016]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
-/

public section

namespace Cslib.Circuits.Boolean.NaturalProof

open Filter Cslib.Circuits Cslib.Circuits.Boolean Cslib.MachineLearning.UniformLearning

/-! ### Elementary `Nat.clog` and `Nat.log` arithmetic helpers -/

private theorem two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hlt
    have hpred := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 m = k + 1 := ⟨Nat.clog 2 m - 1, by omega⟩
    rw [hk, Nat.pred_succ] at hpred
    rw [hk, pow_succ']
    omega

private theorem one_div_two_pow_clog_le {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (2 : ℝ) ^ Nat.clog 2 m ≤ 1 / (m : ℝ) := by
  have hle : (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact one_div_le_one_div_of_le hm_pos hle

private theorem clog_poly_le {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ C : ℕ, ∀ n : ℕ, Nat.clog 2 (f n) ≤ C * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨C, hC⟩ := hf.exists_clog_le_mul_log
  exact ⟨C, fun n => (hC n).trans (Nat.mul_le_mul_left C
    (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1))⟩

/-! ### Shared CIKK query, hypothesis, and density-gap helpers -/

/-- Advantage exponent `g(ℓ) = (a₀ + 1) * ℓ + 1` matching largeness exponent `a₀`. -/
private def natGap (a₀ ℓ : ℕ) : ℕ := (a₀ + 1) * ℓ + 1

private theorem natGap_density {a₀ ℓ : ℕ} {D : Set (BooleanFunction ℓ)}
    (hlarge : 2 ^ 2 ^ ℓ ≤ 2 ^ (a₀ * ℓ) * D.ncard) :
    2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ natGap a₀ ℓ * D.ncard := by
  calc 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1)
      ≤ (2 ^ (a₀ * ℓ) * D.ncard) * 2 ^ (ℓ + 1) := Nat.mul_le_mul_right _ hlarge
    _ = (2 ^ (a₀ * ℓ) * 2 ^ (ℓ + 1)) * D.ncard := by ring
    _ = 2 ^ natGap a₀ ℓ * D.ncard := by
        rw [← pow_add, natGap]
        congr 2
        ring

private theorem queriesAtMost_cikkLearner_of_natGap (n ℓ e h a₀ : ℕ)
    (test : BitString (2 ^ ℓ) → Bool) :
    (cikkLearner n ℓ e (natGap a₀ ℓ) h test).QueriesAtMost
      (2 ^ ((10 * a₀ + 12) * ℓ + 6 * e + h + 69)) := by
  intro ω
  have hq := queriesAtMost_cikkLearner_two_pow n ℓ e (natGap a₀ ℓ) h test ω
  have hh : h + 1 ≤ 2 ^ h := Nat.lt_two_pow_self
  calc (cikkLearner n ℓ e (natGap a₀ ℓ) h test ω).depth
      ≤ (h + 1) * 2 ^ (2 * ℓ + 10 * natGap a₀ ℓ + 6 * e + 59) := hq
    _ ≤ 2 ^ h * 2 ^ (2 * ℓ + 10 * natGap a₀ ℓ + 6 * e + 59) := Nat.mul_le_mul_right _ hh
    _ = 2 ^ ((10 * a₀ + 12) * ℓ + 6 * e + h + 69) := by
        rw [← pow_add, natGap]
        congr 1
        ring

private theorem complexity_eval_cikkLearner_of_natGap {n ℓ e h a₀ b₀ : ℕ}
    {test : BitString (2 ^ ℓ) → Bool}
    (htest : complexity interpretation (single test) ≤ 2 ^ (b₀ * ℓ))
    (f : BooleanFunction n) (ω) :
    complexity interpretation
        (single ((cikkLearner n ℓ e (natGap a₀ ℓ) h test ω).eval f)) ≤
      2 ^ ((11 * a₀ + b₀ + 14) * ℓ + 9 * e + 92) := by
  have hc := complexity_eval_cikkLearner_le_two_pow n ℓ e (natGap a₀ ℓ) h test f ω
  have hadd : complexity interpretation (single test) + 1 ≤ 2 ^ (b₀ * ℓ + 1) := by
    have h1 : 1 ≤ 2 ^ (b₀ * ℓ) := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  calc complexity interpretation (single ((cikkLearner n ℓ e (natGap a₀ ℓ) h test ω).eval f))
      ≤ 2 ^ (11 * natGap a₀ ℓ + 9 * e + 3 * ℓ + 80) *
          (complexity interpretation (single test) + 1) := hc
    _ ≤ 2 ^ (11 * natGap a₀ ℓ + 9 * e + 3 * ℓ + 80) * 2 ^ (b₀ * ℓ + 1) :=
        Nat.mul_le_mul_left _ hadd
    _ = 2 ^ ((11 * a₀ + b₀ + 14) * ℓ + 9 * e + 92) := by
        rw [← pow_add, natGap]
        congr 1
        ring

/-- Closed-form polynomial upper bound on `cikkK (Nat.clog 2 (invErr n)) (natGap a₀ ℓ)`. -/
private theorem cikkK_clog_natGap_le {invErr : ℕ → ℕ} (hErrPos : ∀ n, 1 ≤ invErr n)
    (a₀ n ℓ : ℕ) :
    cikkK (Nat.clog 2 (invErr n)) (natGap a₀ ℓ) ≤
      2 ^ 11 * invErr n * (6 * (a₀ + 1) * ℓ + 6 * invErr n + 42) := by
  have hk := cikkK_le (Nat.clog 2 (invErr n)) (natGap a₀ ℓ)
  have hpow : 2 ^ (Nat.clog 2 (invErr n) + 10) ≤ 2 ^ 11 * invErr n := by
    rw [pow_add, show 2 ^ 11 * invErr n = (2 * invErr n) * 2 ^ 10 by ring]
    exact Nat.mul_le_mul_right _ (two_pow_clog_le_two_mul (hErrPos n))
  have he_le : Nat.clog 2 (invErr n) ≤ 2 * invErr n :=
    (Nat.lt_two_pow_self.le).trans (two_pow_clog_le_two_mul (hErrPos n))
  have hlin : 6 * natGap a₀ ℓ + 3 * Nat.clog 2 (invErr n) + 36 ≤
      6 * (a₀ + 1) * ℓ + 6 * invErr n + 42 := by
    unfold natGap
    linarith
  exact hk.trans (Nat.mul_le_mul hpow hlin)

/-- Pure-`ℕ` subexponential root schedule `ℓ(n) = ⌊n^{1/r}⌋ + 1`. -/
private def rootLen (r n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => m ^ r ≤ n) n + 1

private theorem one_le_rootLen (r n : ℕ) : 1 ≤ rootLen r n :=
  Nat.succ_pos _

private theorem pred_rootLen_pow_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : (rootLen r n - 1) ^ r ≤ n := by
  unfold rootLen
  rw [Nat.add_sub_cancel]
  exact Nat.findGreatest_spec (P := fun m => m ^ r ≤ n) (m := 0) (Nat.zero_le n)
    (by rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n)

private theorem lt_rootLen_pow {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : n < (rootLen r n) ^ r := by
  unfold rootLen
  set m := Nat.findGreatest (fun k => k ^ r ≤ n) n with hm
  rcases Nat.lt_or_ge m n with hlt | hge
  · have hnot := Nat.findGreatest_is_greatest (P := fun k => k ^ r ≤ n) (n := n) (k := m + 1)
      (by omega) (by omega)
    omega
  · have hpow : m + 1 ≤ (m + 1) ^ r := Nat.le_self_pow (by omega) (m + 1)
    omega

private theorem tendsto_rootLen {r : ℕ} (hr : 1 ≤ r) : Tendsto (rootLen r) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨B ^ r, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (rootLen r n) ^ r ≤ B ^ r := Nat.pow_le_pow_left hlt.le r
  have h2 := lt_rootLen_pow hr n
  omega

private theorem eventually_log_le_rootLen {r : ℕ} (hr : 1 ≤ r) :
    ∀ᶠ n in atTop, Nat.log 2 (n + 2) + 1 ≤ rootLen r n := by
  have hpoly : PolynomiallyBounded fun m => (m + 1) ^ r + 2 := by fun_prop
  obtain ⟨M, hM⟩ := eventually_atTop.1 hpoly.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2 ^ M + 2)] with n hn
  have hlog_ge : M ≤ Nat.log 2 (n + 2) := by
    have hle : 2 ^ M ≤ n + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hle
  have hlt := hM (Nat.log 2 (n + 2)) hlog_ge
  have h2 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpow_le : (Nat.log 2 (n + 2) + 1) ^ r ≤ n := by omega
  by_contra hgt
  push Not at hgt
  have h3 : (rootLen r n) ^ r < (Nat.log 2 (n + 2) + 1) ^ r :=
    Nat.pow_lt_pow_left hgt (by omega)
  have h4 := lt_rootLen_pow hr n
  omega

private theorem eventually_linear_rootLen_le_floor_rpow {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ n in atTop, A * rootLen (⌊1 / ε⌋₊ + 2) n + A ≤ ⌊(n : ℝ) ^ ε⌋₊ := by
  set q := ⌊1 / ε⌋₊ + 1 with hq_def
  set r := q + 1 with hr_def
  have hq_pos : 1 ≤ q := Nat.succ_pos _
  have hr_ge : 2 ≤ r := by omega
  have hq_inv : (1 : ℝ) / (q : ℝ) < ε := by
    have hgt : (1 : ℝ) / ε < (q : ℝ) := by
      rw [hq_def]
      exact_mod_cast Nat.lt_floor_add_one (1 / ε)
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    rw [div_lt_iff₀ hq_rpos]
    rw [div_lt_iff₀ hε] at hgt
    linarith
  let B : ℕ := max 2 ((3 * A + 1) ^ q)
  filter_upwards [(tendsto_rootLen (r := r) (by omega)).eventually (eventually_ge_atTop (B + 1)),
      eventually_ge_atTop 1] with n hnB hn1
  have hL_ge : B ≤ rootLen r n - 1 := by omega
  set L := rootLen r n - 1 with hL_def
  have hL1 : 1 ≤ L := by
    have hB2 : 2 ≤ B := le_max_left 2 _
    omega
  have hroot_eq : rootLen r n = L + 1 := by
    have := one_le_rootLen r n
    omega
  have hE_le : A * rootLen r n + A ≤ (3 * A + 1) * L := by
    rw [hroot_eq]
    nlinarith
  have hpow_nat : (A * rootLen r n + A) ^ q ≤ n := by
    have hL_pow : L ^ r ≤ n := pred_rootLen_pow_le (by omega) n
    calc (A * rootLen r n + A) ^ q
        ≤ ((3 * A + 1) * L) ^ q := Nat.pow_le_pow_left hE_le q
      _ = (3 * A + 1) ^ q * L ^ q := Nat.mul_pow _ _ _
      _ ≤ L * L ^ q := Nat.mul_le_mul_right _ ((le_max_right 2 _).trans hL_ge)
      _ = L ^ r := by rw [hr_def, ← pow_succ']
      _ ≤ n := hL_pow
  refine Nat.le_floor ?_
  have hpow_real : ((A * rootLen r n + A : ℕ) : ℝ) ^ (q : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast hpow_nat
  have hbase_nonneg : (0 : ℝ) ≤ ((A * rootLen r n + A : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hstep1 : ((A * rootLen r n + A : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    calc ((A * rootLen r n + A : ℕ) : ℝ)
        = (((A * rootLen r n + A : ℕ) : ℝ) ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
          rw [← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hq_rpos.ne', Real.rpow_one]
      _ = (((A * rootLen r n + A : ℕ) : ℝ) ^ (q : ℕ)) ^ ((1 : ℝ) / (q : ℝ)) := by
          rw [Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow_real (by positivity)
  exact hstep1.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hq_inv.le)

/-- Lifting a polynomial bound in `(n, ℓ)` to a polynomial bound in `ℓ` when `n ≤ ℓ ^ r`. -/
private theorem poly_of_le_pow {f : ℕ → ℕ} (hf : PolynomiallyBounded f) (r : ℕ) :
    ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧ ∀ n ℓ, n ≤ ℓ ^ r → f n ≤ g ℓ := by
  obtain ⟨A, d, hAd⟩ := polynomiallyBounded_iff_le.1 hf
  refine ⟨fun ℓ => A * (ℓ ^ r + 1) ^ d, by fun_prop, fun n ℓ hn => ?_⟩
  exact (hAd n).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) d))

/-- Every basis containing primitive `MOD_2` gates via `φ` has a nonempty constant-depth class
(containing `⊥`). -/
private theorem nonempty_constDepth_of_hom {σ : Signature} {I : Interpretation σ Bool}
    (φ : Unbounded.extSignature.Hom σ) [φ.Preserves (Unbounded.extInterpretation (modGate 2)) I] :
    (ConstDepth I).Nonempty :=
  ⟨⊥, ConstDepth.mono φ (AC0_subset_AC0Mod 2 (ConstDepth.bot_mem (Signature.Hom.id _)))⟩

/-- Comparing a polynomial `A * (n + 2) ^ d` with `(2 : ℝ) ^ ((ℓ n : ℝ) ^ γ)` where
`ℓ n = (Nat.log 2 (n + 2) + 1) ^ K₀` and `2 ≤ K₀ * γ`. -/
private theorem eventually_poly_le_two_rpow_polylog {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop,
      (S n : ℝ) ≤ (2 : ℝ) ^ ((((Nat.log 2 (n + 2) + 1) ^ (⌈2 / γ⌉₊) : ℕ) : ℝ) ^ γ) := by
  obtain ⟨A, d, hAd⟩ := polynomiallyBounded_iff_le.1 hS
  set K₀ := ⌈2 / γ⌉₊ with hK₀_def
  have hK₀_ge : (2 : ℝ) ≤ (K₀ : ℝ) * γ := by
    have hle : (2 : ℝ) / γ ≤ (K₀ : ℝ) := Nat.le_ceil (2 / γ)
    exact (div_le_iff₀ hγ).1 hle
  set B := Nat.log 2 A + 1 + d with hB_def
  filter_upwards [eventually_ge_atTop (2 ^ (B + d + 1))] with n hn
  set L := Nat.log 2 (n + 2) + 1 with hL_def
  have hL_ge : B + d + 1 ≤ L := by
    have hle : 2 ^ (B + d + 1) ≤ n + 2 := by omega
    have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hle
    omega
  have hS_pow : S n ≤ 2 ^ (L ^ 2) := by
    have hA : A ≤ 2 ^ (Nat.log 2 A + 1) := (Nat.lt_pow_succ_log_self (by norm_num) A).le
    have hn1 : n + 1 ≤ 2 ^ L := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)
      rw [hL_def]
      omega
    have hexp : Nat.log 2 A + 1 + d * L ≤ L ^ 2 := by
      have hL1 : 1 ≤ L := by omega
      have h1 : Nat.log 2 A + 1 ≤ B := by omega
      have h2 : B + d * L ≤ (d + 1) * L := by nlinarith
      have h3 : (d + 1) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
      nlinarith
    calc S n ≤ A * (n + 1) ^ d := hAd n
      _ ≤ 2 ^ (Nat.log 2 A + 1) * (2 ^ L) ^ d := Nat.mul_le_mul hA (Nat.pow_le_pow_left hn1 d)
      _ = 2 ^ (Nat.log 2 A + 1 + d * L) := by rw [← pow_mul, ← pow_add, mul_comm L d]
      _ ≤ 2 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_pos (Nat.log 2 (n + 2)))
  have hexp_real : ((L ^ 2 : ℕ) : ℝ) ≤ (((L ^ K₀ : ℕ) : ℝ) ^ γ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (L : ℝ) K₀,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (L : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num; exact hK₀_ge)
  calc (S n : ℝ) ≤ ((2 ^ (L ^ 2) : ℕ) : ℝ) := by exact_mod_cast hS_pow
    _ = (2 : ℝ) ^ ((L ^ 2 : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((((L ^ K₀ : ℕ) : ℝ) ^ γ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_real

/-- Common query-count and hypothesis-size bounds for the subexponential schedule `rootLen r`. -/
private theorem eventually_subexp_queries_and_complexity {D : ∀ ℓ, Set (BooleanFunction ℓ)}
    {a₀ b₀ : ℕ}
    (hb₀ : ∀ m, 1 ≤ m → complexity interpretation (single (truthTableTest (D m))) ≤ 2 ^ (b₀ * m))
    {invErr invConf : ℕ → ℕ}
    (hErr : PolynomiallyBounded invErr) (hConf : PolynomiallyBounded invConf)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let r := ⌊1 / ε⌋₊ + 2
      let ℓ := rootLen r n
      let g := natGap a₀ ℓ
      let e := Nat.clog 2 (invErr n)
      let h := Nat.clog 2 (invConf n)
      (cikkLearner n ℓ e g h (truthTableTest (D ℓ))).QueriesAtMost (2 ^ ⌊(n : ℝ) ^ ε⌋₊) ∧
      ∀ (f : BooleanFunction n) (ω),
        complexity interpretation
            (single ((cikkLearner n ℓ e g h (truthTableTest (D ℓ)) ω).eval f)) ≤
          2 ^ ⌊(n : ℝ) ^ ε⌋₊ := by
  let r : ℕ := ⌊1 / ε⌋₊ + 2
  have hr : 1 ≤ r := by dsimp only [r]; omega
  obtain ⟨Ce, hCe⟩ := clog_poly_le hErr
  obtain ⟨Ch, hCh⟩ := clog_poly_le hConf
  let A : ℕ := (11 * a₀ + b₀ + 14) + 9 * Ce + Ch + 92
  filter_upwards [eventually_log_le_rootLen hr,
    eventually_linear_rootLen_le_floor_rpow hε A] with n hlog_le hlin_le
  dsimp only
  have hℓ1 : 1 ≤ rootLen r n := one_le_rootLen r n
  have he_bound : Nat.clog 2 (invErr n) ≤ Ce * rootLen r n :=
    (hCe n).trans (Nat.mul_le_mul_left Ce hlog_le)
  have hh_bound : Nat.clog 2 (invConf n) ≤ Ch * rootLen r n :=
    (hCh n).trans (Nat.mul_le_mul_left Ch hlog_le)
  have hexp_le : (11 * a₀ + b₀ + 14) * rootLen r n +
      9 * Nat.clog 2 (invErr n) + Nat.clog 2 (invConf n) + 92 ≤ ⌊(n : ℝ) ^ ε⌋₊ := by
    have h1 : (11 * a₀ + b₀ + 14) * rootLen r n +
        9 * Nat.clog 2 (invErr n) + Nat.clog 2 (invConf n) + 92 ≤ A * rootLen r n + A := by
      dsimp only [A]
      nlinarith
    exact h1.trans hlin_le
  refine ⟨fun ω => ?_, fun f ω => ?_⟩
  · refine (queriesAtMost_cikkLearner_of_natGap n (rootLen r n) _ _ a₀ _ ω).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · refine (complexity_eval_cikkLearner_of_natGap (hb₀ (rootLen r n) hℓ1) f ω).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Polynomial growth and divergence of the polylogarithmic schedule `(⌊log₂(n + 2)⌋ + 1) ^ K₀`. -/
private theorem polylogLen_poly_and_tendsto {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    PolynomiallyBounded (fun n => (Nat.log 2 (n + 2) + 1) ^ K₀) ∧
      Tendsto (fun n => (Nat.log 2 (n + 2) + 1) ^ K₀) atTop atTop := by
  refine ⟨?_, ?_⟩
  · refine (show PolynomiallyBounded fun n => (n + 2) ^ K₀ by fun_prop).mono_of_le fun n => ?_
    have hlog_le : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by
      have := Nat.log_lt_self 2 (by omega : n + 2 ≠ 0)
      omega
    exact Nat.pow_le_pow_left hlog_le K₀
  · rw [tendsto_atTop_atTop]
    intro B
    refine ⟨2 ^ B, fun n hn => ?_⟩
    have hlog : B ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
    have hpow : Nat.log 2 (n + 2) + 1 ≤ (Nat.log 2 (n + 2) + 1) ^ K₀ :=
      Nat.le_self_pow (by omega) _
    omega

/-- Common query-count and hypothesis-size bounds for the quasipolynomial schedule
`ℓ n = (⌊log₂(n + 2)⌋ + 1) ^ K₀`. -/
private theorem exists_quasipoly_queries_and_complexity {D : ∀ ℓ, Set (BooleanFunction ℓ)}
    {a₀ b₀ K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hb₀ : ∀ m, 1 ≤ m → complexity interpretation (single (truthTableTest (D m))) ≤ 2 ^ (b₀ * m))
    {invErr invConf : ℕ → ℕ}
    (hErr : PolynomiallyBounded invErr) (hConf : PolynomiallyBounded invConf) :
    ∃ K : ℕ, ∀ n : ℕ,
      let ℓ := (Nat.log 2 (n + 2) + 1) ^ K₀
      let g := natGap a₀ ℓ
      let e := Nat.clog 2 (invErr n)
      let h := Nat.clog 2 (invConf n)
      (cikkLearner n ℓ e g h (truthTableTest (D ℓ))).QueriesAtMost
          (2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) ∧
      ∀ (f : BooleanFunction n) (ω),
        complexity interpretation
            (single ((cikkLearner n ℓ e g h (truthTableTest (D ℓ)) ω).eval f)) ≤
          2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K) := by
  obtain ⟨Ce, hCe⟩ := clog_poly_le hErr
  obtain ⟨Ch, hCh⟩ := clog_poly_le hConf
  let K : ℕ := max K₀ ((11 * a₀ + b₀ + 14) + 9 * Ce + Ch + 92)
  refine ⟨K, fun n => ?_⟩
  dsimp only
  set L := Nat.log 2 (n + 2) + 1
  set ℓ := L ^ K₀
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hL_le_ℓ : L ≤ ℓ := Nat.le_self_pow (by omega) L
  have hℓ_le_pow : ℓ ≤ L ^ K := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left K₀ _)
  have hexp_le : (11 * a₀ + b₀ + 14) * ℓ + 9 * Nat.clog 2 (invErr n) +
      Nat.clog 2 (invConf n) + 92 ≤ K * L ^ K := by
    have he' : Nat.clog 2 (invErr n) ≤ Ce * ℓ := (hCe n).trans (Nat.mul_le_mul_left Ce hL_le_ℓ)
    have hh' : Nat.clog 2 (invConf n) ≤ Ch * ℓ := (hCh n).trans (Nat.mul_le_mul_left Ch hL_le_ℓ)
    have hK_ge : (11 * a₀ + b₀ + 14) + 9 * Ce + Ch + 92 ≤ K := le_max_right K₀ _
    calc (11 * a₀ + b₀ + 14) * ℓ + 9 * Nat.clog 2 (invErr n) + Nat.clog 2 (invConf n) + 92
        ≤ ((11 * a₀ + b₀ + 14) + 9 * Ce + Ch + 92) * ℓ := by nlinarith
      _ ≤ K * L ^ K := Nat.mul_le_mul hK_ge hℓ_le_pow
  refine ⟨fun ω => ?_, fun f ω => ?_⟩
  · refine (queriesAtMost_cikkLearner_of_natGap n ℓ _ _ a₀ _ ω).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · refine (complexity_eval_cikkLearner_of_natGap (hb₀ ℓ hℓ1) f ω).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ### Query and hypothesis-size analysis of `cikkLearner` for constant-depth bases -/

/-- Shared subexponential parameter-selection shell combining largeness, constructivity, and a
class-specific asymptotic learning guarantee along `ℓ = rootLen (⌊1 / ε⌋₊ + 2)`. -/
private theorem exists_subexp_cikkLearner_of_isNatural_aux
    {C : ∀ n, Set (BooleanFunction n)} {T : ∀ n, Set (BooleanFunction n)}
    (hNat : IsNatural PPoly C)
    {s invErr invConf : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hErr : PolynomiallyBounded invErr) (hErrPos : ∀ n, 1 ≤ invErr n)
    (hConf : PolynomiallyBounded invConf) (hConfPos : ∀ n, 1 ≤ invConf n)
    {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (a₀ r : ℕ) (SL₀ : ℕ → ℕ),
      (∀ m, D m ⊆ C m) → 1 ≤ r →
      (∀ᶠ ℓ in atTop, 2 ^ 2 ^ ℓ ≤ 2 ^ (a₀ * ℓ) * (D ℓ).ncard) →
      PolynomiallyBounded SL₀ →
      (∀ n,
        cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n)) * s n +
          6 * (cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n)) * n +
            cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n))) ^ 2 + 3 ≤
          SL₀ (rootLen r n)) →
      ∀ᶠ n in atTop,
        let ℓ := rootLen r n
        let g := natGap a₀ ℓ
        let e := Nat.clog 2 (invErr n)
        let h := Nat.clog 2 (invConf n)
        (cikkLearner n ℓ e g h (truthTableTest (D ℓ))).Learns
          (cikkSeed n ℓ e g h) (T n) (1 / (2 : ℝ) ^ e) (1 / (2 : ℝ) ^ h)) :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ),
      (∀ m, D m ⊆ C m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n)) (T n)
          (1 / (invErr n : ℝ)) (1 / (invConf n : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ ⌊(n : ℝ) ^ ε⌋₊) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ ⌊(n : ℝ) ^ ε⌋₊ := by
  obtain ⟨D, hDC, ⟨a₀, ha₀⟩, hDPPoly⟩ := hNat
  obtain ⟨b₀, hb₀⟩ := exists_complexity_truthTableTest_le hDPPoly
  let r : ℕ := ⌊1 / ε⌋₊ + 2
  have hr : 1 ≤ r := by dsimp only [r]; omega
  obtain ⟨sL, hsL_poly, hsL⟩ := poly_of_le_pow hs r
  obtain ⟨eL, heL_poly, heL⟩ := poly_of_le_pow hErr r
  let kL : ℕ → ℕ := fun m => 2 ^ 11 * eL m * (6 * (a₀ + 1) * m + 6 * eL m + 42)
  let SL₀ : ℕ → ℕ := fun m => kL m * sL m + 6 * (kL m * m ^ r + kL m) ^ 2 + 3
  have hSL₀_poly : PolynomiallyBounded SL₀ := by dsimp only [SL₀, kL]; fun_prop
  have hSL₀_le (n : ℕ) :
      cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n)) * s n +
        6 * (cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n)) * n +
          cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n))) ^ 2 + 3 ≤
        SL₀ (rootLen r n) := by
    have hn_le : n ≤ (rootLen r n) ^ r := (lt_rootLen_pow hr n).le
    have hk_le : cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (rootLen r n)) ≤ kL (rootLen r n) :=
      (cikkK_clog_natGap_le hErrPos a₀ n (rootLen r n)).trans
        (by dsimp only [kL]; have he' := heL n (rootLen r n) hn_le; gcongr)
    dsimp only [SL₀]; have hs' := hsL n (rootLen r n) hn_le; gcongr
  refine ⟨D, rootLen r, fun n => natGap a₀ (rootLen r n),
    fun n => Nat.clog 2 (invErr n), fun n => Nat.clog 2 (invConf n), hDC, ?_⟩
  filter_upwards [hstep D a₀ r SL₀ hDC hr ha₀ hSL₀_poly hSL₀_le,
    eventually_subexp_queries_and_complexity (a₀ := a₀) hb₀ hErr hConf hε] with n hl ⟨hq, hc⟩
  exact ⟨hl.mono subset_rfl (one_div_two_pow_clog_le (hErrPos n))
    (one_div_two_pow_clog_le (hConfPos n)), hq, hc⟩

/-- Shared quasipolynomial parameter-selection shell combining largeness, constructivity, and a
class-specific asymptotic learning guarantee along `ℓ n = (⌊log₂(n + 2)⌋ + 1) ^ ⌈2 / γ⌉₊`. -/
private theorem exists_quasipoly_cikkLearner_of_isNatural_aux
    {C : ∀ n, Set (BooleanFunction n)} {T : ∀ n, Set (BooleanFunction n)}
    (hNat : IsNatural PPoly C) {γ : ℝ} (hγ : 0 < γ)
    {s invErr invConf : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hErr : PolynomiallyBounded invErr) (hErrPos : ∀ n, 1 ≤ invErr n)
    (hConf : PolynomiallyBounded invConf) (hConfPos : ∀ n, 1 ≤ invConf n)
    (hstep : ∀ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (a₀ : ℕ) (S₀ : ℕ → ℕ),
      let ℓ := fun n => (Nat.log 2 (n + 2) + 1) ^ ⌈2 / γ⌉₊
      (∀ m, D m ⊆ C m) →
      (∀ᶠ m in atTop, 2 ^ 2 ^ m ≤ 2 ^ (a₀ * m) * (D m).ncard) →
      PolynomiallyBounded ℓ → Tendsto ℓ atTop atTop → PolynomiallyBounded S₀ →
      (∀ n,
        cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (ℓ n)) * s n +
          6 * (cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (ℓ n)) * n +
            cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (ℓ n))) ^ 2 + 3 ≤ S₀ n) →
      ∀ᶠ n in atTop,
        let g := natGap a₀ (ℓ n)
        let e := Nat.clog 2 (invErr n)
        let h := Nat.clog 2 (invConf n)
        (cikkLearner n (ℓ n) e g h (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) e g h) (T n) (1 / (2 : ℝ) ^ e) (1 / (2 : ℝ) ^ h)) :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ) (K : ℕ),
      (∀ m, D m ⊆ C m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n)) (T n)
          (1 / (invErr n : ℝ)) (1 / (invConf n : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K) := by
  obtain ⟨D, hDC, ⟨a₀, ha₀⟩, hDPPoly⟩ := hNat
  obtain ⟨b₀, hb₀⟩ := exists_complexity_truthTableTest_le hDPPoly
  have hK₀_pos : 1 ≤ ⌈2 / γ⌉₊ := Nat.ceil_pos.2 (div_pos (by norm_num) hγ)
  obtain ⟨hℓ_poly, hℓ_tend⟩ := polylogLen_poly_and_tendsto hK₀_pos
  obtain ⟨K, hK⟩ := exists_quasipoly_queries_and_complexity (a₀ := a₀) hK₀_pos hb₀ hErr hConf
  let ℓ : ℕ → ℕ := fun n => (Nat.log 2 (n + 2) + 1) ^ ⌈2 / γ⌉₊
  let kBound : ℕ → ℕ := fun n => 2 ^ 11 * invErr n * (6 * (a₀ + 1) * ℓ n + 6 * invErr n + 42)
  let S₀ : ℕ → ℕ := fun n => kBound n * s n + 6 * (kBound n * n + kBound n) ^ 2 + 3
  have hS₀_poly : PolynomiallyBounded S₀ := by dsimp only [S₀, kBound]; fun_prop
  have hS₀_le (n : ℕ) :
      cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (ℓ n)) * s n +
        6 * (cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (ℓ n)) * n +
          cikkK (Nat.clog 2 (invErr n)) (natGap a₀ (ℓ n))) ^ 2 + 3 ≤ S₀ n := by
    have hk_le := cikkK_clog_natGap_le hErrPos a₀ n (ℓ n)
    dsimp only [S₀]; gcongr
  refine ⟨D, ℓ, fun n => natGap a₀ (ℓ n),
    fun n => Nat.clog 2 (invErr n), fun n => Nat.clog 2 (invConf n), K, hDC, ?_⟩
  filter_upwards [hstep D a₀ S₀ hDC ha₀ hℓ_poly hℓ_tend hS₀_poly hS₀_le] with n hl
  exact ⟨hl.mono subset_rfl (one_div_two_pow_clog_le (hErrPos n))
    (one_div_two_pow_clog_le (hConfPos n)), (hK n).1, (hK n).2⟩

/-- **Query and hypothesis-size analysis of `cikkLearner` for `ConstDepth I` (subexponential
regime, a step of [CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 5.1, p. 10:19]; machine
running time and abstract Theorem 5.1 remain open on `#798` and `#4635`)**:
certifies accuracy (`.Learns`), query count (`QueriesAtMost`), and De Morgan hypothesis circuit
size (`complexity`), not Turing-machine running time or proper learning. Let `(σ, I)` be any
constant-depth Boolean basis containing primitive `MOD_2` gates via an arity-preserving,
single-gate map `φ : Unbounded.extSignature.Hom σ` with
`[φ.Preserves (Unbounded.extInterpretation (modGate 2)) I]` (for example `AC0Mod 2` via
`Signature.Hom.id _`, or an enlarged signature adjoining primitive `MOD_2` gates; canonical
`TC0` and `AC0Mod (2 * q)` for `q ≥ 2` require an enlarged signature or constant-depth
simulation bridge, and `q = 0` is excluded because `AC0Mod 0 = AC0`),
and let `C` be a `P/poly`-natural property useful against `ConstDepth I`. Then for every target
depth `d`, polynomially bounded target size `s`, polynomially bounded inverse error `invErr` and
inverse confidence `invConf` (`≥ 1`), and every `ε > 0`, there is a sub-property `D ⊆ C` and
parameter schedules `(ℓ, g, e, h)` such that for all sufficiently large `n`, `cikkLearner` learns
depth-`d`, size-`s n` `σ`-circuits under the uniform distribution with error `1 / invErr n` and
confidence `1 - 1 / invConf n`, making at most `2 ^ ⌊n ^ ε⌋₊` membership queries and outputting
De Morgan hypotheses of circuit complexity at most `2 ^ ⌊n ^ ε⌋₊`.

In this proof, largeness and usefulness drive `.Learns` for `cikkLearner`, `P/poly` constructivity
bounds `cikkLearner`'s output hypothesis size, and `QueriesAtMost` depends only on the parameter
schedule. -/
theorem exists_subexp_cikkLearner_constDepth_of_isNatural {σ : Signature}
    {I : Interpretation σ Bool} (φ : Unbounded.extSignature.Hom σ)
    [φ.Preserves (Unbounded.extInterpretation (modGate 2)) I]
    {C : ∀ n, Set (BooleanFunction n)}
    (hNat : IsNatural PPoly C) (hUse : IsUseful (ConstDepth I) C)
    (d : ℕ) {s invErr invConf : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hErr : PolynomiallyBounded invErr) (hErrPos : ∀ n, 1 ≤ invErr n)
    (hConf : PolynomiallyBounded invConf) (hConfPos : ∀ n, 1 ≤ invConf n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ),
      (∀ m, D m ⊆ C m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | ∃ Cn : Circuit σ n 1, Cn.Computes I (single f) ∧ Cn.depth ≤ d ∧ Cn.size ≤ s n}
          (1 / (invErr n : ℝ)) (1 / (invConf n : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ ⌊(n : ℝ) ^ ε⌋₊) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ ⌊(n : ℝ) ^ ε⌋₊ := by
  refine exists_subexp_cikkLearner_of_isNatural_aux hNat hs hErr hErrPos hConf hConfPos hε
    fun D a₀ r SL₀ hDC hr ha₀ hSL₀_poly hSL₀_le => ?_
  have hUse_ev := hUse.eventually_constDepth (nonempty_constDepth_of_hom φ) (d + 7) SL₀ hSL₀_poly
  filter_upwards [(tendsto_rootLen hr).eventually ha₀, (tendsto_rootLen hr).eventually hUse_ev] with
    n hlarge huse
  exact learns_cikkLearner_of_hom φ d (s n) _ _ _ (natGap_density hlarge)
    (fun G hGd hGs F hFD => huse G hGd (hGs.trans (hSL₀_le n)) F (hDC _ hFD))

/-- **Query and hypothesis-size analysis of `cikkLearner` for `ConstDepth I` (quasipolynomial
regime, a step of [CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 5.1, p. 10:19]; machine
running time and abstract Theorem 5.1 remain open on `#798` and `#4635`)**:
certifies accuracy (`.Learns`), query count (`QueriesAtMost`), and De Morgan hypothesis circuit
size (`complexity`), not Turing-machine running time or proper learning. If a `P/poly`-natural
property `C` further has depth-parametric subexponential usefulness against `σ`-circuits
(`∀ d', ∃ γ > 0, ∀ᶠ ℓ`, no depth-`d'` `σ`-circuit of size `≤ 2 ^ (ℓ ^ γ)` computes a member of
`C ℓ`), where the single-gate map `φ : Unbounded.extSignature.Hom σ` with
`[φ.Preserves (Unbounded.extInterpretation (modGate 2)) I]` maps primitive `MOD_2` gates into
`(σ, I)` (so `AC0Mod 2` applies directly via `Signature.Hom.id _`, whereas canonical `TC0` and
`AC0Mod (2 * q)` for `q ≥ 2` require an enlarged signature or constant-depth simulation bridge,
and `q = 0` is excluded because `AC0Mod 0 = AC0`), then for every depth `d` and polynomially
bounded `s`, `invErr`, `invConf`, `cikkLearner` learns depth-`d`, size-`s n` `σ`-circuits under
the uniform distribution with quasipolynomial query count and De Morgan hypothesis size
`2 ^ (K * (⌊log₂(n + 2)⌋ + 1) ^ K)`.

In this proof, largeness and usefulness drive `.Learns` for `cikkLearner`, `P/poly` constructivity
bounds `cikkLearner`'s output hypothesis size, and `QueriesAtMost` depends only on the parameter
schedule. -/
theorem exists_quasipoly_cikkLearner_constDepth_of_isNatural {σ : Signature}
    {I : Interpretation σ Bool} (φ : Unbounded.extSignature.Hom σ)
    [φ.Preserves (Unbounded.extInterpretation (modGate 2)) I]
    {C : ∀ n, Set (BooleanFunction n)}
    (hNat : IsNatural PPoly C)
    (hUseExp : ∀ d' : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ ℓ in atTop,
      ∀ G : Circuit σ ℓ 1, G.depth ≤ d' → (G.size : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) →
        ∀ F ∈ C ℓ, ¬ G.Computes I (single F))
    (d : ℕ) {s invErr invConf : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hErr : PolynomiallyBounded invErr) (hErrPos : ∀ n, 1 ≤ invErr n)
    (hConf : PolynomiallyBounded invConf) (hConfPos : ∀ n, 1 ≤ invConf n) :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ) (K : ℕ),
      (∀ m, D m ⊆ C m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | ∃ Cn : Circuit σ n 1, Cn.Computes I (single f) ∧ Cn.depth ≤ d ∧ Cn.size ≤ s n}
          (1 / (invErr n : ℝ)) (1 / (invConf n : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K) := by
  obtain ⟨γ, hγ, hUse_ev⟩ := hUseExp (d + 7)
  refine exists_quasipoly_cikkLearner_of_isNatural_aux hNat hγ hs hErr hErrPos hConf hConfPos
    fun D a₀ S₀ hDC ha₀ _ hℓ_tend hS₀_poly hS₀_le => ?_
  filter_upwards [hℓ_tend.eventually ha₀, hℓ_tend.eventually hUse_ev,
    eventually_poly_le_two_rpow_polylog hS₀_poly hγ] with n hlarge huse hS_rpow
  exact learns_cikkLearner_of_hom φ d (s n) _ _ _ (natGap_density hlarge)
    (fun G hGd hGs F hFD => huse G hGd
      ((Nat.cast_le.2 (hGs.trans (hS₀_le n))).trans hS_rpow) F (hDC _ hFD))

-- Negative arity-2 boundary witness: any preserving `φ : Unbounded.extSignature.Hom σ` must map
-- `.gate 2` to a binary operation in `σ` computing `modGate 2 2`. Hence no preserving
-- `Signature.Hom` exists into any `I` lacking such a binary operation, including
-- `Unbounded.extInterpretation majority` (canonical `TC0`) and
-- `Unbounded.extInterpretation (modGate m)` for every `m ≠ 2` (covering `m = 0` for `AC0` and
-- every `m = 2 * q` with `q ≥ 2`).
private example :
    (∀ {σ : Signature} (I : Interpretation σ Bool),
      (¬ ∃ (op : σ.Op) (h : σ.Arity op = 2),
        ∀ x : Fin 2 → Bool, I op (fun a => x (Fin.cast h a)) = modGate 2 2 x) →
      ¬ ∃ φ : Unbounded.extSignature.Hom σ,
        φ.Preserves (Unbounded.extInterpretation (modGate 2)) I) ∧
    (¬ ∃ φ : Unbounded.extSignature.Hom Unbounded.extSignature,
      φ.Preserves (Unbounded.extInterpretation (modGate 2))
        (Unbounded.extInterpretation majority)) ∧
    (∀ m : ℕ, m ≠ 2 → ¬ ∃ φ : Unbounded.extSignature.Hom Unbounded.extSignature,
      φ.Preserves (Unbounded.extInterpretation (modGate 2))
        (Unbounded.extInterpretation (modGate m))) := by
  have hext (g : ∀ k, BooleanFunction k) (hg : g 2 ≠ modGate 2 2) :
      ¬ ∃ φ : Unbounded.extSignature.Hom Unbounded.extSignature,
        φ.Preserves (Unbounded.extInterpretation (modGate 2))
          (Unbounded.extInterpretation g) := by
    rintro ⟨φ, hφ⟩
    obtain ⟨op, har, hfun⟩ : ∃ (op : Unbounded.ExtOp) (h : Unbounded.extSignature.Arity op = 2),
        ∀ x : Fin 2 → Bool,
          Unbounded.extInterpretation g op (fun a => x (Fin.cast h a)) = modGate 2 2 x :=
      ⟨φ (.gate 2), φ.arity_eq (.gate 2), fun x => hφ.interpret_eq (.gate 2) x⟩
    cases op with
    | ac op =>
      cases op with
      | not => exact absurd har (by decide)
      | and k =>
        cases har
        have h1 := hfun (fun _ => true)
        rw [Unbounded.extInterpretation_ac] at h1
        exact absurd h1 (by decide)
      | or k =>
        cases har
        have h1 := hfun (fun _ => true)
        rw [Unbounded.extInterpretation_ac] at h1
        exact absurd h1 (by decide)
    | gate k =>
      cases har
      exact hg (funext hfun)
  refine ⟨fun _ hno ⟨φ, hφ⟩ =>
      hno ⟨φ (.gate 2), φ.arity_eq (.gate 2), fun x => hφ.interpret_eq (.gate 2) x⟩,
    hext majority (fun h => absurd (congrFun h (fun _ => true)) (by decide)), fun m hm => ?_⟩
  refine hext (modGate m) fun h => ?_
  rcases m with _ | _ | m
  · exact absurd (congrFun h (fun _ => true)) (by decide)
  · exact absurd (congrFun h ![true, false]) (by decide)
  · have hlt : 2 < m + 2 := by omega
    have htrue : modGate (m + 2) 2 (fun _ => true) = true := by
      have hcard : (Finset.univ.filter fun _ : Fin 2 => true = true).card = 2 := by decide
      rw [modGate, hcard, Nat.mod_eq_of_lt hlt]
      decide
    have hfalse : modGate 2 2 (fun _ => true) = false := by decide
    exact Bool.noConfusion (htrue.symm.trans ((congrFun h (fun _ => true)).trans hfalse))

/-! ### Query and hypothesis-size analysis of `cikkLearner` for `P/poly` -/

/-- **Query and hypothesis-size analysis of `cikkLearner` for `P/poly` (subexponential regime, a
step of [CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 5.1, p. 10:19]; machine running time
and abstract Theorem 5.1 remain open on `#798` and `#4635`)**: certifies
accuracy (`.Learns`), query count (`QueriesAtMost`), and De Morgan hypothesis circuit size
(`complexity`), not Turing-machine running time. If a `P/poly`-natural property `C` is useful
against `PPoly`, then for every polynomially bounded target size `s`, inverse error `invErr`,
inverse confidence `invConf` (`≥ 1`), and every `ε > 0`, `cikkLearner` learns the functions of De
Morgan circuit complexity at most `s n` under the uniform distribution with error `1 / invErr n`,
confidence `1 - 1 / invConf n`, at most `2 ^ ⌊n ^ ε⌋₊` membership queries, and De Morgan
hypothesis complexity at most `2 ^ ⌊n ^ ε⌋₊`.

In this proof, largeness and usefulness drive `.Learns` for `cikkLearner`, `P/poly` constructivity
bounds `cikkLearner`'s output hypothesis size, and `QueriesAtMost` depends only on the parameter
schedule. -/
theorem exists_subexp_cikkLearner_PPoly_of_isNatural
    {C : ∀ n, Set (BooleanFunction n)}
    (hNat : IsNatural PPoly C) (hUse : IsUseful PPoly C)
    {s invErr invConf : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hErr : PolynomiallyBounded invErr) (hErrPos : ∀ n, 1 ≤ invErr n)
    (hConf : PolynomiallyBounded invConf) (hConfPos : ∀ n, 1 ≤ invConf n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ),
      (∀ m, D m ⊆ C m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | complexity interpretation (single f) ≤ s n}
          (1 / (invErr n : ℝ)) (1 / (invConf n : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ ⌊(n : ℝ) ^ ε⌋₊) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ ⌊(n : ℝ) ^ ε⌋₊ := by
  refine exists_subexp_cikkLearner_of_isNatural_aux hNat hs hErr hErrPos hConf hConfPos hε
    fun D a₀ r SL₀ hDC hr ha₀ hSL₀_poly hSL₀_le => ?_
  let SL : ℕ → ℕ := fun m => 280 * (m + SL₀ m + 1) ^ 3
  have hSL_poly : PolynomiallyBounded SL := by dsimp only [SL]; fun_prop
  have hUse_ev := (isUseful_PPoly_iff.1 hUse) SL hSL_poly
  filter_upwards [(tendsto_rootLen hr).eventually ha₀, (tendsto_rootLen hr).eventually hUse_ev] with
    n hlarge huse
  have hP_le : cikkPPolyBound n (rootLen r n) (Nat.clog 2 (invErr n))
      (natGap a₀ (rootLen r n)) (s n) ≤ SL (rootLen r n) := by
    rw [cikkPPolyBound_def]; dsimp only [SL]; have := hSL₀_le n; gcongr
  exact learns_cikkLearner_of_lt_complexity (s n) _ _ _ (natGap_density hlarge)
    (fun F hFD => hP_le.trans_lt (huse F (hDC _ hFD)))

/-- **Query and hypothesis-size analysis of `cikkLearner` for `P/poly` (quasipolynomial regime, a
step of [CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 5.1, p. 10:19]; machine running time
and abstract Theorem 5.1 remain open on `#798` and `#4635`)**: certifies
accuracy (`.Learns`), query count (`QueriesAtMost`), and De Morgan hypothesis circuit size
(`complexity`), not Turing-machine running time. If a `P/poly`-natural property `C` rules out De
Morgan circuits of subexponential size `2 ^ (ℓ ^ γ)` (`γ > 0`), then `cikkLearner` learns
polynomially bounded De Morgan circuits under the uniform distribution with quasipolynomial query
count and De Morgan hypothesis complexity `2 ^ (K * (⌊log₂(n + 2)⌋ + 1) ^ K)`.

In this proof, largeness and usefulness drive `.Learns` for `cikkLearner`, `P/poly` constructivity
bounds `cikkLearner`'s output hypothesis size, and `QueriesAtMost` depends only on the parameter
schedule. -/
theorem exists_quasipoly_cikkLearner_PPoly_of_isNatural
    {C : ∀ n, Set (BooleanFunction n)}
    (hNat : IsNatural PPoly C)
    {γ : ℝ} (hγ : 0 < γ)
    (hUseExp : ∀ᶠ ℓ in atTop, ∀ F ∈ C ℓ,
      (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) < (complexity interpretation (single F) : ℝ))
    {s invErr invConf : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hErr : PolynomiallyBounded invErr) (hErrPos : ∀ n, 1 ≤ invErr n)
    (hConf : PolynomiallyBounded invConf) (hConfPos : ∀ n, 1 ≤ invConf n) :
    ∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ) (K : ℕ),
      (∀ m, D m ⊆ C m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | complexity interpretation (single f) ≤ s n}
          (1 / (invErr n : ℝ)) (1 / (invConf n : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K) := by
  refine exists_quasipoly_cikkLearner_of_isNatural_aux hNat hγ hs hErr hErrPos hConf hConfPos
    fun D a₀ S₀ hDC ha₀ hℓ_poly hℓ_tend hS₀_poly hS₀_le => ?_
  let SBound : ℕ → ℕ := fun n => 280 * ((Nat.log 2 (n + 2) + 1) ^ ⌈2 / γ⌉₊ + S₀ n + 1) ^ 3
  have hS_poly : PolynomiallyBounded SBound := by dsimp only [SBound]; fun_prop
  filter_upwards [hℓ_tend.eventually ha₀, hℓ_tend.eventually hUseExp,
    eventually_poly_le_two_rpow_polylog hS_poly hγ] with n hlarge huse hS_rpow
  have hP_le : cikkPPolyBound n ((Nat.log 2 (n + 2) + 1) ^ ⌈2 / γ⌉₊) (Nat.clog 2 (invErr n))
      (natGap a₀ ((Nat.log 2 (n + 2) + 1) ^ ⌈2 / γ⌉₊)) (s n) ≤ SBound n := by
    rw [cikkPPolyBound_def]; dsimp only [SBound]; have := hS₀_le n; gcongr
  exact learns_cikkLearner_of_lt_complexity (s n) _ _ _ (natGap_density hlarge)
    fun F hFD => by
      exact_mod_cast ((Nat.cast_le.2 hP_le).trans hS_rpow).trans_lt (huse F (hDC _ hFD))

/-! ### Unconditional subexponential usefulness of Razborov's rank property against `AC⁰[2]` -/

/-- **Razborov's rank property is subexponentially useful against `AC⁰[2]`** at every fixed depth
`d` ([CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 5.3, p. 10:19]): with
`γ = 1 / (2 d + 3)`, eventually no depth-`d` `AC⁰[2]` circuit of size at most `2 ^ (ℓ ^ γ)`
computes a member of `Razborov.rankProperty Razborov.sliceLevel ℓ`. -/
theorem subexpUseful_AC0Mod_two_rankProperty (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ ℓ in atTop,
      ∀ G : Circuit Unbounded.extSignature ℓ 1, G.depth ≤ d →
        (G.size : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) →
        ∀ F ∈ Razborov.rankProperty Razborov.sliceLevel ℓ,
          ¬ G.Computes (Unbounded.extInterpretation (modGate 2)) (single F) := by
  let k : ℕ := 2 * (d + 1)
  let γ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hγ : 0 < γ := by positivity
  refine ⟨γ, hγ, ?_⟩
  have hpoly : PolynomiallyBounded fun j => (2005 * (j + 1) ^ k) ^ 2 := by fun_prop
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hpoly.eventually_lt_two_pow
  let L : ℕ := max L₀ (max 2 (2 ^ (k + 1) * 401 * 2 ^ k))
  filter_upwards [eventually_ge_atTop (100 * (L ^ (d + 1) + 1) ^ 2 + L)] with m hm G hGd hGs F hf
    hGc
  set j := Nat.findGreatest (fun ℓ => 100 * (ℓ ^ (d + 1) + 1) ^ 2 ≤ m + 1) m with hj
  have hPL : 100 * (L ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by omega
  have hLj : L ≤ j := Nat.le_findGreatest (by omega) hPL
  have hj1 : 1 ≤ j := by omega
  have hjm : 100 * (j ^ (d + 1) + 1) ^ 2 ≤ m + 1 :=
    hj ▸ Nat.findGreatest_spec (P := fun ℓ => 100 * (ℓ ^ (d + 1) + 1) ^ 2 ≤ m + 1) (m := L)
      (by omega) hPL
  have hQ : m + 1 ≤ 100 * ((j + 1) ^ (d + 1) + 1) ^ 2 + 1 := by
    rcases Nat.lt_or_ge j m with hlt | hge
    · have := Nat.findGreatest_is_greatest
        (P := fun ℓ => 100 * (ℓ ^ (d + 1) + 1) ^ 2 ≤ m + 1)
        (n := m) (k := j + 1) (by rw [← hj]; omega) (by omega)
      simp only [not_le] at this
      omega
    · have h1 : j + 1 ≤ (j + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
      have h2 : (j + 1) ^ (d + 1) + 1 ≤ ((j + 1) ^ (d + 1) + 1) ^ 2 :=
        Nat.le_self_pow (by omega) _
      omega
  have hm_le : m + 1 ≤ 401 * (j + 1) ^ k := by
    set w := (j + 1) ^ (d + 1)
    have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (Nat.succ_pos j)
    have hsq : w ^ 2 = (j + 1) ^ k := by
      dsimp only [w, k]
      rw [← pow_mul, mul_comm 2 (d + 1)]
    have h401 : 100 * (w + 1) ^ 2 + 1 ≤ 401 * w ^ 2 := by nlinarith
    exact hQ.trans (hsq ▸ h401)
  have hm_pow : 2 ^ (k + 1) * m ≤ j ^ (k + 1) := by
    have hj_big : 2 ^ (k + 1) * 401 * 2 ^ k ≤ j := by omega
    calc 2 ^ (k + 1) * m
        ≤ 2 ^ (k + 1) * (401 * (j + 1) ^ k) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ (k + 1) * (401 * (2 * j) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
      _ = (2 ^ (k + 1) * 401 * 2 ^ k) * j ^ k := by rw [Nat.mul_pow]; ring
      _ ≤ j * j ^ k := Nat.mul_le_mul_right _ hj_big
      _ = j ^ (k + 1) := by rw [pow_succ']
  have hm_gamma_le : (m : ℝ) ^ γ ≤ (j : ℝ) / 2 := by
    have hpow_r : (m : ℝ) ≤ ((j : ℝ) / 2) ^ (k + 1 : ℕ) := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      cast_linarith
    calc (m : ℝ) ^ γ
        ≤ (((j : ℝ) / 2) ^ (k + 1 : ℕ)) ^ γ :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hpow_r hγ.le
      _ = (((j : ℝ) / 2) ^ ((k + 1 : ℕ) : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = (j : ℝ) / 2 := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
  have hfac_lt : (5 * (m + 1) : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 2) := by
    have hsq_nat : (5 * (m + 1)) ^ 2 < 2 ^ j :=
      (Nat.pow_le_pow_left (by omega : 5 * (m + 1) ≤ 2005 * (j + 1) ^ k) 2).trans_lt
        (hL₀ j (by omega))
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    exact_mod_cast hsq_nat
  rw [Razborov.rankProperty_apply] at hf
  have htrade_r : (2 : ℝ) * (2 : ℝ) ^ j ≤ (5 * (m + 1) : ℝ) * (G.size : ℝ) := by
    exact_mod_cast Razborov.two_mul_two_pow_le_size_of_mem_rankTest_sliceLevel hj1 hjm hf hGc
      (hGd.trans (Nat.le_succ d))
  have hprod_lt : (5 * (m + 1) : ℝ) * (G.size : ℝ) < (2 : ℝ) ^ j := by
    have hGs' : (G.size : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2) :=
      hGs.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_gamma_le)
    calc (5 * (m + 1) : ℝ) * (G.size : ℝ)
        ≤ (5 * (m + 1) : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hGs' (by positivity)
      _ < (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
          mul_lt_mul_of_pos_right hfac_lt (by positivity)
      _ = (2 : ℝ) ^ j := by
          rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]

-- Positive unconditional instantiation witness at `AC0Mod 2` (`φ = Signature.Hom.id _`) for both
-- `exists_subexp_cikkLearner_constDepth_of_isNatural` and
-- `exists_quasipoly_cikkLearner_constDepth_of_isNatural` via `Razborov.rankProperty`.
private example (d : ℕ) :
    (∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ),
      (∀ m, D m ⊆ Razborov.rankProperty Razborov.sliceLevel m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | ∃ Cn : Circuit Unbounded.extSignature n 1,
            Cn.Computes (Unbounded.extInterpretation (modGate 2)) (single f) ∧
            Cn.depth ≤ d ∧ Cn.size ≤ n ^ 2}
          (1 / ((n + 1 : ℕ) : ℝ)) (1 / ((n + 1 : ℕ) : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊) ∧
    (∃ (D : ∀ ℓ, Set (BooleanFunction ℓ)) (ℓ g e h : ℕ → ℕ) (K : ℕ),
      (∀ m, D m ⊆ Razborov.rankProperty Razborov.sliceLevel m) ∧
      ∀ᶠ n in atTop,
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).Learns
          (cikkSeed n (ℓ n) (e n) (g n) (h n))
          {f | ∃ Cn : Circuit Unbounded.extSignature n 1,
            Cn.Computes (Unbounded.extInterpretation (modGate 2)) (single f) ∧
            Cn.depth ≤ d ∧ Cn.size ≤ n ^ 2}
          (1 / ((n + 1 : ℕ) : ℝ)) (1 / ((n + 1 : ℕ) : ℝ)) ∧
        (cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n)))).QueriesAtMost
          (2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) ∧
        ∀ (f : BooleanFunction n) (ω),
          complexity interpretation (single
            ((cikkLearner n (ℓ n) (e n) (g n) (h n) (truthTableTest (D (ℓ n))) ω).eval f)) ≤
            2 ^ (K * (Nat.log 2 (n + 2) + 1) ^ K)) :=
  ⟨exists_subexp_cikkLearner_constDepth_of_isNatural (Signature.Hom.id _)
      (Razborov.isNatural_PPoly_rankProperty Razborov.sliceLevel)
      Razborov.isUseful_AC0Mod_two_rankProperty d
      (s := fun n => n ^ 2) (invErr := fun n => n + 1) (invConf := fun n => n + 1)
      (by fun_prop) (by fun_prop) (fun _ => Nat.le_add_left 1 _)
      (by fun_prop) (fun _ => Nat.le_add_left 1 _) (ε := 1 / 2) (by norm_num),
    exists_quasipoly_cikkLearner_constDepth_of_isNatural (Signature.Hom.id _)
      (Razborov.isNatural_PPoly_rankProperty Razborov.sliceLevel)
      subexpUseful_AC0Mod_two_rankProperty d
      (s := fun n => n ^ 2) (invErr := fun n => n + 1) (invConf := fun n => n + 1)
      (by fun_prop) (by fun_prop) (fun _ => Nat.le_add_left 1 _)
      (by fun_prop) (fun _ => Nat.le_add_left 1 _)⟩

end Cslib.Circuits.Boolean.NaturalProof
