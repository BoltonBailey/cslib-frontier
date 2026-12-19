/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Generator
public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.MCSP.ZeroErrorAverageCase
public import Mathlib.Data.Nat.Log
import Cslib.Crypto.Primitives.PRG.Basic
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rudich's conjecture (`NP/poly`-natural proofs barrier) and average-case `MCSP` barriers

Steven Rudich [Rudich1997] strengthened the Razborov–Rudich natural proofs framework
[RazborovRudich1997] from deterministic constructivity (`P/poly`) to nondeterministic
constructivity, conjecturing that no nondeterministically constructive natural property is useful
against `P/poly`. In this module, `Cslib.Circuits.Boolean.NaturalProof.RudichConjecture` formalizes
the **`NP/poly` (polynomial advice, almost-everywhere usefulness against `P/poly`)** variant of
Rudich's demi-bit / no-`NP/poly`-natural-proofs conjecture (`∀ C, IsNatural (NPPoly encBits) C →
¬ IsUseful PPoly C`).

## Source-to-Lean mapping

* `Cslib.Circuits.Boolean.Rudich.IsNondetCircuitTest`, `oneSidedAdvantage`, `SecureOneSided`,
  `IsSubexponentiallyNondetSecure`: formalize nondeterministic De Morgan circuit tests and Rudich's
  one-sided subexponential super-bit security (`2 ≤ d`) [Rudich1997, Sections 2–3].
* `Cslib.Circuits.Boolean.NaturalProof.RudichConjecture`: formalizes the `NP/poly`-natural proofs
  barrier (`NPPoly encBits` constructivity, `IsLarge`, and almost-everywhere `IsUseful PPoly`).
  Note that Rudich's original title [Rudich1997] (*Super-Bits, Demi-Bits, and NP/qpoly-Natural
  Proofs*) uses quasipolynomial advice `NP/qpoly` (`2^(polylog N)`), whereas `RudichConjecture`
  here uses polynomial advice `NP/poly` matching the library's `NPPoly` interface and the super-bit
  GGM barrier `rudichConjecture_of_nondetPRG`.
* [Ilango2025] motivates the conditional barriers below. We use the polynomial-advice
  formulation above and make no claim of an exact correspondence with that report.

The first group derives `RudichConjecture` from a generator hypothesis. The second assumes it.

1. **Super-bit PRG foundation (`Cslib.Circuits.Boolean.Rudich`, `rudichConjecture_of_nondetPRG`):**
   - `Rudich.IsNondetCircuitTest`, `Rudich.oneSidedAdvantage`, `Rudich.SecureOneSided`, and
     `Rudich.IsSubexponentiallyNondetSecure` formalize nondeterministic circuit tests and Rudich's
     one-sided subexponential super-bit security (`2 ≤ d`).
   - Extending the GGM hybrid reduction to one-sided nondeterministic advantage proves
     `rudichConjecture_of_nondetPRG`: polynomial-size length-doubling PRGs satisfying
     `Rudich.IsSubexponentiallyNondetSecure G d` imply `RudichConjecture`.
2. **`GapMCSP` and average-case `MCSP` barriers under `RudichConjecture`:**
   - `RudichConjecture.not_exists_dense_NPPoly_hardCertifier`: no `NP/poly` language can
     simultaneously accept only truth tables of complexity exceeding a super-polynomial threshold
     `s` and accept at least a `2 ^ (-c * n) = 1 / poly(2 ^ n)` fraction of `2 ^ n`-bit truth
     tables eventually.
   - `RudichConjecture.gapMCSP_notMem_promiseClass_coNPPoly`: for any super-polynomial `s₁ ≤ s₂`
     with `{f | s₂ n < complexity f}` large (in particular `s₂ n ≤ 2 ^ n / (5 * n)`),
     `GapMCSP s₁ s₂ h ∉ promiseClass (coNPPoly encBits)`.
   - `RudichConjecture.not_solvesOnAverage_MCSP_of_certHard_mem_NPPoly`: connecting directly to
     `Cslib.MCSP.SolvesOnAverage` (`ZeroErrorAverageCase.lean`), no zero-error average-case decider
     for `MCSP[s]` with unknown fraction at most `1 / 3` at any super-polynomial threshold
     `s n ≤ 2 ^ n / (5 * n)` has its certified-hard language in `NP/poly`.

## Main definitions

* `Cslib.Circuits.Boolean.Rudich.IsNondetCircuitTest`,
  `Cslib.Circuits.Boolean.Rudich.oneSidedAdvantage`,
  `Cslib.Circuits.Boolean.Rudich.SecureOneSided`,
  `Cslib.Circuits.Boolean.Rudich.IsSubexponentiallyNondetSecure`:
  nondeterministic circuit tests and Rudich's one-sided subexponential super-bit security
  [Rudich1997].
* `Cslib.Circuits.Boolean.NaturalProof.RudichConjecture`: no `NP/poly`-natural property is useful
  against `P/poly` [Rudich1997; Ilango2025] (tracked in `#1774`).

## Main results

* `Cslib.Circuits.Boolean.Rudich.IsSubexponentiallyNondetSecure.isSubexponentiallySecure_succ`:
  one-sided nondeterministic security at exponent `d` implies two-sided deterministic security at
  exponent `d + 1`.
* `Cslib.Circuits.Boolean.Rudich.secureOneSided_nondet_truthTableGenerator_booleanFamily`:
  one-sided GGM hybrid reduction for nondeterministic circuit tests.
* `Cslib.Circuits.Boolean.NaturalProof.rudichConjecture_of_nondetPRG`: super-bit PRGs imply
  `RudichConjecture`.
* `Cslib.Circuits.Boolean.NaturalProof.RudichConjecture.not_exists_dense_NPPoly_hardCertifier`,
  `Cslib.Circuits.Boolean.NaturalProof.RudichConjecture.gapMCSP_notMem_promiseClass_coNPPoly`,
  `RudichConjecture.not_solvesOnAverage_MCSP_of_certHard_mem_NPPoly`:
  conditional `MCSP`, `GapMCSP`, and zero-error average-case `MCSP` barriers under
  `RudichConjecture`.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*, Section 4][RazborovRudich1997]
* [S. Rudich, *Super-Bits, Demi-Bits, and NP/qpoly-Natural Proofs*][Rudich1997]
* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
* [R. Ilango, *The Oracle Derandomization Hypothesis is False (And More) Assuming No Natural
  Proofs*, ECCC TR25-190][Ilango2025]
-/

public section

namespace Cslib.Circuits.Boolean.Rudich

open Filter Finset Function Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.NaturalProof Cslib.Complexity Cslib.Crypto Cslib.MCSP
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators NNReal

/-! ### 1. Nondeterministic circuit tests and Rudich's one-sided super-bit security -/

/-- **Nondeterministic De Morgan circuit tests of size `t`** [Rudich1997]: a deterministic test
`D : BitString m → Bool` computed by a De Morgan circuit `C` of size at most `t` with at most `t`
existential witness bits: `D x = true ↔ ∃ w : BitString k, C(x, w) = true`. -/
@[expose] def IsNondetCircuitTest {m : ℕ} (t : ℕ) (adversary : PRG.Adversary (BitString m)) :
    Prop :=
  ∃ (k : ℕ) (C : Circuit signature (m + k) 1),
    k ≤ t ∧ C.size ≤ t ∧
    adversary = fun x => PMF.pure (decide (∃ w : BitString k,
      C.eval interpretation (Fin.append x w) 0 = true))

/-- Every deterministic circuit test is a nondeterministic circuit test (with `0` witness bits). -/
theorem IsNondetCircuitTest.of_isCircuitTest {m t : ℕ} {adv : PRG.Adversary (BitString m)}
    (h : PRG.IsCircuitTest t adv) : IsNondetCircuitTest t adv := by
  obtain ⟨C, hCsize, rfl⟩ := (PRG.isCircuitTest_iff_exists_circuit adv).1 h
  refine ⟨0, C.mapInputs (Fin.cast (Nat.add_zero m)), Nat.zero_le t,
    by simpa using hCsize, ?_⟩
  funext x
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · intro hx
    refine ⟨Fin.elim0, ?_⟩
    have hcomp : Fin.append x Fin.elim0 ∘ Fin.cast (Nat.add_zero m) = x :=
      funext fun i => Fin.append_left x Fin.elim0 i
    simpa only [Circuit.eval_mapInputs, hcomp] using hx
  · rintro ⟨w, hw⟩
    have hcomp : Fin.append x w ∘ Fin.cast (Nat.add_zero m) = x :=
      funext fun i => Fin.append_left x w i
    simpa only [Circuit.eval_mapInputs, hcomp] using hw

/-- **One-sided PRG distinguishing advantage** [Rudich1997, Sections 2–3]: the excess probability
with which `adversary` accepts a uniformly random output over a generated output `G s`,
`Pr_{y ~ U}[adversary y = true] - Pr_{s}[adversary (G s) = true]`.

Unlike the two-sided absolute advantage `Cslib.Crypto.PRG.Generator.advantage`, this signed
difference does not reward a nondeterministic test for guessing the seed and accepting outputs in
the range of `G` (for `G.rangeAdversary`, `oneSidedAdvantage G G.rangeAdversary ≤ 0`). -/
@[expose] noncomputable def oneSidedAdvantage {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : PRG.Generator Seed Output) (adversary : PRG.Adversary Output) : ℝ :=
  (PRG.Generator.idealExperiment adversary true).toReal -
    (G.realExperiment adversary true).toReal

/-- Concrete one-sided security against admissible adversaries [Rudich1997, Sections 2–3]:
every admissible test accepts uniform outputs with probability exceeding its acceptance probability
on generated outputs by at most `ε`. -/
@[expose] def SecureOneSided {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : PRG.Generator Seed Output) (Admissible : PRG.Adversary Output → Prop)
    (ε : ℝ≥0) : Prop :=
  ∀ adversary, Admissible adversary → oneSidedAdvantage G adversary ≤ ε

/-- Enlarging the allowed one-sided advantage preserves `SecureOneSided`. -/
theorem SecureOneSided.mono {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {G : PRG.Generator Seed Output} {Admissible : PRG.Adversary Output → Prop} {ε δ : ℝ≥0}
    (h : SecureOneSided G Admissible ε) (hεδ : ε ≤ δ) :
    SecureOneSided G Admissible δ :=
  fun adv ha => (h adv ha).trans (by exact_mod_cast hεδ)

/-- One-sided security against a larger adversary class implies one-sided security against any
subclass. -/
theorem SecureOneSided.of_admissible {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {G : PRG.Generator Seed Output} {Admissible Restricted : PRG.Adversary Output → Prop}
    {ε : ℝ≥0} (h : SecureOneSided G Admissible ε)
    (hsub : ∀ adv, Restricted adv → Admissible adv) :
    SecureOneSided G Restricted ε :=
  fun adv ha => h adv (hsub adv ha)

/-- **Rudich's one-sided subexponential super-bit security** [Rudich1997, Sections 2–3]: for an
exponent denominator `d ≥ 2` (so `0 < 1 / d ≤ 1 / 2`), a family of length-doubling generators
`G k : BitString k → BitString (2 * k)` resists nondeterministic circuit tests of size `S = 2 ^ m`
with one-sided advantage `Pr_{y ~ U}[T y = true] - Pr_s[T (G k s) = true] ≤ 1 / S` whenever
`m ^ d ≤ k`, for all sufficiently large seed lengths `k`.

Both one-sidedness and `2 ≤ d` are essential:
* under two-sided advantage, the range test `y ↦ ∃ s, G k s = y` is an admissible nondeterministic
  circuit test of size `complexity (G k) + O(k)` with two-sided advantage at least `1 - 2 ^ (-k)`,
  so two-sided nondeterministic security is unsatisfiable for every polynomial-size generator
  family, whereas the range test has one-sided advantage at most `0`;
* for `d ≤ 1`, the side condition `m ^ d ≤ k` allows `m = k` (and arbitrary `m` when `d = 0`),
  which is refuted unconditionally for every generator family by the `(8 * k + 5)`-gate
  deterministic test rejecting two outputs `G k s₀, G k s₁` (one-sided advantage
  `≥ 2 / 2 ^ k - 2 / 2 ^ (2 * k) > 1 / 2 ^ k`).

For deterministic De Morgan circuit tests (closed under negation with one `NOT` gate), this implies
two-sided subexponential security at exponent `d + 1`
(`IsSubexponentiallyNondetSecure.isSubexponentiallySecure_succ`). -/
@[expose] def IsSubexponentiallyNondetSecure
    (G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))) (d : ℕ) : Prop :=
  2 ≤ d ∧ ∀ᶠ k in atTop, ∀ m, m ^ d ≤ k →
    SecureOneSided (G k) (IsNondetCircuitTest (2 ^ m)) (2 ^ m)⁻¹

private theorem oneSidedAdvantage_pure_not {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    (G : PRG.Generator Seed Output) (test : Output → Bool) :
    oneSidedAdvantage G (fun y => PMF.pure (!test y)) =
      -oneSidedAdvantage G (fun y => PMF.pure (test y)) := by
  rw [oneSidedAdvantage, oneSidedAdvantage, PRG.Generator.toReal_idealExperiment_pure,
    PRG.Generator.toReal_realExperiment_pure, PRG.Generator.toReal_idealExperiment_pure,
    PRG.Generator.toReal_realExperiment_pure]
  have hOut : (dens {y : Output | test y = true} : ℝ) +
      dens {y : Output | (!test y) = true} = 1 := by
    have h := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset Output))
      fun y => test y = true
    have h' : dens {y : Output | test y = true} + dens {y : Output | (!test y) = true} = 1 := by
      simpa only [Bool.not_eq_true', Bool.not_eq_true, dens_univ] using h
    exact_mod_cast h'
  have hSeed : (dens {z : Seed | test (G z) = true} : ℝ) +
      dens {z : Seed | (!test (G z)) = true} = 1 := by
    have h := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset Seed))
      fun z => test (G z) = true
    have h' : dens {z : Seed | test (G z) = true} +
        dens {z : Seed | (!test (G z)) = true} = 1 := by
      simpa only [Bool.not_eq_true', Bool.not_eq_true, dens_univ] using h
    exact_mod_cast h'
  linarith

/-- One-sided subexponential nondeterministic security at exponent `d` (which carries `2 ≤ d`)
implies two-sided subexponential deterministic security at exponent `d + 1` (automatically
satisfying `2 ≤ d + 1`, avoiding the vacuous `d ≤ 1` regime of `PRG.IsSubexponentiallySecure`):
deterministic De Morgan circuits are closed under negation at the cost of one `NOT` gate
(`2 ^ m + 1 ≤ 2 ^ (m + 1)`), and `(m + 1) ^ d ≤ k` eventually whenever `m ^ (d + 1) ≤ k`. -/
theorem IsSubexponentiallyNondetSecure.isSubexponentiallySecure_succ
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (h : IsSubexponentiallyNondetSecure G d) : PRG.IsSubexponentiallySecure G (d + 1) := by
  filter_upwards [h.2, eventually_ge_atTop (max 1 ((2 ^ d) ^ d))] with k hk hkge m hm
  have hm1 : (m + 1) ^ d ≤ k := by
    by_cases hlt : m < 2 ^ d
    · exact (Nat.pow_le_pow_left hlt d).trans (le_trans (le_max_right _ _) hkge)
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp only [pow_zero]
        exact le_trans (le_max_left _ _) hkge
      · have hm_ge : 2 ^ d ≤ m := Nat.le_of_not_lt hlt
        have h1m : 1 ≤ m := (Nat.one_le_two_pow (n := d)).trans hm_ge
        calc (m + 1) ^ d ≤ (2 * m) ^ d := Nat.pow_le_pow_left (by omega) d
          _ = 2 ^ d * m ^ d := mul_pow 2 m d
          _ ≤ m * m ^ d := Nat.mul_le_mul_right _ hm_ge
          _ = m ^ (d + 1) := by rw [pow_succ']
          _ ≤ k := hm
  have hsec := hk (m + 1) hm1
  have hpow_le : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := m)
    omega
  have herr : ((((2 : ℝ≥0) ^ (m + 1))⁻¹ : ℝ≥0) : ℝ) ≤ ((((2 : ℝ≥0) ^ m)⁻¹ : ℝ≥0) : ℝ) := by
    exact_mod_cast inv_anti₀ (by positivity : (0 : ℝ≥0) < 2 ^ m)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ m))
  rintro _ ⟨test, htest, rfl⟩
  have hpos : oneSidedAdvantage (G k) (fun x => PMF.pure (test x)) ≤
      ((((2 : ℝ≥0) ^ m)⁻¹ : ℝ≥0) : ℝ) :=
    (hsec _ (IsNondetCircuitTest.of_isCircuitTest
      ⟨test, htest.trans (Nat.le_trans (Nat.le_succ _) hpow_le), rfl⟩)).trans herr
  have hneg : oneSidedAdvantage (G k) (fun x => PMF.pure (!test x)) ≤
      ((((2 : ℝ≥0) ^ m)⁻¹ : ℝ≥0) : ℝ) :=
    (hsec _ (IsNondetCircuitTest.of_isCircuitTest
      ⟨fun x => !test x, (complexity_not_le test).trans ((Nat.add_le_add_right htest 1).trans
        hpow_le), rfl⟩)).trans herr
  rw [oneSidedAdvantage_pure_not] at hneg
  rw [PRG.Generator.advantage, abs_sub_le_iff]
  dsimp only [oneSidedAdvantage] at hpos hneg
  constructor <;> linarith

/-! ### 2. One-sided GGM hybrid reduction for nondeterministic circuit tests -/

/-- **Nondeterministic circuits for `NP/poly`**: every language `L ∈ NPPoly encBits` is decided at
every input length `N` by a nondeterministic De Morgan circuit of witness length and gate count
polynomially bounded in `N`. -/
theorem exists_nondetCircuit_of_mem_NPPoly {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ NPPoly encBits) :
    ∃ (b : ℕ → ℕ), PolynomiallyBounded b ∧
      ∀ N : ℕ, ∃ (k : ℕ) (C : Circuit signature (N + k) 1),
        k ≤ b N ∧ C.size ≤ b N ∧
        ∀ x : BitString N,
          L.slice N x = decide (∃ w : BitString k,
            C.eval interpretation (Fin.append x w) 0 = true) := by
  classical
  obtain ⟨adv, hadv, B, hB, hLB⟩ := hL
  obtain ⟨q, V, hV_pt, hVB⟩ := mem_NP.1 hB
  obtain ⟨K, hK_PPoly, hVK⟩ := PPoly.exists_of_polyTime hV_pt
  let aLen : ℕ → ℕ := fun N => (adv N).length
  have haLen : PolynomiallyBounded aLen := hadv
  let pairLen : ℕ → ℕ := fun N => 2 * aLen N + 1 + N
  let witLen : ℕ → ℕ := fun N => q.eval (pairLen N)
  have hpairLen : PolynomiallyBounded pairLen := by fun_prop
  have hwitLen : PolynomiallyBounded witLen :=
    (PolynomiallyBounded.polynomial_eval q).comp hpairLen
  let fullLen : ℕ → ℕ := fun N => 2 * pairLen N + 1 + witLen N
  have hfullLen : PolynomiallyBounded fullLen := by fun_prop
  have hKsize : PolynomiallyBounded fun N =>
      complexity interpretation (single (K.slice (fullLen N))) :=
    hK_PPoly.comp hfullLen
  let b : ℕ → ℕ := fun N =>
    max (witLen N) (complexity interpretation (single (K.slice (fullLen N))) + 4)
  have hb : PolynomiallyBounded b :=
    PolynomiallyBounded.mono_of_le (g := fun N => witLen N +
      (complexity interpretation (single (K.slice (fullLen N))) + 4)) (by fun_prop)
      fun N => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  refine ⟨b, hb, fun N => ?_⟩
  let aBits : BitString (2 * aLen N + 1) := BitString.ofList (2 * aLen N + 1) (delimit (adv N))
  have haBits : List.ofFn aBits = delimit (adv N) := BitString.ofFn_ofList (length_delimit (adv N))
  let P0 : ℕ := 2 * aLen N + 1
  let ρPre : Fin (pairLen N + witLen N) → Fin (N + witLen N) ⊕ Bool := fun i =>
    if h : i.val < P0 then .inr (aBits ⟨i.val, h⟩)
    else .inl ⟨i.val - P0, by have := i.isLt; dsimp only [pairLen, P0] at *; omega⟩
  let fN : BooleanFunction (N + witLen N) :=
    fun y => framedSlice K (pairLen N) (witLen N) (substitute ρPre y)
  have hfN_comp : complexity interpretation (single fN) ≤
      complexity interpretation (single (K.slice (fullLen N))) + 4 := by
    have h1 := complexity_substitute_le ρPre (framedSlice K (pairLen N) (witLen N))
    have h2 : complexity interpretation (single (framedSlice K (pairLen N) (witLen N))) ≤
        complexity interpretation (single (K.slice (fullLen N))) + 2 :=
      complexity_substitute_le (frameWiring (pairLen N) (witLen N)) (K.slice (fullLen N))
    exact h1.trans (Nat.add_le_add_right h2 2)
  obtain ⟨C, hCcomp, hCsize⟩ := complexity_le_iff.1 hfN_comp
  refine ⟨witLen N, C, le_max_left _ _, hCsize.trans (le_max_right _ _), fun x => ?_⟩
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, decide_eq_true_iff]
  have hL1 := hLB (List.ofFn x)
  simp only [encBits_apply, List.length_ofFn] at hL1
  rw [show (List.ofFn x ∈ L) ↔ (adv N, List.ofFn x) ∈ B from hL1]
  rw [hVB (adv N, List.ofFn x)]
  have hpairEq : (encProd encBits encBits (adv N, List.ofFn x)).length = pairLen N := by
    simp [aLen, pairLen]
  rw [hpairEq]
  have hsub (wVec : BitString (witLen N)) :
      substitute ρPre (Fin.append x wVec) = Fin.append (Fin.append aBits x) wVec := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · rw [Fin.append_left]
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) i₁
      · rw [Fin.append_left]
        have hlt : j₁.val < P0 := j₁.isLt
        simp only [substitute, ρPre, Fin.val_castAdd, hlt, ↓reduceDIte, Sum.elim_inr, id_eq]
      · rw [Fin.append_right]
        have hge : ¬ (Fin.castAdd (witLen N) (Fin.natAdd (2 * aLen N + 1) j₂)).val < P0 := by
          simp only [Fin.val_castAdd, Fin.val_natAdd, P0]; omega
        simp only [substitute, ρPre, hge, ↓reduceDIte, Sum.elim_inl]
        have hidx : (⟨(Fin.castAdd (witLen N) (Fin.natAdd (2 * aLen N + 1) j₂)).val - P0, by
            simp only [Fin.val_castAdd, Fin.val_natAdd, P0]; omega⟩ : Fin (N + witLen N)) =
            Fin.castAdd (witLen N) j₂ := by
          ext; simp only [Fin.val_castAdd, Fin.val_natAdd, P0]; omega
        rw [hidx, Fin.append_left]
    · rw [Fin.append_right]
      have hge : ¬ (Fin.natAdd (pairLen N) i₂).val < P0 := by
        simp only [Fin.val_natAdd, pairLen, P0]; omega
      simp only [substitute, ρPre, hge, ↓reduceDIte, Sum.elim_inl]
      have hidx : (⟨(Fin.natAdd (pairLen N) i₂).val - P0, by
          simp only [Fin.val_natAdd, pairLen, P0]; omega⟩ : Fin (N + witLen N)) =
          Fin.natAdd N i₂ := by
        ext; simp only [Fin.val_natAdd, pairLen, P0]; omega
      rw [hidx, Fin.append_right]
  have hofPair : List.ofFn (Fin.append aBits x) =
      encProd encBits encBits (adv N, List.ofFn x) := by
    rw [encProd_apply, encBits_apply, encBits_apply, ← haBits]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    by_cases hjp : j < 2 * aLen N + 1
    · rw [List.getElem_append_left (by simp [hjp]), List.getElem_ofFn]
      exact Fin.append_left aBits x ⟨j, hjp⟩
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hidx : (⟨j, hj⟩ : Fin (2 * aLen N + 1 + N)) =
          Fin.natAdd (2 * aLen N + 1) ⟨j - (2 * aLen N + 1), by omega⟩ := by
        ext; simp only [Fin.val_natAdd]; omega
      rw [hidx, Fin.append_right]
      simp
  constructor
  · rintro ⟨w, hwlen, hVw⟩
    let wVec : BitString (witLen N) := BitString.ofList (witLen N) w
    have hwOf : List.ofFn wVec = w := BitString.ofFn_ofList hwlen
    refine ⟨wVec, ?_⟩
    rw [Circuit.computes_single_iff.1 hCcomp (Fin.append x wVec)]
    change framedSlice K (pairLen N) (witLen N) (substitute ρPre (Fin.append x wVec)) = true
    rw [hsub wVec, framedSlice_append_eq_true, hofPair, hwOf]
    exact (hVK _).1 hVw
  · rintro ⟨wVec, hCw⟩
    rw [Circuit.computes_single_iff.1 hCcomp (Fin.append x wVec)] at hCw
    change framedSlice K (pairLen N) (witLen N) (substitute ρPre (Fin.append x wVec)) = true at hCw
    rw [hsub wVec, framedSlice_append_eq_true, hofPair] at hCw
    exact ⟨List.ofFn wVec, List.length_ofFn, (hVK _).2 hCw⟩

private theorem isNondetCircuitTest_comp {r m w t : ℕ}
    (g : BitString r → BitString m) (C : Circuit signature (m + w) 1)
    (htw : w ≤ t) (htc : complexity interpretation g + C.size ≤ t) :
    IsNondetCircuitTest t (fun y => PMF.pure (decide (∃ u : BitString w,
      C.eval interpretation (Fin.append (g y) u) 0 = true))) := by
  obtain ⟨Cg, hCgcomp, hCgsize⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := g)
  let Cpad : Circuit signature (r + w) (m + w) :=
    (Cg.mapInputs (Fin.castAdd w)).append (Circuit.wiring signature (Fin.natAdd r))
  refine ⟨w, C.comp Cpad, htw, ?_, ?_⟩
  · simp only [Circuit.size_comp, Cpad, Circuit.size_append, Circuit.mapInputs_size,
      Circuit.size_wiring, add_zero, hCgsize]
    omega
  · funext y
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    refine exists_congr fun u => ?_
    rw [Circuit.eval_comp]
    have hev : Cpad.eval interpretation (Fin.append y u) = Fin.append (g y) u := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Cpad, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs]
        have hcomp : Fin.append y u ∘ Fin.castAdd w = y := funext fun a => Fin.append_left y u a
        rw [hcomp, hCgcomp]
      · simp [Cpad, Circuit.eval_append, Fin.append_right]
    rw [hev]

private theorem nondetExpect_comp_apply_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    [NeZero k] (F : (ι → Bool) → ℝ) :
    𝔼 L : ι → BitString k, F (fun x => L x 0) = 𝔼 f, F f := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let e : (ι → Fin (k' + 1) → Bool) ≃ (ι → Bool) × (ι → Fin k' → Bool) :=
    (Equiv.arrowCongr (Equiv.refl ι) (Fin.consEquiv fun _ => Bool).symm).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  exact (Fintype.expect_equiv e _ _ fun _ => rfl).trans
    (Fintype.expect_comp_fst (β := ι → Fin k' → Bool) F)

private def nondetLeaves {k n : ℕ} (G : PRG.Generator (BitString k) (BitString (2 * k)))
    (j m : ℕ) (h : j + m = n) (labels : BitString j → BitString k) (x : BitString n) :
    BitString k :=
  GGM.evalBits G (labels fun i : Fin j => x ⟨i, by omega⟩) fun i : Fin m => x ⟨j + i, by omega⟩

private def nondetReshape {k j : ℕ} :
    (BitString j → BitString (2 * k)) ≃ (BitString (j + 1) → BitString k) :=
  ((Equiv.piCongrRight fun _ : BitString j => (BitString.blocksEquiv (m := 2) (k := k)).trans
    (Equiv.arrowCongr finTwoEquiv (Equiv.refl (BitString k)))).trans
    (Equiv.curry (BitString j) Bool (BitString k)).symm).trans
    (Equiv.arrowCongr ((Fin.snocEquiv fun _ : Fin (j + 1) => Bool).symm.trans
      (Equiv.prodComm _ _)).symm (Equiv.refl (BitString k)))

private theorem nondetReshape_apply {k j : ℕ} (Y : BitString j → BitString (2 * k))
    (p : BitString (j + 1)) :
    nondetReshape Y p = BitString.block (Y (Fin.init p)) (finTwoEquiv.symm (p (Fin.last j))) :=
  rfl

private theorem nondetLeaves_succ {k n j m : ℕ}
    (G : PRG.Generator (BitString k) (BitString (2 * k)))
    (h : j + (m + 1) = n) (labels : BitString j → BitString k) :
    nondetLeaves G j (m + 1) h labels =
      nondetLeaves G (j + 1) m (by omega) (nondetReshape fun q => G (labels q)) := by
  funext x
  rw [nondetLeaves, GGM.evalBits_succ]
  exact congrArg (GGM.evalBits G _)
    (funext fun i => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega)))

private noncomputable def nondetHybridProb {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : BitString (2 ^ n) → Bool)
    (j m : ℕ) (h : j + m = n) : ℝ :=
  𝔼 labels : BitString j → BitString k,
    if D (truthTable n fun x => nondetLeaves G j m h labels x 0) then 1 else 0

private theorem nondetHybridProb_zero {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : BitString (2 ^ n) → Bool) :
    nondetHybridProb G D 0 n (zero_add n) =
      ((PRG.truthTableGenerator (GGM.booleanFamily G n)).realExperiment
        (fun T => PMF.pure (D T)) true).toReal := by
  rw [PRG.Generator.toReal_realExperiment_pure, ← Fintype.expect_boole, nondetHybridProb]
  refine Fintype.expect_equiv (Equiv.funUnique (BitString 0) (BitString k)) _ _ fun L => ?_
  have hx (x : BitString n) : nondetLeaves G 0 n (zero_add n) L x =
      GGM.evalBits G (Equiv.funUnique (BitString 0) (BitString k) L) x :=
    congrArg₂ (GGM.evalBits G) (congrArg L (Subsingleton.elim _ _))
      (funext fun i => congrArg x (Fin.ext (zero_add _)))
  simp only [hx, PRG.truthTableGenerator_apply]
  rfl

private theorem nondetHybridProb_self {k n : ℕ} [NeZero k]
    (G : PRG.Generator (BitString k) (BitString (2 * k))) (D : BitString (2 ^ n) → Bool) :
    nondetHybridProb G D n 0 (add_zero n) =
      (PRG.Generator.idealExperiment (fun T => PMF.pure (D T)) true).toReal := by
  rw [PRG.Generator.toReal_idealExperiment_pure, ← Fintype.expect_boole,
    ← Fintype.expect_equiv (truthTable n) (fun f => if D (truthTable n f) then (1 : ℝ) else 0) _
      fun _ => rfl, ← nondetExpect_comp_apply_zero (k := k), nondetHybridProb]
  rfl

private theorem expect_sub_expect_comp_le {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α → β) (T : (ι → β) → ℝ) {ε : ℝ}
    (hT : ∀ (c : ι → β) (i : ι), 𝔼 b, T (update c i b) - 𝔼 a, T (update c i (g a)) ≤ ε) :
    𝔼 y : ι → β, T y - 𝔼 s : ι → α, T (fun i => g (s i)) ≤ Fintype.card ι * ε := by
  let v : Finset ι → (ι → α) → (ι → β) → ι → β := fun S s y j => if j ∈ S then y j else g (s j)
  let H : Finset ι → ℝ := fun S => 𝔼 s, 𝔼 y, T (v S s y)
  have hstep (i : ι) (S : Finset ι) (hi : i ∉ S) : H (insert i S) - H S ≤ ε := by
    have hS : H S = 𝔼 s, 𝔼 y, 𝔼 a, T (update (v S s y) i (g a)) := by
      change 𝔼 s, 𝔼 y, T (v S s y) = _
      rw [← Fintype.expect_expect_update (fun s => 𝔼 y, T (v S s y)) i]
      refine expect_congr rfl fun s _ => ?_
      rw [expect_comm]
      refine expect_congr rfl fun y _ => expect_congr rfl fun a _ => congrArg T ?_
      funext j
      by_cases hj : j = i
      · subst hj; simp [v, hi]
      · simp [v, hj]
    have hS' : H (insert i S) = 𝔼 s, 𝔼 y, 𝔼 b, T (update (v S s y) i b) := by
      change 𝔼 s, 𝔼 y, T (v (insert i S) s y) = _
      refine expect_congr rfl fun s _ => ?_
      rw [← Fintype.expect_expect_update (fun y => T (v (insert i S) s y)) i]
      refine expect_congr rfl fun y _ => expect_congr rfl fun b _ => congrArg T ?_
      funext j
      by_cases hj : j = i
      · subst hj; simp [v]
      · simp [v, hj]
    rw [hS, hS', ← expect_sub_distrib]
    refine (expect_le_expect fun s _ => ?_).trans_eq (Fintype.expect_const ε)
    rw [← expect_sub_distrib]
    refine (expect_le_expect fun y _ => ?_).trans_eq (Fintype.expect_const ε)
    exact hT _ i
  have hind (S : Finset ι) : H S - H ∅ ≤ S.card * ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      calc H (insert i S) - H ∅ = (H (insert i S) - H S) + (H S - H ∅) := by ring
        _ ≤ ε + S.card * ε := add_le_add (hstep i S hi) ih
        _ = (insert i S).card * ε := by rw [card_insert_of_notMem hi]; push_cast; ring
  have h0 : H ∅ = 𝔼 s : ι → α, T (fun i => g (s i)) := by
    simp only [H, v, notMem_empty, ite_false, Fintype.expect_const]
  have h1 : H univ = 𝔼 y : ι → β, T y := by
    simp only [H, v, mem_univ, ite_true, Fintype.expect_const]
  simpa only [h0, h1, card_univ] using hind univ

/-- **One-sided GGM hybrid reduction for nondeterministic circuit tests** [Rudich1997]: if `G`
resists nondeterministic circuits of size `t + 2 ^ n * (n * complexity G + 1)` with one-sided
advantage `ε`, then `truthTableGenerator (GGM.booleanFamily G n)` resists nondeterministic
circuits of size `t` with one-sided advantage `(2 ^ n - 1) * ε`. -/
theorem secureOneSided_nondet_truthTableGenerator_booleanFamily {k n : ℕ} [NeZero k]
    {G : PRG.Generator (BitString k) (BitString (2 * k))} {t : ℕ} {ε : ℝ≥0}
    (hG : SecureOneSided G
      (IsNondetCircuitTest (t + 2 ^ n * (n * complexity interpretation ⇑G + 1))) ε) :
    SecureOneSided (PRG.truthTableGenerator (GGM.booleanFamily G n))
      (IsNondetCircuitTest t) ((2 ^ n - 1) * ε) := by
  rintro _ ⟨w, C, hwt, hCt, rfl⟩
  let D : BitString (2 ^ n) → Bool := fun T =>
    decide (∃ u : BitString w, C.eval interpretation (Fin.append T u) 0 = true)
  have htel (m : ℕ) : ∀ j (h : j + m = n),
      nondetHybridProb G D n 0 (add_zero n) - nondetHybridProb G D j m h ≤
        (2 ^ n - 2 ^ j) * ε := by
    induction m with
    | zero => exact fun _ h => by simp [← h]
    | succ m ih =>
      intro j h
      have hstep : nondetHybridProb G D (j + 1) m (by omega) -
          nondetHybridProb G D j (m + 1) h ≤ 2 ^ j * ε := by
        rw [nondetHybridProb, nondetHybridProb, ← Fintype.expect_equiv nondetReshape
          (fun Y => (if D (truthTable n fun x =>
            nondetLeaves G (j + 1) m (by omega) (nondetReshape Y) x 0) then 1 else 0 : ℝ))
          _ fun _ => rfl]
        simp only [nondetLeaves_succ G h]
        refine (expect_sub_expect_comp_le (ε := (ε : ℝ)) ⇑G
          (fun Y => (if D (truthTable n fun x =>
            nondetLeaves G (j + 1) m (by omega) (nondetReshape Y) x 0) then 1 else 0 : ℝ))
          fun c q => ?_).trans_eq (by simp [BitString])
        let gSlice : BitString (2 * k) → BitString (2 ^ n) := fun y =>
          truthTable n fun x =>
            nondetLeaves G (j + 1) m (by omega) (nondetReshape (update c q y)) x 0
        have hgSlice : complexity interpretation gSlice ≤
            2 ^ n * (m * complexity interpretation ⇑G + 1) := by
          refine (complexity_pi_le (I := interpretation) fun i y => gSlice y i).trans ?_
          refine (sum_le_sum (g := fun _ => m * complexity interpretation ⇑G + 1) fun i _ => ?_)
            |>.trans_eq (by simp)
          set p : BitString (j + 1) := fun l => ((BitString.equivFin n).symm i) ⟨l, by omega⟩
          simp only [gSlice, truthTable_apply, nondetLeaves, nondetReshape_apply]
          by_cases hp : Fin.init p = q
          · simpa only [p, hp, update_self] using
              (GGM.complexity_evalBits_block_le G _ _ 0).trans (Nat.le_succ _)
          · simpa only [p, update_of_ne hp] using
              (Synthesis.const _).complexity_le.trans (Nat.le_add_left _ _)
        have hadm : IsNondetCircuitTest (t + 2 ^ n * (n * complexity interpretation ⇑G + 1))
            (fun y => PMF.pure (D (gSlice y))) :=
          isNondetCircuitTest_comp gSlice C (hwt.trans (Nat.le_add_right _ _))
            (by
              have hmn : m ≤ n := by omega
              have h1 := Nat.mul_le_mul_right (complexity interpretation ⇑G) hmn
              have h2 := Nat.mul_le_mul_left (2 ^ n) (Nat.add_le_add_right h1 1)
              omega)
        have hadv := hG (fun y => PMF.pure (D (gSlice y))) hadm
        rwa [oneSidedAdvantage, PRG.Generator.toReal_realExperiment_pure,
          PRG.Generator.toReal_idealExperiment_pure, ← Fintype.expect_boole,
          ← Fintype.expect_boole] at hadv
      calc nondetHybridProb G D n 0 (add_zero n) - nondetHybridProb G D j (m + 1) h
          = (nondetHybridProb G D n 0 (add_zero n) -
              nondetHybridProb G D (j + 1) m (by omega)) +
            (nondetHybridProb G D (j + 1) m (by omega) -
              nondetHybridProb G D j (m + 1) h) := by ring
        _ ≤ (2 ^ n - 2 ^ (j + 1)) * ε + 2 ^ j * ε :=
            add_le_add (ih (j + 1) (by omega)) hstep
        _ = (2 ^ n - 2 ^ j) * ε := by ring
  simpa only [nondetHybridProb_zero, nondetHybridProb_self, pow_zero, oneSidedAdvantage,
    NNReal.coe_mul, NNReal.coe_sub (one_le_pow₀ one_le_two), NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_one] using htel n 0 (zero_add n)

end Cslib.Circuits.Boolean.Rudich

namespace Cslib.Circuits.Boolean.NaturalProof

open Filter Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.Rudich Cslib.Complexity Cslib.Crypto Cslib.MCSP
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped NNReal

/-! ### 3. Rudich's conjecture and its `MCSP` / `GapMCSP` consequences -/

/-- **Rudich's conjecture (`NP/poly` variant)** [Rudich1997; Ilango2025]: no `NP/poly`-natural
property of Boolean functions is useful against `P/poly`.

Source-to-Lean note (tracked in `#1774`): this formalizes the polynomial-advice (`NPPoly encBits`),
almost-everywhere usefulness (`IsUseful PPoly`) variant of Rudich's demi-bit /
no-nondeterministic-natural-proofs conjecture, matching the super-bit GGM barrier
`rudichConjecture_of_nondetPRG`. By contrast, the title of [Rudich1997] (*Super-Bits, Demi-Bits,
and NP/qpoly-Natural Proofs*) refers to quasipolynomial advice `NP/qpoly`, and [Ilango2025]
(ECCC TR25-190) has not been checked against source offline. -/
@[expose] def RudichConjecture : Prop :=
  ∀ C : ∀ n, Set (BooleanFunction n),
    IsNatural {L : Language Bool | (L : Set (List Bool)) ∈ NPPoly encBits} C →
    ¬ IsUseful PPoly C

/-- **Super-bit PRGs imply Rudich's conjecture** [Rudich1997, Section 3]: if a family of
polynomial-size length-doubling generators `G` has one-sided subexponential security against
nondeterministic circuits (`Rudich.IsSubexponentiallyNondetSecure G d`, `2 ≤ d`), then
`RudichConjecture` holds (no `NP/poly`-natural property is useful against `P/poly`). -/
theorem rudichConjecture_of_nondetPRG
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Rudich.IsSubexponentiallyNondetSecure G d) :
    RudichConjecture := by
  intro C hC huseful
  obtain ⟨D, hDC, ⟨a, ha⟩, hD_NP⟩ := hC
  obtain ⟨b, hb_poly, hD_circ⟩ := Rudich.exists_nondetCircuit_of_mem_NPPoly hD_NP
  obtain ⟨cb, db, hb_le⟩ := polynomiallyBounded_iff_le.1 hb_poly
  let keyLen : ℕ → ℕ := fun n => (n + 1) ^ (2 * d + 1)
  have hkey_ne (n : ℕ) : NeZero (keyLen n) := ⟨by positivity⟩
  let sGGM : ℕ → ℕ := fun n =>
    n * (complexity interpretation ⇑(G (keyLen n)) + 4 * keyLen n) + 2
  have hsGGM : PolynomiallyBounded sGGM := by
    have hcomp := hsize.comp (g := keyLen) (by fun_prop)
    fun_prop
  have hkey_sec : ∀ᶠ n in atTop, ∀ m, m ^ d ≤ keyLen n →
      SecureOneSided (G (keyLen n)) (IsNondetCircuitTest (2 ^ m)) (2 ^ m)⁻¹ :=
    (tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _))
      tendsto_id).eventually hG.2
  have hpolyG : PolynomiallyBounded fun n => n * complexity interpretation ⇑(G (keyLen n)) + 1 := by
    have hcomp := hsize.comp (g := keyLen) (by fun_prop)
    fun_prop
  let cExp : ℕ := cb + 2 * db
  have hb_exp : ∀ n ≥ 1, b (2 ^ n) ≤ 2 ^ (cExp * n) := fun n hn => by
    calc b (2 ^ n) ≤ cb * (2 ^ n + 1) ^ db := hb_le (2 ^ n)
      _ ≤ 2 ^ cb * (2 ^ (n + 1)) ^ db := by
          gcongr
          · exact Nat.lt_two_pow_self.le
          · rw [pow_succ]
            have := Nat.one_le_two_pow (n := n)
            omega
      _ = 2 ^ (cb + (n + 1) * db) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (cExp * n) := Nat.pow_le_pow_right two_pos (by dsimp only [cExp]; nlinarith)
  have huse := isUseful_PPoly_iff.1 (huseful.anti Set.Subset.rfl hDC) sGGM hsGGM
  obtain ⟨n, hn_use, hlarge, hsec, hpolyG_lt, hn_ge⟩ :=
    (huse.and (ha.and (hkey_sec.and (hpolyG.eventually_lt_two_pow.and
      (eventually_ge_atTop (a + cExp + 4)))))).exists
  have : NeZero (keyLen n) := hkey_ne n
  have hn1 : 1 ≤ n := by omega
  have hGsec : SecureOneSided (G (keyLen n)) (IsNondetCircuitTest (2 ^ (n ^ 2))) (2 ^ (n ^ 2))⁻¹ :=
    hsec (n ^ 2) (by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)))
  have hsize_le : 2 ^ ((a + cExp + 1) * n) +
      2 ^ n * (n * complexity interpretation ⇑(G (keyLen n)) + 1) ≤ 2 ^ (n ^ 2) := by
    have h1 : 2 ^ ((a + cExp + 1) * n) ≤ 2 ^ ((a + cExp + 4) * n - 1) :=
      Nat.pow_le_pow_right two_pos (Nat.le_sub_one_of_lt (by nlinarith))
    have h2 : 2 ^ n * (n * complexity interpretation ⇑(G (keyLen n)) + 1) ≤
        2 ^ ((a + cExp + 4) * n - 1) := by
      calc _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hpolyG_lt.le
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.le_sub_one_of_lt (by nlinarith))
    have hpos : 1 ≤ (a + cExp + 4) * n := Nat.mul_pos (by omega) (by omega)
    calc _ ≤ 2 * 2 ^ ((a + cExp + 4) * n - 1) := by omega
      _ = 2 ^ ((a + cExp + 4) * n) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right two_pos
          (by rw [sq]; exact Nat.mul_le_mul_right _ hn_ge)
  have hggm_sec : SecureOneSided (PRG.truthTableGenerator (GGM.booleanFamily (G (keyLen n)) n))
      (IsNondetCircuitTest (2 ^ ((a + cExp + 1) * n))) (2 ^ ((a + cExp + 1) * n))⁻¹ := by
    refine (Rudich.secureOneSided_nondet_truthTableGenerator_booleanFamily
      (hGsec.of_admissible fun _ ⟨w, C, hw, hCs, hEq⟩ =>
        ⟨w, C, hw.trans hsize_le, hCs.trans hsize_le, hEq⟩)).mono ?_
    have hpow : (2 : ℝ≥0) ^ n * 2 ^ ((a + cExp + 1) * n) ≤ 2 ^ (n ^ 2) :=
      pow_add (2 : ℝ≥0) n _ ▸ pow_le_pow_right₀ one_le_two (by rw [sq]; nlinarith)
    calc ((2 : ℝ≥0) ^ n - 1) * (2 ^ (n ^ 2))⁻¹
        ≤ 2 ^ n * (2 ^ n * 2 ^ ((a + cExp + 1) * n))⁻¹ := by
          gcongr
          exact tsub_le_self
      _ = (2 ^ ((a + cExp + 1) * n))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  obtain ⟨w, C, hwb, hCb, hCeq⟩ := hD_circ (2 ^ n)
  have hb_bound : b (2 ^ n) ≤ 2 ^ ((a + cExp + 1) * n) :=
    (hb_exp n hn1).trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have hadm : IsNondetCircuitTest (2 ^ ((a + cExp + 1) * n))
      (fun T => PMF.pure (truthTableTest (D n) T)) := by
    refine ⟨w, C, hwb.trans hb_bound, hCb.trans hb_bound, ?_⟩
    funext T
    congr 1
    rw [← slice_truthTableLanguage D n, hCeq T]
  have hadv := hggm_sec _ hadm
  have hnotD : ∀ key, GGM.booleanFamily (G (keyLen n)) n key ∉ D n := fun key hkey =>
    (hn_use _ hkey).not_ge (GGM.complexity_booleanFamily_le _ n key)
  have hreal : ((PRG.truthTableGenerator (GGM.booleanFamily (G (keyLen n)) n)).realExperiment
      (fun T => PMF.pure (truthTableTest (D n) T)) true).toReal = 0 := by
    rw [PRG.Generator.toReal_realExperiment_pure]
    have h0 : ({key | truthTableTest (D n)
        (PRG.truthTableGenerator (GGM.booleanFamily (G (keyLen n)) n) key) = true} :
        Finset (BitString (keyLen n))) = ∅ :=
      Finset.filter_false_of_mem fun key _ => by
        rw [PRG.truthTableGenerator_apply, truthTableTest_truthTable_eq_true_iff]
        exact hnotD key
    rw [h0, Finset.dens_empty, NNRat.cast_zero]
  have hone : oneSidedAdvantage (PRG.truthTableGenerator (GGM.booleanFamily (G (keyLen n)) n))
      (fun T => PMF.pure (truthTableTest (D n) T)) = (D n).ncard / 2 ^ 2 ^ n := by
    have htwo := advantage_truthTableGenerator_truthTableTest _ hnotD
    rw [PRG.Generator.advantage, hreal, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      at htwo
    rw [oneSidedAdvantage, hreal, sub_zero, htwo]
  rw [hone] at hadv
  have hdensity : ((2 : ℝ) ^ (a * n))⁻¹ ≤ (D n).ncard / 2 ^ 2 ^ n := by
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hlarge
  have hlt : ((2 ^ ((a + cExp + 1) * n) : ℝ≥0)⁻¹ : ℝ) < ((2 : ℝ) ^ (a * n))⁻¹ := by
    push_cast
    exact (inv_lt_inv₀ (by positivity) (by positivity)).2
      (pow_lt_pow_right₀ one_lt_two (by nlinarith))
  exact (hlt.trans_le hdensity).not_ge hadv

/-- Checking whether a bit-string's length is a power of two is computable in polynomial time. -/
theorem computableInPolyTime_isPow2Length :
    ComputableInPolyTime (fun w : List Bool => decide (w.length = 2 ^ Nat.log 2 w.length))
      encBits encBool := by
  polytime

/-- Restricting any `NP/poly` language `A` to words of power-of-two length preserves membership in
`NP/poly` and equals `truthTableLanguage` of the induced Boolean-function property. -/
theorem truthTableLanguage_mem_NPPoly_of_mem_NPPoly {A : Set (List Bool)}
    (hA : A ∈ NPPoly encBits) :
    (truthTableLanguage (fun n => {f : BooleanFunction n |
      List.ofFn (MCSP.truthTable n f) ∈ A}) : Set (List Bool)) ∈ NPPoly encBits := by
  obtain ⟨adv, hadv, B, hB, hAB⟩ := hA
  obtain ⟨q, V, hV, hVB⟩ := mem_NP.1 hB
  let V' : (List Bool × List Bool) × List Bool → Bool := fun z =>
    decide (z.1.2.length = 2 ^ Nat.log 2 z.1.2.length) && V z
  have hV' : ComputableInPolyTime V' (encProd (encProd encBits encBits) encBits) encBool := by
    polytime [V']
  let B' : Set (List Bool × List Bool) :=
    {p | p.2.length = 2 ^ Nat.log 2 p.2.length ∧ p ∈ B}
  have hB' : B' ∈ NP (encProd encBits encBits) := by
    refine mem_NP.2 ⟨q, V', hV', fun p => ?_⟩
    simp only [B', Set.mem_ofPred_eq, hVB p, V', Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlenp, w, hw, hVw⟩
      exact ⟨w, hw, hlenp, hVw⟩
    · rintro ⟨w, hw, hlenp, hVw⟩
      exact ⟨hlenp, w, hw, hVw⟩
  refine ⟨adv, hadv, B', hB', fun w => ?_⟩
  simp only [B', Set.mem_ofPred_eq, ← hAB w]
  constructor
  · rintro ⟨n, hwn, hmem⟩
    have hn : Nat.log 2 w.length = n := by rw [hwn, Nat.log_pow one_lt_two]
    refine ⟨by rw [hn, hwn], ?_⟩
    have hof : List.ofFn (MCSP.truthTable n ((MCSP.truthTable n).symm
        (fun i => w[(i : ℕ)]'(i.isLt.trans_eq hwn.symm)))) = w := by
      rw [Equiv.apply_symm_apply]
      exact List.ext_getElem (by simp only [List.length_ofFn, hwn]) fun i _ _ => by
        simp only [List.getElem_ofFn]
    dsimp only [Set.mem_ofPred_eq] at hmem
    rwa [hof] at hmem
  · rintro ⟨hpow, hwA⟩
    refine ⟨Nat.log 2 w.length, hpow, ?_⟩
    have hof : List.ofFn (MCSP.truthTable (Nat.log 2 w.length)
        ((MCSP.truthTable (Nat.log 2 w.length)).symm
          (fun i => w[(i : ℕ)]'(i.isLt.trans_eq hpow.symm)))) = w := by
      rw [Equiv.apply_symm_apply]
      exact List.ext_getElem (by rw [List.length_ofFn, ← hpow]) fun i _ _ => by
        simp only [List.getElem_ofFn]
    dsimp only [Set.mem_ofPred_eq]
    rwa [hof]

/-- **Conditional on `RudichConjecture`:** the Shannon-hard property
`{f | 2 ^ n / (5 * n) < complexity f}` is not `NP/poly`-natural. -/
theorem RudichConjecture.not_isNatural_NPPoly_setOf_lt_complexity (hR : RudichConjecture) :
    ¬ IsNatural {L : Language Bool | (L : Set (List Bool)) ∈ NPPoly encBits}
        (fun n => {f : BooleanFunction n |
          2 ^ n / (5 * n) < complexity interpretation (single f)}) :=
  fun hnat => hR _ hnat isUseful_PPoly_setOf_lt_complexity

/-- **Conditional on `RudichConjecture`:** the Shannon-hard truth-table language
`GapMCSP.noSet (fun n => 2 ^ n / (5 * n))` does not lie in `NP/poly`. -/
theorem RudichConjecture.truthTableLanguage_setOf_lt_complexity_notMem_NPPoly
    (hR : RudichConjecture) :
    (GapMCSP.noSet (fun n => 2 ^ n / (5 * n)) : Set (List Bool)) ∉ NPPoly encBits :=
  fun hmem => hR.not_isNatural_NPPoly_setOf_lt_complexity
    ⟨_, fun _ => Set.Subset.rfl, isLarge_setOf_lt_complexity, hmem⟩

/-- Helper: any super-polynomial lower bound `s` defines a property useful against `P/poly`. -/
theorem isUseful_PPoly_of_eventually_superpoly {s : ℕ → ℕ}
    (hs : ∀ q : ℕ → ℕ, PolynomiallyBounded q → ∀ᶠ n in atTop, q n ≤ s n) :
    IsUseful PPoly (fun n => {f : BooleanFunction n |
      s n < complexity interpretation (single f)}) :=
  isUseful_PPoly_iff.2 fun q hq => (hs q hq).mono fun _ hn _ hf => lt_of_le_of_lt hn hf

/-- **Conditional on `RudichConjecture` — Dense `NP/poly` hardness-certifier barrier**
[Rudich1997; Ilango2025]: for any super-polynomial threshold `s`, no `NP/poly` language `A` can
simultaneously certify only truth tables of complexity exceeding `s n` (eventually) and accept at
least a `2 ^ (-c * n) = 1 / poly(2 ^ n)` fraction of `2 ^ n`-bit truth tables (eventually). -/
theorem RudichConjecture.not_exists_dense_NPPoly_hardCertifier (hR : RudichConjecture)
    {s : ℕ → ℕ} (hs : ∀ q : ℕ → ℕ, PolynomiallyBounded q → ∀ᶠ n in atTop, q n ≤ s n)
    {A : Set (List Bool)} (hA : A ∈ NPPoly encBits)
    (hsound : ∀ᶠ n in atTop, ∀ T : BitString (2 ^ n),
      List.ofFn T ∈ A → s n < complexity interpretation (single ((MCSP.truthTable n).symm T))) :
    ¬ ∃ c : ℕ, ∀ᶠ n in atTop,
      2 ^ 2 ^ n ≤ 2 ^ (c * n) * {T : BitString (2 ^ n) | List.ofFn T ∈ A}.ncard := by
  classical
  rintro ⟨c, hc⟩
  let D : ∀ n, Set (BooleanFunction n) := fun n => {f | List.ofFn (MCSP.truthTable n f) ∈ A}
  have hD_nat : IsNatural {L : Language Bool | (L : Set (List Bool)) ∈ NPPoly encBits} D := by
    refine ⟨D, fun _ => Set.Subset.rfl, ⟨c, ?_⟩, truthTableLanguage_mem_NPPoly_of_mem_NPPoly hA⟩
    filter_upwards [hc] with n hn
    have hcard : {T : BitString (2 ^ n) | List.ofFn T ∈ A}.ncard = (D n).ncard := by
      have himg : MCSP.truthTable n '' D n = {T : BitString (2 ^ n) | List.ofFn T ∈ A} := by
        ext T
        simp only [Set.mem_image, D, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨f, hf, rfl⟩
          exact hf
        · intro hT
          exact ⟨(MCSP.truthTable n).symm T, by simpa using hT, Equiv.apply_symm_apply _ _⟩
      rw [← himg, Set.ncard_image_of_injective _ (MCSP.truthTable n).injective]
    rwa [← hcard]
  have hD_use : IsUseful PPoly D := by
    refine isUseful_PPoly_iff.2 fun q hq => ?_
    filter_upwards [hs q hq, hsound] with n hqs hsn f hf
    have := hsn (MCSP.truthTable n f) hf
    rw [Equiv.symm_apply_apply] at this
    exact lt_of_le_of_lt hqs this
  exact hR D hD_nat hD_use

/-- **Conditional on `RudichConjecture` — `GapMCSP` promise barrier against `coNP/poly`**
[Rudich1997; KabanetsCai2000; Ilango2025]: for any thresholds `s₁ ≤ s₂` where `s₁` dominates every
polynomial and `{f | s₂ n < complexity f}` is large (in particular whenever `s₂ n ≤ 2 ^ n / (5 * n)`
eventually), `GapMCSP s₁ s₂ h` does not lie in `promiseClass (coNPPoly encBits)`. Equivalently, no
`NP/poly` language separates `GapMCSP.noSet s₂` from `GapMCSP.yesSet s₁`. -/
theorem RudichConjecture.gapMCSP_notMem_promiseClass_coNPPoly (hR : RudichConjecture)
    {s₁ s₂ : ℕ → ℕ} (hle : ∀ n, s₁ n ≤ s₂ n)
    (hs₁ : ∀ q : ℕ → ℕ, PolynomiallyBounded q → ∀ᶠ n in atTop, q n ≤ s₁ n)
    (hs₂ : IsLarge fun n => {f : BooleanFunction n |
      s₂ n < complexity interpretation (single f)}) :
    GapMCSP s₁ s₂ hle ∉ promiseClass (coNPPoly encBits) := by
  classical
  rintro ⟨B, hBco, hyes, hdisj⟩
  have hBc_NP : Bᶜ ∈ NPPoly encBits := hBco
  have hsound : ∀ᶠ n in atTop, ∀ T : BitString (2 ^ n),
      List.ofFn T ∈ Bᶜ →
        s₁ n < complexity interpretation (single ((MCSP.truthTable n).symm T)) := by
    refine Eventually.of_forall fun n T hT => ?_
    by_contra hle'
    have hmem_yes : List.ofFn T ∈ GapMCSP.yesSet s₁ :=
      GapMCSP.ofFn_mem_yesSet_iff.2 (not_lt.1 hle')
    exact hT (hyes hmem_yes)
  obtain ⟨c, hc⟩ := hs₂
  refine hR.not_exists_dense_NPPoly_hardCertifier hs₁ hBc_NP hsound ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  refine hn.trans (Nat.mul_le_mul_left _ ?_)
  have hsub : {f : BooleanFunction n | s₂ n < complexity interpretation (single f)} ⊆
      {f : BooleanFunction n | List.ofFn (MCSP.truthTable n f) ∈ Bᶜ} := fun f hf hB => by
    have hno : List.ofFn (MCSP.truthTable n f) ∈ GapMCSP.noSet s₂ := by
      rw [GapMCSP.ofFn_mem_noSet_iff, Equiv.symm_apply_apply]
      exact hf
    exact Set.disjoint_left.1 hdisj hB hno
  have himg : MCSP.truthTable n '' {f : BooleanFunction n | List.ofFn (MCSP.truthTable n f) ∈ Bᶜ} =
      {T : BitString (2 ^ n) | List.ofFn T ∈ Bᶜ} := by
    ext T
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hT
      exact ⟨(MCSP.truthTable n).symm T, by simpa using hT, Equiv.apply_symm_apply _ _⟩
  rw [← himg, Set.ncard_image_of_injective _ (MCSP.truthTable n).injective]
  exact Set.ncard_le_ncard hsub

/-- **Conditional on `RudichConjecture` — Zero-error average-case `MCSP` barrier against `NP/poly`**
[Rudich1997; OliveiraSanthanam2018; Ilango2025]: for any super-polynomial threshold `s` with
`s n ≤ 2 ^ n / (5 * n)` eventually and unknown-fraction parameter `3 ≤ k n` eventually, if
`D : ∀ n, BitString (2 ^ n) → Option Bool` solves `MCSP[s]` on average with zero error
(`Cslib.MCSP.SolvesOnAverage s k D`), then its certified-hard truth-table language
`{w | ∃ n h, D n (...) = some false}` does not lie in `NP/poly`. -/
theorem RudichConjecture.not_solvesOnAverage_MCSP_of_certHard_mem_NPPoly (hR : RudichConjecture)
    {s k : ℕ → ℕ} {D : ∀ n, BitString (2 ^ n) → Option Bool}
    (hs_super : ∀ q : ℕ → ℕ, PolynomiallyBounded q → ∀ᶠ n in atTop, q n ≤ s n)
    (hs_le : ∀ᶠ n in atTop, s n ≤ 2 ^ n / (5 * n))
    (hk : ∀ᶠ n in atTop, 3 ≤ k n)
    (havg : MCSP.SolvesOnAverage s k D) :
    (truthTableLanguage (fun n => {f : BooleanFunction n |
      D n (MCSP.truthTable n f) = some false}) : Set (List Bool)) ∉ NPPoly encBits := by
  classical
  intro hNP
  let certHard : ∀ n, Set (BooleanFunction n) :=
    fun n => {f | D n (MCSP.truthTable n f) = some false}
  have havg' : ∀ᶠ n in atTop, MCSP.IsZeroErrorDecider s n (k n) (D n) :=
    MCSP.solvesOnAverage_iff.1 havg
  have huse : IsUseful PPoly certHard := by
    refine isUseful_PPoly_iff.2 fun q hq => ?_
    filter_upwards [havg', hs_super q hq] with n hD hqs f hf
    have hnot : List.ofFn (MCSP.truthTable n f) ∉ GapMCSP.yesSet s := fun hyes => by
      have := (hD.correct (MCSP.truthTable n f) false hf).2 hyes
      exact Bool.noConfusion this
    rw [GapMCSP.ofFn_mem_yesSet_iff, Equiv.symm_apply_apply, not_le] at hnot
    exact lt_of_le_of_lt hqs hnot
  have hlarge : IsLarge certHard := by
    refine ⟨3, ?_⟩
    filter_upwards [havg', hs_le, hk, eventually_ge_atTop 16] with n hD hsle hk3 hn16
    have hshannon : 2 ^ 2 ^ n ≤ 2 * {f : BooleanFunction n |
        2 ^ n / (5 * n) < complexity interpretation (single f)}.ncard :=
      two_pow_two_pow_le_two_mul_ncard_setOf_lt_complexity hn16
    let hardT : Finset (BitString (2 ^ n)) :=
      Finset.univ.filter fun T => 2 ^ n / (5 * n) <
        complexity interpretation (single ((MCSP.truthTable n).symm T))
    let unkT : Finset (BitString (2 ^ n)) :=
      Finset.univ.filter fun T => D n T = none
    let certT : Finset (BitString (2 ^ n)) :=
      Finset.univ.filter fun T => D n T = some false
    have hhard_card : hardT.card = {f : BooleanFunction n |
        2 ^ n / (5 * n) < complexity interpretation (single f)}.ncard := by
      rw [← card_filter_truthTableTest]
      congr 1
      ext T
      simp only [hardT, Finset.mem_filter, Finset.mem_univ, true_and, truthTableTest_eq_true_iff,
        Set.mem_ofPred_eq]
    have hcert_card : certT.card = (certHard n).ncard := by
      rw [← card_filter_truthTableTest]
      congr 1
      ext T
      simp only [certT, certHard, Finset.mem_filter, Finset.mem_univ, true_and,
        truthTableTest_eq_true_iff, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
    have hsub : hardT ⊆ unkT ∪ certT := by
      intro T hT
      simp only [hardT, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simp only [Finset.mem_union, unkT, certT, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hDT : D n T with
      | none => exact Or.inl rfl
      | some b =>
        cases b with
        | false => exact Or.inr rfl
        | true =>
          have hyes := (hD.correct T true hDT).1 rfl
          rw [GapMCSP.ofFn_mem_yesSet_iff] at hyes
          omega
    have hle_union : hardT.card ≤ unkT.card + certT.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hunk_le : 3 * unkT.card ≤ 2 ^ 2 ^ n :=
      (Nat.mul_le_mul_right _ hk3).trans hD.card_unknown_le
    have h6 : 2 ^ 2 ^ n ≤ 6 * certT.card := by
      rw [← hhard_card] at hshannon
      omega
    have h6pow : 6 ≤ 2 ^ (3 * n) := by
      have : 2 ^ 3 ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    rw [← hcert_card]
    exact h6.trans (Nat.mul_le_mul_right _ h6pow)
  exact hR certHard ⟨certHard, fun _ => Set.Subset.rfl, hlarge, hNP⟩ huse

end Cslib.Circuits.Boolean.NaturalProof
