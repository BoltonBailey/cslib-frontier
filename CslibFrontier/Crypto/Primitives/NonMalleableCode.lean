/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Primitives.AMDCode

import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Non-Malleable Codes

Information-theoretic definitions of non-malleable codes (introduced by Dziembowski, Pietrzak, and
Wichs [DziembowskiPietrzakWichs2018]), impossibility against unrestricted tampering functions, and
the bridge from strict non-`⊥` algebraic manipulation detection (AMD) codes
[CramerDodisFehrPadroWichs2008] to additive non-malleable codes.

For probabilistic existence against arbitrary finite tampering families, see
`CslibFrontier.Crypto.Primitives.NonMalleableCode.Existence`.

This module models randomized encodings and simulators semantically as `PMF` distributions; no
machine execution or running-time claim is made.

## Main definitions

* `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme`,
  `Cslib.Crypto.Primitives.AMDCode.toCodingScheme`: randomized coding schemes and the embedding
  from `AMDCode`.
* `Cslib.Crypto.Primitives.NonMalleableCode.tamperExp`,
  `Cslib.Crypto.Primitives.NonMalleableCode.evalSim`,
  `Cslib.Crypto.Primitives.NonMalleableCode.IsNonMalleableCode`: tampering experiments, simulator
  evaluation (`none` denotes `same*`, `some d` denotes a fixed tampered output or `⊥`), and
  `ε`-non-malleability with respect to a tampering family `ℱ`.

## Main results

* `Cslib.Crypto.Primitives.NonMalleableCode.IsNonMalleableCode.mono`,
  `Cslib.Crypto.Primitives.NonMalleableCode.IsNonMalleableCode.anti`,
  `Cslib.Crypto.Primitives.NonMalleableCode.IsNonMalleableCode.union`: monotonicity in the error
  bound, antimonotonicity, and union closure in the tampering family.
* `Cslib.Crypto.Primitives.NonMalleableCode.evalSim_apply_of_ne`: simulator evaluation at
  outcomes distinct from `some s`.
* `Cslib.Crypto.Primitives.NonMalleableCode.isNonMalleableCode_singleton_id`,
  `Cslib.Crypto.Primitives.NonMalleableCode.isNonMalleableCode_const`: every coding scheme is
  `0`-non-malleable against the identity and against all constant tampering functions.
* `Cslib.Crypto.Primitives.NonMalleableCode.not_isNonMalleableCode_allFunctions`,
  `Cslib.Crypto.Primitives.NonMalleableCode.exists_additive_tamper_mismatch_of_det`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_isNonMalleableCode_det_additive`: `1 / 2`
  impossibility barriers against unrestricted tampering `Set.univ` and for deterministic codes
  against additive offsets.
* `Cslib.Crypto.Primitives.NonMalleableCode.amdCode_isNonMalleableCode_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.cdfpwAMD_isNonMalleableCode_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.cdfpwCubicAMD_isNonMalleableCode_additive`: every
  strict non-`⊥` `ε`-strong AMD code (in particular `cdfpwAMD` and `cdfpwCubicAMD` over any finite
  integral domain of admissible characteristic) is `ε`-non-malleable against all additive offsets
  `c ↦ c + Δ`.

## Scope

Information-theoretic (semantic `PMF`) non-malleable codes only; no machine execution, PPT
encoding/decoding, or computational hardness assumptions are claimed. Standalone definitions and
bounds following [DziembowskiPietrzakWichs2018] are formalized here without claiming unverified
JACM 2018 section/theorem locators or a `register_result` entry pending direct primary-source
verification.

## References

* [S. Dziembowski, K. Pietrzak, and D. Wichs, *Non-Malleable Codes*][DziembowskiPietrzakWichs2018].
* [R. Cramer, Y. Dodis, S. Fehr, C. Padró, and D. Wichs, *Detection of Algebraic Manipulation with
  Applications to Robust Secret Sharing and Fuzzy Extractors*][CramerDodisFehrPadroWichs2008],
  Section 2.1, Theorem 2, pp. 476–477.
-/

public section

namespace Cslib.Crypto.Primitives

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF

namespace NonMalleableCode

/-! ### 1. Coding Schemes and Non-Malleability Definitions -/

/-- A randomized coding scheme with message space `S` and codeword space `C`
[DziembowskiPietrzakWichs2018]. -/
structure CodingScheme (S C : Type*) where
  /-- Randomized encoding distribution on `C`. -/
  encode : S → PMF C
  /-- Deterministic decoding returning `some s` on valid codewords or `none` (`⊥`). -/
  decode : C → Option S
  /-- Completeness: every codeword in the support of `encode s` decodes to `some s`. -/
  correct : ∀ s : S, ∀ c ∈ (encode s).support, decode c = some s

/-- The real tampering experiment `Tamper_f(s)`: encode `s`, apply the tampering function `f`,
and decode the result. -/
@[expose] noncomputable def tamperExp {S C : Type*} (cs : CodingScheme S C) (f : C → C) (s : S) :
    PMF (Option S) :=
  (cs.encode s).map fun c => cs.decode (f c)

/-- Evaluate a message-independent simulator `sim : PMF (Option (Option S))` on a message `s`:
`none` represents the special symbol `same*` (replaced by `some s`), while `some d` represents a
fixed tampered output `d : Option S` (either `some s'` or `none` = `⊥`). -/
@[expose] noncomputable def evalSim {S : Type*} (sim : PMF (Option (Option S))) (s : S) :
    PMF (Option S) :=
  sim.map fun o => match o with
    | none => some s
    | some d => d

/-- A coding scheme `cs` is `ε`-non-malleable with respect to a family `ℱ` of tampering functions
if for every `f ∈ ℱ` there exists a message-independent simulator distribution `sim` whose
evaluation on every message `s` is within statistical distance `ε` of `tamperExp cs f s`
[DziembowskiPietrzakWichs2018]. -/
@[expose] def IsNonMalleableCode {S C : Type*} [Fintype S]
    (cs : CodingScheme S C) (ℱ : Set (C → C)) (ε : ℝ) : Prop :=
  ∀ f ∈ ℱ, ∃ sim : PMF (Option (Option S)), ∀ s : S,
    dist (tamperExp cs f s) (evalSim sim s) ≤ ε

/-- Monotonicity of `IsNonMalleableCode` in the error parameter `ε`. -/
theorem IsNonMalleableCode.mono {S C : Type*} [Fintype S]
    {cs : CodingScheme S C} {ℱ : Set (C → C)} {ε₁ ε₂ : ℝ}
    (h : IsNonMalleableCode cs ℱ ε₁) (hle : ε₁ ≤ ε₂) :
    IsNonMalleableCode cs ℱ ε₂ := fun f hf =>
  let ⟨sim, hsim⟩ := h f hf
  ⟨sim, fun s => (hsim s).trans hle⟩

/-- Antimonotonicity of `IsNonMalleableCode` in the tampering family `ℱ`. -/
theorem IsNonMalleableCode.anti {S C : Type*} [Fintype S]
    {cs : CodingScheme S C} {ℱ₁ ℱ₂ : Set (C → C)} {ε : ℝ}
    (h : IsNonMalleableCode cs ℱ₂ ε) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsNonMalleableCode cs ℱ₁ ε := fun f hf =>
  h f (hsub hf)

/-- Union of tampering families: `ε₁`-non-malleability on `ℱ₁` and `ε₂`-non-malleability on
`ℱ₂` yield `max ε₁ ε₂`-non-malleability on `ℱ₁ ∪ ℱ₂`. -/
theorem IsNonMalleableCode.union {S C : Type*} [Fintype S]
    {cs : CodingScheme S C} {ℱ₁ ℱ₂ : Set (C → C)} {ε₁ ε₂ : ℝ}
    (h₁ : IsNonMalleableCode cs ℱ₁ ε₁) (h₂ : IsNonMalleableCode cs ℱ₂ ε₂) :
    IsNonMalleableCode cs (ℱ₁ ∪ ℱ₂) (max ε₁ ε₂) := by
  rintro f (hf | hf)
  · exact let ⟨sim, hsim⟩ := h₁ f hf; ⟨sim, fun s => (hsim s).trans (le_max_left _ _)⟩
  · exact let ⟨sim, hsim⟩ := h₂ f hf; ⟨sim, fun s => (hsim s).trans (le_max_right _ _)⟩

/-- Evaluating the `same*` point-mass simulator returns `some s`. -/
@[simp] theorem evalSim_pure_none {S : Type*} (s : S) :
    evalSim (PMF.pure none) s = PMF.pure (some s) := by
  simp [evalSim]

/-- Evaluating a fixed-output point-mass simulator ignores `s`. -/
@[simp] theorem evalSim_pure_some {S : Type*} (d : Option S) (s : S) :
    evalSim (PMF.pure (some d)) s = PMF.pure d := by
  simp [evalSim]

/-- Evaluating `sim` at any outcome `d ≠ some s` reads off `sim (some d)`. -/
theorem evalSim_apply_of_ne {S : Type*} (sim : PMF (Option (Option S)))
    {s : S} {d : Option S} (hsd : d ≠ some s) :
    evalSim sim s d = sim (some d) := by
  rw [evalSim, PMF.map_apply, tsum_eq_single (some d)]
  · simp
  · intro o ho
    cases o with
    | none => simp [hsd]
    | some d' =>
      have hne : d ≠ d' := fun h => ho (by rw [h])
      simp [hne]

/-- The identity tampering function always decodes back to the original message. -/
@[simp] theorem tamperExp_id {S C : Type*} (cs : CodingScheme S C) (s : S) :
    tamperExp cs id s = PMF.pure (some s) :=
  Cslib.Probability.PMF.map_eq_pure_iff.mpr (cs.correct s)

/-- Every coding scheme is `0`-non-malleable against the identity tampering function. -/
theorem isNonMalleableCode_singleton_id {S C : Type*} [Fintype S] (cs : CodingScheme S C) :
    IsNonMalleableCode cs {id} 0 := by
  intro f hf
  rw [Set.mem_singleton_iff.mp hf]
  refine ⟨PMF.pure none, fun s => ?_⟩
  rw [tamperExp_id, evalSim_pure_none, dist_self]

/-- Every coding scheme is `0`-non-malleable against all constant tampering functions
(illustrating that non-malleability permits overwriting, unlike error detection). -/
theorem isNonMalleableCode_const {S C : Type*} [Fintype S] (cs : CodingScheme S C) :
    IsNonMalleableCode cs {f : C → C | ∃ c₀ : C, f = Function.const C c₀} 0 := by
  rintro f ⟨c₀, rfl⟩
  refine ⟨PMF.pure (some (cs.decode c₀)), fun s => ?_⟩
  have htamper : tamperExp cs (Function.const C c₀) s = PMF.pure (cs.decode c₀) :=
    Cslib.Probability.PMF.map_eq_pure_iff.mpr fun _ _ => rfl
  rw [htamper, evalSim_pure_some, dist_self]

/-! ### 2. Impossibility Against Unrestricted Tampering and Deterministic Codes -/

private theorem half_le_of_tamperExp_pure {S C : Type*} [Fintype S]
    (cs : CodingScheme S C) {f : C → C} {sim : PMF (Option (Option S))}
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) {d₁ : Option S} (hd₁ : d₁ ≠ some s₁)
    (h0 : tamperExp cs f s₀ = PMF.pure (some s₁))
    (h1 : tamperExp cs f s₁ = PMF.pure d₁)
    {ε : ℝ} (hsim0 : dist (tamperExp cs f s₀) (evalSim sim s₀) ≤ ε)
    (hsim1 : dist (tamperExp cs f s₁) (evalSim sim s₁) ≤ ε) :
    1 / 2 ≤ ε := by
  classical
  rw [h0, dist_pure_left, evalSim_apply_of_ne sim fun h => hne (Option.some.inj h).symm] at hsim0
  rw [h1, dist_pure_left, evalSim_apply_of_ne sim hd₁] at hsim1
  have hpair_ne : (some (some s₁) : Option (Option S)) ≠ some d₁ :=
    fun h => hd₁ (Option.some.inj h).symm
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun o => (sim o).toReal)
    (Finset.subset_univ ({some (some s₁), some d₁} : Finset (Option (Option S))))
    (fun _ _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_pair hpair_ne, Cslib.Probability.PMF.sum_toReal] at hsum
  linarith

/-- **Impossibility against unrestricted tampering** [DziembowskiPietrzakWichs2018]: no coding
scheme for `|S| ≥ 2` messages can be `ε`-non-malleable against all functions `Set.univ` when
`ε < 1 / 2`. -/
theorem not_isNonMalleableCode_allFunctions {S C : Type*} [Fintype S]
    (cs : CodingScheme S C) (hS : 2 ≤ Fintype.card S) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsNonMalleableCode cs Set.univ ε := by
  classical
  intro hnmc
  obtain ⟨s₀, s₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card S)
  obtain ⟨c₀, hc₀⟩ := (cs.encode s₀).support_nonempty
  obtain ⟨c₁, hc₁⟩ := (cs.encode s₁).support_nonempty
  let f : C → C := fun c =>
    if cs.decode c = some s₀ then c₁ else if cs.decode c = some s₁ then c₀ else c
  have hf₀ : tamperExp cs f s₀ = PMF.pure (some s₁) :=
    Cslib.Probability.PMF.map_eq_pure_iff.mpr fun c hc => by
      simp [f, cs.correct s₀ c hc, cs.correct s₁ c₁ hc₁]
  have hf₁ : tamperExp cs f s₁ = PMF.pure (some s₀) :=
    Cslib.Probability.PMF.map_eq_pure_iff.mpr fun c hc => by
      have hne' : some s₁ ≠ some s₀ := fun h => hne (Option.some.inj h).symm
      simp [f, cs.correct s₁ c hc, hne', cs.correct s₀ c₀ hc₀]
  obtain ⟨sim, hsim⟩ := hnmc f (Set.mem_univ f)
  have hd₁ : (some s₀ : Option S) ≠ some s₁ := fun h => hne (Option.some.inj h)
  have hhalf := half_le_of_tamperExp_pure cs hne hd₁ hf₀ hf₁ (hsim s₀) (hsim s₁)
  linarith

/-- Any deterministic coding scheme over a finite additive group `G` that encodes two distinct
messages `s₀ ≠ s₁` as point masses `PMF.pure c₀` and `PMF.pure c₁` admits an additive shift
`(· + Δ)` mapping `s₀` to `some s₁` and `s₁` to some `d₁ ≠ some s₁`. -/
theorem exists_additive_tamper_mismatch_of_det {S G : Type*} [AddGroup G] [Finite G]
    (cs : CodingScheme S G) {s₀ s₁ : S} (hne : s₀ ≠ s₁) {c₀ c₁ : G}
    (hc₀ : cs.encode s₀ = PMF.pure c₀) (hc₁ : cs.encode s₁ = PMF.pure c₁) :
    ∃ Δ : G, tamperExp cs (· + Δ) s₀ = PMF.pure (some s₁) ∧
      ∃ d₁ : Option S, d₁ ≠ some s₁ ∧ tamperExp cs (· + Δ) s₁ = PMF.pure d₁ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let Δ : G := -c₀ + c₁
  have hdec0 : cs.decode c₀ = some s₀ :=
    cs.correct s₀ c₀ (by rw [hc₀, PMF.support_pure]; rfl)
  have hdec1 : cs.decode c₁ = some s₁ :=
    cs.correct s₁ c₁ (by rw [hc₁, PMF.support_pure]; rfl)
  obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := Δ)
  have hN : (Fintype.card G : ℕ) • Δ = 0 := by
    rw [hq, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hex : ∃ k : ℕ, cs.decode (c₀ + (k + 1) • Δ) ≠ some s₁ := by
    refine ⟨Fintype.card G - 1, ?_⟩
    rw [Nat.sub_add_cancel Fintype.card_pos, hN, add_zero, hdec0]
    exact fun h => hne (Option.some.inj h)
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : cs.decode (c₀ + (k₀ + 1) • Δ) ≠ some s₁ := Nat.find_spec hex
  have hbase : c₀ + Δ = c₁ := add_neg_cancel_left c₀ c₁
  have hk₀_pos : 0 < k₀ := by
    refine Nat.pos_of_ne_zero fun h0 => hk₀_spec ?_
    rw [h0, zero_add, one_nsmul, hbase]
    exact hdec1
  have hshift0 : cs.decode (c₀ + k₀ • Δ) = some s₁ := by
    have hnot := Nat.find_min hex (Nat.sub_lt hk₀_pos Nat.one_pos)
    rw [not_not, Nat.sub_add_cancel hk₀_pos] at hnot
    exact hnot
  have hc1_shift : c₁ + k₀ • Δ = c₀ + (k₀ + 1) • Δ := by
    calc c₁ + k₀ • Δ = (c₀ + Δ) + k₀ • Δ := by rw [hbase]
      _ = c₀ + (1 • Δ + k₀ • Δ) := by rw [add_assoc, one_nsmul]
      _ = c₀ + (k₀ + 1) • Δ := by rw [← add_nsmul, add_comm 1 k₀]
  refine ⟨k₀ • Δ, by simp [tamperExp, hc₀, hshift0], cs.decode (c₁ + k₀ • Δ),
    hc1_shift ▸ hk₀_spec, by simp [tamperExp, hc₁]⟩

/-- **Additive barrier for deterministic codes**: if a coding scheme over a finite additive group
`G` encodes two distinct messages `s₀ ≠ s₁` deterministically as point masses `PMF.pure c₀` and
`PMF.pure c₁`, it cannot be `ε`-non-malleable against additive offsets `{c ↦ c + Δ}` for any
`ε < 1 / 2`. -/
theorem not_isNonMalleableCode_det_additive {S G : Type*} [AddGroup G] [Finite G]
    [Fintype S] (cs : CodingScheme S G) {s₀ s₁ : S} (hne : s₀ ≠ s₁) {c₀ c₁ : G}
    (hc₀ : cs.encode s₀ = PMF.pure c₀) (hc₁ : cs.encode s₁ = PMF.pure c₁)
    {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsNonMalleableCode cs {f : G → G | ∃ Δ : G, f = (· + Δ)} ε := by
  intro hnmc
  obtain ⟨Δ, h0, d₁, hd₁, h1⟩ := exists_additive_tamper_mismatch_of_det cs hne hc₀ hc₁
  obtain ⟨sim, hsim⟩ := hnmc (· + Δ) ⟨Δ, rfl⟩
  have hhalf := half_le_of_tamperExp_pure cs hne hd₁ h0 h1 (hsim s₀) (hsim s₁)
  linarith

end NonMalleableCode

/-! ### 3. AMD Code to Additive Non-Malleable Code Bridge -/

/-- View an `AMDCode` over an additive group `G` as a `NonMalleableCode.CodingScheme`. -/
@[expose] def AMDCode.toCodingScheme {S G : Type*} [AddCommGroup G] (C : AMDCode S G) :
    NonMalleableCode.CodingScheme S G where
  encode := C.encode
  decode := C.decode
  correct := C.correct

namespace NonMalleableCode

/-- **AMD-to-NMC bridge**: any strict non-`⊥` `ε`-strong AMD code over an additive group `G` is
an `ε`-non-malleable code against the family `{c ↦ c + Δ | Δ : G}` of all additive offsets. -/
theorem amdCode_isNonMalleableCode_additive {S G : Type*} [AddCommGroup G] [Fintype S]
    (C : AMDCode S G) {ε : ℝ} (hε : 0 ≤ ε)
    (hC : C.IsStrongAMDNonBot (ENNReal.ofReal ε)) :
    IsNonMalleableCode C.toCodingScheme {f : G → G | ∃ Δ : G, f = (· + Δ)} ε := by
  rintro f ⟨Δ, rfl⟩
  by_cases hΔ : Δ = 0
  · subst hΔ
    refine ⟨PMF.pure none, fun s => ?_⟩
    have ht : tamperExp C.toCodingScheme (· + (0 : G)) s = PMF.pure (some s) :=
      Cslib.Probability.PMF.map_eq_pure_iff.mpr fun c hc => by
        simpa only [AMDCode.toCodingScheme, add_zero] using C.correct s c hc
    rw [ht, evalSim_pure_none, dist_self]
    exact hε
  · refine ⟨PMF.pure (some none), fun s => ?_⟩
    rw [evalSim_pure_some, dist_comm, dist_pure_left]
    have hnone : tamperExp C.toCodingScheme (· + Δ) s none =
        (C.encode s).toOuterMeasure {c | C.decode (c + Δ) = none} := by
      rw [tamperExp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    have hcompl :
        1 - ((C.encode s).toOuterMeasure {c | C.decode (c + Δ) = none}).toReal =
          ((C.encode s).toOuterMeasure {c | C.decode (c + Δ) ≠ none}).toReal := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (C.encode s) {c | C.decode (c + Δ) = none}
      have hset : ({c | C.decode (c + Δ) = none} : Set G)ᶜ = {c | C.decode (c + Δ) ≠ none} := rfl
      rw [hset] at hadd
      linarith
    rw [hnone, hcompl]
    ennreal_to_real using hC s Δ hΔ

/-- Explicit additive non-malleable code obtained by combining the CDFPW generalized polynomial AMD
code `cdfpwAMD F d` ([CramerDodisFehrPadroWichs2008], Section 2.1, Theorem 2, pp. 476–477) with the
AMD-to-additive-NMC bridge `amdCode_isNonMalleableCode_additive` ([DziembowskiPietrzakWichs2018]),
over any finite integral domain `F` with `((d + 2 : ℕ) : F) ≠ 0`. -/
theorem cdfpwAMD_isNonMalleableCode_additive {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    IsNonMalleableCode (AMDCode.cdfpwAMD F d).toAMDCode.toCodingScheme
      {f | ∃ Δ : (Fin d → F) × F × F, f = (· + Δ)}
      (((d + 1 : ℕ) : ℝ) / Fintype.card F) := by
  refine amdCode_isNonMalleableCode_additive (AMDCode.cdfpwAMD F d).toAMDCode (by positivity) ?_
  have h := AMDCode.cdfpwAMD_isStrongAMDNonBot (F := F) d hchar
  have heq : (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) =
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ) / Fintype.card F) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rwa [← heq]

/-- Explicit additive non-malleable code obtained by combining the cubic CDFPW AMD code
`cdfpwCubicAMD F` (the `d = 1` scalar specialization of [CramerDodisFehrPadroWichs2008],
Section 2.1, Theorem 2, pp. 476–477) with `amdCode_isNonMalleableCode_additive`
([DziembowskiPietrzakWichs2018]), over any finite integral domain `F` of characteristic `≠ 3`
(including all binary fields `GF(2^k)`). -/
theorem cdfpwCubicAMD_isNonMalleableCode_additive {F : Type*} [CommRing F] [IsDomain F]
    [Fintype F] [DecidableEq F] (hchar : (3 : F) ≠ 0) :
    IsNonMalleableCode (AMDCode.cdfpwCubicAMD F).toAMDCode.toCodingScheme
      {f | ∃ Δ : F × F × F, f = (· + Δ)}
      ((2 : ℝ) / Fintype.card F) := by
  refine amdCode_isNonMalleableCode_additive (AMDCode.cdfpwCubicAMD F).toAMDCode (by positivity) ?_
  have h := AMDCode.cdfpwCubicAMD_isStrongAMDNonBot (F := F) hchar
  have heq : ((2 : ℝ≥0∞) / Fintype.card F) = ENNReal.ofReal ((2 : ℝ) / Fintype.card F) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rwa [← heq]

end NonMalleableCode

end Cslib.Crypto.Primitives
