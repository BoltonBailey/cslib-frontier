/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Subsingleton
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Algebraic Manipulation Detection (AMD) Codes

Information-theoretic definitions, security hierarchy, weak-vs-strong separation, and the
Cramer–Dodis–Fehr–Padró–Wichs [CramerDodisFehrPadroWichs2008] generalized polynomial systematic
AMD code construction over finite integral domains (in particular finite fields).

This module models randomized encodings semantically as `PMF G` distributions over an additive
commutative group `G`; no machine execution or running-time claim is made.

## Main definitions

* `Cslib.Crypto.Primitives.AMDCode`,
  `Cslib.Crypto.Primitives.AMDCode.SystematicAMDCode`: general and systematic AMD codes.
* `Cslib.Crypto.Primitives.AMDCode.mapGroup`: transport of an `AMDCode` along an additive group
  equivalence `G ≃+ G'`.
* `Cslib.Crypto.Primitives.AMDCode.IsStrongAMDNonBot`,
  `Cslib.Crypto.Primitives.AMDCode.IsStrongAMD`,
  `Cslib.Crypto.Primitives.AMDCode.IsWeakAMD`: strict non-`⊥` tamper rejection, strong worst-case
  forgery resistance, and weak uniform-message forgery resistance.
* `Cslib.Crypto.Primitives.AMDCode.weakQuadraticAMD`: deterministic quadratic tag separating weak
  AMD from strong AMD.
* `Cslib.Crypto.Primitives.AMDCode.cdfpwTag`,
  `Cslib.Crypto.Primitives.AMDCode.cdfpwAMD`,
  `Cslib.Crypto.Primitives.AMDCode.cdfpwCubicAMD`: systematic polynomial AMD code
  `f(s, x) = x ^ (d + 2) + ∑ i, s i * x ^ (i + 1)` and its cubic (`d = 1`) specialization valid
  in characteristic `≠ 3` (including all binary fields `GF(2^k)`).
* `Cslib.Crypto.Primitives.AMDCode.cdfpwCoordEquiv`,
  `Cslib.Crypto.Primitives.AMDCode.cdfpwVecAMD`: coordinatewise additive group packing for
  composition with linear secret sharing.

## Main results

* `Cslib.Crypto.Primitives.AMDCode.IsStrongAMDNonBot.isStrongAMD`,
  `Cslib.Crypto.Primitives.AMDCode.IsStrongAMD.isWeakAMD`: security hierarchy implications.
* `Cslib.Crypto.Primitives.AMDCode.IsStrongAMDNonBot.mapGroup`,
  `Cslib.Crypto.Primitives.AMDCode.IsStrongAMD.mapGroup`: invariance under additive group
  isomorphisms.
* `Cslib.Crypto.Primitives.AMDCode.SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff`: tag-equation
  characterization of strict non-`⊥` security for systematic AMD codes.
* `Cslib.Crypto.Primitives.AMDCode.weakQuadraticAMD_isWeakAMD`,
  `Cslib.Crypto.Primitives.AMDCode.not_isStrongAMD_weakQuadraticAMD`: weak-vs-strong separation.
* `Cslib.Crypto.Primitives.AMDCode.cdfpwAMD_isStrongAMDNonBot`,
  `Cslib.Crypto.Primitives.AMDCode.cdfpwCubicAMD_isStrongAMDNonBot`,
  `Cslib.Crypto.Primitives.AMDCode.cdfpwVecAMD_isStrongAMDNonBot`: `(d + 1) / |F|` (resp. `2 / |F|`)
  strict non-`⊥` strong AMD security bounds when `((d + 2 : ℕ) : F) ≠ 0` (resp. `(3 : F) ≠ 0`).

## References

* [R. Cramer, Y. Dodis, S. Fehr, C. Padró, and D. Wichs, *Detection of Algebraic Manipulation with
  Applications to Robust Secret Sharing and Fuzzy Extractors*][CramerDodisFehrPadroWichs2008].
-/

public section

namespace Cslib.Crypto.Primitives

open scoped BigOperators ENNReal Polynomial
open Cslib.Probability.PMF

/-! ### 1. General and Systematic AMD Codes -/

/-- An algebraic manipulation detection (AMD) code with message space `S` and additive codeword
group `G` [CramerDodisFehrPadroWichs2008]. -/
structure AMDCode (S G : Type*) [AddCommGroup G] where
  /-- Randomized encoding distribution on the additive group `G`. -/
  encode : S → PMF G
  /-- Deterministic decoding returning `some s` on valid codewords or `none` (`⊥`). -/
  decode : G → Option S
  /-- Completeness: every codeword in the support of `encode s` decodes to `some s`. -/
  correct : ∀ s : S, ∀ c ∈ (encode s).support, decode c = some s

namespace AMDCode

/-- A systematic AMD code specified by its authentication tag `tag : S → X → T`.
Encoding samples `x ← U(X)` and outputs `(s, x, tag s x)`; decoding accepts iff
`t = tag s x` [CramerDodisFehrPadroWichs2008]. -/
@[ext]
structure SystematicAMDCode (S X T : Type*) where
  /-- Authentication tag `f(s, x) ∈ T`. -/
  tag : S → X → T

/-- Transport an `AMDCode` along an additive group isomorphism `e : G ≃+ G'`. -/
noncomputable def mapGroup {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (C : AMDCode S G) (e : G ≃+ G') : AMDCode S G' where
  encode s := (C.encode s).map e
  decode c' := C.decode (e.symm c')
  correct s c' hc' := by
    rcases (PMF.mem_support_map_iff _ _ _).mp hc' with ⟨c, hc, rfl⟩
    simpa only [AddEquiv.symm_apply_apply] using C.correct s c hc

@[simp]
theorem mapGroup_encode {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (C : AMDCode S G) (e : G ≃+ G') (s : S) :
    (C.mapGroup e).encode s = (C.encode s).map e := by rfl

@[simp]
theorem mapGroup_decode {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (C : AMDCode S G) (e : G ≃+ G') (c' : G') :
    (C.mapGroup e).decode c' = C.decode (e.symm c') := by rfl

/-- **Strong non-`⊥` AMD security** (strict tamper rejection): for every message `s` and every
nonzero offset `Δ ≠ 0`, tampering `c ↦ c + Δ` fails to be rejected with probability at most `δ`.
This is a strict strengthening of [CramerDodisFehrPadroWichs2008] Definition 1 (p. 475), which
defines only `IsStrongAMD` (`Pr[D(E(s) + Δ) ∉ {s, ⊥}] ≤ δ`). -/
@[expose] def IsStrongAMDNonBot {S G : Type*} [AddCommGroup G]
    (C : AMDCode S G) (δ : ℝ≥0∞) : Prop :=
  ∀ (s : S) (Δ : G), Δ ≠ 0 →
    (C.encode s).toOuterMeasure {c | C.decode (c + Δ) ≠ none} ≤ δ

/-- **Strong AMD security** (worst-case forgery resistance; [CramerDodisFehrPadroWichs2008],
Definition 1, p. 475): for every message `s` and every offset `Δ`, tampering `c ↦ c + Δ` decodes to
a distinct valid message with probability at most `δ`. -/
@[expose] def IsStrongAMD {S G : Type*} [AddCommGroup G]
    (C : AMDCode S G) (δ : ℝ≥0∞) : Prop :=
  ∀ (s : S) (Δ : G),
    (C.encode s).toOuterMeasure
      {c | C.decode (c + Δ) ≠ none ∧ C.decode (c + Δ) ≠ some s} ≤ δ

/-- **Weak AMD security** (uniform-message forgery resistance; noted following Definition 1,
p. 475 of [CramerDodisFehrPadroWichs2008]): for a uniformly random message `s ← U(S)` and any offset
`Δ` chosen independently of `s`,
tampering causes forgery with probability at most `δ`. -/
@[expose] def IsWeakAMD {S G : Type*} [AddCommGroup G] [Fintype S] [Nonempty S]
    (C : AMDCode S G) (δ : ℝ≥0∞) : Prop :=
  ∀ Δ : G,
    ((uniformOfFintype S).bind fun s => (C.encode s).map fun c => (s, c)).toOuterMeasure
      {sc | C.decode (sc.2 + Δ) ≠ none ∧ C.decode (sc.2 + Δ) ≠ some sc.1} ≤ δ

/-- Monotonicity of `IsStrongAMDNonBot` in the error bound `δ`. -/
theorem IsStrongAMDNonBot.mono {S G : Type*} [AddCommGroup G]
    {C : AMDCode S G} {δ₁ δ₂ : ℝ≥0∞} (h : C.IsStrongAMDNonBot δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsStrongAMDNonBot δ₂ :=
  fun s Δ hΔ => (h s Δ hΔ).trans hle

/-- Monotonicity of `IsStrongAMD` in the error bound `δ`. -/
theorem IsStrongAMD.mono {S G : Type*} [AddCommGroup G]
    {C : AMDCode S G} {δ₁ δ₂ : ℝ≥0∞} (h : C.IsStrongAMD δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsStrongAMD δ₂ :=
  fun s Δ => (h s Δ).trans hle

/-- Monotonicity of `IsWeakAMD` in the error bound `δ`. -/
theorem IsWeakAMD.mono {S G : Type*} [AddCommGroup G] [Fintype S] [Nonempty S]
    {C : AMDCode S G} {δ₁ δ₂ : ℝ≥0∞} (h : C.IsWeakAMD δ₁) (hle : δ₁ ≤ δ₂) :
    C.IsWeakAMD δ₂ :=
  fun Δ => (h Δ).trans hle

/-- Strict non-`⊥` tamper detection implies strong AMD forgery resistance. -/
theorem IsStrongAMDNonBot.isStrongAMD {S G : Type*} [AddCommGroup G]
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMDNonBot δ) :
    C.IsStrongAMD δ := by
  intro s Δ
  by_cases hΔ : Δ = 0
  · subst hΔ
    rw [toOuterMeasure_eq_zero_of_forall_notMem_support _ fun c hc hmem => by
      simp [C.correct s c hc] at hmem]
    exact zero_le
  · refine (MeasureTheory.measure_mono (μ := (C.encode s).toOuterMeasure) ?_).trans (h s Δ hΔ)
    exact fun _ hc => hc.1

/-- Strong AMD security implies weak AMD security by averaging over uniform `s`. -/
theorem IsStrongAMD.isWeakAMD {S G : Type*} [AddCommGroup G] [Fintype S] [Nonempty S]
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMD δ) :
    C.IsWeakAMD δ := by
  intro Δ
  refine toOuterMeasure_bind_le (uniformOfFintype S) _ _ fun s => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact h s Δ

/-- `mapGroup` preserves `IsStrongAMDNonBot`. -/
theorem IsStrongAMDNonBot.mapGroup {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMDNonBot δ) (e : G ≃+ G') :
    (C.mapGroup e).IsStrongAMDNonBot δ := by
  intro s Δ' hΔ'
  have hΔ : e.symm Δ' ≠ 0 := by
    intro hzero
    exact hΔ' (by simpa [map_zero] using congrArg e hzero)
  simp only [mapGroup_encode, mapGroup_decode, PMF.toOuterMeasure_map_apply]
  have hset :
      (e : G → G') ⁻¹' {c' | C.decode (e.symm (c' + Δ')) ≠ none} =
        {c | C.decode (c + e.symm Δ') ≠ none} := by
    ext c
    simp [map_add]
  rw [hset]
  exact h s (e.symm Δ') hΔ

/-- `mapGroup` preserves `IsStrongAMD`. -/
theorem IsStrongAMD.mapGroup {S G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    {C : AMDCode S G} {δ : ℝ≥0∞} (h : C.IsStrongAMD δ) (e : G ≃+ G') :
    (C.mapGroup e).IsStrongAMD δ := by
  intro s Δ'
  simp only [mapGroup_encode, mapGroup_decode, PMF.toOuterMeasure_map_apply]
  have hset :
      (e : G → G') ⁻¹'
          {c' | C.decode (e.symm (c' + Δ')) ≠ none ∧ C.decode (e.symm (c' + Δ')) ≠ some s} =
        {c | C.decode (c + e.symm Δ') ≠ none ∧ C.decode (c + e.symm Δ') ≠ some s} := by
    ext c
    simp [map_add]
  rw [hset]
  exact h s (e.symm Δ')

namespace SystematicAMDCode

/-- Encoding of a systematic AMD code: sample `x ← U(X)` and return `(s, x, tag s x)`. -/
private noncomputable def encode {S X T : Type*} [Fintype X] [Nonempty X]
    (C : SystematicAMDCode S X T) (s : S) : PMF (S × X × T) :=
  (uniformOfFintype X).map fun x => (s, x, C.tag s x)

/-- Decoding of a systematic AMD code: return `some s` iff `t = tag s x`. -/
@[expose] def decode {S X T : Type*} [DecidableEq T]
    (C : SystematicAMDCode S X T) : S × X × T → Option S
  | (s, x, t) => if t = C.tag s x then some s else none

/-- View a systematic AMD code as an `AMDCode` over the product group `S × X × T`. -/
noncomputable def toAMDCode {S X T : Type*}
    [AddCommGroup S] [AddCommGroup X] [AddCommGroup T]
    [Fintype X] [Nonempty X] [DecidableEq T]
    (C : SystematicAMDCode S X T) : AMDCode S (S × X × T) where
  encode := C.encode
  decode := C.decode
  correct s c hc := by
    unfold encode at hc
    rcases (PMF.mem_support_map_iff _ _ _).mp hc with ⟨x, _, rfl⟩
    simp [decode]

@[simp]
theorem toAMDCode_encode {S X T : Type*}
    [AddCommGroup S] [AddCommGroup X] [AddCommGroup T]
    [Fintype X] [Nonempty X] [DecidableEq T]
    (C : SystematicAMDCode S X T) (s : S) :
    C.toAMDCode.encode s = (uniformOfFintype X).map fun x => (s, x, C.tag s x) := by rfl

@[simp]
theorem toAMDCode_decode {S X T : Type*}
    [AddCommGroup S] [AddCommGroup X] [AddCommGroup T]
    [Fintype X] [Nonempty X] [DecidableEq T]
    (C : SystematicAMDCode S X T) (c : S × X × T) :
    C.toAMDCode.decode c = C.decode c := by rfl

/-- Characterization of `IsStrongAMDNonBot` for systematic codes via the tag tampering equation
`tag (s + Δs) (x + Δx) = tag s x + Δt`. -/
theorem isStrongAMDNonBot_toAMDCode_iff {S X T : Type*}
    [AddCommGroup S] [AddCommGroup X] [AddCommGroup T]
    [Fintype X] [Nonempty X] [DecidableEq T]
    (C : SystematicAMDCode S X T) (δ : ℝ≥0∞) :
    C.toAMDCode.IsStrongAMDNonBot δ ↔
      ∀ (s Δs : S) (Δx : X) (Δt : T), (Δs, Δx, Δt) ≠ 0 →
        (uniformOfFintype X).toOuterMeasure
          {x | C.tag (s + Δs) (x + Δx) = C.tag s x + Δt} ≤ δ := by
  have hmeas : ∀ (s Δs : S) (Δx : X) (Δt : T),
      (C.toAMDCode.encode s).toOuterMeasure
          {c | C.toAMDCode.decode (c + (Δs, Δx, Δt)) ≠ none} =
        (uniformOfFintype X).toOuterMeasure
          {x | C.tag (s + Δs) (x + Δx) = C.tag s x + Δt} := by
    intro s Δs Δx Δt
    rw [toAMDCode_encode, PMF.toOuterMeasure_map_apply]
    congr 1
    ext x
    simp [decode, eq_comm]
  constructor
  · intro h s Δs Δx Δt hΔ
    rw [← hmeas]
    exact h s (Δs, Δx, Δt) hΔ
  · intro h s ⟨Δs, Δx, Δt⟩ hΔ
    rw [hmeas]
    exact h s Δs Δx Δt hΔ

end SystematicAMDCode

/-! ### 2. Weak-vs-Strong Separation (Deterministic Quadratic Tag) -/

/-- Deterministic quadratic systematic code `tag s () = s ^ 2` over a commutative ring `F`.
Over any finite integral domain of characteristic `≠ 2`, it is `1 / |F|`-weakly AMD secure yet
fails strong AMD security for every `δ < 1` whenever `F` is nontrivial. -/
@[expose] def weakQuadraticAMD (F : Type*) [CommRing F] : SystematicAMDCode F Unit F where
  tag s _ := s ^ 2

/-- `weakQuadraticAMD F` is `1 / |F|`-weakly AMD secure whenever `(2 : F) ≠ 0`. -/
theorem weakQuadraticAMD_isWeakAMD (F : Type*) [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] (hchar : (2 : F) ≠ 0) :
    (weakQuadraticAMD F).toAMDCode.IsWeakAMD ((1 : ℝ≥0∞) / Fintype.card F) := by
  intro ⟨Δs, Δx, Δt⟩
  have hunit : uniformOfFintype Unit = PMF.pure () := eq_of_subsingleton _ _
  have hmap :
      ((uniformOfFintype F).bind fun s =>
          ((weakQuadraticAMD F).toAMDCode.encode s).map fun c => (s, c)) =
        (uniformOfFintype F).map fun s => (s, (s, (), s ^ 2)) := by
    simp only [SystematicAMDCode.toAMDCode_encode, weakQuadraticAMD, hunit,
      PMF.map, Function.comp_def, PMF.pure_bind]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  by_cases hΔs : Δs = 0
  · have hempty :
        (fun s : F => (s, (s, (), s ^ 2))) ⁻¹'
          {sc | (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ none ∧
            (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ some sc.1} = ∅ := by
      ext s
      simp [SystematicAMDCode.decode, hΔs]
    rw [hempty]
    simp
  · let p : F[X] := Polynomial.C (2 * Δs) * Polynomial.X + Polynomial.C (Δs ^ 2 - Δt)
    have hcoeff1 : p.coeff 1 = 2 * Δs := by
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, ↓reduceIte, mul_one, Nat.one_ne_zero, add_zero]
    have hne : p ≠ 0 := by
      intro hp
      have h0 : p.coeff 1 = 0 := by simp [hp]
      rw [hcoeff1] at h0
      exact mul_ne_zero hchar hΔs h0
    have hdeg : p.natDegree ≤ 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      have hm0 : m ≠ 0 := by omega
      have hm1 : m ≠ 1 := hm.ne'
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, ite_eq_right (fun h => absurd h hm1),
        ite_eq_right (fun h => absurd h hm0), mul_zero, add_zero]
    have hsub : ∀ s ∈ (fun s : F => (s, (s, (), s ^ 2))) ⁻¹'
        {sc | (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ none ∧
          (weakQuadraticAMD F).toAMDCode.decode (sc.2 + (Δs, Δx, Δt)) ≠ some sc.1},
        p.eval s = (0 : F[X]).eval s := by
      intro s hs
      have hdec : s ^ 2 + Δt = (s + Δs) ^ 2 := by
        simpa [SystematicAMDCode.decode, weakQuadraticAMD] using hs.1
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero]
      linear_combination -hdec
    simpa only [Nat.cast_one] using
      toOuterMeasure_uniformOfFintype_le_of_eval_eq hne hdeg (by simp) hsub

/-- `weakQuadraticAMD F` is not `δ`-strongly AMD secure for any `δ < 1` over any nontrivial
commutative ring `F`. -/
theorem not_isStrongAMD_weakQuadraticAMD (F : Type*) [CommRing F] [Nontrivial F] [DecidableEq F]
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ (weakQuadraticAMD F).toAMDCode.IsStrongAMD δ := by
  intro hstrong
  have hunit : uniformOfFintype Unit = PMF.pure () := eq_of_subsingleton _ _
  have h0 := hstrong (0 : F) ((1 : F), (), (1 : F))
  have henc : (weakQuadraticAMD F).toAMDCode.encode (0 : F) = PMF.pure ((0 : F), (), (0 : F)) := by
    simp [SystematicAMDCode.toAMDCode_encode, weakQuadraticAMD, hunit]
  rw [henc, PMF.toOuterMeasure_pure_apply] at h0
  have hmem :
      ((0 : F), (), (0 : F)) ∈
        {c | (weakQuadraticAMD F).toAMDCode.decode (c + ((1 : F), (), (1 : F))) ≠ none ∧
          (weakQuadraticAMD F).toAMDCode.decode (c + ((1 : F), (), (1 : F))) ≠ some (0 : F)} := by
    simp [SystematicAMDCode.decode, weakQuadraticAMD]
  simp only [hmem, ↓reduceIte] at h0
  exact not_le_of_gt hδ h0

/-! ### 3. Generalized Polynomial Systematic AMD Construction -/

/-- Authentication tag `f(s, x) = x ^ (d + 2) + ∑ i : Fin d, s i * x ^ (i + 1)` over a
commutative ring `F` [CramerDodisFehrPadroWichs2008]. Valid for all `d : ℕ` (including `d = 0`). -/
@[expose] def cdfpwTag {F : Type*} [CommRing F] {d : ℕ} (s : Fin d → F) (x : F) : F :=
  x ^ (d + 2) + ∑ i : Fin d, s i * x ^ (i.val + 1)

/-- The systematic polynomial AMD code for `d`-tuples over `F` [CramerDodisFehrPadroWichs2008]. -/
@[expose] def cdfpwAMD (F : Type*) [CommRing F] (d : ℕ) :
    SystematicAMDCode (Fin d → F) F F where
  tag := cdfpwTag

private noncomputable def cdfpwTamperPoly {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) : F[X] :=
  (Polynomial.X + Polynomial.C Δx) ^ (d + 2) - Polynomial.X ^ (d + 2) +
    ∑ i : Fin d,
      (Polynomial.C (s i + Δs i) * (Polynomial.X + Polynomial.C Δx) ^ (i.val + 1) -
        Polynomial.C (s i) * Polynomial.X ^ (i.val + 1)) -
    Polynomial.C Δt

private theorem eval_cdfpwTamperPoly {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt x : F) :
    (cdfpwTamperPoly s Δs Δx Δt).eval x =
      cdfpwTag (s + Δs) (x + Δx) - (cdfpwTag s x + Δt) := by
  simp only [cdfpwTamperPoly, cdfpwTag, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Pi.add_apply, Finset.sum_sub_distrib]
  ring

private theorem coeff_X_add_C_pow_eq_zero_of_lt {F : Type*} [CommRing F]
    {n m : ℕ} (hnm : n < m) (a : F) :
    ((Polynomial.X + Polynomial.C a) ^ n).coeff m = 0 := by
  rw [Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero, mul_zero]

private theorem coeff_tamperSum_eq_zero_of_gt {F : Type*} [CommRing F] {d m : ℕ}
    (s Δs : Fin d → F) (Δx : F) (hm : d < m) :
    ∑ i : Fin d,
      ((Polynomial.C (s i + Δs i) * (Polynomial.X + Polynomial.C Δx) ^ (i.val + 1)).coeff m -
        (Polynomial.C (s i) * Polynomial.X ^ (i.val + 1)).coeff m) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : i.val + 1 < m := by omega
  have hne : m ≠ i.val + 1 := by omega
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [coeff_X_add_C_pow_eq_zero_of_lt hi, ite_eq_right (fun h => absurd h hne)]
  ring

private theorem natDegree_cdfpwTamperPoly_le {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) :
    (cdfpwTamperPoly s Δs Δx Δt).natDegree ≤ d + 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  simp only [cdfpwTamperPoly, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  have hsum := coeff_tamperSum_eq_zero_of_gt s Δs Δx (by omega : d < m)
  have hC : (Polynomial.C Δt).coeff m = 0 := by
    rw [Polynomial.coeff_C, ite_eq_right (fun h => absurd h (by omega))]
  have hlead :
      ((Polynomial.X + Polynomial.C Δx) ^ (d + 2)).coeff m -
        (Polynomial.X ^ (d + 2)).coeff m = 0 := by
    by_cases hmeq : m = d + 2
    · subst hmeq
      simp [Polynomial.coeff_X_add_C_pow]
    · rw [coeff_X_add_C_pow_eq_zero_of_lt (by omega : d + 2 < m), Polynomial.coeff_X_pow,
        ite_eq_right (fun h => absurd h hmeq)]
      ring
  rw [hlead, hsum, hC]
  ring

private theorem coeff_cdfpwTamperPoly_succ {F : Type*} [CommRing F] {d : ℕ}
    (s Δs : Fin d → F) (Δx Δt : F) :
    (cdfpwTamperPoly s Δs Δx Δt).coeff (d + 1) = ((d + 2 : ℕ) : F) * Δx := by
  simp only [cdfpwTamperPoly, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  have hsum := coeff_tamperSum_eq_zero_of_gt s Δs Δx (by omega : d < d + 1)
  have hC : (Polynomial.C Δt).coeff (d + 1) = 0 := by
    rw [Polynomial.coeff_C, ite_eq_right (fun h => absurd h (Nat.succ_ne_zero d))]
  have hX : (Polynomial.X ^ (d + 2) : F[X]).coeff (d + 1) = 0 := by
    rw [Polynomial.coeff_X_pow, ite_eq_right (fun h => absurd h (by omega))]
  have hpow :
      ((Polynomial.X + Polynomial.C Δx) ^ (d + 2)).coeff (d + 1) = ((d + 2 : ℕ) : F) * Δx := by
    rw [Polynomial.coeff_X_add_C_pow, show d + 2 - (d + 1) = 1 by omega, pow_one,
      Nat.choose_succ_self_right (d + 1), mul_comm]
  rw [hpow, hX, hsum, hC]
  ring

private theorem cdfpwTamperPoly_ne_zero {F : Type*} [CommRing F] [IsDomain F] {d : ℕ}
    (hchar : ((d + 2 : ℕ) : F) ≠ 0)
    (s Δs : Fin d → F) (Δx Δt : F) (hΔ : (Δs, Δx, Δt) ≠ 0) :
    cdfpwTamperPoly s Δs Δx Δt ≠ 0 := by
  intro hp
  by_cases hdx : Δx ≠ 0
  · have h0 : (cdfpwTamperPoly s Δs Δx Δt).coeff (d + 1) = 0 := by simp [hp]
    rw [coeff_cdfpwTamperPoly_succ] at h0
    exact mul_ne_zero hchar hdx h0
  · push Not at hdx
    subst hdx
    have hp' : (∑ i : Fin d, Polynomial.C (Δs i) * Polynomial.X ^ (i.val + 1)) -
        Polynomial.C Δt = 0 := by
      simpa only [cdfpwTamperPoly, map_zero, add_zero, sub_self, zero_add, map_add, add_mul,
        add_sub_cancel_left] using hp
    by_cases hdt : Δt ≠ 0
    · have h0 := congrArg (fun q : F[X] => q.coeff 0) hp'
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_zero,
        Finset.sum_eq_zero (fun i _ => by simp), zero_sub, neg_eq_zero] at h0
      exact hdt h0
    · push Not at hdt
      subst hdt
      have hds : Δs ≠ 0 := fun hds0 => hΔ (by simp [hds0])
      obtain ⟨j, hj⟩ : ∃ j : Fin d, Δs j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hds (funext hall)
      have hcoeff := congrArg (fun q : F[X] => q.coeff (j.val + 1)) hp'
      rw [Polynomial.coeff_zero, map_zero, sub_zero, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single j] at hcoeff
      · exact hj (by simpa using hcoeff)
      · intro i _ hij
        simp [show j.val ≠ i.val from fun h => hij (Fin.ext h.symm)]
      · intro hjmem
        exact absurd (Finset.mem_univ j) hjmem

/-- **Strong non-`⊥` security of `cdfpwAMD`:** over any finite integral domain `F` with
`((d + 2 : ℕ) : F) ≠ 0`, `cdfpwAMD F d` detects every nonzero additive tampering offset with
failure probability at most `(d + 1) / |F|`. This proves the strict `IsStrongAMDNonBot`
strengthening of [CramerDodisFehrPadroWichs2008] Theorem 2 (Section 2.1, pp. 476–477); Theorem 2's
`IsStrongAMD` (Definition 1, p. 475) bound follows directly via `IsStrongAMDNonBot.isStrongAMD`. -/
theorem cdfpwAMD_isStrongAMDNonBot {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwAMD F d).toAMDCode.IsStrongAMDNonBot
      (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff]
  intro s Δs Δx Δt hΔ
  refine toOuterMeasure_uniformOfFintype_le_of_eval_eq
    (p := cdfpwTamperPoly s Δs Δx Δt) (q := 0) (d := d + 1)
    (cdfpwTamperPoly_ne_zero hchar s Δs Δx Δt hΔ)
    (natDegree_cdfpwTamperPoly_le s Δs Δx Δt)
    (by simp) fun x hx => ?_
  rw [Polynomial.eval_zero, eval_cdfpwTamperPoly, sub_eq_zero]
  exact hx

/-! ### 4. Cubic Specialization (`d = 1`, Valid in Characteristic 2) and Vector Packing -/

/-- Scalar cubic systematic AMD code `f(s, x) = x ^ 3 + s * x`, the `d = 1` scalar specialization
of the polynomial construction in [CramerDodisFehrPadroWichs2008] Theorem 2 (Section 2.1,
pp. 476–477; not separately named in the paper), valid over every finite integral domain of
characteristic `≠ 3` (including all binary fields `GF(2^k)`). -/
@[expose] def cdfpwCubicAMD (F : Type*) [CommRing F] : SystematicAMDCode F F F where
  tag s x := x ^ 3 + s * x

/-- Strict non-`⊥` security of `cdfpwCubicAMD F`: error at most `2 / |F|` when `(3 : F) ≠ 0`. -/
theorem cdfpwCubicAMD_isStrongAMDNonBot {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] (hchar : (3 : F) ≠ 0) :
    (cdfpwCubicAMD F).toAMDCode.IsStrongAMDNonBot ((2 : ℝ≥0∞) / Fintype.card F) := by
  rw [SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff]
  intro s Δs Δx Δt hΔ
  have hchar1 : ((1 + 2 : ℕ) : F) ≠ 0 := by simpa using hchar
  have hΔ' : ((fun _ : Fin 1 => Δs), Δx, Δt) ≠ 0 := by
    intro h0
    apply hΔ
    rcases Prod.mk.inj h0 with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    have hds : Δs = 0 := by simpa using congrFun h1 0
    simp [hds, h2, h3]
  have h1 := (SystematicAMDCode.isStrongAMDNonBot_toAMDCode_iff (cdfpwAMD F 1) _).mp
    (cdfpwAMD_isStrongAMDNonBot 1 hchar1) (fun _ => s) (fun _ => Δs) Δx Δt hΔ'
  have hset :
      {x : F | (cdfpwCubicAMD F).tag (s + Δs) (x + Δx) = (cdfpwCubicAMD F).tag s x + Δt} =
        {x : F | (cdfpwAMD F 1).tag ((fun _ => s) + (fun _ => Δs)) (x + Δx) =
          (cdfpwAMD F 1).tag (fun _ => s) x + Δt} := by
    ext x
    simp [cdfpwCubicAMD, cdfpwAMD, cdfpwTag]
  rw [hset]
  simpa using h1

/-- Coordinatewise additive group equivalence
`((Fin d → F) × F × F) ≃+ ((Fin d ⊕ Unit ⊕ Unit) → F)` for plugging `cdfpwAMD` directly into
coordinatewise linear secret sharing. -/
def cdfpwCoordEquiv (F : Type*) [AddCommGroup F] (d : ℕ) :
    ((Fin d → F) × F × F) ≃+ ((Fin d ⊕ Unit ⊕ Unit) → F) where
  toFun := fun (s, x, t) => Sum.elim s (Sum.elim (fun _ => x) (fun _ => t))
  invFun v := (fun i => v (Sum.inl i), v (Sum.inr (Sum.inl ())), v (Sum.inr (Sum.inr ())))
  left_inv := fun (_, _, _) => rfl
  right_inv v := by
    ext k
    rcases k with i | (⟨⟩ | ⟨⟩) <;> rfl
  map_add' := fun (_, _, _) (_, _, _) => by
    ext k
    rcases k with i | (⟨⟩ | ⟨⟩) <;> rfl

@[simp]
theorem cdfpwCoordEquiv_apply {F : Type*} [AddCommGroup F] (d : ℕ)
    (s : Fin d → F) (x t : F) :
    cdfpwCoordEquiv F d (s, x, t) = Sum.elim s (Sum.elim (fun _ => x) (fun _ => t)) := by rfl

@[simp]
theorem cdfpwCoordEquiv_symm_apply {F : Type*} [AddCommGroup F] (d : ℕ)
    (v : (Fin d ⊕ Unit ⊕ Unit) → F) :
    (cdfpwCoordEquiv F d).symm v =
      (fun i => v (Sum.inl i), v (Sum.inr (Sum.inl ())), v (Sum.inr (Sum.inr ()))) := by rfl

/-- Vector-valued `cdfpwAMD` with codeword group `(Fin d ⊕ Unit ⊕ Unit) → F`. -/
noncomputable def cdfpwVecAMD (F : Type*) [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    (d : ℕ) : AMDCode (Fin d → F) ((Fin d ⊕ Unit ⊕ Unit) → F) :=
  (cdfpwAMD F d).toAMDCode.mapGroup (cdfpwCoordEquiv F d)

@[simp]
theorem cdfpwVecAMD_encode {F : Type*} [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    (d : ℕ) (s : Fin d → F) :
    (cdfpwVecAMD F d).encode s = ((cdfpwAMD F d).toAMDCode.encode s).map (cdfpwCoordEquiv F d) := by
  rfl

@[simp]
theorem cdfpwVecAMD_decode {F : Type*} [CommRing F] [Fintype F] [Nonempty F] [DecidableEq F]
    (d : ℕ) (v : (Fin d ⊕ Unit ⊕ Unit) → F) :
    (cdfpwVecAMD F d).decode v = (cdfpwAMD F d).decode ((cdfpwCoordEquiv F d).symm v) := by rfl

/-- `cdfpwVecAMD F d` inherits strong non-`⊥` `(d + 1) / |F|`-AMD security. -/
theorem cdfpwVecAMD_isStrongAMDNonBot {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    (cdfpwVecAMD F d).IsStrongAMDNonBot (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  (cdfpwAMD_isStrongAMDNonBot d hchar).mapGroup (cdfpwCoordEquiv F d)

end AMDCode

end Cslib.Crypto.Primitives
