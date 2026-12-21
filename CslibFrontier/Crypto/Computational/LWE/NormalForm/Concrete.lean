/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control bounds and refutations for normal-form prime LWE

Original concrete-security infrastructure (`#4088`, not registered textbook theorem endpoints of
[Peikert2016]) building on `Cslib.Crypto.PrimeLWE`
(`CslibFrontier/Crypto/Computational/LWE/NormalForm.lean`),
`Cslib.Crypto.WithinDistinguisherControl` (`CslibFrontier/Crypto/Computational/Control.lean`), and
`Cslib.Probability.ControlTime` (`#5285`):

1. **Finite-control decision and search transfers:** lifts arbitrary `WithinDistinguisherControl`
   and `WithinNormalPrimeSearchControl` adversaries through `normalDecisionReduction` and
   `normalSearchReduction` to explicit `normalControlProfile` overheads via
   `ControlTime.exists_withinControlProfile_prepare`, `ControlTime.exists_keep_controlTime`, and
   `ComputesInControlTimeOn.bind_seqTime`, deriving factor-`4` finite-control transfers and
   recovering asymptotic decision and search security along every polynomially bounded step
   schedule.
2. **Concrete noiseless decision refutation (`normalZeroNoiseHeadDist`):**
   * Uniform strict-PPT noiseless normal-form distinguisher `normalZeroNoiseHeadDist` achieving
     exact advantage `1 - 1 / q κ ≥ 1 / 2` whenever `0 < m κ`, refuting finite-control
     `WithinDistinguisherControl` bounds strictly below `1 - 1 / q κ` and asymptotic normal-form
     decision security under zero noise (without requiring computability of `q`).

## Main definitions

* `Cslib.Crypto.PrimeLWE.WithinNormalPrimeSearchControl`: finite-control `ControlProfile`
  admissibility predicate for normal-form search LWE adversaries.
* `Cslib.Crypto.PrimeLWE.normalControlProfile`: lifted finite-control profile for normal-form
  reductions (`tapes`, `states`, and `seqTime` step schedule).
* `Cslib.Crypto.PrimeLWE.normalZeroNoiseHeadDist`: explicit `q`-independent uniform strict-PPT
  distinguisher testing row `0`, column `0` of the framed matrix word against `encIntBin 0`.

## Main results

* `Cslib.Crypto.PrimeLWE.polynomiallyBounded_normalControlProfile`: polynomial closure of
  `normalControlProfile`.
* `Cslib.Crypto.PrimeLWE.exists_withinDistinguisherControl_normalDecisionReduction`: fixed-overhead
  finite-control lift for `normalDecisionReduction`.
* `Cslib.Crypto.PrimeLWE.exists_withinNormalPrimeSearchControl_normalSearchReduction`:
  fixed-overhead finite-control lift for `normalSearchReduction`.
* `Cslib.Crypto.PrimeLWE.decisionNormalForm_controlWithin`,
  `Cslib.Crypto.PrimeLWE.decisionNormalForm_of_controlWithin`: concrete finite-control factor-`4`
  decision-LWE transfer and asymptotic recovery.
* `Cslib.Crypto.PrimeLWE.searchNormalForm_controlWithin`,
  `Cslib.Crypto.PrimeLWE.searchNormalForm_of_controlWithin`: concrete finite-control factor-`4`
  search-LWE transfer and asymptotic recovery.
* `Cslib.Crypto.PrimeLWE.isPPT_normalZeroNoiseHeadDist`,
  `Cslib.Crypto.PrimeLWE.advantage_normalZeroNoiseHeadDist_eq`: PPT certificate and exact
  `1 - 1 / q κ` distinguishing advantage of `normalZeroNoiseHeadDist` against zero-noise
  error-secret LWE.
* `Cslib.Crypto.PrimeLWE.exists_controlProfile_not_normalDecision_indistinguishableWithin_zeroNoise`
  and `Cslib.Crypto.PrimeLWE.not_computationallyIndistinguishable_normalDecision_zeroNoise`:
  concrete finite-control and asymptotic zero-noise decision refutations without modulus
  computability.

## References

* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016] (February 17, 2016 author PDF),
  Section 4.2.1 (printed p. 23), as background for normal-form prime-modulus LWE.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal _root_.Matrix

section FiniteControlTransfers

/-! ### Finite-control predicates, reductions, and lifted profiles -/

/-- A prime-modulus normal-form search LWE solver runs within finite-control profile `B`
(`B.tapes`, `B.states`, `B.profile`) on `encProd encUnary encBits (κ, word)`. -/
abbrev WithinNormalPrimeSearchControl (_κ : ℕ) (B : ControlProfile)
    (adversary : ℕ → List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits _κ B fun x => adversary x.1 x.2

/-- Lifted finite-control profile for normal-form reductions: prepares transformed samples with
overheads `(c₁, d₁)` and postprocesses the retained input and sub-adversary output with polynomial
glue `(c₂, d₂)`. -/
@[expose] def normalControlProfile (kGlue sGlue c₁ d₁ c₂ d₂ : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := seqTime (prepareSteps c₁ d₁ B.profile) (gluePoly c₂ d₂)

/-- Polynomial closure of `normalControlProfile`'s step schedule. -/
theorem polynomiallyBounded_normalControlProfile (kGlue sGlue c₁ d₁ c₂ d₂ : ℕ)
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B).profile :=
  polynomiallyBounded_seqTime (polynomiallyBounded_prepareSteps hB)
    (polynomiallyBounded_gluePoly c₂ d₂)

/-- Generic finite-control lift across `prepareNormalWord`, optional postprocessing when the
invertibility flag succeeds, and a constant fallback otherwise. -/
private theorem exists_withinControlProfile_normalLift {γ : Type} {out : γ ↪ List Bool}
    {q : ℕ → ℕ} (hq : ComputableInPolyTime q encUnary encNat)
    {onTrue : (ℕ × List Bool) × γ → γ} {fallback : γ}
    (honTrue : ComputableInPolyTime onTrue (encProd (encProd encUnary encBits) out) out) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (adversary : ℕ → List Bool → ProbComp γ),
        WithinControlProfile (encProd encUnary encBits) out κ B (fun x => adversary x.1 x.2) →
        WithinControlProfile (encProd encUnary encBits) out κ
          (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
          (fun x =>
            if (prepareNormalWord (inferredDim x.2) (inferredSamples x.2) (q x.1) x.2).1 then
              (fun b => onTrue (x, b)) <$>
                adversary x.1
                  (prepareNormalWord (inferredDim x.2) (inferredSamples x.2) (q x.1) x.2).2
            else pure fallback) := by
  have hprepWord := computableInPolyTime_prepareNormalWord
    (computableInPolyTime_inferredDim.comp (ComputableInPolyTime.snd encUnary encBits))
    (computableInPolyTime_inferredSamples.comp (ComputableInPolyTime.snd encUnary encBits))
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
    (ComputableInPolyTime.snd encUnary encBits)
  dsimp only [Function.comp_def] at hprepWord
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_keepPrepPost (input := encProd encUnary encBits)
      (encK := encProd encUnary encBits) (middle := encProd encUnary encBits)
      (output := out) (final := out) (keep := id)
      (prepare := fun x =>
        (x.1, (prepareNormalWord (inferredDim x.2) (inferredSamples x.2) (q x.1) x.2).2))
      (post := fun p =>
        if (prepareNormalWord (inferredDim p.1.2) (inferredSamples p.1.2) (q p.1.1) p.1.2).1 then
          onTrue p
        else fallback)
      (by fun_prop) (by realize_ppt) (by realize_ppt)
  refine ⟨kGlue, sGlue, 2 * c, d, c, d, by omega, hd, hc, hd, fun κ B adversary hA =>
    ((hlift κ B (fun x => adversary x.1 x.2) hA).mono le_rfl le_rfl fun _ =>
      seqTime_le (fun m => by
        have hstep := stepEnvelope_mono B.profile
          (gluePoly_mono (by omega : c ≤ 2 * c) (le_refl d) (le_refl m))
        simp only [keepPrepSteps, prepareSteps, gluePoly, mul_assoc] at hstep ⊢
        omega)
        (fun _ => le_rfl) (gluePoly_mono_right c d) _).congr fun x => by
      dsimp only [id_eq]
      split_ifs <;> simp [pmf_norm, PMF.map, PMF.bind_const]⟩

/-- Explicit finite-control lift for `normalDecisionReduction`: fixed overheads
`(kGlue, sGlue, c₁, d₁, c₂, d₂)` independent of `adversary`, `κ`, and `B` map every
`WithinDistinguisherControl` distinguisher into `normalControlProfile`. -/
theorem exists_withinDistinguisherControl_normalDecisionReduction (q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl κ B adversary →
        WithinDistinguisherControl κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
          (normalDecisionReduction q adversary) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hlift⟩ :=
    exists_withinControlProfile_normalLift (out := encBool) hq
      (onTrue := Prod.snd) (fallback := false) (by polytime)
  refine ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B adversary hA =>
    (hlift κ B adversary hA).congr fun ⟨k, word⟩ => ?_⟩
  simp only [normalDecisionReduction, reduceNormalDecision_eq_prepare]
  split_ifs <;> simp [pmf_norm]

/-- Explicit finite-control lift for `normalSearchReduction`: fixed overheads
`(kGlue, sGlue, c₁, d₁, c₂, d₂)` independent of `adversary`, `κ`, and `B` map every
`WithinNormalPrimeSearchControl` solver into `normalControlProfile`. -/
theorem exists_withinNormalPrimeSearchControl_normalSearchReduction (q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (adversary : ℕ → List Bool → ProbComp (List Bool)),
        WithinNormalPrimeSearchControl κ B adversary →
        WithinNormalPrimeSearchControl κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)
          (normalSearchReduction q adversary) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hlift⟩ :=
    exists_withinControlProfile_normalLift (out := encBits) hq (fallback := [])
      (onTrue := fun p => recoverNormalSearchWord (inferredDim p.1.2) (q p.1.1) p.1.2 p.2)
      (computableInPolyTime_recoverNormalSearchWord
        (computableInPolyTime_inferredDim.comp (by polytime))
        (hq.comp (by polytime)) (by polytime) (by polytime))
  exact ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B adversary hA =>
    (hlift κ B adversary hA).congr fun ⟨_, _⟩ => by
      simp only [normalSearchReduction, reduceNormalSearch_eq_prepare]⟩

/-! ### Finite-control transfers and asymptotic recovery -/

/-- **Concrete finite-control normal-form decision transfer:** whenever `q` is computable in binary
polynomial time, any finite-control uniform-secret decision bound `(WithinDistinguisherControl, ε)`
on `n κ + m κ` samples yields fixed overheads `(kGlue, sGlue, c₁, d₁, c₂, d₂)` and a concrete
`Game.IndistinguishableWithin` bound `4 * ε κ (normalControlProfile ... B)` for error-secret
normal form on `m κ` samples. -/
theorem decisionNormalForm_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdec : Game.IndistinguishableWithin
      (fun (D : Distinguisher) κ =>
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ) (D κ))
      (fun (D : Distinguisher) κ =>
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ) (D κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.IndistinguishableWithin
        (fun (D : Distinguisher) κ =>
          distinguishingGame (realEnsembleErrorSecret n m q noise κ) (D κ))
        (fun (D : Distinguisher) κ =>
          distinguishingGame (uniformEnsemble n m q κ) (D κ))
        WithinDistinguisherControl
        (fun κ B => 4 * ε κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinDistinguisherControl_normalDecisionReduction q hq
  exact ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B adversary hB =>
    (advantage_errorSecret_le_four_mul_normalDecisionReduction n m q noise adversary κ).trans
      (mul_le_mul_of_nonneg_left (hdec κ _ _ (hmap κ B adversary hB)) zero_le)⟩

/-- Concrete-to-asymptotic recovery of error-secret decision-LWE indistinguishability from
finite-control `WithinDistinguisherControl` uniform-secret bounds that are negligible along every
polynomially bounded step profile. -/
theorem decisionNormalForm_of_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdec : Game.IndistinguishableWithin
      (fun (D : Distinguisher) κ =>
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ) (D κ))
      (fun (D : Distinguisher) κ =>
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ) (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (realEnsembleErrorSecret n m q noise)
      (uniformEnsemble n m q) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, -, -, -, -, hconc⟩ :=
    decisionNormalForm_controlWithin n m q noise hq hdec
  exact indistinguishable_of_controlWithin hconc fun B hB =>
    (hneg _ (polynomiallyBounded_normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ hB)).const_mul 4

/-- **Concrete finite-control normal-form search transfer:** whenever `q` is computable in binary
polynomial time, any finite-control uniform-secret search bound
`(WithinNormalPrimeSearchControl, ε)` on `n κ + m κ` samples yields fixed overheads
`(kGlue, sGlue, c₁, d₁, c₂, d₂)` and a concrete `Game.SuccWithin` bound
`4 * ε κ (normalControlProfile ... B)` for `searchGameErrorSecret` on `m κ` samples. -/
theorem searchNormalForm_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsearch : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (A κ))
      WithinNormalPrimeSearchControl ε) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
          searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (A κ))
        WithinNormalPrimeSearchControl
        (fun κ B => 4 * ε κ (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinNormalPrimeSearchControl_normalSearchReduction q hq
  exact ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B adversary hB =>
    (succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction n m q noise
      adversary κ).trans
      (mul_le_mul_of_nonneg_left (hsearch κ _ _ (hmap κ B adversary hB)) zero_le)⟩

/-- Concrete-to-asymptotic recovery of error-secret search-LWE security from finite-control
`WithinNormalPrimeSearchControl` uniform-secret bounds that are negligible along every polynomially
bounded step profile. -/
theorem searchNormalForm_of_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsearch : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (A κ))
      WithinNormalPrimeSearchControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits adversary →
        Negligible fun κ =>
          Game.succProbability
            (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, -, -, -, -, hconc⟩ :=
    searchNormalForm_controlWithin n m q noise hq hsearch
  intro adversary hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le
    ((hneg _ (polynomiallyBounded_normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ hB)).const_mul 4)
    fun κ => hconc κ B adversary (hw κ)

end FiniteControlTransfers

section Refutations

/-! ### Concrete zero-noise refutations -/

/-- Explicit `q`-independent uniform strict-PPT distinguisher for noiseless error-secret LWE:
checks whether row `0`, entry `0` of the framed matrix word equals `encIntBin 0 = [false]`. -/
@[expose] def normalZeroNoiseHeadDist : Distinguisher :=
  fun _ word => pure (decide (((frames ((frames word).headD [])).headD []) = [false]))

/-- `normalZeroNoiseHeadDist` is unconditionally uniform strict PPT (`IsPPT encBool`). -/
@[program_certificate]
theorem isPPT_normalZeroNoiseHeadDist : IsPPT encBool normalZeroNoiseHeadDist := by
  realize_ppt [normalZeroNoiseHeadDist]

private theorem normalZeroNoiseHeadDist_encMatrix (κ : ℕ) {m k q : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin k) (ZMod q)) (hk : 0 < k) :
    normalZeroNoiseHeadDist κ (encMatrix m k q M) =
      pure (decide (M ⟨0, hm⟩ ⟨0, hk⟩ = 0)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hz : encZMod q (0 : ZMod q) = [false] := by simp [encZMod, ZMod.cast_zero]
  rw [normalZeroNoiseHeadDist, encMatrix, Function.Embedding.coeFn_mk, frames_encList,
    List.ofFn_succ, List.map_cons, List.headD_cons, frames_encList, List.ofFn_succ, List.map_cons,
    List.headD_cons]
  simp only [← hz, (encZMod q).injective.eq_iff]
  rfl

private theorem realGame_normalZeroNoiseHeadDist_eq_one {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {κ : ℕ} (hm : 0 < m κ) :
    Game.succProbability
      (distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) κ)
        (normalZeroNoiseHeadDist κ)) = 1 := by
  simp only [Game.succProbability_eq_one_iff, distinguishingGame_eq_bind, realEnsembleErrorSecret,
    publicMatrixLawErrorSecret, PMF.pi_pure, pmf_norm,
    normalZeroNoiseHeadDist_encMatrix κ hm _ (Nat.succ_pos _)]
  simp [LWE.publicMatrix, Matrix.mulVec, dotProduct, PMF.bind_const]

private theorem uniformGame_normalZeroNoiseHeadDist_eq_inv {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {κ : ℕ} (hm : 0 < m κ) :
    Game.succProbability
      (distinguishingGame (uniformEnsemble n m q κ) (normalZeroNoiseHeadDist κ)) =
      1 / (q κ : ℝ≥0) := by
  rw [Game.succProbability_eq_iff_apply_true_eq, distinguishingGame_eq_bind, uniformEnsemble]
  simp only [pmf_norm, normalZeroNoiseHeadDist_encMatrix κ hm _ (Nat.succ_pos _)]
  change ((PMF.uniformOfFintype (Fin (m κ) → Fin (n κ + 1) → ZMod (q κ))).map
      (((fun a : ZMod (q κ) => decide (a = 0)) ∘ (fun row => row ⟨0, Nat.succ_pos _⟩)) ∘
        (fun M => M ⟨0, hm⟩))) true = _
  rw [← PMF.map_comp, ← PMF.map_comp,
    Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (m κ) => _) ⟨0, hm⟩,
    Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (n κ + 1) => _) ⟨0, _⟩,
    Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card, one_div]
  exact (ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q κ)).ne_zero)).symm

/-- Exact `1 - 1 / q κ` distinguishing advantage of `normalZeroNoiseHeadDist` against noiseless
normal-form LWE whenever `0 < m κ` (`1 - 1 / q κ ≥ 1 / 2` for every prime `q κ`). -/
theorem advantage_normalZeroNoiseHeadDist_eq (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    {κ : ℕ} (hm : 0 < m κ) :
    Game.advantage
        (distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) κ)
          (normalZeroNoiseHeadDist κ))
        (distinguishingGame (uniformEnsemble n m q κ) (normalZeroNoiseHeadDist κ)) =
      (1 : ℝ≥0) - 1 / (q κ : ℝ≥0) := by
  have hinv_le : (1 : ℝ≥0) / (q κ : ℝ≥0) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (Fact.out : Nat.Prime (q κ)).one_lt.le) (Nat.cast_nonneg _)
  rw [← NNReal.coe_inj, Game.coe_advantage, realGame_normalZeroNoiseHeadDist_eq_one hm,
    uniformGame_normalZeroNoiseHeadDist_eq_inv hm, NNReal.coe_sub hinv_le, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hinv_le))]

/-- Finite-control noiseless normal-form decision refutation: without requiring any
computability assumption on `q`, a polynomially bounded `ControlProfile` `B` refutes
`Game.IndistinguishableWithin _ _ WithinDistinguisherControl ε` at every `(κ, m κ)` with
`0 < m κ` and `ε κ B < 1 - 1 / (q κ : ℝ≥0)`. -/
theorem exists_controlProfile_not_normalDecision_indistinguishableWithin_zeroNoise
    (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 0 < m κ → ε κ B < 1 - 1 / (q κ : ℝ≥0) →
        ¬ Game.IndistinguishableWithin
          (fun (D : Distinguisher) k =>
            distinguishingGame (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0) k) (D k))
          (fun (D : Distinguisher) k =>
            distinguishingGame (uniformEnsemble n m q k) (D k))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_normalZeroNoiseHeadDist
  exact ⟨B, hBpoly, fun κ hm hlt =>
    Game.IndistinguishableWithin.not_of_lt κ B normalZeroNoiseHeadDist (hB κ)
      (advantage_normalZeroNoiseHeadDist_eq n m q hm ▸ hlt)⟩

/-- Unconditional asymptotic refutation of noiseless normal-form decision LWE whenever at least one
sample is present for every `κ` (`hm : ∀ κ, 0 < m κ`). -/
theorem not_computationallyIndistinguishable_normalDecision_zeroNoise (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (hm : ∀ κ, 0 < m κ) :
    ¬ ComputationallyIndistinguishable
      (realEnsembleErrorSecret n m q (fun _ => PMF.pure 0))
      (uniformEnsemble n m q) := by
  intro hci
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le (hci normalZeroNoiseHeadDist isPPT_normalZeroNoiseHeadDist) fun κ => ?_)
  have hinv : (1 : ℝ≥0) / (q κ : ℝ≥0) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (Fact.out : Nat.Prime (q κ)).two_le)
  rw [advantage_normalZeroNoiseHeadDist_eq n m q (hm κ)]
  exact le_tsub_of_add_le_left
    (by simpa [add_comm] using (add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq (by norm_num))

end Refutations

end Cslib.Crypto.PrimeLWE
