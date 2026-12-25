/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Word
public import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size -- shake: keep
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
import CslibFrontier.Crypto.Game.Order -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag -- shake: keep
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# EUF-CMA Security of Word-Level Pointcheval–Sanders Signatures

This module defines the interactive Type-3 bilinear hardness assumption `PSAssumptionHard` and
proves existential unforgeability under adaptive chosen-message attack (EUF-CMA) in the standard
model (no random oracle) for the word-level Pointcheval–Sanders signature algorithms defined in
`CslibFrontier.Crypto.Computational.PointchevalSandersSig.Word`, for any fixed constant block
length `r : ℕ` (not uniform in a growing `r(n)`).

`PSAssumptionHard` is novel to this library (inspired by Pointcheval–Sanders, CT-RSA 2016,
rather than a source-verified CT-RSA 2016 theorem endpoint; tracked in issue #5293 and inventoried
in `manual/programs-crypto-and-probability/assumptions.md`).

## Main definitions

* `Cslib.Crypto.PointchevalSandersSig.encPSInput`,
  `Cslib.Crypto.PointchevalSandersSig.PSAdversary`,
  `Cslib.Crypto.PointchevalSandersSig.PSAdversary.IsPPT`,
  `Cslib.Crypto.PointchevalSandersSig.psAssumptionOracle`,
  `Cslib.Crypto.PointchevalSandersSig.psAssumptionWin`,
  `Cslib.Crypto.PointchevalSandersSig.psAssumptionGame`,
  `Cslib.Crypto.PointchevalSandersSig.PSAssumptionHard`: interactive single-scalar Type-3
  bilinear PS assumption over a `DecodablePairingGroupFamily`.
* `Cslib.Crypto.PointchevalSandersSig.psVectorEufCmaFixed`,
  `Cslib.Crypto.PointchevalSandersSig.psVectorEufCmaGame`: fixed-parameter and setup-averaged
  adaptive EUF-CMA experiments over a `BiDecodablePairingGroupFamily` and canonical `r`-message
  vectors, giving the forger both the encoded group description `d` and the public-key payload
  `pkWord`.
* `Cslib.Crypto.PointchevalSandersSig.psToAssumptionAdversary`: direct algebraic-masking
  reduction from an adaptive word forger to `PSAssumptionHard`.

## Main results

* `Cslib.Crypto.PointchevalSandersSig.PSAssumptionHard.negligible_expected_inv_order`: the
  expected inverse group order `(∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal` is negligible
  under `PSAssumptionHard`.
* `Cslib.Crypto.PointchevalSandersSig.isPPT_psToAssumptionAdversary`: strict-PPT witness for the
  reduction adversary.
* `Cslib.Crypto.PointchevalSandersSig.psVectorEufCma_of_psAssumptionHard`: adaptive standard-model
  EUF-CMA security for fixed constant `r`-block word signatures under `PSAssumptionHard`.
-/

public section

namespace Cslib.Crypto.PointchevalSandersSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Interactive single-scalar PS hardness assumption -/

/-- Input encoding for single-scalar PS assumption adversaries as the right-nested framed product
`encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))` over `(n, (d, (XWord, YWord)))`,
with security parameter `n` encoded in unary (`encUnary`). -/
abbrev encPSInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))

/-- Adaptive oracle adversary against the single-scalar PS assumption. -/
abbrev PSAdversary (P : PairingGroupFamily) :=
  ℕ → P.G₀.Desc × List Bool × List Bool → FunctionOracleComp Unit (List Bool × List Bool)

/-- Uniform strict oracle-PPT efficiency for a `PSAdversary`. -/
@[expose] def PSAdversary.IsPPT (P : PairingGroupFamily) (adversary : PSAdversary P) : Prop :=
  IsOraclePPTOn (encPSInput P) (encProd encBits encBits) fun x => adversary x.1 x.2

/-- Ideal single-scalar PS signing oracle on `s ∈ ZMod q`: refuses non-canonical queries without
logging and otherwise draws a fresh uniform nonzero base `(u : ZMod q) • g₀` and returns
`(u • g₀, (u * (x + s * y)) • g₀)`. -/
@[expose] noncomputable def psAssumptionOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x y : ZMod (P.G₀.order d)) (request : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d))) PMF (List Bool) :=
  fun queried =>
    match scalarModDecoder (P.G₀.order d) request.2 with
    | none => PMF.pure ([], queried)
    | some s =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u =>
        let h : P.G₀.Carrier d := (u : ZMod (P.G₀.order d)) • P.G₀.generator d
        let s2 : P.G₀.Carrier d :=
          ((u : ZMod (P.G₀.order d)) * (x + s * y)) • P.G₀.generator d
        (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s2), s :: queried)

/-- Fixed-parameter single-scalar PS forgery predicate on adversary output `(sWord, sigWord)`. -/
@[expose] noncomputable def psAssumptionWin (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x y : ZMod (P.G₀.order d)) (sWord sigWord : List Bool)
    (queried : List (ZMod (P.G₀.order d))) : Bool :=
  match scalarModDecoder (P.G₀.order d) sWord, bitsPairDecoder.decode sigWord with
  | some sStar, some (s1Word, s2Word) =>
    match P.decode₀ d s1Word, P.decode₀ d s2Word with
    | some s1, some s2 =>
      decide (sStar ∉ queried ∧ s1 ≠ 0 ∧
        P.pair d s1 (x • P.G₁.generator d + sStar • (y • P.G₁.generator d)) =
          P.pair d s2 (P.G₁.generator d))
    | _, _ => false
  | _, _ => false

/-- The single-scalar Type-3 interactive Pointcheval–Sanders experiment relative to `setup`. -/
@[expose] noncomputable def psAssumptionGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : PSAdversary P.toPairingGroupFamily) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
        let xWord := P.G₁.encode d (x • P.G₁.generator d)
        let yWord := P.G₁.encode d (y • P.G₁.generator d)
        (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
          (adversary n (d, xWord, yWord)) []).map fun ((sWord, sigWord), queried) =>
          psAssumptionWin P d x y sWord sigWord queried

/-- Hardness of the single-scalar interactive Type-3 Pointcheval–Sanders assumption relative to
`setup`: every uniform strict oracle-PPT adversary wins `psAssumptionGame` with negligible
probability.

This predicate is novel to this library; it is an interactive assumption in Type-3 bilinear
groups that is not known to follow from static bilinear assumptions such as `DecisionBDH` or
`CoCDH`, and is plausible in the generic bilinear group model. It is plausible only in asymmetric
Type-3 pairing families where no efficient homomorphism `ψ : G₁ → G₀` exists: on symmetric
pairing families (`G₁ = G₀`) or any Type-2 family admitting an efficient homomorphism `ψ : G₁ → G₀`,
an adversary breaks `PSAssumptionHard` in zero queries via `x • g₀ = ψ(x • g₁)` by outputting
`(0, (g₀, ψ(x • g₁)))`, so `psVectorEufCma_of_psAssumptionHard` holds vacuously there. -/
@[expose] def PSAssumptionHard (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ adversary : PSAdversary P.toPairingGroupFamily,
    PSAdversary.IsPPT P.toPairingGroupFamily adversary →
    Negligible fun n => Game.succProbability (psAssumptionGame P setup adversary n)

private noncomputable def breakZeroPSAdversary (P : PairingGroupFamily) : PSAdversary P :=
  fun _ input =>
    let d := input.1
    pure (encNat 0, encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0))

private theorem isPPT_breakZeroPSAdversary (P : PairingGroupFamily) :
    PSAdversary.IsPPT P (breakZeroPSAdversary P) := by
  realize_ppt [PSAdversary.IsPPT, breakZeroPSAdversary]

private theorem expected_inv_order_le_succProbability_breakZeroPSAdversary
    (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.succProbability
        (psAssumptionGame P setup (breakZeroPSAdversary P.toPairingGroupFamily) n) := by
  have hfixed (d : P.G₀.Desc) :
      (P.G₀.order d : ℝ≥0∞)⁻¹ ≤
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
            (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
              (breakZeroPSAdversary P.toPairingGroupFamily n
                (d, P.G₁.encode d (x • P.G₁.generator d),
                  P.G₁.encode d (y • P.G₁.generator d))) []).map
              fun ((sWord, sigWord), queried) =>
                psAssumptionWin P d x y sWord sigWord queried) true := by
    have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order d)))
    have hdec0 : scalarModDecoder (P.G₀.order d) (encNat 0) =
        some (0 : ZMod (P.G₀.order d)) := by
      simpa using scalarModDecoder_encNat (0 : ZMod (P.G₀.order d))
    have hsigDec := bitsPairDecoder.decode_enc
      (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)
    have hwin0 : ∀ y : ZMod (P.G₀.order d),
        psAssumptionWin P d 0 y (encNat 0)
          (encProd encBits encBits
            (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)) [] = true := by
      intro y
      simp only [psAssumptionWin, hdec0, hsigDec, P.decode₀_encode, List.not_mem_nil,
        not_false_eq_true, true_and, zero_smul, add_zero, map_zero, LinearMap.zero_apply,
        decide_eq_true_eq, ne_eq, P.G₀.generator_ne_zero d]
    have hmap0 : ∀ y : ZMod (P.G₀.order d),
        ((PMF.pure ((encNat 0, encProd encBits encBits
          (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)),
          ([] : List (ZMod (P.G₀.order d))))).map
          (fun out => psAssumptionWin P d 0 y out.1.1 out.1.2 out.2)) = PMF.pure true := by
      intro y
      rw [← PMF.bind_pure_comp, PMF.pure_bind]
      exact congrArg PMF.pure (hwin0 y)
    simp only [breakZeroPSAdversary, ProbOracleComp.runWith_pure, hmap0, PMF.bind_const,
      PMF.pure_apply, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ZMod.card, le_refl]
  have hsum : ∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹ ≤
      (psAssumptionGame P setup (breakZeroPSAdversary P.toPairingGroupFamily) n) true := by
    simp only [psAssumptionGame, PMF.bind_apply]
    exact tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hfixed d) zero_le
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hsum

/-- Expected inverse group order is negligible under `PSAssumptionHard`: if
`PSAssumptionHard P setup` holds, then `n ↦ (∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal` is
negligible. -/
theorem PSAssumptionHard.negligible_expected_inv_order {P : DecodablePairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hHard : PSAssumptionHard P setup) :
    Negligible fun n => (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal :=
  negligible_of_le (hHard _ (isPPT_breakZeroPSAdversary P.toPairingGroupFamily))
    (expected_inv_order_le_succProbability_breakZeroPSAdversary P setup)

/-! ### Statistical and algebraic support lemmas -/

private theorem map_uniform_exists_dotProd_eq_le {q r : ℕ} [hq : Fact q.Prime]
    (mStar : Fin r → ZMod q) :
    ∀ (queried : List (Fin r → ZMod q)), mStar ∉ queried →
      ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
        decide (∃ m ∈ queried, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true ≤
        (queried.length : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹
  | [], _ => by simp
  | m :: ms, hnot => by
    have hm_ne : m - mStar ≠ 0 := by
      intro h0
      exact hnot (List.mem_cons.mpr (Or.inl (sub_eq_zero.mp h0).symm))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm_ne
    have hms_not : mStar ∉ ms := fun h => hnot (List.mem_cons_of_mem _ h)
    have hsingle : ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
        decide (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true = (q : ℝ≥0∞)⁻¹ := by
      have hdot : ∀ α : Fin r → ZMod q,
          (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i) ↔
            (∑ i : Fin r, α i * (m i - mStar i) = 0) := by
        intro α
        simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      have hmap : ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
          decide (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) =
          ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
            ∑ i : Fin r, α i * (m - mStar) i).map fun z => decide (z = 0) := by
        rw [PMF.map_comp]
        congr 1 with α
        simp [hdot]
      rw [hmap, Probability.uniformOfFintype_map_linearComb hi₀,
        Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]
    have hsplit : ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
        decide (∃ x ∈ m :: ms, ∑ i : Fin r, α i * x i = ∑ i : Fin r, α i * mStar i)) true ≤
        ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
          decide (∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)) true +
        ((PMF.uniformOfFintype (Fin r → ZMod q)).map fun α =>
          decide (∃ x ∈ ms, ∑ i : Fin r, α i * x i = ∑ i : Fin r, α i * mStar i)) true := by
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      refine Probability.PMF.map_true_le_add _ fun α _ h => ?_
      simp only [decide_eq_true_eq, List.mem_cons, exists_eq_or_imp] at h ⊢
      exact h
    calc _ ≤ _ := hsplit
      _ ≤ (q : ℝ≥0∞)⁻¹ + (ms.length : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
        add_le_add hsingle.le (map_uniform_exists_dotProd_eq_le mStar ms hms_not)
      _ = ((m :: ms).length : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        ring

/-! ### Adaptive EUF-CMA game and direct strict-PPT reduction -/

/-- Fixed-parameter adaptive EUF-CMA experiment for word-level Pointcheval–Sanders signatures over
canonical `r`-message vectors. The forger receives `(d, pkWord)` encoded canonically as
`encProd P.G₀.encDesc encBits (d, pkWord)`. -/
@[expose] noncomputable def psVectorEufCmaFixed (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  ProbComp.eval do
    let (pkWord, skWord) ← psVectorKeyGen P.toDecodablePairingGroupFamily d r n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P.toDecodablePairingGroupFamily n d r) skWord))
      (adversary n (encProd P.G₀.encDesc encBits (d, pkWord)))).run []
    let ((msgWord, sigWord), queried) := out
    return isMsgVector (P.G₀.order d) r msgWord && !queried.contains msgWord &&
      psVectorVerify P d r pkWord msgWord sigWord

/-- Adaptive EUF-CMA experiment for word-level Pointcheval–Sanders signatures over canonical
`r`-message vectors, sampling group parameters `d ← setup n` and passing `(d, pkWord)` encoded as
`encProd P.G₀.encDesc encBits (d, pkWord)` to the forger. -/
@[expose] noncomputable def psVectorEufCmaGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (setup n).bind fun d => psVectorEufCmaFixed P d r adversary n

/-- Uniform polynomial bit-length bound for valid `G₀` signature pairs. -/
private def psReplyLimit (P : PairingGroupFamily) (c₀ d₀ : ℕ) (d : P.G₀.Desc) : ℕ :=
  3 * (c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀) + 2

@[local fun_prop]
private theorem computableInPolyTime_psReplyLimit (P : PairingGroupFamily)
    {c₀ d₀ : ℕ} {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) :
    ComputableInPolyTime (fun a => psReplyLimit P c₀ d₀ (d a)) enc encUnary := by
  unfold psReplyLimit
  have hlen : ComputableInPolyTime (fun a => (P.G₀.encDesc (d a)).length) enc encUnary :=
    (ComputableInPolyTime.encoding_length P.G₀.encDesc).comp hd
  fun_prop

/-- Build masked public key elements `α_i • Y + β_i • g₁` in `G₁`. -/
private def mkMaskedYWords (P : PairingGroupFamily) (d : P.G₀.Desc) (YWord : List Bool) :
    ∀ k : ℕ, (Fin k → ℕ) → (Fin k → ℕ) → List (List Bool)
  | 0, _, _ => []
  | k + 1, αs, βs =>
    let q := P.G₀.order d
    let g₁Word := P.G₁.encode d (P.G₁.generator d)
    let yiWord := P.G₁.add (d, P.G₁.smul (d, αs 0 % q, YWord), P.G₁.smul (d, βs 0 % q, g₁Word))
    yiWord :: mkMaskedYWords P d YWord k (fun i => αs i.succ) (fun i => βs i.succ)

@[local fun_prop]
private theorem computableInPolyTime_mkMaskedYWords (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {YWord : α → List Bool} :
    ∀ k : ℕ, ∀ {αs βs : α → Fin k → ℕ},
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime YWord enc encBits →
      ComputableInPolyTime αs enc (encFinFn k encNat) →
      ComputableInPolyTime βs enc (encFinFn k encNat) →
      ComputableInPolyTime (fun a => mkMaskedYWords P (d a) (YWord a) k (αs a) (βs a)) enc
        (encList encBits)
  | 0, _, _, _, _, _, _ => by
    simpa [mkMaskedYWords] using ComputableInPolyTime.const ([] : List (List Bool))
  | k + 1, αs, βs, hd, hY, hα, hβ => by
    have _ : ComputableInPolyTime (fun a => αs a 0) enc encNat :=
      (ComputableInPolyTime.finFn_apply encNat 0).comp hα
    have _ : ComputableInPolyTime (fun a => βs a 0) enc encNat :=
      (ComputableInPolyTime.finFn_apply encNat 0).comp hβ
    have hαtail : ComputableInPolyTime (fun a => fun i : Fin k => αs a i.succ) enc
        (encFinFn k encNat) :=
      ComputableInPolyTime.finFn fun i => (ComputableInPolyTime.finFn_apply encNat i.succ).comp hα
    have hβtail : ComputableInPolyTime (fun a => fun i : Fin k => βs a i.succ) enc
        (encFinFn k encNat) :=
      ComputableInPolyTime.finFn fun i => (ComputableInPolyTime.finFn_apply encNat i.succ).comp hβ
    have _ := computableInPolyTime_mkMaskedYWords P k hd hY hαtail hβtail
    realize_ppt [mkMaskedYWords]

/-- Stateless oracle handler simulating the `r`-block PS signing oracle via one call to the
single-scalar PS oracle. -/
private def psReductionHandler (P : PairingGroupFamily) (c₀ d₀ : ℕ) (d : P.G₀.Desc)
    (r : ℕ) (αNats βNats : List ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ =>
  match natListDecoder.decode request.2 with
  | none => return ([], ())
  | some mNats =>
    let q := P.G₀.order d
    if mNats.length == r && mNats.all (· < q) then do
      let s := PrimeOrderGroupFamily.dotProductNat q mNats αNats
      let b := PrimeOrderGroupFamily.dotProductNat q mNats βNats
      let raw ← List.take (psReplyLimit P c₀ d₀ d) <$> ProbOracleComp.query ((), encNat s)
      match bitsPairDecoder.decode raw with
      | none => return ([], ())
      | some (hWord, s2Word) =>
        let masked := P.G₀.add (d, s2Word, P.G₀.smul (d, b, hWord))
        return (encProd encBits encBits (hWord, masked), ())
    else return ([], ())

/-- Explicit uniform strict-PPT reduction adversary from an `r`-block adaptive word forger to
`PSAssumptionHard`. -/
noncomputable def psToAssumptionAdversary (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) : PSAdversary P := fun n input => do
  let (d, xWord, yWord) := input
  let αs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp n d))
  let βs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp n d))
  let αNats := List.ofFn fun i => αs i % P.G₀.order d
  let βNats := List.ofFn fun i => βs i % P.G₀.order d
  let pkWord := encPKPayload
    (xWord, mkMaskedYWords P d yWord r (fun i => αs i) (fun i => βs i))
  let ((mStarWord, sigStarWord), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (psReductionHandler P c₀ d₀ d r αNats βNats))
    (adversary n (encProd P.G₀.encDesc encBits (d, pkWord)))).run ()
  let q := P.G₀.order d
  match natListDecoder.decode mStarWord, bitsPairDecoder.decode sigStarWord with
  | some mNats, some (s1Word, s2Word) =>
    let sStar := PrimeOrderGroupFamily.dotProductNat q mNats αNats
    let bStar := PrimeOrderGroupFamily.dotProductNat q mNats βNats
    let s2Out := P.G₀.add (d, s2Word,
      P.G₀.smul (d, PrimeOrderGroupFamily.negModNat q bStar, s1Word))
    return (encNat sStar, encProd encBits encBits (s1Word, s2Out))
  | _, _ => return ([], [])

private theorem psReplyLimit_bound {P : PairingGroupFamily} {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (d : P.G₀.Desc) (h s₂ : P.G₀.Carrier d) :
    (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂)).length ≤
      psReplyLimit P c₀ d₀ d := by
  have h1 := hbound d h
  have h2 := hbound d s₂
  unfold psReplyLimit
  enc_len

private structure PSRedEnv (P : PairingGroupFamily) (r : ℕ) where
  n : ℕ
  d : P.G₀.Desc
  xWord : List Bool
  yWord : List Bool
  αs : Fin r → ℕ
  βs : Fin r → ℕ

private enc_structure encPSRedEnv (P : PairingGroupFamily) (r : ℕ) : PSRedEnv P r where
  n : encUnary,
  d : (P.G₀.encDesc),
  xWord : encBits,
  yWord : encBits,
  αs : (encFinFn r encNat),
  βs : (encFinFn r encNat)

private structure PSPostIn (P : PairingGroupFamily) (r : ℕ) where
  env : PSRedEnv P r
  word1 : List Bool
  word2 : List Bool

private enc_structure encPSPostIn (P : PairingGroupFamily) (r : ℕ) : PSPostIn P r where
  env : (encPSRedEnv P r),
  word1 : encBits,
  word2 : encBits

private def psHandlerPost (P : PairingGroupFamily) (r : ℕ) (z : PSPostIn P r) : List Bool :=
  match natListDecoder.decode z.word1, bitsPairDecoder.decode z.word2 with
  | some mNats, some (hWord, s2Word) =>
    let q := P.G₀.order z.env.d
    let b := PrimeOrderGroupFamily.dotProductNat q mNats (List.ofFn z.env.βs)
    encProd encBits encBits (hWord, P.G₀.add (z.env.d, s2Word, P.G₀.smul (z.env.d, b, hWord)))
  | _, _ => []

private theorem computableInPolyTime_psHandlerPost (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime (psHandlerPost P r) (encPSPostIn P r) encBits := by
  have _ := natListDecoder.computable
  have _ := bitsPairDecoder.computable
  realize_ppt [psHandlerPost]

private theorem isOraclePPTOn_psReductionHandler (P : PairingGroupFamily) (c₀ d₀ r : ℕ) :
    IsOraclePPTOn (encHandlerCall (encPSRedEnv P r) encUnit encUnit) (encProd encBits encUnit)
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
        psReductionHandler P c₀ d₀ x.1.d r (List.ofFn x.1.αs) (List.ofFn x.1.βs) x.2.1 x.2.2) := by
  let E := encHandlerCall (encPSRedEnv P r) encUnit encUnit
  have _ := natListDecoder.computable
  have hquery : IsOraclePPTOn E encBits
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
        List.take (psReplyLimit P c₀ d₀ x.1.d) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encNat (PrimeOrderGroupFamily.dotProductNat (P.G₀.order x.1.d)
              ((natListDecoder.decode x.2.1.2).getD []) (List.ofFn x.1.αs)))) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hwrap : ComputableInPolyTime
      (fun pair : (PSRedEnv P r × (Unit × List Bool) × Unit) × List Bool =>
        (psHandlerPost P r ⟨pair.1.1, pair.1.2.1.2, pair.2⟩, ()))
      (encProd E encBits) (encProd encBits encUnit) :=
    ((computableInPolyTime_psHandlerPost P r).comp (by realize_ppt)).prod (by realize_ppt)
  have hbranch := hquery.map_with
    (f := fun inp raw => (psHandlerPost P r ⟨inp.1, inp.2.1.2, raw⟩, ())) hwrap
  have hcond : ComputableInPolyTime
      (fun x : PSRedEnv P r × (Unit × List Bool) × Unit =>
        isMsgVector (P.G₀.order x.1.d) r x.2.1.2) E encBool := by
    realize_ppt
  have hite := IsOraclePPTOn.cond hcond hbranch
    ((ComputableInPolyTime.const (([] : List Bool), ())).isOraclePPTOn)
  refine hite.congr fun x State oracle s => ?_
  dsimp only [psReductionHandler, isMsgVector]
  rcases Option.eq_none_or_eq_some (natListDecoder.decode x.2.1.2) with hm | ⟨mNats, hm⟩
  · simp [hm]
  · simp only [hm, Option.getD_some]
    by_cases hc : (mNats.length == r && mNats.all (· < P.G₀.order x.1.d)) = true
    · simp only [hc, ↓reduceIte, map_eq_pure_bind]
      refine congrArg (fun p => ProbOracleComp.runWith oracle p s) (congrArg (Bind.bind _) ?_)
      funext raw
      dsimp only [psHandlerPost]
      rw [hm]
      cases bitsPairDecoder.decode raw <;> rfl
    · simp [hc]

private theorem mkMaskedYWords_mod (P : PairingGroupFamily) (d : P.G₀.Desc) (YWord : List Bool) :
    ∀ k : ℕ, ∀ αs βs : Fin k → ℕ,
      mkMaskedYWords P d YWord k (fun i => αs i % P.G₀.order d) (fun i => βs i % P.G₀.order d) =
        mkMaskedYWords P d YWord k αs βs
  | 0, _, _ => rfl
  | k + 1, αs, βs => by
    simp only [mkMaskedYWords, Nat.mod_mod]
    congr 1
    exact mkMaskedYWords_mod P d YWord k _ _

private theorem isPPT_psRunBody (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (encPSRedEnv P r) (encProd (encProd encBits encBits) encUnit)
      (fun env : PSRedEnv P r =>
        let pkWord := encPKPayload
          (env.xWord, mkMaskedYWords P env.d env.yWord r env.αs env.βs)
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (psReductionHandler P c₀ d₀ env.d r (List.ofFn env.αs) (List.ofFn env.βs)))
          (adversary env.n (encProd P.G₀.encDesc encBits (env.d, pkWord)))).run ()) := by
  have hprep : ComputableInPolyTime
      (fun env : PSRedEnv P r =>
        (env.n, encProd P.G₀.encDesc encBits (env.d,
          encPKPayload (env.xWord, mkMaskedYWords P env.d env.yWord r env.αs env.βs))))
      (encPSRedEnv P r) (encProd encUnary encBits) := by
    realize_ppt
  exact IsOraclePPT.run_interpret_preprocess_open_of_finite
    (External := Unit) (Caller := PSRedEnv P r) (State := Unit)
    hadv hprep (isOraclePPTOn_psReductionHandler P c₀ d₀ r) (ComputableInPolyTime.const ())

private def psAdversaryPost (P : PairingGroupFamily) (r : ℕ) (z : PSPostIn P r) :
    List Bool × List Bool :=
  let q := P.G₀.order z.env.d
  match natListDecoder.decode z.word1, bitsPairDecoder.decode z.word2 with
  | some mNats, some (s1Word, s2Word) =>
    let sStar := PrimeOrderGroupFamily.dotProductNat q mNats (List.ofFn z.env.αs)
    let bStar := PrimeOrderGroupFamily.dotProductNat q mNats (List.ofFn z.env.βs)
    let s2Out := P.G₀.add (z.env.d, s2Word,
      P.G₀.smul (z.env.d, PrimeOrderGroupFamily.negModNat q bStar, s1Word))
    (encNat sStar, encProd encBits encBits (s1Word, s2Out))
  | _, _ => ([], [])

private theorem computableInPolyTime_psAdversaryPost (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime (psAdversaryPost P r) (encPSPostIn P r) (encProd encBits encBits) := by
  have _ := natListDecoder.computable
  have _ := bitsPairDecoder.computable
  realize_ppt [psAdversaryPost]

private theorem computableInPolyTime_psMakeEnv (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        (⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2,
          fun i => p.1.2 i % P.G₀.order p.1.1.2.1,
          fun i => p.2 i % P.G₀.order p.1.1.2.1⟩ : PSRedEnv P r))
      (encProd (encProd (encPSInput P) (encFinFn r encNat)) (encFinFn r encNat))
      (encPSRedEnv P r) := by
  let EEnv := encProd (encProd (encPSInput P) (encFinFn r encNat)) (encFinFn r encNat)
  have hαMod : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        fun i : Fin r => p.1.2 i % P.G₀.order p.1.1.2.1) EEnv (encFinFn r encNat) :=
    ComputableInPolyTime.finFn fun i => by realize_ppt
  have hβMod : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc × List Bool × List Bool) × (Fin r → ℕ)) × (Fin r → ℕ) =>
        fun i : Fin r => p.2 i % P.G₀.order p.1.1.2.1) EEnv (encFinFn r encNat) :=
    ComputableInPolyTime.finFn fun i => by realize_ppt
  realize_ppt

private noncomputable def psRedBody (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (env : PSRedEnv P r) :
    FunctionOracleComp Unit ((List Bool × List Bool) × Unit) :=
  let pkWord := encPKPayload (env.xWord, mkMaskedYWords P env.d env.yWord r env.αs env.βs)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (psReductionHandler P c₀ d₀ env.d r (List.ofFn env.αs) (List.ofFn env.βs)))
    (adversary env.n (encProd P.G₀.encDesc encBits (env.d, pkWord)))).run ()

private noncomputable def psRedStep2 (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (inp : ℕ × P.G₀.Desc × List Bool × List Bool) (αs : Fin r → ℕ) :
    FunctionOracleComp Unit (List Bool × List Bool) := do
  let βs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp inp.1 inp.2.1))
  let env : PSRedEnv P r :=
    ⟨inp.1, inp.2.1, inp.2.2.1, inp.2.2.2,
      fun i => αs i % P.G₀.order inp.2.1, fun i => βs i % P.G₀.order inp.2.1⟩
  let out ← psRedBody P c₀ d₀ r adversary env
  return psAdversaryPost P r ⟨env, out.1.1, out.1.2⟩

/-- Direct uniform strict oracle-PPT certificate for `psToAssumptionAdversary`. -/
theorem isPPT_psToAssumptionAdversary (P : PairingGroupFamily) (c₀ d₀ r : ℕ)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    PSAdversary.IsPPT P (psToAssumptionAdversary P c₀ d₀ r adversary) := by
  let E0 := encPSInput P
  have hsamp1 : IsPPTOn E0 (encFinFn r encNat)
      (fun inp => OracleComp.replicateFin r (P.G₀.sampleExp inp.1 inp.2.1)) :=
    IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)) r
  let E1 := encProd E0 (encFinFn r encNat)
  have hsamp2 : IsPPTOn E1 (encFinFn r encNat)
      (fun p => OracleComp.replicateFin r (P.G₀.sampleExp p.1.1 p.1.2.1)) :=
    IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)) r
  have hpostEnv : ComputableInPolyTime
      (fun pair : PSRedEnv P r × ((List Bool × List Bool) × Unit) =>
        psAdversaryPost P r ⟨pair.1, pair.2.1.1, pair.2.1.2⟩)
      (encProd (encPSRedEnv P r) (encProd (encProd encBits encBits) encUnit))
      (encProd encBits encBits) :=
    (computableInPolyTime_psAdversaryPost P r).comp
      (encPSPostIn_mk_polyTime P r (by fun_prop) (by fun_prop) (by fun_prop))
  have hmappedEnv : IsOraclePPTOn (encPSRedEnv P r) (encProd encBits encBits)
      (fun env => do
        let out ← psRedBody P c₀ d₀ r adversary env
        return psAdversaryPost P r ⟨env, out.1.1, out.1.2⟩) :=
    ((isPPT_psRunBody P c₀ d₀ r adversary hadv).map_with
      (f := fun env out => psAdversaryPost P r ⟨env, out.1.1, out.1.2⟩) hpostEnv).congr
        fun _ _ _ _ => by
          rw [map_eq_pure_bind]
          rfl
  have hmapped := hmappedEnv.preprocess (computableInPolyTime_psMakeEnv P r)
  have hstep2 : IsOraclePPTOn E1 (encProd encBits encBits)
      (fun p => psRedStep2 P c₀ d₀ r adversary p.1 p.2) :=
    (hsamp2.isOraclePPTOn (Operation := Unit)).bind_with hmapped
  have hfull := (hsamp1.isOraclePPTOn (Operation := Unit)).bind_with hstep2
  have hprog : ∀ x : ℕ × P.G₀.Desc × List Bool × List Bool,
      (do
        let αs ← ProbOracleComp.sample (OracleComp.replicateFin r (P.G₀.sampleExp x.1 x.2.1))
        psRedStep2 P c₀ d₀ r adversary x αs) =
      psToAssumptionAdversary P c₀ d₀ r adversary x.1 x.2 := by
    intro x
    dsimp only [psToAssumptionAdversary, psRedStep2, psRedBody]
    congr 1
    funext αs
    congr 1
    funext βs
    simp only [mkMaskedYWords_mod]
    congr 1
    funext out
    dsimp only [psAdversaryPost]
    rcases Option.eq_none_or_eq_some (natListDecoder.decode out.1.1) with hm | ⟨mNats, hm⟩ <;>
      rcases Option.eq_none_or_eq_some (bitsPairDecoder.decode out.1.2) with
        hs | ⟨⟨s1, s2⟩, hs⟩ <;>
      simp [hm, hs]
  exact hfull.congr fun x State oracle s => by rw [hprog x]

/-! ### Simulation, idealization, and EUF-CMA reduction proof -/

private noncomputable def psPKWord (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  encPKPayload
    (P.G₁.encode d (x • P.G₁.generator d),
      List.ofFn fun i => P.G₁.encode d (y i • P.G₁.generator d))

private noncomputable def psForgerInput (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  encProd P.G₀.encDesc encBits (d, psPKWord P d r x y)

private noncomputable def psSKWord (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  encProd encNat (encList encNat) (x.val, List.ofFn fun i => (y i).val)

private def psForgerInputLenBound (c₁ d₁ r descLen : ℕ) : ℕ :=
  let B := c₁ * (descLen + 1) ^ d₁
  2 * descLen + 1 + (2 * B + 1 + (r * (2 * B + 2) + 1))

private theorem psForgerInput_length_le (P : PairingGroupFamily) {c₁ d₁ : ℕ}
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (d : P.G₀.Desc) (r : ℕ) (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) :
    (psForgerInput P d r x y).length ≤ psForgerInputLenBound c₁ d₁ r (P.G₀.encDesc d).length := by
  let B := c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁
  have hx := hbound₁ d (x • P.G₁.generator d)
  have hy_len : (encList encBits
      (List.ofFn fun i => P.G₁.encode d (y i • P.G₁.generator d))).length ≤
      (List.ofFn fun i => P.G₁.encode d (y i • P.G₁.generator d)).length * (2 * B + 1) :=
    length_encList_le encBits _ fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact hbound₁ d (y i • P.G₁.generator d)
  simp only [List.length_ofFn] at hy_len
  have hy : (encList encBits (List.ofFn fun i => P.G₁.encode d (y i • P.G₁.generator d))).length ≤
      r * (2 * B + 2) + 1 :=
    hy_len.trans (by nlinarith)
  dsimp only [B] at hy
  unfold psForgerInput psPKWord psForgerInputLenBound
  enc_len

private noncomputable def psIdealFunctionOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) (request : Unit × List Bool) :
    StateT (List (List Bool)) PMF (List Bool) :=
  fun queried =>
    match decodeMsgVector (P.G₀.order d) r request.2 with
    | none => PMF.pure ([], queried)
    | some m =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u =>
        let h := (u : ZMod (P.G₀.order d)) • P.G₀.generator d
        let s₂ := ((u : ZMod (P.G₀.order d)) * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
        (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), request.2 :: queried)

private noncomputable def psIdealVecOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d)) (request : Unit × List Bool) :
    StateT (List (Fin r → ZMod (P.G₀.order d))) PMF (List Bool) :=
  fun queried =>
    match decodeMsgVector (P.G₀.order d) r request.2 with
    | none => PMF.pure ([], queried)
    | some m =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u =>
        let h := (u : ZMod (P.G₀.order d)) • P.G₀.generator d
        let s₂ := ((u : ZMod (P.G₀.order d)) * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
        (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), m :: queried)

private theorem closeTo_signingOracle_psIdealFunctionOracle (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (queried : List (List Bool)) :
    CloseTo
      (psIdealFunctionOracle P.toPairingGroupFamily d r x y req queried)
      (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
        (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req queried))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  have hskDec : skPayloadDecoder.decode (psSKWord P.toPairingGroupFamily d r x y) =
      some (x.val, List.ofFn fun i => (y i).val) :=
    skPayloadDecoder.decode_enc _
  cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    have his : isMsgVector (P.G₀.order d) r req.2 = false := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]
      rfl
    simp only [psIdealFunctionOracle, hdec, SignatureScheme.signingOracleOn, his,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono (bot_le)
  | some m =>
    have his : isMsgVector (P.G₀.order d) r req.2 = true := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]
      rfl
    have hmDec := natListDecoder_decode_of_decodeMsgVector_eq_some hdec
    have hall := list_ofFn_zmodVal_all_lt m
    have hexp : (x.val + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d)
        (List.ofFn fun i => (m i).val) (List.ofFn fun i => (y i).val)) % P.G₀.order d =
        (x + ∑ i : Fin r, m i * y i).val := by
      rw [PrimeOrderGroupFamily.dotProductNat_ofFn_val, ← ZMod.val_add]
      rfl
    let resp : ZMod (P.G₀.order d) → List Bool × List (List Bool) := fun unz =>
      let h := unz • P.G₀.generator d
      let s₂ := (unz * (x + ∑ i : Fin r, m i * y i)) • P.G₀.generator d
      (encProd encBits encBits (P.G₀.encode d h, P.G₀.encode d s₂), req.2 :: queried)
    have hsign : ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
        (psVectorSign P n d r) (psSKWord P.toPairingGroupFamily d r x y) req queried) =
        ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map
          (Nat.cast : ℕ → ZMod (P.G₀.order d))).map resp := by
      simp only [SignatureScheme.signingOracleOn, his, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, psVectorSign, hskDec, hmDec, List.length_ofFn, beq_self_eq_true,
        hall, Bool.and_self, hexp, P.G₀.smul_encode, pmf_norm, resp]
      refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleNonzeroExp n d)))
        (funext fun u => congrArg PMF.pure ?_)
      simp only [ZMod.natCast_zmod_val, mul_comm (x + ∑ i, m i * y i), smul_smul]
    have hL : psIdealFunctionOracle P.toPairingGroupFamily d r x y req queried =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val).map resp := by
      rw [psIdealFunctionOracle, hdec]
      dsimp only [resp]
      simp only [← PMF.bind_pure_comp, pmf_norm]
    rw [hsign, hL]
    exact ((P.G₀.closeTo_sampleNonzeroExp_units n d).symm).map resp

private theorem runWith_psIdealFunctionOracle_map_state (P : PairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d))
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    ((ProbOracleComp.runWith (psIdealFunctionOracle P d r x y) prog []).map
        fun (a, s) => (a, s.filterMap (decodeMsgVector (P.G₀.order d) r))) =
      ProbOracleComp.runWith (psIdealVecOracle P d r x y) prog [] := by
  refine ProbOracleComp.runWith_map_state (psIdealFunctionOracle P d r x y)
    (psIdealVecOracle P d r x y) (List.filterMap (decodeMsgVector (P.G₀.order d) r))
    (fun extQ s => ?_) prog []
  dsimp only [psIdealFunctionOracle, psIdealVecOracle]
  cases hdec : decodeMsgVector (P.G₀.order d) r extQ.2 with
  | none => simp [pmf_norm]
  | some m =>
    simp only [pmf_norm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ))
      (funext fun u => congrArg PMF.pure ?_)
    rw [List.filterMap_cons_some hdec]

private noncomputable def psIdealVecGameFixed (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y =>
      (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y)
        (adversary n (psForgerInput P.toPairingGroupFamily d r x y)) []).map fun out =>
        match decodeMsgVector (P.G₀.order d) r out.1.1 with
        | none => false
        | some mStar =>
          !out.2.contains mStar &&
            psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y) out.1.1 out.1.2

private noncomputable def psKeyGenEufFixed (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y =>
      (ProbOracleComp.runWith (fun req s =>
        ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (psVectorSign P.toDecodablePairingGroupFamily n d r)
          (psSKWord P.toPairingGroupFamily d r x y) req s))
        (adversary n (psForgerInput P.toPairingGroupFamily d r x y)) []).map fun out =>
        isMsgVector (P.G₀.order d) r out.1.1 && !out.2.contains out.1.1 &&
          psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y) out.1.1 out.1.2

private theorem psIdealVecGameFixed_eq_word (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    psIdealVecGameFixed P d r adversary n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y =>
          (ProbOracleComp.runWith (psIdealFunctionOracle P.toPairingGroupFamily d r x y)
            (adversary n (psForgerInput P.toPairingGroupFamily d r x y)) []).map fun out =>
            isMsgVector (P.G₀.order d) r out.1.1 && !out.2.contains out.1.1 &&
              psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y) out.1.1 out.1.2 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  dsimp only [psIdealVecGameFixed]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun x => ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))))
    (funext fun y => ?_)
  rw [← runWith_psIdealFunctionOracle_map_state, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨⟨mStarWord, sigStarWord⟩, queried⟩ => ?_)
  dsimp only [Function.comp_def]
  cases hdec : decodeMsgVector (P.G₀.order d) r mStarWord with
  | none =>
    simp [isMsgVector_eq_isSome_decodeMsgVector, hdec]
  | some mStar =>
    have his : isMsgVector (P.G₀.order d) r mStarWord = true := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]
      rfl
    have hmem : queried.contains mStarWord =
        (queried.filterMap (decodeMsgVector (P.G₀.order d) r)).contains mStar := by
      rw [Bool.eq_iff_iff]
      simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_filterMap]
      constructor
      · intro h
        exact ⟨mStarWord, h, hdec⟩
      · rintro ⟨w, hw, hwd⟩
        have heq1 := encodeMsgVector_eq_of_decode_eq_some hdec
        have heq2 := encodeMsgVector_eq_of_decode_eq_some hwd
        simpa only [← heq1, heq2] using hw
    dsimp only
    rw [his, ← hmem]
    rfl

private theorem closeTo_uniform_sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  rw [Game.advantage_comm, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact F.advantage_bind_sampleNonzeroExp_le n d fun a => PMF.pure (decide (a ∈ E))

private theorem closeTo_replicateFin_sampleNonzeroExp (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (r : ℕ) :
    CloseTo (PMF.uniformOfFintype (Fin r → ZMod (F.order d)))
      ((ProbComp.eval (OracleComp.replicateFin r (F.sampleNonzeroExp n d))).map
        fun v i => (v i : ZMod (F.order d)))
      ((((r : ℝ≥0) / 2 ^ n + (r : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hiid := (closeTo_uniform_sampleNonzeroExp F n d).iid r
  have hrhs : PMF.iid ((ProbComp.eval (F.sampleNonzeroExp n d)).map
      (Nat.cast : ℕ → ZMod (F.order d))) r =
      (ProbComp.eval (OracleComp.replicateFin r (F.sampleNonzeroExp n d))).map
        fun v i => (v i : ZMod (F.order d)) := by
    rw [PMF.iid_eq_pi, ← ProbComp.eval_map, ← ProbComp.eval_replicateFin,
      ProbComp.eval_replicateFin_map_coords]
  rw [PMF.iid_uniformOfFintype, hrhs] at hiid
  refine hiid.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast r, ← ENNReal.coe_mul]
  congr 1
  rw [mul_add, mul_one_div, add_comm]

private theorem psKeyGenEufFixed_closeTo_real (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) :
    CloseTo (psKeyGenEufFixed P d r adversary n) (psVectorEufCmaFixed P d r adversary n)
      ((((r + 1 : ℕ) : ℝ≥0) / 2 ^ n + ((r + 1 : ℕ) : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) :
        ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have heuf : psVectorEufCmaFixed P d r adversary n =
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).bind
        fun x => ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleNonzeroExp n d))).map
          fun v i => (v i : ZMod (P.G₀.order d))).bind fun y =>
            (ProbOracleComp.runWith (fun req s => ProbComp.eval
              (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
                (psVectorSign P.toDecodablePairingGroupFamily n d r)
                (psSKWord P.toPairingGroupFamily d r x y) req s))
              (adversary n (psForgerInput P.toPairingGroupFamily d r x y)) []).map fun out =>
              isMsgVector (P.G₀.order d) r out.1.1 && !out.2.contains out.1.1 &&
                psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y)
                  out.1.1 out.1.2 := by
    simp only [psVectorEufCmaFixed, psVectorKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm]
    refine congrArg (PMF.bind _) (funext fun xNat =>
      congrArg (PMF.bind _) (funext fun yNats => ?_))
    have hsk_eq : (encProd encNat (encList encNat))
        (xNat % P.G₀.order d, List.ofFn fun i => yNats i % P.G₀.order d) =
        psSKWord P.toPairingGroupFamily d r (xNat : ZMod (P.G₀.order d))
          (fun i => (yNats i : ZMod (P.G₀.order d))) := by
      simp only [psSKWord, ZMod.val_natCast]
    rw [hsk_eq, ProbOracleComp.eval_run_interpret_eq_runWith, ← PMF.bind_pure_comp]
    rfl
  rw [heuf]
  refine ((closeTo_uniform_sampleNonzeroExp P.G₀ n d).bind fun _ _ =>
    (closeTo_replicateFin_sampleNonzeroExp P.G₀ n d r).bind fun _ _ => CloseTo.refl _).mono
    (le_of_eq ?_)
  rw [add_zero, ← ENNReal.coe_add]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one, add_div, add_mul, one_mul]
  ring

private theorem psVectorEufCmaFixed_closeTo_idealVec (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ x : ZMod (P.G₀.order d), ∀ y : Fin r → ZMod (P.G₀.order d),
      (adversary n (psForgerInput P.toPairingGroupFamily d r x y)).IsQueryBounded Q) :
    CloseTo (psIdealVecGameFixed P d r adversary n) (psVectorEufCmaFixed P d r adversary n)
      ((((r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Q : ℝ≥0) / 2 ^ n +
        ((r + 1 : ℕ) : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h1 : CloseTo (psIdealVecGameFixed P d r adversary n) (psKeyGenEufFixed P d r adversary n)
      (((Q : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [psIdealVecGameFixed_eq_word]
    unfold psKeyGenEufFixed
    peel_binds x y
    exact ((ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (closeTo_signingOracle_psIdealFunctionOracle P.toDecodablePairingGroupFamily n d r x y)
        (hQ x y) []).map _).mono
      (le_of_eq (by rw [← ENNReal.coe_natCast Q, ← ENNReal.coe_mul, mul_one_div]))
  refine (h1.trans (psKeyGenEufFixed_closeTo_real P n d r adversary)).mono (le_of_eq ?_)
  rw [← ENNReal.coe_add]
  congr 1
  ring

private theorem psIdealVecOracle_length_step (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x : ZMod (P.G₀.order d)) (y : Fin r → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (s : List (Fin r → ZMod (P.G₀.order d))) (a : List Bool)
    (s' : List (Fin r → ZMod (P.G₀.order d)))
    (hmem : (a, s') ∈ (psIdealVecOracle P d r x y req s).support) :
    s'.length ≤ s.length + 1 := by
  dsimp only [psIdealVecOracle] at hmem
  cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    simp only [hdec, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [hmem.2]
    exact Nat.le_succ _
  | some m =>
    simp only [hdec, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨u, _, _, rfl⟩
    simp

private theorem psReductionHandler_step_pre (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (α β m : Fin r → ZMod (P.G₀.order d)) {word : List Bool}
    (hdec : decodeMsgVector (P.G₀.order d) r word = some m) :
    natListDecoder.decode word = some (List.ofFn fun i => (m i).val) ∧
    (List.ofFn fun i : Fin r => (m i).val).all (· < P.G₀.order d) = true ∧
    scalarModDecoder (P.G₀.order d) (encNat (PrimeOrderGroupFamily.dotProductNat (P.G₀.order d)
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => (α i).val))) =
      some (∑ i : Fin r, α i * m i) ∧
    PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) (List.ofFn fun i => (m i).val)
      (List.ofFn fun i => (β i).val) = (∑ i : Fin r, β i * m i).val := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hdot (c : Fin r → ZMod (P.G₀.order d)) :
      PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) (List.ofFn fun i => (m i).val)
        (List.ofFn fun i => (c i).val) = (∑ i : Fin r, c i * m i).val := by
    rw [PrimeOrderGroupFamily.dotProductNat_ofFn_val]
    exact congrArg ZMod.val (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hall := list_ofFn_zmodVal_all_lt m
  refine ⟨natListDecoder_decode_of_decodeMsgVector_eq_some hdec, hall, ?_, hdot β⟩
  rw [hdot α]
  exact scalarModDecoder_encNat _

private theorem psReductionHandler_step (P : PairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (d : P.G₀.Desc) (r : ℕ) (x y : ZMod (P.G₀.order d))
    (α β : Fin r → ZMod (P.G₀.order d)) (req : Unit × List Bool)
    (s : List (Fin r → ZMod (P.G₀.order d))) :
    let rep := fun qv : List (Fin r → ZMod (P.G₀.order d)) =>
      ((), qv.map fun m => ∑ i : Fin r, α i * m i)
    PMF.map (fun x_1 => (x_1.1, rep x_1.2))
        (psIdealVecOracle P d r x (fun i => α i * y + β i) req s) =
      (ProbOracleComp.runWith (psAssumptionOracle P d x y)
          ((psReductionHandler P c₀ d₀ d r
            (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val) req).run ())
          (rep s).2).map
        (fun (((a, s₂), e) : (List Bool × Unit) × List (ZMod (P.G₀.order d))) => (a, s₂, e)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro rep
  dsimp only [psIdealVecOracle, psReductionHandler, StateT.run]
  cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    have his : isMsgVector (P.G₀.order d) r req.2 = false := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, hdec]
      rfl
    cases hm : natListDecoder.decode req.2 with
    | none => simp [ProbOracleComp.runWith_pure, ← PMF.bind_pure_comp]
    | some mNats =>
      have hcond : (mNats.length == r && mNats.all (· < P.G₀.order d)) = false := by
        simpa only [isMsgVector, hm] using his
      simp [hcond, ProbOracleComp.runWith_pure, ← PMF.bind_pure_comp]
  | some m =>
    obtain ⟨hm, hall, hsDec, hb_eq⟩ := psReductionHandler_step_pre P d r α β m hdec
    simp only [hm, List.length_ofFn, beq_self_eq_true, hall, Bool.and_self, ↓reduceIte,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, psAssumptionOracle, hsDec, map_eq_pure_bind, pmf_norm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ))
      (funext fun u => ?_)
    have hlim := psReplyLimit_bound hbound d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)
      (((u : ZMod (P.G₀.order d)) * (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d)
    have hrawDec : bitsPairDecoder.decode (List.take (psReplyLimit P c₀ d₀ d)
        (encProd encBits encBits
        (P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d),
         P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
           (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d)))) =
        some (P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d),
              P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
                (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d)) := by
      rw [List.take_of_length_le hlim]
      exact bitsPairDecoder.decode_enc _
    have hs2 : P.G₀.add (d,
        P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
          (x + (∑ i : Fin r, α i * m i) * y)) • P.G₀.generator d),
        P.G₀.smul (d, (PrimeOrderGroupFamily.dotProductNat (P.G₀.order d)
            (List.ofFn fun i => (m i).val) (List.ofFn fun i => (β i).val)),
          P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d))) =
        P.G₀.encode d (((u : ZMod (P.G₀.order d)) *
          (x + ∑ i : Fin r, m i * (α i * y + β i))) • P.G₀.generator d) := by
      rw [hb_eq, P.G₀.smul_encode, ZMod.natCast_zmod_val, P.G₀.add_encode, smul_smul, ← add_smul]
      congr 2
      simp only [Finset.mul_sum, mul_add, mul_left_comm, mul_comm,
        Finset.sum_add_distrib]
      ring
    simp only [hrawDec, ProbOracleComp.runWith_pure, PMF.pure_map, hs2, rep, List.map_cons]

private theorem eval_psReductionHandler_run (P : PairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (d : P.G₀.Desc) (r : ℕ) (x y : ZMod (P.G₀.order d))
    (α β : Fin r → ZMod (P.G₀.order d)) (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    ((ProbOracleComp.runWith (psAssumptionOracle P d x y)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (psReductionHandler P c₀ d₀ d r
            (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
        prog).run ()) []).map fun out => (out.1.1, out.2)) =
      (ProbOracleComp.runWith (psIdealVecOracle P d r x (fun i => α i * y + β i))
        prog []).map fun out => (out.1, out.2.map fun m => ∑ i : Fin r, α i * m i) := by
  have hrun := ProbOracleComp.runWith_run_interpret_map
    (psReductionHandler P c₀ d₀ d r (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val))
    (psAssumptionOracle P d x y)
    (psIdealVecOracle P d r x (fun i => α i * y + β i))
    (fun _ => ()) (fun qv => qv.map fun m => ∑ i : Fin r, α i * m i)
    (fun q s => psReductionHandler_step P hbound d r x y α β q s)
    prog []
  simp only [List.map_nil] at hrun
  rw [hrun, PMF.map_comp]
  rfl

private theorem psIdealVec_pair_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x y : ZMod (P.G₀.order d)) (α β : Fin r → ZMod (P.G₀.order d))
    (mStar : Fin r → ZMod (P.G₀.order d)) (σ₁ σ₂ : P.G₀.Carrier d)
    (hV2 : P.pair d σ₁ (x • P.G₁.generator d +
      ∑ i : Fin r, mStar i • (α i * y + β i) • P.G₁.generator d) = P.pair d σ₂ (P.G₁.generator d)) :
    P.pair d σ₁ (x • P.G₁.generator d + (∑ i : Fin r, α i * mStar i) • (y • P.G₁.generator d)) =
      P.pair d (σ₂ + (-(∑ i : Fin r, β i * mStar i)) • σ₁) (P.G₁.generator d) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [map_smul, smul_smul, ← Finset.sum_smul, ← add_smul] at hV2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_smul, ← add_smul,
    ← hV2]
  congr 1
  have hsum : ∑ i : Fin r, mStar i * (α i * y + β i) =
      (∑ i : Fin r, α i * mStar i) * y + ∑ i : Fin r, β i * mStar i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private theorem psIdealVec_win_implies_assumption_win (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (x y : ZMod (P.G₀.order d))
    (α β : Fin r → ZMod (P.G₀.order d)) {mStarWord sigStarWord : List Bool}
    {queried : List (Fin r → ZMod (P.G₀.order d))} {mStar : Fin r → ZMod (P.G₀.order d)}
    (hm : decodeMsgVector (P.G₀.order d) r mStarWord = some mStar)
    (hver : psVectorVerify P d r
      (psPKWord P.toPairingGroupFamily d r x (fun i => α i * y + β i))
      mStarWord sigStarWord = true)
    (hnocoll : ¬ ∃ m ∈ queried, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i) :
    let post := psAdversaryPost P.toPairingGroupFamily r
      ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
        fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩
    psAssumptionWin P.toDecodablePairingGroupFamily d x y post.1 post.2
      (queried.map fun m => ∑ i : Fin r, α i * m i) = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  let q := P.G₀.order d
  let pk : PublicKey (P.G₁.Carrier d) r :=
    ⟨x • P.G₁.generator d, fun i => (α i * y + β i) • P.G₁.generator d⟩
  obtain ⟨σ₁, σ₂, hsigEq, hV⟩ := psVectorVerify_unpack P d r pk hm hver
  obtain ⟨hmDec, -, hsDec, hb_eq⟩ :=
    psReductionHandler_step_pre P.toPairingGroupFamily d r α β mStar hm
  have hsig : bitsPairDecoder.decode sigStarWord =
      some (P.G₀.encode d σ₁, P.G₀.encode d σ₂) := hsigEq ▸ bitsPairDecoder.decode_enc _
  have hneg : ((PrimeOrderGroupFamily.negModNat q (∑ i : Fin r, β i * mStar i).val : ℕ) :
      ZMod q) = -(∑ i : Fin r, β i * mStar i) := by
    rw [PrimeOrderGroupFamily.negModNat_natCast, ZMod.natCast_zmod_val]
  have hs2Out : P.G₀.add (d, P.G₀.encode d σ₂, P.G₀.smul (d,
      PrimeOrderGroupFamily.negModNat q (PrimeOrderGroupFamily.dotProductNat q
        (List.ofFn fun i => (mStar i).val) (List.ofFn fun i => (β i).val)),
      P.G₀.encode d σ₁)) =
      P.G₀.encode d (σ₂ + (-(∑ i : Fin r, β i * mStar i)) • σ₁) := by
    rw [hb_eq, P.G₀.smul_encode, hneg, P.G₀.add_encode]
  have hpair_eq := psIdealVec_pair_eq P.toDecodablePairingGroupFamily d r x y α β mStar σ₁ σ₂
    (by simpa [toPSParams, pk] using hV.2)
  have hnot' : (∑ i : Fin r, α i * mStar i) ∉ queried.map fun m => ∑ i : Fin r, α i * m i := by
    simpa only [List.mem_map] using hnocoll
  dsimp only [psAdversaryPost, psAssumptionWin]
  rw [hmDec, hsig]
  dsimp only
  rw [hsDec, hs2Out, bitsPairDecoder.decode_enc]
  dsimp only
  rw [P.decode₀_encode, P.decode₀_encode]
  dsimp only
  rw [decide_eq_true_eq]
  exact ⟨hnot', hV.1, hpair_eq⟩

private noncomputable def psAssumptionIdealFixed (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
      (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun β =>
          (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
            ((fun ((mStarWord, sigStarWord), _) =>
              psAdversaryPost P.toPairingGroupFamily r
                ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                  P.G₁.encode d (y • P.G₁.generator d),
                  fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
                    (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
                (adversary n (psForgerInput P.toPairingGroupFamily d r x
                  fun i => α i * y + β i))).run ()))
            []).map fun (post, queried) =>
              psAssumptionWin P d x y post.1 post.2 queried

private noncomputable def psAssumptionFixed (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
      let xWord := P.G₁.encode d (x • P.G₁.generator d)
      let yWord := P.G₁.encode d (y • P.G₁.generator d)
      (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
        (psToAssumptionAdversary P.toPairingGroupFamily c₀ d₀ r adversary n (d, xWord, yWord))
        []).map fun (post, queried) =>
          psAssumptionWin P d x y post.1 post.2 queried

private theorem psAssumptionIdealFixed_inner_eq (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger)
    (x y : ZMod (P.G₀.order d)) (α β : Fin r → ZMod (P.G₀.order d)) :
    ((ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
      ((fun ((mStarWord, sigStarWord), _) =>
        psAdversaryPost P.toPairingGroupFamily r
          ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
            fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
              (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
                (adversary n (psForgerInput P.toPairingGroupFamily d r x
                  fun i => α i * y + β i))).run ()))
      []).map fun (post, queried) => psAssumptionWin P d x y post.1 post.2 queried) =
      ((ProbOracleComp.runWith
        (psIdealVecOracle P.toPairingGroupFamily d r x fun i => α i * y + β i)
        (adversary n (psForgerInput P.toPairingGroupFamily d r x fun i => α i * y + β i)) []).map
        fun ((mStarWord, sigStarWord), queried) =>
          let post := psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩
          psAssumptionWin P d x y post.1 post.2 (queried.map fun m => ∑ i : Fin r, α i * m i)) := by
  have heval := eval_psReductionHandler_run P.toPairingGroupFamily hbound d r x y α β
    (adversary n (psForgerInput P.toPairingGroupFamily d r x fun i => α i * y + β i))
  have hcomp := congrArg (PMF.map fun ((mStarWord, sigStarWord), qv) =>
    let post := psAdversaryPost P.toPairingGroupFamily r
      ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
        fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩
    psAssumptionWin P d x y post.1 post.2 qv) heval
  simp only [PMF.map_comp, Function.comp_def] at hcomp
  rw [ProbOracleComp.runWith_map, PMF.map_comp]
  exact hcomp

private theorem psAssumptionIdealFixed_reparam_inner (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger)
    (x y : ZMod (P.G₀.order d)) (α : Fin r → ZMod (P.G₀.order d)) :
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind (fun β =>
      (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
        ((fun ((mStarWord, sigStarWord), _) =>
          psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
              P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
                (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
            (adversary n (psForgerInput P.toPairingGroupFamily d r x
              fun i => α i * y + β i))).run ()))
        []).map fun (post, queried) => psAssumptionWin P d x y post.1 post.2 queried) =
    (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y' =>
      (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
        (adversary n (psForgerInput P.toPairingGroupFamily d r x y')) []).map
        fun ((mStarWord, sigStarWord), queried) =>
          let post := psAdversaryPost P.toPairingGroupFamily r
            ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
              P.G₁.encode d (y • P.G₁.generator d),
              fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mStarWord, sigStarWord⟩
          psAssumptionWin P d x y post.1 post.2 (queried.map fun m => ∑ i : Fin r, α i * m i) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  nth_rw 1 [← Probability.PMF.uniformOfFintype_map_sub_right (fun i => α i * y)]
  rw [PMF.bind_map]
  dsimp only [Function.comp_def, Pi.sub_apply]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))))
    (funext fun y' => ?_)
  have hy' : (fun i => α i * y + (y' i - α i * y)) = y' := funext fun i => add_sub_cancel _ _
  rw [psAssumptionIdealFixed_inner_eq P hbound n d r adversary x y α (fun i => y' i - α i * y), hy']

private theorem psAssumptionIdealFixed_reparam (P : DecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) :
    psAssumptionIdealFixed P c₀ d₀ d r adversary n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).bind fun y' =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
            (ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
              (adversary n (psForgerInput P.toPairingGroupFamily d r x y')) []).bind
              fun ((mStarWord, sigStarWord), queried) =>
                (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
                  let post := psAdversaryPost P.toPairingGroupFamily r
                    ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                      P.G₁.encode d (y • P.G₁.generator d),
                      fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mStarWord, sigStarWord⟩
                  psAssumptionWin P d x y post.1 post.2
                    (queried.map fun m => ∑ i : Fin r, α i * m i) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold psAssumptionIdealFixed
  simp_rw [psAssumptionIdealFixed_reparam_inner P hbound n d r adversary]
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d)))
  pmf_swap with x y' y
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  dsimp only [Function.comp_def]

private theorem idealVec_point_le_assumption_point (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ)
    (x y : ZMod (P.G₀.order d)) (y' : Fin r → ZMod (P.G₀.order d))
    (mW sW : List Bool) (qv : List (Fin r → ZMod (P.G₀.order d)))
    (mStar : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r mW = some mStar)
    (hwin : !qv.contains mStar = true ∧
      psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW = true)
    (hlen : qv.length ≤ Q) :
    (1 : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
        let post := psAdversaryPost P.toPairingGroupFamily r
          ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
            fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
        psAssumptionWin P.toDecodablePairingGroupFamily d x y post.1 post.2
          (qv.map fun m => ∑ i : Fin r, α i * m i)) true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let μ := PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))
  let winA : (Fin r → ZMod (P.G₀.order d)) → Bool := fun α =>
    let post := psAdversaryPost P.toPairingGroupFamily r
      ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
        fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
    psAssumptionWin P.toDecodablePairingGroupFamily d x y post.1 post.2
      (qv.map fun m => ∑ i : Fin r, α i * m i)
  let coll : (Fin r → ZMod (P.G₀.order d)) → Bool := fun α =>
    decide (∃ m ∈ qv, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i)
  have hnotmem : mStar ∉ qv := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hwin.1
  have hunion : (1 : ℝ≥0∞) ≤ (μ.map winA) true + (μ.map coll) true := by
    have h1 : (μ.map fun _ => true) true = 1 := by
      rw [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const, PMF.pure_apply_self]
    rw [← h1]
    refine Probability.PMF.map_true_le_add μ fun α _ _ => ?_
    by_cases hc : ∃ m ∈ qv, ∑ i : Fin r, α i * m i = ∑ i : Fin r, α i * mStar i
    · exact Or.inr (decide_eq_true hc)
    · exact Or.inl (psIdealVec_win_implies_assumption_win P n d r x y α
        (fun i => y' i - α i * y) hm (by simpa [add_sub_cancel] using hwin.2) hc)
  have hcoll : (μ.map coll) true ≤ (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ :=
    (map_uniform_exists_dotProd_eq_le mStar qv hnotmem).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) zero_le)
  exact hunion.trans (add_le_add le_rfl hcoll)

private theorem idealVec_cond_le_assumption_cond (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ x : ZMod (P.G₀.order d), ∀ y' : Fin r → ZMod (P.G₀.order d),
      (adversary n (psForgerInput P.toPairingGroupFamily d r x y')).IsQueryBounded Q)
    (x y : ZMod (P.G₀.order d)) (y' : Fin r → ZMod (P.G₀.order d)) :
    ((ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
      (adversary n (psForgerInput P.toPairingGroupFamily d r x y')) []).map fun ((mW, sW), qv) =>
        match decodeMsgVector (P.G₀.order d) r mW with
        | none => false
        | some mStar => !qv.contains mStar &&
            psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW) true ≤
      ((ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
        (adversary n (psForgerInput P.toPairingGroupFamily d r x y')) []).bind fun ((mW, sW), qv) =>
          (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
            let post := psAdversaryPost P.toPairingGroupFamily r
              ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                P.G₁.encode d (y • P.G₁.generator d),
                fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
            psAssumptionWin P.toDecodablePairingGroupFamily d x y post.1 post.2
              (qv.map fun m => ∑ i : Fin r, α i * m i)) true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let μ := ProbOracleComp.runWith (psIdealVecOracle P.toPairingGroupFamily d r x y')
    (adversary n (psForgerInput P.toPairingGroupFamily d r x y')) []
  let bad : ℝ≥0∞ := (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹
  let winVec : (List Bool × List Bool) × List (Fin r → ZMod (P.G₀.order d)) → Bool :=
    fun ((mW, sW), qv) =>
      match decodeMsgVector (P.G₀.order d) r mW with
      | none => false
      | some mStar =>
        !qv.contains mStar && psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW
  let winAsmPMF : (List Bool × List Bool) × List (Fin r → ZMod (P.G₀.order d)) → PMF Bool :=
    fun ((mW, sW), qv) => (PMF.uniformOfFintype (Fin r → ZMod (P.G₀.order d))).map fun α =>
      let post := psAdversaryPost P.toPairingGroupFamily r
        ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₁.encode d (y • P.G₁.generator d),
          fun i => (α i).val, fun i => (y' i - α i * y).val⟩, mW, sW⟩
      psAssumptionWin P.toDecodablePairingGroupFamily d x y post.1 post.2
        (qv.map fun m => ∑ i : Fin r, α i * m i)
  change (μ.map winVec) true ≤ (μ.bind winAsmPMF) true + bad
  rw [← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_le_add_const_on_support μ true fun ⟨⟨mW, sW⟩, qv⟩ hout => ?_
  rcases Option.eq_none_or_eq_some (decodeMsgVector (P.G₀.order d) r mW) with hm | ⟨mStar, hm⟩
  · simp [winVec, hm]
  · by_cases hwin : (!qv.contains mStar &&
        psVectorVerify P d r (psPKWord P.toPairingGroupFamily d r x y') mW sW) = true
    · have hlen : qv.length ≤ Q := by
        simpa using ProbOracleComp.IsCostBounded.measure_runWith_le (hQ x y') _ List.length
          (psIdealVecOracle_length_step P.toPairingGroupFamily d r x y') hout
      have hw : winVec ((mW, sW), qv) = true := by simp only [winVec, hm, hwin]
      simpa only [Function.comp_def, hw, PMF.pure_apply, ↓reduceIte] using
        idealVec_point_le_assumption_point P n d r Q x y y' mW sW qv mStar hm
          (Bool.and_eq_true _ _ |>.mp hwin) hlen
    · have hw : winVec ((mW, sW), qv) = false := by
        simpa only [winVec, hm] using Bool.eq_false_iff.mpr hwin
      simp [hw]

private theorem idealVec_succ_le_assumption_ideal (P : BiDecodablePairingGroupFamily) {c₀ d₀ : ℕ}
    (hbound : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ x : ZMod (P.G₀.order d), ∀ y' : Fin r → ZMod (P.G₀.order d),
      (adversary n (psForgerInput P.toPairingGroupFamily d r x y')).IsQueryBounded Q) :
    psIdealVecGameFixed P d r adversary n true ≤
      psAssumptionIdealFixed P.toDecodablePairingGroupFamily c₀ d₀ d r adversary n true +
        (Q : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold psIdealVecGameFixed
  rw [psAssumptionIdealFixed_reparam P.toDecodablePairingGroupFamily hbound]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun x _ => ?_
  refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun y' _ => ?_
  refine le_of_eq_of_le
    (congrArg (fun p : PMF Bool => p true)
      (PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _).symm) ?_
  exact Probability.PMF.bind_apply_le_add_const_on_support _ true fun y _ =>
    idealVec_cond_le_assumption_cond P n d r Q adversary hQ x y y'

private theorem mkMaskedYWords_eq_zmod (P : PairingGroupFamily) (d : P.G₀.Desc)
    (y : ZMod (P.G₀.order d)) :
    ∀ (k : ℕ) (αs βs : Fin k → ℕ),
      mkMaskedYWords P d (P.G₁.encode d (y • P.G₁.generator d)) k αs βs =
        List.ofFn fun i => P.G₁.encode d (((αs i : ZMod (P.G₀.order d)) * y +
          (βs i : ZMod (P.G₀.order d))) • P.G₁.generator d)
  | 0, _, _ => by simp [mkMaskedYWords]
  | k + 1, αs, βs => by
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    simp only [mkMaskedYWords, P.G₁.smul_encode, P.G₁.add_encode, smul_smul, ← add_smul,
      List.ofFn_succ, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
    congr 1
    exact mkMaskedYWords_eq_zmod P d y k (fun i => αs i.succ) (fun i => βs i.succ)

private theorem psPost_match_pure (P : PairingGroupFamily) (r : ℕ) (d : P.G₀.Desc)
    (n : ℕ) (xWord yWord : List Bool) (αs βs : Fin r → ℕ) (mStarWord sigStarWord : List Bool) :
    (match natListDecoder.decode mStarWord, bitsPairDecoder.decode sigStarWord with
     | some mNats, some (s1Word, s2Word) =>
       (pure (encNat (PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) mNats
           (List.ofFn fun i => αs i % P.G₀.order d)),
         encProd encBits encBits (s1Word, P.G₀.add (d, s2Word, P.G₀.smul (d,
           PrimeOrderGroupFamily.negModNat (P.G₀.order d)
             (PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) mNats
               (List.ofFn fun i => βs i % P.G₀.order d)),
           s1Word)))) : FunctionOracleComp Unit (List Bool × List Bool))
     | _, _ => pure ([], [])) =
      pure (psAdversaryPost P r
        ⟨⟨n, d, xWord, yWord, fun i => αs i % P.G₀.order d, fun i => βs i % P.G₀.order d⟩,
          mStarWord, sigStarWord⟩) := by
  dsimp only [psAdversaryPost]
  cases natListDecoder.decode mStarWord <;> cases bitsPairDecoder.decode sigStarWord <;> rfl

private theorem psAssumptionFixed_eq_sample (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    psAssumptionFixed P c₀ d₀ d r adversary n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun y =>
          ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
              fun v i => (v i : ZMod (P.G₀.order d))).bind fun α =>
            ((ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))).map
                fun v i => (v i : ZMod (P.G₀.order d))).bind fun β =>
              (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
                ((fun ((mStarWord, sigStarWord), _) =>
                  psAdversaryPost P.toPairingGroupFamily r
                    ⟨⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
                      P.G₁.encode d (y • P.G₁.generator d),
                      fun i => (α i).val, fun i => (β i).val⟩, mStarWord, sigStarWord⟩) <$>
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                      (psReductionHandler P.toPairingGroupFamily c₀ d₀ d r
                        (List.ofFn fun i => (α i).val) (List.ofFn fun i => (β i).val)))
                    (adversary n (psForgerInput P.toPairingGroupFamily d r x
                      fun i => α i * y + β i))).run ()))
                []).map fun (post, queried) =>
                  psAssumptionWin P d x y post.1 post.2 queried := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold psAssumptionFixed
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun x =>
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order d)))) (funext fun y => ?_))
  dsimp only [psToAssumptionAdversary]
  rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))))
    (funext fun αs => ?_)
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind (ProbComp.eval (OracleComp.replicateFin r (P.G₀.sampleExp n d))))
    (funext fun βs => ?_)
  have henc : encPKPayload (P.G₁.encode d (x • P.G₁.generator d),
      mkMaskedYWords P.toPairingGroupFamily d (P.G₁.encode d (y • P.G₁.generator d)) r
        (fun i => αs i) (fun i => βs i)) =
      psPKWord P.toPairingGroupFamily d r x
        (fun i => (αs i : ZMod (P.G₀.order d)) * y + (βs i : ZMod (P.G₀.order d))) := by
    rw [mkMaskedYWords_eq_zmod, psPKWord]
  rw [henc]
  change (ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y) _ []).map _ = _
  simp only [ZMod.val_natCast]
  refine congrArg (PMF.map _) ?_
  rw [← bind_pure_comp]
  refine congrArg (fun p => ProbOracleComp.runWith (psAssumptionOracle P.toPairingGroupFamily d x y)
    p []) ?_
  refine congrArg (Bind.bind _) (funext fun ((mW, sW), _) => ?_)
  dsimp only
  exact psPost_match_pure P.toPairingGroupFamily r d n
    (P.G₁.encode d (x • P.G₁.generator d)) (P.G₁.encode d (y • P.G₁.generator d)) αs βs mW sW

private theorem psAssumptionGameFixed_closeTo_ideal (P : DecodablePairingGroupFamily) (c₀ d₀ : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    CloseTo (psAssumptionIdealFixed P c₀ d₀ d r adversary n)
      (psAssumptionFixed P c₀ d₀ d r adversary n)
      ((((2 * r : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [psAssumptionFixed_eq_sample]
  unfold psAssumptionIdealFixed
  peel_binds x y
  refine ((P.G₀.closeTo_replicateFin_sampleExp n d r).bind fun α _ =>
    (P.G₀.closeTo_replicateFin_sampleExp n d r).bind fun β _ => CloseTo.refl _).mono
    (le_of_eq ?_)
  rw [add_zero, ← ENNReal.coe_add]
  refine congrArg ENNReal.ofNNReal ?_
  rw [Nat.cast_mul, Nat.cast_two, two_mul, add_div]

private theorem psVectorEufCmaFixed_true_le_assumptionFixed (P : BiDecodablePairingGroupFamily)
    {c₀ d₀ c₁ d₁ : ℕ}
    (hbound₀ : ∀ d : P.G₀.Desc, ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ d : P.G₀.Desc, ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (r cq dq : ℕ) (upper : ℕ → ℕ) (adversary : Forger)
    (hqb : ∀ n : ℕ, ∀ input : List Bool,
      (adversary n input).IsQueryBounded (cq * (n + input.length + 2) ^ dq))
    (n : ℕ) (d : P.G₀.Desc) (hdesc : (P.G₀.encDesc d).length ≤ upper n) :
    let Qn := cq * (n + psForgerInputLenBound c₁ d₁ r (upper n) + 2) ^ dq
    psVectorEufCmaFixed P d r adversary n true ≤
      psAssumptionFixed P.toDecodablePairingGroupFamily c₀ d₀ d r adversary n true +
        ((((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        ((Qn + (r + 1) : ℕ) : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  intro Qn
  let P0 := P.toDecodablePairingGroupFamily
  have hQ : ∀ x : ZMod (P.G₀.order d), ∀ y' : Fin r → ZMod (P.G₀.order d),
      (adversary n (psForgerInput P.toPairingGroupFamily d r x y')).IsQueryBounded Qn := fun x y' =>
    have hlen : (psForgerInput P.toPairingGroupFamily d r x y').length ≤
        psForgerInputLenBound c₁ d₁ r (upper n) :=
      (psForgerInput_length_le P.toPairingGroupFamily hbound₁ d r x y').trans (by
        dsimp only [psForgerInputLenBound]
        gcongr)
    (hqb n _).mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  have hop1 := (Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp
    (psVectorEufCmaFixed_closeTo_idealVec P n d r Qn adversary hQ))).2
  have hop2 := idealVec_succ_le_assumption_ideal P hbound₀ n d r Qn adversary hQ
  have hop3 := (Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp
    (psAssumptionGameFixed_closeTo_ideal P0 c₀ d₀ d r adversary n))).1
  have hcomb : ((((2 * r : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
      (Qn : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ +
      ((((r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) / 2 ^ n +
        ((r + 1 : ℕ) : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
      ((((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        ((Qn + (r + 1) : ℕ) : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    have hord : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hord, ENNReal.coe_natCast,
      ENNReal.coe_one, ENNReal.coe_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, div_eq_mul_inv]
    ring
  calc psVectorEufCmaFixed P d r adversary n true
      ≤ psAssumptionFixed P0 c₀ d₀ d r adversary n true +
          (((((2 * r : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
            (Qn : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ +
            ((((r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (Qn : ℝ≥0) / 2 ^ n +
              ((r + 1 : ℕ) : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
        have h := hop1.trans (add_le_add (hop2.trans (add_le_add hop3 le_rfl)) le_rfl)
        simpa only [add_assoc] using h
    _ = _ := by rw [hcomb, ← add_assoc]

/-- Word-level adaptive EUF-CMA security in the standard model of vector Pointcheval–Sanders
signatures for any fixed constant block length `r : ℕ` under the novel interactive assumption
`PSAssumptionHard`: against any uniform strict oracle-PPT word forger `adversary` receiving the
sampled group description `d` and public-key payload `pkWord` encoded as
`encProd P.G₀.encDesc encBits (d, pkWord)` and making oracle calls to the vector signing oracle
over `(ZMod (P.G₀.order d)) ^ r`, for any setup distribution `setup` with polynomially bounded
group descriptions, the probability of a valid forgery on an unqueried message vector is
negligible. -/
theorem psVectorEufCma_of_psAssumptionHard (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (hHard : PSAssumptionHard P.toDecodablePairingGroupFamily setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (psVectorEufCmaGame P setup r adversary n) := by
  let P0 := P.toDecodablePairingGroupFamily
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, d₁, hbound₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cq, dq, hqb⟩ := hadv.query_bounds
  obtain ⟨upper, hupperPoly, hupper⟩ := hdescBound
  let polyQ : ℕ → ℕ := fun n => cq * (n + psForgerInputLenBound c₁ d₁ r (upper n) + 2) ^ dq
  have hpolyQ : PolynomiallyBounded polyQ := by
    dsimp only [polyQ, psForgerInputLenBound]
    fun_prop
  let baseErr : ℕ → ℝ≥0 := fun n => ((3 * r + 1 : ℕ) : ℝ≥0) / 2 ^ n + (polyQ n : ℝ≥0) / 2 ^ n
  let err : ℕ → ℝ≥0 := fun n =>
    baseErr n + ((polyQ n + (r + 1) : ℕ) : ℝ≥0) *
      (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal
  have herrNeg : Negligible err := by
    have _ := hHard.negligible_expected_inv_order
    dsimp only [err, baseErr]
    negligible
  have hredNeg := hHard (psToAssumptionAdversary P.toPairingGroupFamily c₀ d₀ r adversary)
    (isPPT_psToAssumptionAdversary P.toPairingGroupFamily c₀ d₀ r adversary hadv)
  refine negligible_of_le (hredNeg.add herrNeg) fun n => ?_
  have htsum : psVectorEufCmaGame P setup r adversary n true ≤
      ((setup n).bind fun d => psAssumptionFixed P0 c₀ d₀ d r adversary n) true +
        ((baseErr n : ℝ≥0∞) +
          ((polyQ n + (r + 1) : ℕ) : ℝ≥0∞) * ∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹) := by
    calc psVectorEufCmaGame P setup r adversary n true
        = ∑' d, setup n d * psVectorEufCmaFixed P d r adversary n true := by
          simp only [psVectorEufCmaGame, PMF.bind_apply]
      _ ≤ ∑' d, setup n d * (psAssumptionFixed P0 c₀ d₀ d r adversary n true +
            (baseErr n : ℝ≥0∞) + ((polyQ n + (r + 1) : ℕ) : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹) :=
          Probability.PMF.tsum_mul_mono_support (setup n) fun d hd =>
            psVectorEufCmaFixed_true_le_assumptionFixed P hbound₀ hbound₁ r cq dq upper adversary
              (fun n inp => (hqb n inp).1) n d (hupper n d hd)
      _ = _ := by
          simp only [mul_add, tsum_add, Probability.PMF.tsum_mul_const, PMF.bind_apply,
            ← ENNReal.tsum_mul_left, add_assoc]
          exact congrArg _ (congrArg _ (tsum_congr fun d => by ring))
  have hne : ∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (tsum_le_tsum fun d => mul_le_of_le_one_right zero_le
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (P.G₀.prime_order d).one_le)))
  change Game.succProbability (psVectorEufCmaGame P setup r adversary n) ≤
    Game.succProbability ((setup n).bind fun d => psAssumptionFixed P0 c₀ d₀ d r adversary n) +
      err n
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hne, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  exact htsum

end Cslib.Crypto.PointchevalSandersSig
