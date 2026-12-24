/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.IID

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Finite-Control Security, Noise Margins, and Breaks for BGV

This module provides concrete finite-control (`ControlTime.ControlProfile` and scalar
`StageControlBudget`) confidentiality reductions, dimensionless `< 1` noise-margin regime
criteria, and concrete break witnesses for the symmetric and leveled BGV scheme in
`CslibFrontier.Crypto.Computational.RLWE.BGV`.

Shared generic finite-control distinguisher, `prepareControlBudget`, `ModuleLWE`, and negacyclic
sharpness infrastructure reside in `CslibFrontier.Crypto.Computational.Control`,
`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`,
`CslibFrontier.Crypto.Computational.LWE.Module.Concrete` / `ControlUpTo`, and
`CslibFrontier.Foundations.Algebra.Negacyclic`.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.nonCoprimeModGDistinguisher`,
  `Cslib.Crypto.RLWE.BGV.maskAndBodyZeroDistinguisher`:
  uniform strict-PPT distinguishers witnessing non-coprime `gcd t q > 1` and uniform-secret
  zero-noise concrete breaks on BGV ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.BGV.fixedMessageControlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.BGV.fixedMessageControlWithin_upTo_of_moduleLWE`:
  concrete RLWE-to-BGV single-ciphertext confidentiality transfers with uniform
  `(kGlue, sGlue, c, dGlue)` overheads hoisted ahead of the secret/error laws, input-length cap,
  and error bound `ε` for `WithinModuleLWEControl` and `WithinModuleLWEControlUpTo`.
* `Cslib.Crypto.RLWE.BGV.evalKeyFixedMessageControlWithin_of_circularSecure`,
  `Cslib.Crypto.RLWE.BGV.evalKeyFixedMessageControlWithin_upTo_of_circularSecure`,
  `Cslib.Crypto.RLWE.BGV.moduleLWEControlWithin_of_circularControlWithin`,
  `Cslib.Crypto.RLWE.BGV.moduleLWEControlWithin_upTo_of_circularControlWithin`:
  concrete joint `(evk, ct)` confidentiality and universal sample-projection reductions with
  hoisted `(kGlue, sGlue, c, dGlue)` overheads from finite-control BGV circular security (the
  concrete form of the novel `RLWE.BGV.CircularSecure` assumption).
* `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_of_tail`,
  `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_sum_coords`,
  `Cslib.Crypto.RLWE.BGV.decryptFailProb_le_mul_of_coordTail`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_shrinks_of_margin`,
  `Cslib.Crypto.RLWE.BGV.freshInputsValidProb_ge_of_coordTail`,
  `Cslib.Crypto.RLWE.BGV.leveledEvalSuccessProb_ge_of_margins`,
  `Cslib.Crypto.RLWE.BGV.bgvRegime_lt_one_of_margins`:
  sampled-noise decryption failure union bounds, dimensionless `< 1` modulus-switching criterion,
  and coupled leveled correctness and single-ciphertext privacy in `< 1` regimes.
* `Cslib.Crypto.RLWE.BGV.advantage_nonCoprimeModGDistinguisher_eq`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_of_nonCoprime`,
  `Cslib.Crypto.RLWE.BGV.not_fixedMessage_of_nonCoprime`,
  `Cslib.Crypto.RLWE.BGV.advantage_bgv_zeroTargetDistinguisher`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_zeroSecretError`,
  `Cslib.Crypto.RLWE.BGV.advantage_bgv_zeroNoise_maskAndBodyZero`,
  `Cslib.Crypto.RLWE.BGV.not_bgvControlWithin_zeroNoise`:
  concrete finite-control breaks (`ControlProfile`-quantified via `Game.IndistinguishableWithin`)
  for non-coprime `t, q`, zero secret/error, and uniform-secret zero noise.

## References

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Probability Turing.MultiTapeTM ControlTime
open scoped ENNReal NNReal

/-! ### Section 1: Concrete Rank-1 RLWE-to-BGV Fixed-Message Confidentiality -/

private theorem distinguishingGame_map_eq (μ : PMF (List Bool)) (f : List Bool → List Bool)
    (W : List Bool → ProbComp Bool) :
    distinguishingGame (μ.map f) W = distinguishingGame μ (fun w => W (f w)) := by
  simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def]

private theorem twoHop_map_advantage_le {real ideal enc₀ enc₁ : PMF (List Bool)}
    {f₀ f₁ : List Bool → List Bool} (W : List Bool → ProbComp Bool)
    (hr₀ : real.map f₀ = enc₀) (hr₁ : real.map f₁ = enc₁)
    (hi₀ : ideal.map f₀ = ideal) (hi₁ : ideal.map f₁ = ideal) :
    Game.advantage (distinguishingGame enc₀ W) (distinguishingGame enc₁ W) ≤
      Game.advantage (distinguishingGame real fun w => W (f₀ w))
        (distinguishingGame ideal fun w => W (f₀ w)) +
      Game.advantage (distinguishingGame real fun w => W (f₁ w))
        (distinguishingGame ideal fun w => W (f₁ w)) := by
  rw [← hr₀, ← hr₁, distinguishingGame_map_eq, distinguishingGame_map_eq]
  have hi {f} (hf : ideal.map f = ideal) :
      distinguishingGame ideal W = distinguishingGame ideal fun w => W (f w) :=
    (congrArg (distinguishingGame · W) hf.symm).trans (distinguishingGame_map_eq ideal f W)
  exact (Game.advantage_triangle _ (distinguishingGame ideal W) _).trans
    (add_le_add (congrArg (Game.advantage _) (hi hi₀)).le
      ((Game.advantage_comm _ _).trans (congrArg (Game.advantage _) (hi hi₁))).le)

private theorem twoHop_controlWithin_of_pairMap
    {f₀ f₁ : ℕ × List Bool → List Bool}
    (hf₀ : ComputableInPolyTime f₀ (encProd encUnary encBits) encBits)
    (hf₁ : ComputableInPolyTime f₁ (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {real ideal enc₀ enc₁ : ℕ → PMF (List Bool)},
        (∀ κ, (real κ).map (fun w => f₀ (κ, w)) = enc₀ κ) →
        (∀ κ, (real κ).map (fun w => f₁ (κ, w)) = enc₁ κ) →
        (∀ κ, (ideal κ).map (fun w => f₀ (κ, w)) = ideal κ) →
        (∀ κ, (ideal κ).map (fun w => f₁ (κ, w)) = ideal κ) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame (real κ) (W κ))
            (fun W κ => distinguishingGame (ideal κ) (W κ))
            WithinDistinguisherControl ε →
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame (enc₀ κ) (W κ))
            (fun W κ => distinguishingGame (enc₁ κ) (W κ))
            WithinDistinguisherControl
            (fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_pairMap hf₀ hf₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun {_ _ _ _} hr₀ hr₁ hi₀ hi₁ {_} hbase κ B W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hprof κ B W hW
  let B' := prepareControlProfile kGlue sGlue c dGlue B
  exact (twoHop_map_advantage_le (W κ) (hr₀ κ) (hr₁ κ) (hi₀ κ) (hi₁ κ)).trans
    ((add_le_add (hbase κ B' _ hW₀) (hbase κ B' _ hW₁)).trans_eq (two_mul _).symm)

private theorem twoHop_controlWithin_upTo_of_pairMap
    {f₀ f₁ : ℕ × List Bool → List Bool}
    (hf₀ : ComputableInPolyTime f₀ (encProd encUnary encBits) encBits)
    (hf₁ : ComputableInPolyTime f₁ (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {real ideal enc₀ enc₁ : ℕ → PMF (List Bool)},
        (∀ κ, (real κ).map (fun w => f₀ (κ, w)) = enc₀ κ) →
        (∀ κ, (real κ).map (fun w => f₁ (κ, w)) = enc₁ κ) →
        (∀ κ, (ideal κ).map (fun w => f₀ (κ, w)) = ideal κ) →
        (∀ κ, (ideal κ).map (fun w => f₁ (κ, w)) = ideal κ) →
        ∀ (maxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame (real κ) (W κ))
            (fun W κ => distinguishingGame (ideal κ) (W κ))
            (WithinDistinguisherControlUpTo maxLen) ε →
          Game.IndistinguishableWithin
            (fun W κ => distinguishingGame (enc₀ κ) (W κ))
            (fun W κ => distinguishingGame (enc₁ κ) (W κ))
            (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (maxLen k)))
            (fun κ budget =>
              2 * ε κ (prepareControlBudget kGlue sGlue c dGlue maxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_pairMap hf₀ hf₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd,
    fun {_ _ _ _} hr₀ hr₁ hi₀ hi₁ maxLen {_} hbase κ budget W hW => ?_⟩
  obtain ⟨hW₀, hW₁⟩ := hup maxLen κ budget W hW
  let b' := prepareControlBudget kGlue sGlue c dGlue maxLen budget κ
  exact (twoHop_map_advantage_le (W κ) (hr₀ κ) (hr₁ κ) (hi₀ κ) (hi₁ κ)).trans
    ((add_le_add (hbase κ b' _ hW₀) (hbase κ b' _ hW₁)).trans_eq (two_mul _).symm)

/-- **Concrete RLWE-to-BGV single-ciphertext confidentiality (`ControlProfile`)**: with uniform
reduction overheads `(kGlue, sGlue, c, dGlue)` fixed solely from `(q, t, m₀, m₁)` ahead of
`secret`, `error`, `hcop`, `ε`, `κ`, `B`, and `W`, any finite-control rank-1 `ModuleLWE` bound `ε`
transfers to a concrete BGV fixed-message indistinguishability bound
`2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)` for preselected polynomial-time computable
messages `m₀, m₁`. -/
theorem fixedMessageControlWithin_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))),
        (∀ κ, Nat.Coprime (t κ) (q κ)) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
            ModuleLWE.realGame (secret κ) (error κ) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
            (fun k => polyLaw (error k)) m₀ κ) (W κ))
          (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
            (fun k => polyLaw (error k)) m₁ κ) (W κ))
          WithinDistinguisherControl
          (fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hhop⟩ :=
    twoHop_controlWithin_of_pairMap (computableInPolyTime_scaleShiftWord hq ht hm₀)
      (computableInPolyTime_scaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun secret error hcop {_} hlwe =>
    hhop (fun κ => realEnsemble_map_scaleShiftWord d q t secret error m₀ κ (hcop κ))
      (fun κ => realEnsemble_map_scaleShiftWord d q t secret error m₁ κ (hcop κ))
      (fun κ => uniformEnsemble_map_scaleShiftWord d q t m₀ κ (hcop κ))
      (fun κ => uniformEnsemble_map_scaleShiftWord d q t m₁ κ (hcop κ)) fun κ B W hW => ?_⟩
  simpa only [ModuleLWE.distinguishingGame_realEnsemble,
    ModuleLWE.distinguishingGame_uniformEnsemble] using
    hlwe κ B _ (withinModuleLWEControl_ofWords hW)

/-- **Concrete RLWE-to-BGV single-ciphertext confidentiality (scalar `StageControlBudget` `UpTo`)**:
with uniform reduction overheads `(kGlue, sGlue, c, dGlue)` fixed solely from `(q, t, m₀, m₁)`
ahead of `secret`, `error`, `hcop`, `lweMaxLen`, and `ε`, any bounded-length finite-control rank-1
`ModuleLWE` bound transfers to scalar `StageControlBudget` BGV indistinguishability. Because
`ModuleLWE.encInput` word length varies with `(d, q)`, `lweMaxLen` is caller-supplied after fixing
the reduction overheads. -/
theorem fixedMessageControlWithin_upTo_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))),
        (∀ κ, Nat.Coprime (t κ) (q κ)) →
        ∀ (lweMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
            ModuleLWE.realGame (secret κ) (error κ) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControlUpTo (fun _ => 1) (fun _ => 1) d q lweMaxLen) ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
            (fun k => polyLaw (error k)) m₀ κ) (W κ))
          (fun W κ => distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
            (fun k => polyLaw (error k)) m₁ κ) (W κ))
          (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (lweMaxLen k)))
          (fun κ b => 2 * ε κ (prepareControlBudget kGlue sGlue c dGlue lweMaxLen b κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hhop⟩ :=
    twoHop_controlWithin_upTo_of_pairMap (computableInPolyTime_scaleShiftWord hq ht hm₀)
      (computableInPolyTime_scaleShiftWord hq ht hm₁)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun secret error hcop lweMaxLen {_} hlwe =>
    hhop (fun κ => realEnsemble_map_scaleShiftWord d q t secret error m₀ κ (hcop κ))
      (fun κ => realEnsemble_map_scaleShiftWord d q t secret error m₁ κ (hcop κ))
      (fun κ => uniformEnsemble_map_scaleShiftWord d q t m₀ κ (hcop κ))
      (fun κ => uniformEnsemble_map_scaleShiftWord d q t m₁ κ (hcop κ)) lweMaxLen
      fun κ b W hW => ?_⟩
  simpa only [ModuleLWE.distinguishingGame_realEnsemble,
    ModuleLWE.distinguishingGame_uniformEnsemble] using
    hlwe κ b _ (withinModuleLWEControlUpTo_ofWords hW)

/-! ### Section 2: Concrete Joint `(evk, ct)` Confidentiality and Sample Projection -/

/-- **Concrete joint `(evk, ct)` confidentiality (`ControlProfile`)**: with uniform reduction
overheads `(kGlue, sGlue, c, dGlue)` fixed solely from `(q, t, m₀, m₁)` ahead of `(b, ℓ, k, hk)`,
`secret`, `error`, `hcop`, and `ε`, the concrete form `hcirc` of the novel
`RLWE.BGV.CircularSecure` assumption on `(circularRealEnsemble, circularIdealEnsemble)` implies
joint `(rlk, autk, ct(m))` finite-control indistinguishability for preselected polynomial-time
computable messages `m₀, m₁` with bound `2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)`. -/
theorem evalKeyFixedMessageControlWithin_of_circularSecure (d q t : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (b ℓ k : ℕ → ℕ) (hk : ∀ κ, Odd (k κ))
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))),
        (∀ κ, Nat.Coprime (t κ) (q κ)) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
          (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
          WithinDistinguisherControl
          (fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hhop⟩ :=
    twoHop_controlWithin_of_pairMap (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₀)
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₁)
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun b ℓ k hk secret error hcop {_} hcirc =>
    hhop (fun κ => circularRealEnsemble_map_evalKeyScaleShiftWord _ _ _ _ _ _ _ _ _ m₀ κ (hcop κ))
      (fun κ => circularRealEnsemble_map_evalKeyScaleShiftWord _ _ _ _ _ _ _ _ _ m₁ κ (hcop κ))
      (fun κ => circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m₀ κ (hcop κ))
      (fun κ => circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m₁ κ (hcop κ)) hcirc⟩

/-- **Concrete joint `(evk, ct)` confidentiality (scalar `StageControlBudget` `UpTo`)**: with
uniform reduction overheads `(kGlue, sGlue, c, dGlue)` fixed solely from `(q, t, m₀, m₁)` ahead of
`(b, ℓ, k, hk)`, `secret`, `error`, `hcop`, `circMaxLen`, and `ε`, the bounded-length concrete form
of the novel `RLWE.BGV.CircularSecure` assumption for caller-supplied input-length threshold
`circMaxLen` implies joint `(rlk, autk, ct(m))` indistinguishability under scalar
`StageControlBudget`. -/
theorem evalKeyFixedMessageControlWithin_upTo_of_circularSecure (d q t : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (b ℓ k : ℕ → ℕ) (hk : ∀ κ, Odd (k κ))
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))),
        (∀ κ, Nat.Coprime (t κ) (q κ)) →
        ∀ (circMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
          (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
          (WithinDistinguisherControlUpTo circMaxLen) ε →
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
          (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (circMaxLen k)))
          (fun κ budget =>
            2 * ε κ (prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hhop⟩ :=
    twoHop_controlWithin_upTo_of_pairMap (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₀)
      (computableInPolyTime_evalKeyScaleShiftWord hq ht hm₁)
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun b ℓ k hk secret error hcop circMaxLen {_} hcirc =>
    hhop (fun κ => circularRealEnsemble_map_evalKeyScaleShiftWord _ _ _ _ _ _ _ _ _ m₀ κ (hcop κ))
      (fun κ => circularRealEnsemble_map_evalKeyScaleShiftWord _ _ _ _ _ _ _ _ _ m₁ κ (hcop κ))
      (fun κ => circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m₀ κ (hcop κ))
      (fun κ => circularIdealEnsemble_map_evalKeyScaleShiftWord d q t ℓ m₁ κ (hcop κ))
      circMaxLen hcirc⟩

/-- Concrete sample projection (`ControlProfile`): universal reduction overheads
`(kGlue, sGlue, c, dGlue)` independent of all ring/key parameters `(d, q, t, b, ℓ, k)`, laws
`(secret, error)`, and error bound `ε` transfer any finite-control circular-security bound to a
concrete word-level rank-1 `ModuleLWE` bound with `prepareControlProfile` overhead. -/
theorem moduleLWEControlWithin_of_circularControlWithin :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (hk : ∀ κ, Odd (k κ))
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
          (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
          WithinDistinguisherControl ε →
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame
              (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
          (fun W κ =>
            distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
          WithinDistinguisherControl
          (fun κ B => ε κ (prepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprof, _⟩ :=
    exists_withinDistinguisherControl_map computableInPolyTime_evalKeySampleProj
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd,
    fun d q t b ℓ k _ hk secret error {_} hcirc κ B W hW => ?_⟩
  dsimp only
  rw [← circularRealEnsemble_map_evalKeySampleProj d q t b ℓ k hk secret error κ,
    ← circularIdealEnsemble_map_evalKeySampleProj d q ℓ κ]
  simpa only [distinguishingGame_map_eq] using
    hcirc κ (prepareControlProfile kGlue sGlue c dGlue B) _ (hprof κ B W hW)

/-- Concrete sample projection (scalar `StageControlBudget` `UpTo`): universal reduction overheads
`(kGlue, sGlue, c, dGlue)` independent of `(d, q, t, b, ℓ, k)`, `(secret, error)`, `circMaxLen`,
and `ε` transfer any bounded-length finite-control circular-security bound to a concrete
bounded-length word-level rank-1 `ModuleLWE` bound. -/
theorem moduleLWEControlWithin_upTo_of_circularControlWithin :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (hk : ∀ κ, Odd (k κ))
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (circMaxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
          (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
          (WithinDistinguisherControlUpTo circMaxLen) ε →
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame
              (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
          (fun W κ =>
            distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
          (WithinDistinguisherControlUpTo (fun k => gluePoly c dGlue (circMaxLen k)))
          (fun κ budget =>
            ε κ (prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, _, hup⟩ :=
    exists_withinDistinguisherControl_map computableInPolyTime_evalKeySampleProj
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd,
    fun d q t b ℓ k _ hk secret error circMaxLen {_} hcirc κ budget W hW => ?_⟩
  dsimp only
  rw [← circularRealEnsemble_map_evalKeySampleProj d q t b ℓ k hk secret error κ,
    ← circularIdealEnsemble_map_evalKeySampleProj d q ℓ κ]
  simpa only [distinguishingGame_map_eq] using
    hcirc κ (prepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ) _
      (hup circMaxLen κ budget W hW)

/-! ### Section 3: Noise-Margin and `< 1` Regime Criteria -/

private theorem existsCoordTail_prob_le_sum {d B_e : ℕ} (law : PMF (Negacyclic ℤ d)) :
    (law.toOuterMeasure {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}).toReal ≤
      ∑ i : Fin d, (law.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal :=
  (congrArg (fun S => (law.toOuterMeasure S).toReal) (Set.ext fun _ => by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left])).trans_le
    (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le law Finset.univ _)

private theorem coordTail_prob_le {d B_e : ℕ} (law : PMF (Negacyclic ℤ d)) {p_coord : ℝ}
    (htail : ∀ i : Fin d, (law.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    (law.toOuterMeasure {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}).toReal ≤
      (d : ℝ) * p_coord :=
  (existsCoordTail_prob_le_sum law).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => htail i).trans_eq (by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))

/-- Fresh BGV decryption fails over integer error `errorIntLaw` at most with the probability that
some noise coordinate exceeds `B_e`, provided `2 * (t / 2 + t * B_e) < q`. -/
theorem decryptFailProb_le_of_tail {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      (errorIntLaw.toOuterMeasure {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}).toReal :=
  ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (errorIntLaw.toOuterMeasure.mono fun e he => not_forall_not.mp fun h =>
      he (decrypt_encrypt s a e m (fun i => not_lt.mp (h i)) hq))

/-- Union bound over `Fin d` coordinates for fresh BGV decryption failure probability. -/
theorem decryptFailProb_le_sum_coords {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      ∑ i : Fin d, (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal :=
  (decryptFailProb_le_of_tail errorIntLaw s a m hq).trans (existsCoordTail_prob_le_sum errorIntLaw)

/-- Per-coordinate tail bound `p_coord` guarantees fresh BGV decryption failure at most
`d * p_coord`. -/
theorem decryptFailProb_le_mul_of_coordTail {d t q B_e : ℕ} [NeZero t]
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hq : 2 * (t / 2 + t * B_e) < q) {p_coord : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    (errorIntLaw.toOuterMeasure {e | decrypt t s (encrypt t s a e m) ≠ m}).toReal ≤
      (d : ℝ) * p_coord :=
  (decryptFailProb_le_of_tail errorIntLaw s a m hq).trans (coordTail_prob_le errorIntLaw htail)

/-- Dimensionless `< 1` modulus-switching shrinkage criterion: whenever the scaling ratio plus
normalized rounding floor `(t/2) * (1 + d * B_s) / B` is at most `1` and `2 * B / q' < 1`,
`modSwitch` preserves `‖v'‖_∞ ≤ B` and decrypts cleanly at modulus `q'`. -/
theorem modSwitch_shrinks_of_margin {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hq' : 0 < q') (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B : ℝ} (hB_pos : 0 < B)
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B)
    (hshrink : ((q' : ℝ) / (q : ℝ)) +
      (((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) / B ≤ 1)
    (hdec : (2 * B) / (q' : ℝ) < 1) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = m ∧
      (∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤ B) ∧
      decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
  obtain ⟨v', hph', hcast', hbd⟩ := modSwitch_phase_and_noise_le ht hq hmod s_int hs ct v hphase
  have hB_le := mul_le_mul_of_nonneg_right hshrink hB_pos.le
  rw [one_mul, add_mul, div_mul_cancel₀ _ hB_pos.ne'] at hB_le
  have hv' : ∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤ B := fun i => (hbd i).trans (by
    linarith [mul_le_mul_of_nonneg_left (hv i) (by positivity : (0 : ℝ) ≤ q' / q)])
  exact ⟨v', hph', hcast'.trans hm, hv', decrypt_of_phase _ _ v' m hph' (hcast'.trans hm) fun i =>
    by exact_mod_cast (show (2 : ℝ) * |(v'.coeffs i : ℝ)| < q' by
      linarith [hv' i, (div_lt_one (Nat.cast_pos.mpr hq')).mp hdec])⟩

/-- Union bound for `N` i.i.d. fresh error samples producing fresh ciphertexts bounded by
`P.freshBd` simultaneously across all `N` inputs and `d` coordinates. -/
theorem freshInputsValidProb_ge_of_coordTail {d t L N B_e : ℕ} (P : LeveledParams d t L)
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (inputs : Fin N → Negacyclic (ZMod t) d) (hbd : t / 2 + t * B_e ≤ P.freshBd) {p_coord : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord) :
    1 - (N : ℝ) * (d : ℝ) * p_coord ≤
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure
        {e_vec | ∀ (r : Fin N) (i : Fin d),
          |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤ P.freshBd}).toReal := by
  have : NeZero t := ⟨by have := P.ht; omega⟩
  let good := {e_vec : Fin N → Negacyclic ℤ d | ∀ (r : Fin N) (i : Fin d),
    |(centerLiftPoly (inputs r) + (t : ℤ) • e_vec r).coeffs i| ≤ P.freshBd}
  have hsub : goodᶜ ⊆ {e_vec | ∃ r : Fin N,
      e_vec r ∈ {e | ∃ i : Fin d, (B_e : ℤ) < |e.coeffs i|}} := fun e_vec he =>
    not_forall_not.mp fun h => he fun r i => by
      have htri := (abs_add_le ((centerLiftPoly (inputs r)).coeffs i)
        ((t : ℤ) * (e_vec r).coeffs i)).trans (add_le_add (abs_centerLiftPoly_le (inputs r) i)
        (by simpa only [abs_mul, Int.abs_natCast] using
          mul_le_mul_of_nonneg_left (not_lt.mp (not_exists.mp (h r) i)) (Int.natCast_nonneg t)))
      rw [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      omega
  have hbad : ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure goodᶜ).toReal ≤
      (N : ℝ) * (d : ℝ) * p_coord :=
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure.mono hsub)).trans
      ((Cslib.Probability.PMF.piFin_const errorIntLaw N ▸
        Cslib.Probability.PMF.toOuterMeasure_toReal_piFin_exists_le _ _).trans
        (by simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
              Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _ ((d : ℝ) * p_coord)
                (fun _ _ => coordTail_prob_le errorIntLaw htail)))
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid errorIntLaw N) good]

/-- Sampled-noise leveled BGV evaluation correctness lower bound: when `N` i.i.d. fresh error
samples satisfy the per-coordinate tail `p_coord`, `P.SatisfiesChain A B`, and `2 * (A * B) < q 0`,
every leveled circuit of fan-in `≤ A` evaluates and decrypts correctly with probability at least
`1 - N * d * p_coord`. -/
theorem leveledEvalSuccessProb_ge_of_margins {d t L N A B_e : ℕ} (P : LeveledParams d t L)
    (errorIntLaw : PMF (Negacyclic ℤ d))
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (hN : 0 < N) (inputs : Fin N → Negacyclic (ZMod t) d)
    (a : Fin N → Negacyclic (ZMod (P.q L)) d) (hbd : t / 2 + t * B_e ≤ P.freshBd)
    {p_coord B : ℝ}
    (htail : ∀ i : Fin d,
      (errorIntLaw.toOuterMeasure {e | (B_e : ℤ) < |e.coeffs i|}).toReal ≤ p_coord)
    (hchain : P.SatisfiesChain A B) (hdec : 2 * ((A : ℝ) * B) < (P.q 0 : ℝ)) :
    let inputsNat (idx : ℕ) : Negacyclic (ZMod t) d := inputs ⟨idx % N, Nat.mod_lt idx hN⟩
    let ctsOf (e_vec : Fin N → Negacyclic ℤ d) (idx : ℕ) : Ciphertext d (P.q L) :=
      encrypt t (castPoly (q := P.q L) s_int) (a ⟨idx % N, Nat.mod_lt idx hN⟩)
        (e_vec ⟨idx % N, Nat.mod_lt idx hN⟩) (inputsNat idx)
    1 - (N : ℝ) * (d : ℝ) * p_coord ≤
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure
        {e_vec | ∀ c : Circuit d t L 0, c.maxAddFactor ≤ A →
          decrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk (ctsOf e_vec)) =
            c.evalPlain inputsNat}).toReal := by
  have : NeZero t := ⟨by have := P.ht; omega⟩
  refine (freshInputsValidProb_ge_of_coordTail P errorIntLaw inputs hbd htail).trans
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid errorIntLaw N).toOuterMeasure.mono fun e_vec he c hA =>
        leveledEval_correct_of_chain P s_int hs rlk e_rlk hrlk _ _ (fun idx =>
          let r : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          ⟨centerLiftPoly (inputs r) + (t : ℤ) • e_vec r,
            phase_encrypt t _ (a r) (e_vec r) (inputs r),
            by rw [map_add, castPoly_smul_self, add_zero, castPoly_centerLiftPoly], he r⟩)
          hchain hdec c hA))

private theorem polyLaw_map_cast_coeffs {d q : ℕ} (law : PMF (Negacyclic ℤ d)) :
    polyLaw (law.map fun e (_ : Fin 1) => (castPoly (q := q) e).coeffs) =
      law.map (castPoly (q := q)) := by
  simp only [polyLaw, PMF.map_comp]
  rfl

/-- **Coupled leveled correctness and single-ciphertext privacy `< 1` regime criterion**:
for a parameter family `P κ : LeveledParams (d κ) (t κ) (L κ)` and polynomial-time computable
top-level modulus `(P κ).q (L κ)`, plaintext modulus `t κ`, and message pair `(m₀, m₁)`, fixed
reduction overheads `(kGlue, sGlue, c, dGlue)` exist ahead of the shared bounded-support integer
secret law `secretIntLaw κ`, shared integer error law `errorIntLaw κ`, relinearization keys `rlk`,
circuit inputs, noise margins `(p_coord, B)`, and concrete rank-1 `ModuleLWE` bound `ε` such that
whenever `N κ * d κ * p_coord κ < 1`, `(P κ).SatisfiesChain`, `2 * (A κ * B κ) < q 0`,
`Nat.Coprime (t κ) ((P κ).q (L κ))`, and for every fixed polynomially bounded `ControlProfile`
`prof` the rank-1 `ModuleLWE` concrete error satisfies `2 * ε κ prof < 1` for all sufficiently
large `κ` (`∀ᶠ κ in Filter.atTop`, as implied by negligibility along every polynomial profile;
fixing `prof` before `κ` avoids collapsing to a per-`κ` statistical TVD bound):
1. Sampling `s_int ← secretIntLaw κ` and `e_vec ← iid (errorIntLaw κ) (N κ)` jointly gives
   positive probability at least `1 - N κ * d κ * p_coord κ` that all leveled circuits of fan-in
   `≤ A κ` evaluate and decrypt cleanly under `s_int` and compatible relinearization keys
   `rlk κ s_int`.
2. Every bounded-control distinguisher between single ciphertexts `ct(m₀)` and `ct(m₁)` (without
   published `rlk`) at top-level modulus `(P κ).q (L κ)` under the reduced `(secretIntLaw κ,
   errorIntLaw κ)` obeys the concrete `IndistinguishableWithin` bound
   `2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof)`, which stays `< 1` for all
   sufficiently large `κ` along every fixed polynomial profile `prof` (`evalKey` privacy with
   `(rlk, autk, ct)` is handled separately in
   `evalKeyFixedMessageControlWithin_of_circularSecure`). -/
theorem bgvRegime_lt_one_of_margins {d t L : ℕ → ℕ}
    (P : ∀ κ, LeveledParams (d κ) (t κ) (L κ)) [∀ κ, NeZero ((P κ).q (L κ))]
    (m₀ m₁ : ∀ κ, Negacyclic (ZMod (t κ)) (d κ))
    (hqF : ComputableInPolyTime (fun κ => (P κ).q (L κ)) encUnary encNat)
    (htF : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := (P κ).q (L κ)) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := (P κ).q (L κ)) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {N A B_e : ℕ → ℕ}
        (secretIntLaw errorIntLaw : ∀ κ, PMF (Negacyclic ℤ (d κ))),
        (∀ κ s, s ∈ (secretIntLaw κ).support →
          ∀ i : Fin (d κ), |s.coeffs i| ≤ (P κ).secretBd) →
        ∀ (rlk : ∀ κ, Negacyclic ℤ (d κ) → ∀ j, KeySwitchKey (d κ) ((P κ).q j) ((P κ).ksLen j))
          (e_rlk : ∀ κ, Negacyclic ℤ (d κ) → ∀ j, Fin ((P κ).ksLen j) → Negacyclic ℤ (d κ)),
          (∀ κ s, s ∈ (secretIntLaw κ).support →
            (P κ).ValidRelinKeys s (rlk κ s) (e_rlk κ s)) →
          ∀ (hN : ∀ κ, 0 < N κ) (inputs : ∀ κ, Fin (N κ) → Negacyclic (ZMod (t κ)) (d κ))
            (a : ∀ κ, Fin (N κ) → Negacyclic (ZMod ((P κ).q (L κ))) (d κ)),
            (∀ κ, t κ / 2 + t κ * B_e κ ≤ (P κ).freshBd) →
            ∀ {p_coord B : ℕ → ℝ},
              (∀ κ, ∀ i : Fin (d κ),
                ((errorIntLaw κ).toOuterMeasure {e | (B_e κ : ℤ) < |e.coeffs i|}).toReal ≤
                  p_coord κ) →
              (∀ κ, (N κ : ℝ) * (d κ : ℝ) * p_coord κ < 1) →
              (∀ κ, (P κ).SatisfiesChain (A κ) (B κ)) →
              (∀ κ, 2 * ((A κ : ℝ) * B κ) < ((P κ).q 0 : ℝ)) →
              (∀ κ, Nat.Coprime (t κ) ((P κ).q (L κ))) →
              ∀ {ε : ℕ → ControlProfile → ℝ≥0},
                Game.IndistinguishableWithin
                  (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d
                    (fun κ => (P κ).q (L κ))) κ =>
                    ModuleLWE.realGame
                      ((secretIntLaw κ).map fun s _ => (castPoly (q := (P κ).q (L κ)) s).coeffs)
                      ((errorIntLaw κ).map fun e _ => (castPoly (q := (P κ).q (L κ)) e).coeffs)
                      (D κ))
                  (fun D κ => ModuleLWE.randomGame (D κ))
                  (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d
                    (fun κ => (P κ).q (L κ))) ε →
                (∀ prof, PolynomiallyBounded prof.profile →
                  ∀ᶠ κ in Filter.atTop, 2 * ε κ prof < 1) →
        let inputsNat (κ idx : ℕ) : Negacyclic (ZMod (t κ)) (d κ) :=
          inputs κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩
        let ctsOf (κ : ℕ) (s_int : Negacyclic ℤ (d κ))
            (e_vec : Fin (N κ) → Negacyclic ℤ (d κ)) (idx : ℕ) :
            Ciphertext (d κ) ((P κ).q (L κ)) :=
          encrypt (t κ) (castPoly (q := (P κ).q (L κ)) s_int)
            (a κ ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩)
            (e_vec ⟨idx % N κ, Nat.mod_lt idx (hN κ)⟩) (inputsNat κ idx)
        (∀ κ, 0 < 1 - (N κ : ℝ) * (d κ : ℝ) * p_coord κ ∧
          1 - (N κ : ℝ) * (d κ : ℝ) * p_coord κ ≤
            (((secretIntLaw κ).bind fun s_int =>
                (Cslib.Probability.PMF.iid (errorIntLaw κ) (N κ)).map fun e_vec =>
                  (s_int, e_vec)).toOuterMeasure
              {p | ∀ c : Circuit (d κ) (t κ) (L κ) 0, c.maxAddFactor ≤ A κ →
                decrypt (t κ) (castPoly (q := (P κ).q 0) p.1)
                  (c.evalCt (P κ) (rlk κ p.1) (ctsOf κ p.1 p.2)) =
                  c.evalPlain (inputsNat κ)}).toReal) ∧
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (encodedEnsemble d (fun k => (P k).q (L k)) t
              (fun k => (secretIntLaw k).map (castPoly (q := (P k).q (L k))))
              (fun k => (errorIntLaw k).map (castPoly (q := (P k).q (L k)))) m₀ κ) (W κ))
          (fun W κ => distinguishingGame
            (encodedEnsemble d (fun k => (P k).q (L k)) t
              (fun k => (secretIntLaw k).map (castPoly (q := (P k).q (L k))))
              (fun k => (errorIntLaw k).map (castPoly (q := (P k).q (L k)))) m₁ κ) (W κ))
          WithinDistinguisherControl
          (fun κ prof => 2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof)) ∧
        (∀ prof, PolynomiallyBounded prof.profile →
          ∀ᶠ κ in Filter.atTop,
            2 * ε κ (prepareControlProfile kGlue sGlue c dGlue prof) < 1) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hred⟩ :=
    fixedMessageControlWithin_of_moduleLWE d (fun κ => (P κ).q (L κ)) t m₀ m₁ hqF htF hm₀ hm₁
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd,
    fun {N A B_e} secretIntLaw errorIntLaw hs_supp rlk e_rlk hrlk hN inputs a hbd {p_coord B} htail
      hfail_lt hchain hdec hcop {_} hlwe hpriv_lt => ⟨fun κ => ⟨sub_pos.mpr (hfail_lt κ), ?_⟩, ?_,
        fun prof hprof => hpriv_lt _ (polynomiallyBounded_prepareSteps hprof)⟩⟩
  · rw [← one_mul (1 - (N κ : ℝ) * (d κ : ℝ) * p_coord κ)]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul _ _ (secretIntLaw κ).support _
      (sub_pos.mpr (hfail_lt κ)).le
      (by rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 Set.Subset.rfl, ENNReal.toReal_one])
      fun s hs _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_ofPred_eq] using
      leveledEvalSuccessProb_ge_of_margins (P κ) (errorIntLaw κ) s (hs_supp κ s hs)
        (rlk κ s) (e_rlk κ s) (hrlk κ s hs) (hN κ) (inputs κ) (a κ) (hbd κ) (htail κ)
        (hchain κ) (hdec κ)
  · simpa only [polyLaw_map_cast_coeffs] using
      hred (fun κ => (secretIntLaw κ).map fun s _ => (castPoly (q := (P κ).q (L κ)) s).coeffs)
        (fun κ => (errorIntLaw κ).map fun e _ => (castPoly (q := (P κ).q (L κ)) e).coeffs)
        hcop hlwe

/-! ### Section 4: Concrete Finite-Control Breaks -/

private theorem encodeCiphertext_rows_eq {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q) :
    ((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1).map (fun row => row.headD 0) =
      List.ofFn fun i : Fin d => (ct.mask.coeffs i).val := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc,
    ModuleSIS.encodeMatrix, SIS.encodeMatrix, List.map_ofFn]
  refine List.ext_getElem (by simp only [List.length_ofFn, one_mul]) fun i h1 _ => ?_
  have hi : i < d := by simpa only [List.length_ofFn, one_mul] using h1
  simp only [List.getElem_ofFn, Function.comp_apply, List.headD_eq_head?, List.head?_eq_getElem?,
    List.getElem?_ofFn, show 0 < 1 * d by omega, ↓reduceDIte, Option.getD_some,
    show (⟨i, by omega⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨i, hi⟩) from
      Fin.ext (by simp),
    show (⟨0, by omega⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨0, hd⟩) from
      Fin.ext (by simp),
    expandModuleMatrix_apply, rotMatrix, Matrix.of_apply, Nat.zero_le, Nat.sub_zero]
  rfl

private theorem allRowsHeadPred_encodeCiphertext {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q)
    (p : ℕ → Bool) :
    (((Decoder.list (Decoder.list Decoder.nat)).decode
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1).all fun row => p (row.headD 0)) =
      decide (∀ i : Fin d, p (ct.mask.coeffs i).val = true) := by
  rw [show (fun row : List ℕ => p (row.headD 0)) = p ∘ fun row => row.headD 0 from rfl,
    ← List.all_map, encodeCiphertext_rows_eq hd ct, Bool.eq_iff_iff, List.all_eq_true,
    decide_eq_true_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private theorem encodeCiphertext_headD_eq {d q : ℕ} (hd : 0 < d) (ct : Ciphertext d q) :
    ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).2.headD 0 = (ct.body.coeffs ⟨0, hd⟩).val := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, Decoder.decode_enc]
  exact ModuleLWE.flattenPolyVec_headD_zero zero_lt_one hd ((pairToCtEquiv d q).symm ct).2

private theorem centerLiftPoly_zero_eq {d t : ℕ} :
    centerLiftPoly (0 : Negacyclic (ZMod t) d) = 0 := by
  ext i
  simp only [centerLiftPoly, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.valMinAbs_zero]

private theorem centerLiftPoly_one_coeff_zero {d t : ℕ} (hd : 0 < d) (ht : 2 ≤ t) :
    (centerLiftPoly (1 : Negacyclic (ZMod t) d)).coeffs ⟨0, hd⟩ = 1 := by
  have : NeZero t := ⟨by omega⟩
  simp only [centerLiftPoly, Negacyclic.coeffs_one, ↓reduceIte]
  refine (ZMod.valMinAbs_spec (1 : ZMod t) 1).mpr ⟨Int.cast_one.symm, Set.mem_Ioc.mpr ?_⟩
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  constructor <;> linarith

private theorem castPoly_centerLiftPoly_one_coeff_zero_val {d t q : ℕ}
    (hd : 0 < d) (ht : 2 ≤ t) (hq : 2 ≤ q) :
    ((castPoly (q := q) (centerLiftPoly (1 : Negacyclic (ZMod t) d))).coeffs ⟨0, hd⟩).val = 1 := by
  simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
    centerLiftPoly_one_coeff_zero hd ht, Int.cast_one, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega : 1 < q)]

/-- Efficient distinguisher for non-coprime `t, q` (`1 < g`, `g ∣ t`, `g ∣ q`): outputs `true` iff
column `0` of the matrix (every ciphertext mask coefficient) vanishes modulo `g` and the first
target entry (ciphertext body coefficient `0`) equals `1 % g`. -/
def nonCoprimeModGDistinguisher (g : ℕ) : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  pure ((rows.all fun row => decide (row.headD 0 % g = 0)) &&
    decide (p.2.headD 0 % g = 1 % g))

private theorem advantage_eq_of_apply_true_zero {g₁ g₂ : Game} {c : ℝ≥0}
    (h₁ : g₁ true = (c : ℝ≥0∞)) (h₂ : g₂ true = 0) :
    Game.advantage g₁ g₂ = c := by
  simp [Game.advantage, Game.succProbability, h₁, h₂, NNReal.nnDist_eq]

private theorem isPPT_colHeadPred {rowPred headPred : ℕ → Bool}
    (hrow : ComputableInPolyTime rowPred encNat encBool)
    (hheadPred : ComputableInPolyTime headPred encNat encBool) :
    IsPPT encBool (fun _ word =>
      let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
      pure ((rows.all fun row => rowPred (row.headD 0)) && headPred (p.2.headD 0))) := by
  have _ := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  exact (by polytime : ComputableInPolyTime _ encBits encBool).isPPT

/-- `nonCoprimeModGDistinguisher g` runs in uniform strict polynomial time. -/
theorem isPPT_nonCoprimeModGDistinguisher (g : ℕ) :
    IsPPT encBool (nonCoprimeModGDistinguisher g) :=
  isPPT_colHeadPred (rowPred := fun n => decide (n % g = 0))
    (headPred := fun n => decide (n % g = 1 % g)) (by polytime) (by polytime)

private theorem mod_dvd_eq_zero_iff {g q : ℕ} [NeZero q] (hgq : g ∣ q) (x : ZMod q) :
    x.val % g = 0 ↔ ZMod.castHom hgq (ZMod g) x = 0 := by
  have : NeZero g := ⟨(Nat.pos_of_dvd_of_pos hgq (NeZero.pos q)).ne'⟩
  rw [← ZMod.val_eq_zero, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private theorem body_zero_mod_eq {d t q g : ℕ} [NeZero q] (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q)
    (hd : 0 < d) (ht_pos : 0 < t) (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (ha : ∀ i : Fin d, (a.coeffs i).val % g = 0) :
    ((encryptMod t s a e m).body.coeffs ⟨0, hd⟩).val % g = (m.coeffs ⟨0, hd⟩).val % g := by
  have : NeZero g := ⟨by omega⟩
  have : NeZero t := ⟨ht_pos.ne'⟩
  have ha0 : Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) a = 0 :=
    Negacyclic.ext (funext fun i => by
      simpa only [Negacyclic.coeffs_mapPoly, Negacyclic.coeffs_zero, Pi.zero_apply] using
        (mod_dvd_eq_zero_iff hgq _).mp (ha i))
  have hpoly := congrArg (fun p : Negacyclic (ZMod g) d => p.coeffs ⟨0, hd⟩) (show
      Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) (encryptMod t s a e m).body =
        Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g)) (castPoly (centerLiftPoly m)) by
    simp only [encryptMod, map_add, map_mul, Negacyclic.mapPoly_smul, ha0, zero_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff t g).mpr hgt, zero_smul, zero_add])
  have h0 := congrArg (fun x => x.coeffs ⟨0, hd⟩) (castPoly_centerLiftPoly m)
  simp only [castPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom] at hpoly h0
  rw [map_intCast, ← map_intCast (ZMod.castHom hgt (ZMod g)), h0] at hpoly
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ hgq, Nat.mod_mod_of_dvd _ hgt] using congrArg ZMod.val hpoly

private theorem eval_nonCoprimeModG_on_encryptMod {d t q g : ℕ} [NeZero q]
    (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q) (hd : 0 < d) (ht_pos : 0 < t) (κ : ℕ)
    (s a e : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    (ProbComp.eval (nonCoprimeModGDistinguisher g κ
        (encodeCiphertext (encryptMod t s a e m))) : PMF Bool) =
      PMF.pure (decide (∀ i : Fin d, (a.coeffs i).val % g = 0) &&
        decide ((m.coeffs ⟨0, hd⟩).val % g = 1 % g)) := by
  simp only [nonCoprimeModGDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd,
    allRowsHeadPred_encodeCiphertext hd _ (fun v => decide (v % g = 0)), decide_eq_true_eq,
    show (encryptMod t s a e m).mask = a from rfl]
  by_cases ha : ∀ i : Fin d, (a.coeffs i).val % g = 0
  · rw [decide_eq_true ha, Bool.true_and, Bool.true_and,
      body_zero_mod_eq hg hgt hgq hd ht_pos s a e m ha]
  · simp [ha]

private theorem prob_uniform_mask_mod_dvd {d q g : ℕ} [NeZero q]
    (hg : 1 < g) (hgq : g ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).toOuterMeasure
      {a | ∀ i : Fin d, (a.coeffs i).val % g = 0}) = ((g : ℝ≥0∞) ^ d)⁻¹ := by
  have : NeZero g := ⟨by omega⟩
  let φ : Negacyclic (ZMod q) d →+ Negacyclic (ZMod g) d :=
    (Negacyclic.mapPoly (ZMod.castHom hgq (ZMod g))).toAddMonoidHom
  have hsurj : Function.Surjective φ := fun p =>
    ⟨Negacyclic.ofCoeffs fun i => ((p.coeffs i).val : ZMod q),
      Negacyclic.ext (funext fun i => by simp [φ])⟩
  rw [show {a : Negacyclic (ZMod q) d | ∀ i : Fin d, (a.coeffs i).val % g = 0} = φ ⁻¹' {0} from
      Set.ext fun a => by simp [φ, Negacyclic.ext_iff, funext_iff, mod_dvd_eq_zero_iff hgq],
    ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow]

/-- Exact fixed-message advantage of `nonCoprimeModGDistinguisher g` between `1` and `0` when
`1 < g`, `g ∣ t κ`, `g ∣ q κ`, `0 < d κ`, and `0 < t κ`: equals `((g : ℝ≥0) ^ (d κ))⁻¹` for
**every** `secret` and `error` distribution (including uniform secret and uniform error, where
`ModuleLWE` advantage is `0`). -/
theorem advantage_nonCoprimeModGDistinguisher_eq (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (g κ : ℕ) (hg : 1 < g) (hgt : g ∣ t κ) (hgq : g ∣ q κ) (hd : 0 < d κ)
    (ht_pos : 0 < t κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) (fun _ => 1) κ) (nonCoprimeModGDistinguisher g κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun k => polyLaw (error k)) (fun _ => 0) κ) (nonCoprimeModGDistinguisher g κ)) =
      ((g : ℝ≥0) ^ (d κ))⁻¹ := by
  have : NeZero (t κ) := ⟨ht_pos.ne'⟩
  refine advantage_eq_of_apply_true_zero ?_ ?_
  · simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, pmf_norm,
      eval_nonCoprimeModG_on_encryptMod hg hgt hgq hd ht_pos, Negacyclic.coeffs_one, ↓reduceIte,
      ZMod.val_one_eq_one_mod, Nat.mod_mod_of_dvd _ hgt, decide_true, Bool.and_true,
      PMF.bind_const, Cslib.Probability.PMF.bind_pure_decide_apply_true,
      prob_uniform_mask_mod_dvd hg hgq,
      ENNReal.coe_inv (pow_ne_zero (d κ) (Nat.cast_ne_zero.mpr (show g ≠ 0 by omega))),
      ENNReal.coe_pow, ENNReal.coe_natCast]
  · simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw, pmf_norm,
      eval_nonCoprimeModG_on_encryptMod hg hgt hgq hd ht_pos, Negacyclic.coeffs_zero,
      Pi.zero_apply, ZMod.val_zero, Nat.zero_mod, Nat.mod_eq_of_lt hg, zero_ne_one, decide_false,
      Bool.and_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting finite-control BGV
indistinguishability whenever `1 < g` divides both `t κ` and `q κ` (`0 < d κ`, `0 < t κ`, and
`ε κ B < ((g : ℝ≥0) ^ (d κ))⁻¹`), even when `secret` and `error` are uniform. -/
theorem not_bgvControlWithin_of_nonCoprime (g : ℕ) (hg : 1 < g) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (κ : ℕ), g ∣ t κ → g ∣ q κ → 0 < d κ → 0 < t κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < ((g : ℝ≥0) ^ (d κ))⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun j => polyLaw (error j)) (fun _ => 1) k) (W k))
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun j => polyLaw (error j)) (fun _ => 0) k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_nonCoprimeModGDistinguisher g).on
  exact ⟨B, hB, fun d q t _ secret error κ hgt hgq hd ht_pos ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B (nonCoprimeModGDistinguisher g) (hw κ)
      (hε.trans_eq (advantage_nonCoprimeModGDistinguisher_eq d q t secret error g κ hg hgt hgq
        hd ht_pos).symm)⟩

/-- Asymptotic BGV fixed-message indistinguishability fails for constant non-coprime `(d, t, q)`
with `1 < g`, `g ∣ t`, `g ∣ q`, `0 < t`, even under uniform secret and uniform error. -/
theorem not_fixedMessage_of_nonCoprime (d q t g : ℕ) [NeZero q]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin d → ZMod q))
    (hg : 1 < g) (hgt : g ∣ t) (hgq : g ∣ q) (hd : 0 < d) (ht_pos : 0 < t) :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) (fun _ => 1))
      (encodedEnsemble (fun _ => d) (fun _ => q) (fun _ => t)
        (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) (fun _ => 0)) :=
  fun hci => not_negligible_const (by positivity : ((g : ℝ≥0) ^ d)⁻¹ ≠ 0)
    ((hci (nonCoprimeModGDistinguisher g) (isPPT_nonCoprimeModGDistinguisher g)).congr fun κ =>
      advantage_nonCoprimeModGDistinguisher_eq (fun _ => d) (fun _ => q) (fun _ => t)
        secret error g κ hg hgt hgq hd ht_pos)

private theorem polyLaw_pure_zero {d q : ℕ} :
    polyLaw (PMF.pure (0 : Fin 1 → Fin d → ZMod q)) = PMF.pure 0 := by
  simp only [polyLaw, PMF.pure_map]
  rfl

/-- Exact fixed-message advantage of `zeroTargetDistinguisher` on BGV with zero secret and zero
noise between `0` and `1` when `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`: equals `1` (even when
`Nat.Coprime (t κ) (q κ)`). -/
theorem advantage_bgv_zeroTargetDistinguisher (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ) (zeroTargetDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ) (zeroTargetDistinguisher κ)) = 1 := by
  have : NeZero (t κ) := ⟨by omega⟩
  refine advantage_eq_of_apply_true_zero (c := 1) ?_ ?_
  · simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
      polyLaw_pure_zero, pmf_norm, ProbComp.eval_pure, zeroTargetDistinguisher,
      encodeCiphertext_headD_eq hd, encryptMod, mul_zero, smul_zero, add_zero,
      centerLiftPoly_zero_eq, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero,
      decide_true, PMF.bind_const, PMF.pure_apply_self, ENNReal.coe_one]
  · simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
      polyLaw_pure_zero, pmf_norm, ProbComp.eval_pure, zeroTargetDistinguisher,
      encodeCiphertext_headD_eq hd, encryptMod, mul_zero, smul_zero, add_zero, zero_add,
      castPoly_centerLiftPoly_one_coeff_zero_val (d := d κ) hd ht hq, one_ne_zero, decide_false,
      PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting finite-control BGV
indistinguishability under zero secret and zero error whenever `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`,
and `ε κ B < 1`. -/
theorem not_bgvControlWithin_zeroSecretError :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ), 0 < d κ → 2 ≤ t κ → 2 ≤ q κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < 1 →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun _ => polyLaw (PMF.pure 0))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_zeroTargetDistinguisher.on
  exact ⟨B, hB, fun d q t _ κ hd ht hq ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B zeroTargetDistinguisher (hw κ)
      (hε.trans_eq (advantage_bgv_zeroTargetDistinguisher d q t κ hd ht hq).symm)⟩

/-- Distinguisher checking `A` column `0` equals `0` and `b[0][0] = 0`, achieving exact
single-ciphertext advantage `((q κ : ℝ≥0) ^ (d κ))⁻¹` against noiseless BGV even under a uniform
secret (a concrete lower bound that is negligible for growing `d, q` and constant-bounded for fixed
`d, q`). -/
def maskAndBodyZeroDistinguisher : Distinguisher := fun _ word =>
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  pure ((rows.all fun row => decide (row.headD 0 = 0)) && decide (p.2.headD 0 = 0))

/-- `maskAndBodyZeroDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_maskAndBodyZeroDistinguisher : IsPPT encBool maskAndBodyZeroDistinguisher :=
  isPPT_colHeadPred (rowPred := fun n => decide (n = 0))
    (headPred := fun n => decide (n = 0)) (by polytime) (by polytime)

private theorem eval_maskAndBodyZero_on_zeroNoise {d q t : ℕ} (hd : 0 < d) (κ : ℕ)
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    ProbComp.eval (maskAndBodyZeroDistinguisher κ
        (encodeCiphertext (encryptMod t s a 0 m))) =
      PMF.pure (decide (a = 0) &&
        decide (((castPoly (q := q) (centerLiftPoly m)).coeffs ⟨0, hd⟩).val = 0)) := by
  simp only [maskAndBodyZeroDistinguisher, ProbComp.eval_pure, encodeCiphertext_headD_eq hd,
    allRowsHeadPred_encodeCiphertext hd _ (fun v => decide (v = 0)),
    show (encryptMod t s a 0 m).mask = a from rfl,
    show decide (∀ i : Fin d, decide ((a.coeffs i).val = 0) = true) = decide (a = 0) from
      decide_eq_decide.mpr (by simp [ZMod.val_eq_zero, Negacyclic.ext_iff, funext_iff])]
  by_cases ha : a = 0
  · simp [ha, encryptMod]
  · simp [ha]

/-- Exact advantage of `maskAndBodyZeroDistinguisher` against noiseless BGV (`error = PMF.pure 0`)
for **arbitrary** secret distribution (including uniform secret): equals `((q κ : ℝ≥0) ^ (d κ))⁻¹`.
-/
theorem advantage_bgv_zeroNoise_maskAndBodyZero (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 0 < d κ) (ht : 2 ≤ t κ) (hq : 2 ≤ q κ) :
    Game.advantage
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) κ) (maskAndBodyZeroDistinguisher κ))
        (distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) κ) (maskAndBodyZeroDistinguisher κ)) =
      ((q κ : ℝ≥0) ^ (d κ))⁻¹ := by
  refine advantage_eq_of_apply_true_zero ?_ ?_
  · simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
      polyLaw_pure_zero, pmf_norm, eval_maskAndBodyZero_on_zeroNoise hd, centerLiftPoly_zero_eq,
      map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero, decide_true, Bool.and_true,
      PMF.bind_const, Cslib.Probability.PMF.bind_pure_decide_apply_true,
      show {a : Negacyclic (ZMod (q κ)) (d κ) | a = 0} = {0} from rfl,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    simp [Fintype.card_congr Negacyclic.coeffsEquiv, ZMod.card,
      ENNReal.coe_inv (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))))]
  · simp only [distinguishingGame_eq_bind, encodedEnsemble, ciphertextLaw, encryptLaw,
      polyLaw_pure_zero, pmf_norm, eval_maskAndBodyZero_on_zeroNoise hd,
      castPoly_centerLiftPoly_one_coeff_zero_val (d := d κ) hd ht hq, one_ne_zero, decide_false,
      Bool.and_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting finite-control BGV
indistinguishability without error noise whenever `0 < d κ`, `2 ≤ t κ`, `2 ≤ q κ`, and
`ε κ B < ((q κ : ℝ≥0) ^ (d κ))⁻¹`, even for uniform secret `secret`. -/
theorem not_bgvControlWithin_zeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (κ : ℕ), 0 < d κ → 2 ≤ t κ → 2 ≤ q κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < ((q κ : ℝ≥0) ^ (d κ))⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
            (fun W k => distinguishingGame (encodedEnsemble d q t (fun j => polyLaw (secret j))
              (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn isPPT_maskAndBodyZeroDistinguisher.on
  exact ⟨B, hB, fun d q t _ secret κ hd ht hq ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B maskAndBodyZeroDistinguisher (hw κ)
      (hε.trans_eq (advantage_bgv_zeroNoise_maskAndBodyZero d q t secret κ hd ht hq).symm)⟩

end Cslib.Crypto.RLWE.BGV
