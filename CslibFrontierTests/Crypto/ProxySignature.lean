/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Protocols.ProxySignature.Word
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for warrant-based Schnorr proxy signatures

Exercises `Cslib.Crypto.Protocols.ProxySignature` over `ZMod 7`: honest delegation and proxy
signing, `DecidableEq` on `Delegation` and `ProxySig`, two-fork extraction of `skO`, `skProxy`,
and `skP` (`decide +kernel`), cross-proxy hijacking rejection (`pkE7 ≠ pkP7`), tampered warrant
and wrong-key/delegation rejections, the `g = 0` degeneracy boundary, unweighted `pkP`-cancellation
vs. challenge-weighted cancellation obstruction, rogue-`pkO'` re-attribution, and PPT non-vacuity
witnesses for `wordDelegationForkGame` and `wordProxySigForkGame`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ProxySignature

open Cslib.Crypto.Protocols.ProxySignature

private theorem prime7 : Nat.Prime 7 := by norm_num

/-- Sample warrant hash `Hw : ℕ → ZMod 7 → ZMod 7 → ZMod 7` binding warrant, proxy public key, and
delegation commitment. -/
private def hw7 (w : ℕ) (pkP kPt : ZMod 7) : ZMod 7 := (w : ZMod 7) + 3 * pkP + 2 * kPt + 1

/-- Sample public message hash `Hm` over `ZMod 7`. -/
private def hm7 (w : ℕ) (commitK : ZMod 7) (m : ℕ) (rPt : ZMod 7) : ZMod 7 :=
  (w : ZMod 7) + commitK + (m : ZMod 7) + 3 * rPt + 2

private def g7 : ZMod 7 := 2

private def skO7 : ZMod 7 := 3

private def pkO7 : ZMod 7 := skO7 • g7

private def skP7 : ZMod 7 := 4

private def pkP7 : ZMod 7 := skP7 • g7

private def skE7 : ZMod 7 := 5

private def pkE7 : ZMod 7 := skE7 • g7

private def del7 : Delegation (ZMod 7) ℕ 7 := delegate g7 hw7 skO7 1 pkP7 4

private def del7Alt : Delegation (ZMod 7) ℕ 7 := delegate g7 hw7 skO7 2 pkP7 4

private def badDel7 : Delegation (ZMod 7) ℕ 7 := ⟨1, del7.commitK, del7.respSigma + 1⟩

private def sig7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 del7) del7 3 6

private def sig7Alt : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 del7) del7 4 6

private def badSigWrongSk7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk (skP7 + 1) del7) del7 3 6

private def badSigDel7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skP7 badDel7) badDel7 3 6

private def badSigWarrant7 : ProxySig (ZMod 7) ℕ 7 :=
  ⟨3, del7.commitK, sig7.sigR, sig7.sigS⟩

private def hijackSig7 : ProxySig (ZMod 7) ℕ 7 :=
  sign g7 hm7 (deriveProxySk skE7 del7) del7 3 6

/-- Executable `decide` tests over `ZMod 7`: completeness, `DecidableEq`, cross-proxy hijacking
rejection (`pkE7 ≠ pkP7`), tampered warrant/key/delegation rejections, and `g = 0` degeneracy. -/
example :
    verifyDelegation g7 hw7 pkO7 pkP7 del7 = true ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sig7 = true ∧
      deriveProxySk skP7 del7 • g7 = proxyPubKey hw7 pkO7 pkP7 del7.warrant del7.commitK ∧
      del7 ≠ del7Alt ∧
      sig7 ≠ sig7Alt ∧
      pkE7 ≠ pkP7 ∧
      hw7 1 pkE7 del7.commitK ≠ hw7 1 pkP7 del7.commitK ∧
      proxyPubKey hw7 pkO7 pkE7 del7.warrant del7.commitK ≠
        proxyPubKey hw7 pkO7 pkP7 del7.warrant del7.commitK ∧
      verifyDelegation g7 hw7 pkO7 pkE7 del7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkE7 3 hijackSig7 = false ∧
      verifyDelegation g7 hw7 pkO7 pkP7 badDel7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigDel7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigWrongSk7 = false ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 badSigWarrant7 = false ∧
      verifyDelegation (0 : ZMod 7) hw7 0 0
        (delegate (0 : ZMod 7) hw7 (skO7 + 1) 1 0 4) = true := by
  decide

section ExtractionTests

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

/-- Kernel-checked `decide +kernel` check for concrete two-fork extraction over `ZMod 7`. -/
example :
    extractOriginalSk (hw7 1 pkP7 del7.commitK) (hw7 2 pkP7 del7Alt.commitK) del7 del7Alt =
        skO7 ∧
      extractProxySk (hm7 sig7.warrant sig7.commitK 3 sig7.sigR)
          (hm7 sig7Alt.warrant sig7Alt.commitK 4 sig7Alt.sigR) sig7 sig7Alt =
        deriveProxySk skP7 del7 ∧
      extractProxySignerSk del7.respSigma (hm7 sig7.warrant sig7.commitK 3 sig7.sigR)
          (hm7 sig7Alt.warrant sig7Alt.commitK 4 sig7Alt.sigR) sig7 sig7Alt = skP7 := by
  decide +kernel

end ExtractionTests

section BoundaryWitnesses

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩

/-- Concrete `ZMod 7` boundary witnesses with nonzero, non-unit challenges: unweighted
`pkP`-cancellation succeeds without `skP7`, the same commitment `K = k • g - pkP` fails to cancel
`pkP7` (and `sigForge` is rejected) under challenge-weighted `K + e • (pkO + pkP)` with `e ≠ 1` and
`pkP7 ≠ 0`, and omitted `pkO`/`(pkO, pkP)` hash bindings allow re-attributing an honest signature
`sig` to a distinct pair `(pkO', pkE7)`. -/
example :
    let commitK := (6 : ZMod 7) • g7 - pkP7
    let e := hw7 1 pkP7 commitK
    let skForge := (6 : ZMod 7) + e * skO7
    let sigR := (6 : ZMod 7) • g7
    let hmForge := hm7 1 commitK 3 sigR
    let sigForge : ProxySig (ZMod 7) ℕ 7 := ⟨1, commitK, sigR, 6 + hmForge * skForge⟩
    let weightedPk := commitK + e • (pkO7 + pkP7)
    let del := delegate g7 hw7 skO7 1 pkP7 2
    let sig := sign g7 hm7 (deriveProxySk skP7 del) del 3 6
    let cP := hw7 sig.warrant pkP7 sig.commitK
    let cE := hw7 sig.warrant pkE7 sig.commitK
    let hmReattr := hm7 sig.warrant sig.commitK 3 sig.sigR
    let pkO' := cE⁻¹ • (cP • pkO7 + pkP7 - pkE7)
    commitK ≠ 0 ∧
      pkP7 ≠ 0 ∧
      e ≠ 0 ∧
      e ≠ 1 ∧
      hmForge ≠ 0 ∧
      hmForge ≠ 1 ∧
      skForge • g7 = proxyPubKey hw7 pkO7 pkP7 1 commitK ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sigForge = true ∧
      weightedPk = (6 : ZMod 7) • g7 + e • pkO7 + (e - 1) • pkP7 ∧
      weightedPk ≠ skForge • g7 ∧
      (Cslib.Crypto.Protocols.SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 7)) g7).verify
        weightedPk sigForge.sigR hmForge sigForge.sigS = false ∧
      cP ≠ 0 ∧
      cP ≠ 1 ∧
      cE ≠ 0 ∧
      cE ≠ 1 ∧
      hmReattr ≠ 0 ∧
      hmReattr ≠ 1 ∧
      proxyPubKey hw7 pkO7 pkP7 sig.warrant sig.commitK ≠ 0 ∧
      pkO' ≠ pkO7 ∧
      pkE7 ≠ pkP7 ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkP7 3 sig = true ∧
      verifyProxySig g7 hw7 hm7 pkO7 pkE7 3 sig = false ∧
      proxyPubKey hw7 pkO' pkE7 sig.warrant sig.commitK =
        proxyPubKey hw7 pkO7 pkP7 sig.warrant sig.commitK ∧
      verifyProxySig g7 hw7 hm7 pkO' pkE7 3 sig = true := by
  decide +kernel

end BoundaryWitnesses

section WordForkTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def zeroGuessDelForkAdv (F : PrimeOrderGroupFamily) : WordDelegationForkAdversary F :=
  fun _ input =>
    let z := F.encode input.1 0
    pure ⟨0, ⟨[], z, 0⟩, 1, ⟨[], z, 0⟩⟩

private theorem isPPTOn_zeroGuessDelForkAdv (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encDiscreteLogInput encWordDelegationForkTranscript
      (fun x => zeroGuessDelForkAdv F x.1 x.2) := by
  have hd : ComputableInPolyTime
      (fun (_, d, _) => d : ℕ × F.Desc × List Bool → F.Desc)
      F.encDiscreteLogInput F.encDesc := by polytime
  have _ := F.computableInPolyTime_encode_zero hd
  have hdet : ComputableInPolyTime
      (fun (_, d, _) =>
        let z := F.encode d 0
        (⟨0, ⟨[], z, 0⟩, 1, ⟨[], z, 0⟩⟩ : WordDelegationForkTranscript) :
        ℕ × F.Desc × List Bool → WordDelegationForkTranscript)
      F.encDiscreteLogInput encWordDelegationForkTranscript := by polytime
  exact hdet.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

private theorem zeroGuess_iff (F : PrimeOrderGroupFamily) (d : F.Desc) (sk : ZMod (F.order d)) :
    (0 : ZMod (F.order d)) ≠ 1 ∧
      F.encode d (0 - (1 : ZMod (F.order d)) • (sk • F.generator d)) = F.encode d 0 ↔
    0 = sk := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hneg : -(sk • F.generator d) = 0 := by
      simpa only [zero_sub, one_smul] using F.encode_injective d h.2
    exact (F.smul_generator_injective d (by simpa only [neg_eq_zero, zero_smul] using hneg)).symm
  · subst h
    simp

/-- Non-vacuity witness for `wordDelegationForkGame`: for every `PrimeOrderGroupFamily` `F` and
group `d : F.Desc`, the uniform strict-PPT adversary `zeroGuessDelForkAdv F` wins on the point
setup `PMF.pure d` with exact positive probability `(F.order d : ℝ≥0)⁻¹`. -/
example (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    IsPPTOn F.encDiscreteLogInput encWordDelegationForkTranscript
      (fun x => zeroGuessDelForkAdv F x.1 x.2) ∧
    Game.succProbability
      (wordDelegationForkGame F (fun _ => PMF.pure d) (zeroGuessDelForkAdv F) n) =
      (F.order d : ℝ≥0)⁻¹ := by
  refine ⟨isPPTOn_zeroGuessDelForkAdv F, ?_⟩
  have hgame :
      wordDelegationForkGame F (fun _ => PMF.pure d) (zeroGuessDelForkAdv F) n =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skO => PMF.pure (decide (0 = skO)) := by
    simp only [wordDelegationForkGame, zeroGuessDelForkAdv, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_pure]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun skO => ?_)
    refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
    simpa only [Nat.cast_zero, Nat.cast_one, zero_smul, sub_zero, true_and, and_true] using
      zeroGuess_iff F d skO
  rw [hgame, Game.succProbability, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
    ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private def zeroDelGen (F : PrimeOrderGroupFamily) :
    ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d) :=
  fun _ _ _ => pure ⟨0, ⟨[], 0, 0⟩⟩

private def zeroGuessSigForkAdv (F : PrimeOrderGroupFamily) : WordProxySigForkAdversary F :=
  fun _ inp =>
    let z := F.encode inp.desc 0
    pure ⟨0, ⟨[], z, z, 0⟩, 1, ⟨[], z, z, 0⟩⟩

private theorem isPPTOn_zeroDelGen (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pkP) => encGroupSuppliedDelegation F d <$> zeroDelGen F n d pkP) := by
  have hd : ComputableInPolyTime
      (fun (_, d, _) => d : ℕ × F.Desc × List Bool → F.Desc)
      F.encDiscreteLogInput F.encDesc := by polytime
  have _ := F.computableInPolyTime_encode_zero hd
  have hdet : ComputableInPolyTime
      (fun (_, d, _) =>
        let z := F.encode d 0
        encProd encBits (encProd encBits (encProd encBits encNat)) (z, [], z, 0) :
        ℕ × F.Desc × List Bool → List Bool)
      F.encDiscreteLogInput encBits := by polytime
  exact hdet.isPPTOn.congr fun ⟨_, _, _⟩ => by
    simp [zeroDelGen, encGroupSuppliedDelegation_apply, encGroupDelegation_apply, encProd_apply]

private theorem isPPTOn_zeroGuessSigForkAdv (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary (encWordProxySigForkInput F)) encWordProxySigForkTranscript
      (fun x => zeroGuessSigForkAdv F x.1 x.2) := by
  have hd : ComputableInPolyTime
      (fun (_, inp) => inp.desc : ℕ × WordProxySigForkInput F → F.Desc)
      (encProd encUnary (encWordProxySigForkInput F)) F.encDesc := by polytime
  have _ := F.computableInPolyTime_encode_zero hd
  have hdet : ComputableInPolyTime
      (fun (_, inp) =>
        let z := F.encode inp.desc 0
        (⟨0, ⟨[], z, z, 0⟩, 1, ⟨[], z, z, 0⟩⟩ : WordProxySigForkTranscript) :
        ℕ × WordProxySigForkInput F → WordProxySigForkTranscript)
      (encProd encUnary (encWordProxySigForkInput F)) encWordProxySigForkTranscript := by polytime
  exact hdet.isPPTOn.congr fun ⟨_, _⟩ => rfl

/-- Non-vacuity witness for `wordProxySigForkGame`: for every `PrimeOrderGroupFamily` `F`,
delegation hash `Hw`, and group `d : F.Desc`, the uniform strict-PPT pair `(zeroDelGen F,
zeroGuessSigForkAdv F)` wins on `PMF.pure d` with exact positive probability
`(F.order d : ℝ≥0)⁻¹`. -/
example (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (n : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pkP) => encGroupSuppliedDelegation F d <$> zeroDelGen F n d pkP) ∧
    IsPPTOn (encProd encUnary (encWordProxySigForkInput F)) encWordProxySigForkTranscript
      (fun x => zeroGuessSigForkAdv F x.1 x.2) ∧
    Game.succProbability
      (wordProxySigForkGame F Hw (fun _ => PMF.pure d)
        (zeroDelGen F) (zeroGuessSigForkAdv F) n) =
      (F.order d : ℝ≥0)⁻¹ := by
  refine ⟨isPPTOn_zeroDelGen F, isPPTOn_zeroGuessSigForkAdv F, ?_⟩
  have hdel (pkP : F.Carrier d) :
      verifyDelegation (F.generator d) (Hw d) 0 pkP ⟨[], 0, 0⟩ = true := by
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod (F.order d)))
      (F.generator d)).Accepts 0 0 (Hw d [] pkP 0) 0
    rw [SigmaProtocol.schnorr_accepts_iff]
    simp
  have hpkProxy (pkP : F.Carrier d) : proxyPubKey (Hw d) 0 pkP [] 0 = pkP := by
    simp [proxyPubKey]
  have hgame :
      wordProxySigForkGame F Hw (fun _ => PMF.pure d)
          (zeroDelGen F) (zeroGuessSigForkAdv F) n =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skP => PMF.pure (decide (0 = skP)) := by
    simp only [wordProxySigForkGame, zeroDelGen, zeroGuessSigForkAdv, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_pure]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun skP => ?_)
    refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
    simpa only [hdel, hpkProxy, Nat.cast_zero, Nat.cast_one, zero_smul, sub_zero, true_and,
      and_true] using zeroGuess_iff F d skP
  rw [hgame, Game.succProbability, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
    ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end WordForkTests

end CslibFrontierTests.Crypto.ProxySignature
