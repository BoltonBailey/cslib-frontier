/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.ForkPass
import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational ROM security of designated-verifier signatures under discrete log

This module proves that the native word-level Fiat–Shamir Schnorr OR-proof designated-verifier
signature scheme (`dvsNativeROMScheme`) is EUF-CMA secure in the random-oracle model under
`PrimeOrderGroupFamily.DiscreteLog` alone, with zero new hardness assumptions:

```
theorem DiscreteLog.eufCma_dvsNativeROMScheme
    (hDL : F.DiscreteLog fun n => PMF.pure (description n)) … :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n))
```

## Reduction architecture

1. **Statistical key/signing transport (`closeTo_eufCmaGame_dvsNative_ideal`)**: moves the
   adaptive word EUF-CMA game from `dvsNativeROMScheme` (`dvsNativeKeyGen` and `dvsSampledRand`)
   to ideal `dvsIdealKeyGen` and uniform `Rand q` within `(3 * Qs + 2) / 2 ^ n`, then identifies
   that game with `dvsWordROMScheme` via `eufCmaGame_dvsEncoded_eq_wordROMScheme`.
2. **Generic Fiat–Shamir forking bound (`succProbability_eufCmaGame_dvsWordROMScheme_sampled_le`)**:
   delegates adaptive RO programming, witness-indistinguishable transcript simulation, and the
   Bellare–Neven forking lemma directly to `succProbability_eufCmaGame_le_fork_of_closeTo`
   using `dvsWordSigma_specialHVZK`, `dvsWordSigma_commit_map_fst_le`, and
   `closeTo_simulateConversation_dvsSampledSimulate`, moving the `3 * (Qs + Qro) / 2 ^ n` sampled
   transcript error outside the square root without restricting challenge width to `2 ^ w ≤ q`.
3. **Random-branch discrete-log reduction (`dvsForkingAdversary`)**: given a discrete-log
   challenge `(d, pkU)`, flips a uniform branch bit `side`, samples `otherSk ← F.sampleExp n d`,
   places `pkU` in `pkS` (`side = false`) or `pkV` (`side = true`), runs `dvsForkPass` twice on
   `2 * B` strict-PPT simulated transcripts (`dvsSimulatedTranscript`) and spliced answer banks,
   and extracts from the branch carrying `pkU` via `dvsForkOutput`. By
   `ofBits_dvsForkOutput_extract` and `ForkingReduction.exists_of_mem_support_fork`, any valid fork
   with distinct challenges modulo `F.order d` extracts a discrete logarithm for either `pkS` or
   `pkV`, so the fair coin succeeds with probability at least half the fork probability minus
   `1 / q + 1 / 2 ^ w` (with only `1 / 2 ^ n` key-sampling error inside
   `2 * (Pr[DL] + 1 / 2 ^ n)`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dvsForkOutput`, `dvsForkingAdversary`: native branch-random
  two-pass forking discrete-logarithm adversary.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsSignOrROOracle`: combined adaptive signing and
  random-oracle handler.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsForkingAdversary`: uniform strict-PPT
  certificate for the reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_eufCmaGame_dvsNative_ideal`: statistical key and
  signing-randomness transport for `dvsNativeROMScheme`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_eufCmaGame_dvsWordROMScheme_sampled_le`:
  finite-query Fiat–Shamir forking bound targeting `dvsSampledSimulate`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ofBits_dvsForkOutput_extract`: two-branch discrete-logarithm
  extraction correctness for `dvsForkOutput`.
* `Cslib.Crypto.PrimeOrderGroupFamily.eufCma_dvsNative_pointwise_le`: concrete discrete-logarithm
  advantage bound for `dvsForkingAdversary` against `dvsNativeROMScheme`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_dvsNativeROMScheme`: ROM EUF-CMA
  security of `dvsNativeROMScheme` under `F.DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_dvsROMSign_simSign_le`: adaptive interactive
  non-transferability bound against arbitrary signing/oracle distinguishers.

## Scope

This module is an unregistered step extending `Cslib.Crypto.Protocols.DesignatedVerifierSig` to a
word-level ROM scheme (`dvsNativeROMScheme`) with discrete-log EUF-CMA security and adaptive
interactive non-transferability. Because `dvsROMVerify` is publicly verifiable (taking only
`pkWord`, not `skV`), `dvsROMSimSign` and `advantage_dvsROMSign_simSign_le` establish statistical
non-transferability (source-hiding) even when `skV` is exposed, rather than Strong DVS (SDVS)
private verification, which is out of scope.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2.2 (Theorem 19.7, Lemma 19.8) and 19.6.1.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols*][CramerDamgardSchoenmakers1994].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature Protocols.SigmaProtocol
  Protocols.DesignatedVerifierSig Interactive
open scoped ENNReal NNReal

/-! ### 1. Strict-PPT simulated transcript sampler -/

variable (F : PrimeOrderGroupFamily)

/-- Finishes a simulated DVS transcript word record from sampled `cBits, c₁, s₁, s₂`. -/
private noncomputable def dvsSimulatedTranscriptFinish (F : PrimeOrderGroupFamily)
    (d : F.Desc) (pkSWord pkVWord cBits : List Bool) (c1 s1 s2 : ℕ) : DVSWordTranscript :=
  let c1' := (c1 % F.order d).bits
  let s1' := (s1 % F.order d).bits
  let s2' := (s2 % F.order d).bits
  let c2' := (subModNat (F.order d) (ofBits cBits) (c1 % F.order d)).bits
  let r1 := F.schnorrRecoverCommitBits (d, pkSWord, c1', s1')
  let r2 := F.schnorrRecoverCommitBits (d, pkVWord, c2', s2')
  ⟨r1, r2, cBits, encDVSSigWord ⟨c1', s1', c2', s2'⟩⟩

@[local fun_prop]
private theorem computableInPolyTime_dvsSimulatedTranscriptFinish (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ =>
        dvsSimulatedTranscriptFinish F x.1 x.2.1 x.2.2.1 x.2.2.2.1
          x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
        (encProd encNat (encProd encNat encNat))))))
      encDVSWordTranscript := by
  have : ComputableInPolyTime Nat.bits encNat encBits := ComputableInPolyTime.of_eq fun _ => rfl
  unfold dvsSimulatedTranscriptFinish
  realize_ppt

/-- Native strict-PPT DVS transcript simulator: samples `c` (`w` fair bits) and `c₁, s₁, s₂` via
`F.sampleExp n d`, without any secret key. -/
private noncomputable def dvsSimulatedTranscript (n : ℕ) (d : F.Desc) (pkSWord pkVWord : List Bool)
    (w : ℕ) : ProbComp DVSWordTranscript := do
  let cBits ← BitString.sampleList w
  let c1 ← F.sampleExp n d
  let s1 ← F.sampleExp n d
  let s2 ← F.sampleExp n d
  return dvsSimulatedTranscriptFinish F d pkSWord pkVWord cBits c1 s1 s2

/-- `dvsSimulatedTranscript` runs in strict probabilistic polynomial time. -/
@[local fun_prop]
private theorem isPPTOn_dvsSimulatedTranscript (F : PrimeOrderGroupFamily) :
    IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encUnary))))
      encDVSWordTranscript
      (fun x => dvsSimulatedTranscript F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold dvsSimulatedTranscript
  ppt

private theorem eval_replicate_dvsSimulatedTranscript (n : ℕ) (d : F.Desc)
    (y : F.Carrier d × F.Carrier d) (w count : ℕ) :
    ProbComp.eval (OracleComp.replicate count
        (dvsSimulatedTranscript F n d (F.encode d y.1) (F.encode d y.2) w)) =
      (PMF.iid (simulateConversation (F.dvsSampledSimulate n d w) y) count).map
        fun trs => (List.ofFn trs).map dvsTranscriptToWord := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hbits (x : ℕ) : (x % F.order d).bits = F.encScalar d (x : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, ZMod.val_natCast]
  have h1 : (dvsSimulatedTranscript F n d (F.encode d y.1) (F.encode d y.2) w).eval =
      (simulateConversation (F.dvsSampledSimulate n d w) y).map dvsTranscriptToWord := by
    have hc2 (c : BitString w) (c1 : ℕ) :
        (subModNat (F.order d) (ofBits (List.ofFn c)) (c1 % F.order d)).bits =
          F.encScalar d ((ofBits (List.ofFn c) : ZMod (F.order d)) - (c1 : ZMod (F.order d))) := by
      rw [← ZMod.val_natCast (F.order d) c1, subModNat_natCast]
      simp [encScalar]
    simp only [dvsSimulatedTranscript, dvsSimulatedTranscriptFinish, simulateConversation,
      dvsSampledSimulate, dvsSimulateWords, dvsSampledRand, dvsTranscriptToWord,
      BitString.eval_sampleList, BitString.uniformList, hbits, hc2, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm, Function.comp_def]
  rw [ProbComp.eval_replicate_iid, h1, PMF.iid_map, PMF.map_comp]
  simp only [Function.comp_def, List.map_ofFn]

/-! ### 2. Statistical transport and Fiat–Shamir forking bound -/

/-- Moves `eufCmaGame` from `dvsNativeROMScheme` (`dvsNativeKeyGen` and `dvsSampledRand`) to ideal
`dvsIdealKeyGen` and uniform `Rand (F.order d)` within `(3 * Qs + 2) / 2 ^ n`. -/
theorem closeTo_eufCmaGame_dvsNative_ideal (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n w Qs : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString w))
    (hc : ∀ pk coins, OracleComp.IsCostBounded signingCost (A.forge pk coins) Qs) :
    CloseTo
      (eufCmaGame (F.dvsNativeROMScheme n d w) A)
      (eufCmaGame (F.dvsEncodedROMScheme d w (F.dvsIdealKeyGen d) (PMF.uniformOfFintype _)) A)
      ↑((3 * Qs + 2) / 2 ^ n : ℝ≥0) := by
  have hEq : (↑((3 * Qs + 2) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ↑(2 / 2 ^ n : ℝ≥0) + ↑Qs * ↑(3 / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    ring
  rw [hEq]
  unfold eufCmaGame dvsNativeROMScheme
  dsimp only [Bind.bind, Pure.pure]
  refine (F.closeTo_dvsNativeKeyGen n d).symm.bind fun keys _ =>
    CloseTo.bind_right _ fun coins _ => CloseTo.bind_left ?_ _
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine (hc keys.1 coins).closeTo_runWith (fun q _ => ?_) ([], [])
  cases q with
  | inl msg =>
    simpa only [signingCost, Nat.cast_one, one_mul, handler, dvsEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, OracleComp.runWith_eq_run_interpret]
      using (F.closeTo_dvsSampledRand n d).symm.bind_left _
  | inr pt => simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using CloseTo.refl _

/-- Finite-query Fiat–Shamir forking bound for `dvsWordROMScheme` targeting `dvsSampledSimulate`:
given any finite upper bound `succ` (`hsucc : succ ≠ ⊤`) on the `Forking.fork` success probability
(`hfork`), bounds the EUF-CMA success probability with the `3 * (Qs + Qro) / 2 ^ n` transcript
sampling error outside the square root and no `2 ^ w ≤ F.order d` restriction on the challenge
width. -/
theorem succProbability_eufCmaGame_dvsWordROMScheme_sampled_le (n : ℕ) (d : F.Desc) (w : ℕ)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool) (DVSCommitWord × List Bool)
      (List Bool) (BitString w))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) {succ : ℝ≥0∞} (hsucc : succ ≠ ⊤)
    (hfork : (Forking.fork
      ((F.dvsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (F.dvsSampledSimulate n d w) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString w)) (Qro + 1)
        (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d w) A))).map
      Option.isSome true ≤ succ) :
    (Game.succProbability (eufCmaGame (F.dvsWordROMScheme d w) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + 3 * (Qs + Qro) / 2 ^ n + (Qro + 1) / 2 ^ w +
        √((Qro + 1) * succ.toReal) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  simpa only [dvsWordROMScheme, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_natCast, ← div_eq_mul_inv, mul_div_assoc', mul_comm _ (3 : ℝ)]
    using succProbability_eufCmaGame_le_fork_of_closeTo (P := F.dvsWordSigma d w)
      (δ := (F.order d : ℝ≥0)⁻¹) (δsim := (3 / 2 ^ n : ℝ≥0)) dvsHashPoint
      (fun key hkey => by
        dsimp only [dvsIdealWitnessKeyGen] at hkey
        supp_cases hkey
        rfl)
      (F.dvsWordSigma_specialHVZK d w)
      (fun key _ => F.closeTo_simulateConversation_dvsSampledSimulate n d w key.2)
      (fun key _ t => by
        rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
        exact F.dvsWordSigma_commit_map_fst_le d w key.1 key.2 t)
      A hA hsucc hfork

/-! ### 3. Discrete-log forking reduction and EUF-CMA security -/

/-- Deterministic extraction function applied by `dvsForkingAdversary` after two `dvsForkPass` runs.
Selects `(c₁, s₁)` when `side = false` (challenge placed in `pkS`) and `(c₂, s₂)` when
`side = true` (challenge placed in `pkV`). -/
@[expose] def dvsForkOutput (F : PrimeOrderGroupFamily) (d : F.Desc) (side : Bool)
    (res₁ res₂ : ℕ × List Bool × List Bool) : List Bool :=
  let (_, _, sigWord₁) := res₁
  let (_, _, sigWord₂) := res₂
  let s₁ := dvsSigWordDecoder.decode sigWord₁
  let s₂ := dvsSigWordDecoder.decode sigWord₂
  if side then
    Nat.bits (extractNat (F.order d)
      (ofBits s₁.c2Word) (ofBits s₁.s2Word) (ofBits s₂.c2Word) (ofBits s₂.s2Word))
  else
    Nat.bits (extractNat (F.order d)
      (ofBits s₁.c1Word) (ofBits s₁.s1Word) (ofBits s₂.c1Word) (ofBits s₂.s1Word))

@[local fun_prop]
private theorem computableInPolyTime_dvsForkOutput (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.Desc × Bool × (ℕ × List Bool × List Bool) × (ℕ × List Bool × List Bool) =>
        F.dvsForkOutput x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd F.encDesc (encProd encBool (encProd
        (encProd encUnary (encProd encBits encBits))
        (encProd encUnary (encProd encBits encBits)))))
      encBits := by
  unfold dvsForkOutput
  realize_ppt

/-- Probabilistic polynomial-time discrete-logarithm reduction from a saved-coin ROM DVS forger
machine. Flips an internal branch bit `side` to embed the challenge key `pkU` randomly into `pkS`
or `pkV`, replays two spliced runs via `dvsForkPass` on `2 * B` simulated transcripts, and extracts
via `dvsForkOutput`. -/
noncomputable def dvsForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let d := input.1
  let pkU := input.2
  let w := width n
  let budget := savedCoinBudget c e keyC keyD n
  let sideBit ← BitString.sampleList 1
  let side := sideBit.headD false
  let otherSk ← F.sampleExp n d
  let otherPk := F.schnorrCommitBits (d, (otherSk % F.order d).bits)
  let pkS := if side then otherPk else pkU
  let pkV := if side then pkU else otherPk
  let pkWord := encDVSPublicKey ⟨pkS, pkV⟩
  let coins ← BitString.sampleList budget
  let trs ← OracleComp.replicate (budget + budget) (dvsSimulatedTranscript F n d pkS pkV w)
  let ans₁ ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let ans₂ ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let banks₁ : DVSForkBanks := ⟨pkS, pkV, trs, ans₁⟩
  let res₁ ← F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins, banks₁⟩
  let split := res₁.1 - 1
  let ansSpliced := List.take split ans₁ ++ List.drop split ans₂
  let banks₂ : DVSForkBanks := ⟨pkS, pkV, trs, ansSpliced⟩
  let res₂ ← F.dvsForkPass machine c e keyC keyD d ⟨n, pkWord, coins, banks₂⟩
  return F.dvsForkOutput d side res₁ res₂

/-- Uniform strict-PPT certificate for `dvsForkingAdversary`. -/
theorem isPPTOn_dvsForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hw : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dvsForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have hPass := F.isPPTOn_dvsForkPass machine c e keyC keyD
  have hSim := isPPTOn_dvsSimulatedTranscript F
  have hBud := computableInPolyTime_savedCoinBudget c e keyC keyD
  have hOut := computableInPolyTime_dvsForkOutput F
  unfold dvsForkingAdversary
  realize_ppt

/-- Any accepting fork of `dvsWordSigma` with identical commitments and distinct challenges modulo
`F.order d` lets `dvsForkOutput` extract either the signer key `skS` (`side = false`) or the
designated-verifier key `skV` (`side = true`). -/
theorem ofBits_dvsForkOutput_extract (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) {t : DVSCommitWord} {c₁ c₂ : BitString w}
    {sig₁ sig₂ : List Bool} {i₁ i₂ : ℕ} {ch₁ ch₂ : List Bool}
    (hacc₁ : (F.dvsWordSigma d w).verify (skS • F.generator d, skV • F.generator d) t c₁ sig₁ =
      true)
    (hacc₂ : (F.dvsWordSigma d w).verify (skS • F.generator d, skV • F.generator d) t c₂ sig₂ =
      true)
    (hne : (ofBits (List.ofFn c₁) : ZMod (F.order d)) ≠
      (ofBits (List.ofFn c₂) : ZMod (F.order d))) :
    (ofBits (F.dvsForkOutput d false (i₁, ch₁, sig₁) (i₂, ch₂, sig₂)) : ZMod (F.order d)) = skS ∨
    (ofBits (F.dvsForkOutput d true (i₁, ch₁, sig₁) (i₂, ch₂, sig₂)) : ZMod (F.order d)) = skV := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  let g := F.generator d
  let s₁ := dvsSigWordDecoder.decode sig₁
  let s₂ := dvsSigWordDecoder.decode sig₂
  let dsig₁ := dvsSigOfWords (F.order d) s₁
  let dsig₂ := dvsSigOfWords (F.order d) s₂
  simp only [dvsWordSigma, dvsCommitWords_encode, Bool.and_eq_true, beq_iff_eq] at hacc₁ hacc₂
  have hcom : commitOfSig g (skS • g) (skV • g) dsig₁ =
      commitOfSig g (skS • g) (skV • g) dsig₂ := by
    ext
    · exact F.encode_injective d (by
        simpa [g, dsig₁, dsig₂] using hacc₁.1.1.2.trans hacc₂.1.1.2.symm)
    · exact F.encode_injective d (by
        simpa [g, dsig₁, dsig₂] using hacc₁.1.2.trans hacc₂.1.2.symm)
  have hv₁ := hacc₁.2
  have hv₂ := hacc₂.2
  rw [F.dvsVerifyBits_eq_verify (pkS := skS • g) (pkV := skV • g) (msg := [])] at hv₁ hv₂
  have hcsum : dsig₁.c₁ + dsig₁.c₂ ≠ dsig₂.c₁ + dsig₂.c₂ := by
    rwa [of_decide_eq_true hv₁, of_decide_eq_true hv₂]
  have hextr {c₁' v₁' c₂' v₂' : List Bool} {sk : ZMod (F.order d)}
      (hc : (ofBits c₁' : ZMod (F.order d)) ≠ ofBits c₂')
      (hext : ((ofBits v₁' : ZMod (F.order d)) - ofBits v₂') *
        ((ofBits c₁' : ZMod (F.order d)) - ofBits c₂')⁻¹ = sk) :
      (ofBits (Nat.bits (extractNat (F.order d)
        (ofBits c₁') (ofBits v₁') (ofBits c₂') (ofBits v₂'))) : ZMod (F.order d)) = sk := by
    rw [ofBits_bits, extractNat_cast hc, mul_comm]
    exact hext
  simp only [dvsForkOutput, Bool.false_eq_true, ↓reduceIte]
  rcases extract_eq_sk_of_fork (F.generator_ne_zero d) hcom hcsum with ⟨hc, hext⟩ | ⟨hc, hext⟩
  · exact Or.inl (hextr hc hext)
  · exact Or.inr (hextr hc hext)

/-- A uniform `w`-bit challenge hits any fixed residue `r : ZMod q` with probability at most
`1 / q + 1 / 2 ^ w`. -/
theorem bad_dvsChallenge_le (q w : ℕ) [NeZero q] (r : ZMod q) :
    (PMF.map (fun c' => decide (r = (ofBits (List.ofFn c') : ZMod q)))
      (PMF.uniformOfFintype (BitString w))) true ≤ (1 / q + 1 / 2 ^ w : ℝ≥0∞) := by
  have : NeZero (2 ^ w) := ⟨pow_ne_zero w two_ne_zero⟩
  have heq : (PMF.map (fun c' => decide (r = (ofBits (List.ofFn c') : ZMod q)))
      (PMF.uniformOfFintype (BitString w))) true =
      ((PMF.uniformOfFintype (Fin (2 ^ w))).map fun x => (x.val : ZMod q)) r := by
    trans ((PMF.uniformOfFintype (BitString w)).map fun c' => (ofBits (List.ofFn c') : ZMod q)) r
    · simp only [PMF.map_apply, eq_comm (a := true), decide_eq_true_eq]
      exact tsum_congr fun a => by split_ifs <;> rfl
    · congr 1
      relabel_uniform (BitString.equivFin w) with c'
      simp [ofBits_ofFn]
  rw [heq]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have h2w0 : (2 ^ w : ℝ≥0∞) ≠ 0 := pow_ne_zero w two_ne_zero
  ennreal_to_real
  rw [Probability.PMF.toReal_map_natCast_apply (2 ^ w) q r]
  have hdiv : ((2 ^ w / q : ℕ) : ℝ) ≤ (2 ^ w : ℝ) / q := by
    simpa using (Nat.cast_div_le : ((2 ^ w / q : ℕ) : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) / q)
  have hite : (if r.val < 2 ^ w % q then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  calc ((2 ^ w / q + if r.val < 2 ^ w % q then 1 else 0 : ℕ) : ℝ) / (2 ^ w : ℕ)
      ≤ ((2 ^ w : ℝ) / q + 1) / (2 ^ w : ℝ) := by
        push_cast
        gcongr
    _ = 1 / (q : ℝ) + 1 / (2 ^ w : ℝ) := by field_simp

private noncomputable def dvsBranchGame (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) : PMF Bool :=
  let B := savedCoinBudget c e keyC keyD n
  let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
  let alg := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString w)) (B + 1)
    (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d w) (F.dvsDecodedForger d forger))
  (PMF.uniformOfFintype Bool).bind fun side =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
        (FiatShamir.coins (F.dvsSampledSimulate n d w) (F.dvsDecodedForger d forger) (B + B)
            (skS • F.generator d, skV • F.generator d)).bind fun s =>
          (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun h₁ =>
            (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun h₂ =>
              let r₁ := alg s h₁
              let r₂ := alg s (Forking.splice (r₁.1.getD ⟨0, Nat.succ_pos _⟩) h₁ h₂)
              PMF.pure (decide ((ofBits (F.dvsForkOutput d side (forkRunWords r₁)
                (forkRunWords r₂)) : ZMod (F.order d)) = if side then skV else skS))

private theorem closeTo_dvsForkingAdversary_branch (F : PrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ) (n : ℕ) :
    CloseTo (F.discreteLogGame (fun _ => PMF.pure d)
        (F.dvsForkingAdversary machine c e keyC keyD width) n)
      (F.dvsBranchGame d (width n) machine c e keyC keyD n)
      ↑(1 / 2 ^ n : ℝ≥0) := by
  let B := savedCoinBudget c e keyC keyD n
  let w := width n
  let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
  let alg := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString w)) (B + 1)
    (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d w) (F.dvsDecodedForger d forger))
  unfold discreteLogGame dvsForkingAdversary dvsBranchGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, pmf_norm]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (BitString.sampleList 1).eval,
    BitString.eval_sampleList, BitString.uniformList_succ 0, BitString.uniformList_zero,
    PMF.bind_bind]
  simp only [PMF.bind_map, PMF.pure_bind, Function.comp_def, List.headD_cons]
  refine CloseTo.bind_right _ fun side _ => ?_
  let rhsF (y : F.Carrier d × F.Carrier d) (target : ZMod (F.order d)) : PMF Bool :=
    (FiatShamir.coins (F.dvsSampledSimulate n d w) (F.dvsDecodedForger d forger) (B + B) y).bind
      fun s => (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun h₁ =>
      (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun h₂ =>
      let r₁ := alg s h₁
      let r₂ := alg s (Forking.splice (r₁.1.getD ⟨0, Nat.succ_pos _⟩) h₁ h₂)
      PMF.pure (decide ((ofBits (F.dvsForkOutput d side (forkRunWords r₁)
        (forkRunWords r₂)) : ZMod (F.order d)) = target))
  have hSwap :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
          rhsF (skS • F.generator d, skV • F.generator d) (if side then skV else skS)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skU =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun otherSk =>
          rhsF (if side then (otherSk • F.generator d, skU • F.generator d)
            else (skU • F.generator d, otherSk • F.generator d)) skU := by
    cases side
    · rfl
    · exact PMF.bind_comm _ _ _
  change CloseTo _ ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skV =>
      rhsF (skS • F.generator d, skV • F.generator d) (if side then skV else skS)) _
  rw [hSwap]
  peel_binds skU
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hBind (f : ZMod (F.order d) → PMF Bool) :
      CloseTo ((F.sampleExp n d).eval.bind fun k => f k)
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind f) ↑(1 / 2 ^ n : ℝ≥0) := by
    simpa only [PMF.bind_map, Function.comp_def] using
      (F.closeTo_uniform_sampleExp n d).symm.bind_left f
  convert hBind _ using 1
  peel_binds otherSk
  have hpk (k : ℕ) : F.schnorrCommitBits (d, (k % F.order d).bits) =
      F.encode d ((k : ZMod (F.order d)) • F.generator d) := by
    rw [← F.schnorrCommitBits_encScalar]
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply, ZMod.val_natCast]
  simp only [hpk]
  let y : F.Carrier d × F.Carrier d :=
    if side then ((otherSk : ZMod (F.order d)) • F.generator d, skU • F.generator d)
    else (skU • F.generator d, (otherSk : ZMod (F.order d)) • F.generator d)
  have hy1 : (if side then F.encode d ((otherSk : ZMod (F.order d)) • F.generator d)
      else F.encode d (skU • F.generator d)) = F.encode d y.1 := by
    cases side <;> rfl
  have hy2 : (if side then F.encode d (skU • F.generator d)
      else F.encode d ((otherSk : ZMod (F.order d)) • F.generator d)) = F.encode d y.2 := by
    cases side <;> rfl
  rw [hy1, hy2]
  dsimp only [rhsF]
  rw [show (if side then ((otherSk : ZMod (F.order d)) • F.generator d, skU • F.generator d)
      else (skU • F.generator d, (otherSk : ZMod (F.order d)) • F.generator d)) = y from rfl]
  simp only [BitString.eval_sampleList, eval_replicate_dvsSimulatedTranscript,
    ProbComp.eval_replicate_sampleList, FiatShamir.coins, dvsDecodedForger,
    pmf_norm, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ =>
    PMF.bind_congr_on_support _ _ _ fun trs htrs =>
    PMF.bind_congr_on_support _ _ _ fun h₁ _ => PMF.bind_congr_on_support _ _ _ fun h₂ _ => ?_
  have hpkT : ∀ t ch sig, (t, ch, sig) ∈ List.ofFn trs →
      t.pkSWord = F.encode d y.1 ∧ t.pkVWord = F.encode d y.2 := fun t ch sig htr => by
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 htr
    have hi' := hi ▸ ((PMF.mem_support_iid_iff _ _).1 htrs) i
    supp_cases hi' [simulateConversation, dvsSampledSimulate, dvsSimulateWords]
    exact ⟨rfl, rfl⟩
  rw [F.eval_dvsForkPass machine c e keyC keyD n d y coins (List.ofFn trs) hpkT (by simp) h₁
      (Classical.arbitrary (BitString w)),
    PMF.pure_bind, take_append_drop_forkRunWords,
    F.eval_dvsForkPass machine c e keyC keyD n d y coins (List.ofFn trs) hpkT (by simp) _
      (Classical.arbitrary (BitString w)),
    PMF.pure_bind]
  rfl

private theorem fork_isSome_le_dvsBranchGame (F : PrimeOrderGroupFamily) (d : F.Desc) (w : ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    let B := savedCoinBudget c e keyC keyD n
    let forger := savedCoinForger machine (encBitString w) c e keyC keyD n
    (PMF.map Option.isSome (Forking.fork
        ((F.dvsIdealWitnessKeyGen d).bind fun key =>
          FiatShamir.coins (F.dvsSampledSimulate n d w) (F.dvsDecodedForger d forger) (B + B) key.2)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString w)) (B + 1)
          (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d w)
            (F.dvsDecodedForger d forger))))) true ≤
      2 * (F.dvsBranchGame d w machine c e keyC keyD n true) +
        (1 / F.order d + 1 / 2 ^ w : ℝ≥0∞) := by
  intro B forger
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let first := (F.dvsIdealWitnessKeyGen d).bind fun key =>
    FiatShamir.coins (F.dvsSampledSimulate n d w) (F.dvsDecodedForger d forger) (B + B) key.2
  let alg := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString w)) (B + 1)
    (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d w) (F.dvsDecodedForger d forger))
  let Res := (Option ℕ × ForkingReduction.Outcome (List Bool) DVSCommitWord (BitString w)
    (List Bool)) × List (List Bool)
  let bad : Option (Fin (B + 1) × Res × Res) → Bool := fun r => r.any fun (_, a, b) =>
    decide ((ofBits (List.ofFn a.1.2.challenge) : ZMod (F.order d)) =
      (ofBits (List.ofFn b.1.2.challenge) : ZMod (F.order d)))
  have hsplit : ((Forking.fork first alg).map Option.isSome) true ≤
      ((Forking.fork first alg).map fun r => r.isSome && !bad r) true +
        ((Forking.fork first alg).map bad) true := by
    simp only [PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun r => ?_
    cases r.isSome <;> cases bad r <;> simp
  have hBad : ((Forking.fork first alg).map bad) true ≤ (1 / F.order d + 1 / 2 ^ w : ℝ≥0∞) := by
    refine (Forking.bad_reply_le first alg (fun r => r.1.2.challenge) (fun s h j hj => ?_)
      (fun c c' => decide ((ofBits (List.ofFn c) : ZMod (F.order d)) =
        (ofBits (List.ofFn c') : ZMod (F.order d))))).trans
      (Finset.sup_le fun c _ => bad_dvsChallenge_le (F.order d) w (ofBits (List.ofFn c)))
    dsimp only [alg, OracleComp.forkingAlgorithm] at hj ⊢
    rcases hrun : OracleComp.runWithAnswers (Classical.arbitrary (BitString w))
        (FiatShamir.forkingProgram dvsHashPoint (F.dvsWordSigma d w)
          (F.dvsDecodedForger d forger) s) (List.ofFn h) with ⟨⟨pos, out⟩, qs⟩
    rw [hrun] at hj
    have hc := ((ForkingReduction.runWithAnswers_program _ (FiatShamir.signer dvsHashPoint)
      (FiatShamir.check dvsHashPoint (F.dvsWordSigma d w) s.1)
      (FiatShamir.rejectsProgrammed dvsHashPoint (F.dvsWordSigma d w) s.1) _ _ _ hrun).2
      j.val (OracleComp.validIndex_eq_some hj).1).2.1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left j.isLt,
      Option.getD_some] using hc.symm
  have hGood : ((Forking.fork first alg).map fun r => r.isSome && !bad r) true ≤
      2 * (F.dvsBranchGame d w machine c e keyC keyD n true) := by
    have htwo (P : Bool → PMF Bool) :
        2 * ((PMF.uniformOfFintype Bool).bind P) true = P false true + P true true := by
      simp [PMF.bind_apply, Fintype.card_bool, mul_add, ← mul_assoc,
        ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num), add_comm]
    unfold dvsBranchGame
    rw [htwo]
    simp only [first, dvsIdealWitnessKeyGen, Forking.fork, PMF.map, Function.comp_def,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      Bool.false_eq_true, ↓reduceIte]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun skS _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun skV _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun s hs =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun h₁ _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun h₂ _ => ?_
    dsimp only [Forking.onTapes]
    rcases hA₁ : alg s h₁ with ⟨_ | j₀, ⟨⟨pos₁, out₁⟩, qs₁⟩⟩
    · simp only [Option.isSome_none, Bool.false_and, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
    · simp only []
      rcases hA₂ : alg s (Forking.splice j₀ h₁ h₂) with ⟨idx₂, ⟨⟨pos₂, out₂⟩, qs₂⟩⟩
      by_cases hcond : idx₂ = some j₀ ∧ h₁ j₀ ≠ h₂ j₀
      · by_cases hbad : bad (some (j₀, ((pos₁, out₁), qs₁), ((pos₂, out₂), qs₂)))
        · simp only [ite_eq_left hcond, Option.isSome_some, hbad, Bool.not_true, Bool.and_false,
            PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
        · have hfork : some (j₀, ((pos₁, out₁), qs₁), ((pos₂, out₂), qs₂)) ∈
              (Forking.fork (PMF.pure s) alg).support := by
            simp only [Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
              PMF.mem_support_uniformOfFintype]
            refine ⟨s, rfl, h₁, trivial, h₂, trivial, ?_⟩
            simp only [Forking.onTapes, hA₁, hA₂, ite_eq_left hcond]
          obtain ⟨s', hs', hpt, -, hacc₁, hacc₂⟩ := ForkingReduction.exists_of_mem_support_fork
            (first := PMF.pure s) (FiatShamir.signer dvsHashPoint)
            (fun x => FiatShamir.check dvsHashPoint (F.dvsWordSigma d w) x.1)
            (fun x => FiatShamir.rejectsProgrammed dvsHashPoint (F.dvsWordSigma d w) x.1)
            (fun x => (F.dvsDecodedForger d forger).forge x.1 x.2.1) (fun x => x.2.2) hfork
          rw [PMF.mem_support_pure_iff] at hs'
          subst s'
          dsimp only [FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hs
          supp_cases hs
          rw [← (Prod.mk.inj (dvsHashPoint.injective hpt)).2] at hacc₂
          have hdisj := F.ofBits_dvsForkOutput_extract d w skS skV
            (i₁ := forkIndexCode (some j₀)) (i₂ := forkIndexCode (some j₀))
            (ch₁ := List.ofFn out₁.challenge) (ch₂ := List.ofFn out₂.challenge)
            hacc₁ hacc₂ (by simpa [bad] using hbad)
          simp only [ite_eq_left hcond, Option.isSome_some, Bool.eq_false_iff.mpr hbad,
            Bool.not_false, Bool.and_true, PMF.pure_apply, ↓reduceIte]
          dsimp only [B, forger, alg] at hA₁ hA₂
          rw [hA₁, Option.getD_some, hA₂, hcond.1]
          simp only [forkRunWords]
          rcases hdisj with h | h
          · simp [h]
          · simp [h]
      · simp only [ite_eq_right hcond, Option.isSome_none, Bool.false_and, PMF.pure_apply,
          Bool.true_eq_false, ↓reduceIte, zero_le]
  exact hsplit.trans (add_le_add hGood hBad)

private theorem negligible_inv_order_of_discreteLog (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (hDL : F.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => (1 / F.order (description n) : ℝ≥0) := by
  refine negligible_of_le (hDL F.dlogZeroGuesser F.isPPTOn_dlogZeroGuesser) fun n => ?_
  simpa [one_div] using F.inv_le_succProbability_discreteLogGame_zeroGuesser
    (fun k => PMF.pure (description k)) (n := n) (M := F.order (description n))
    fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; rfl

/-- Polynomial public-key length bound for `dvsNativeKeyGen` under a polynomial-length
`description` schedule. -/
theorem exists_dvsNativeKeyGen_length_bound (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc)
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length) :
    ∃ keyC keyD, ∀ n, ∀ keys ∈ (F.dvsNativeKeyGen n (description n)).eval.support,
      keys.1.length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_dvsNativeKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]; fun_prop)
  exact ⟨keyC, keyD, fun n keys hkeys =>
    (length_le_encProd_left encBits encBits keys).trans
      ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))⟩

/-- Concrete discrete-logarithm advantage bound for `dvsForkingAdversary` against
`dvsNativeROMScheme` for an arbitrary saved-coin ROM DVS forger machine. -/
theorem eufCma_dvsNative_pointwise_le (F : PrimeOrderGroupFamily)
    (description : ℕ → F.Desc) {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (n : ℕ) :
    let B := savedCoinBudget c e keyC keyD n
    let forger := ROMSignature.savedCoinForger machine (encBitString (width n)) c e keyC keyD n
    (Game.succProbability (Protocols.ROMSignature.eufCmaGame
        (F.dvsNativeROMScheme n (description n) (width n)) forger) : ℝ) ≤
      ((9 * B + 2 : ℕ) : ℝ) / 2 ^ n + (B + 1 : ℝ) / 2 ^ width n +
        √((B + 1 : ℝ) *
          (2 * ((Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) +
              (1 : ℝ) / 2 ^ n) +
            (1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n))) +
        (2 * B * B : ℝ) / F.order (description n) := by
  intro B forger
  have hcall := ROMSignature.callBounded_savedCoinForger machine (encBitString (width n))
    c e keyC keyD n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp (F.closeTo_eufCmaGame_dvsNative_ideal (description n) n
      (width n) B forger fun pk coins => (hcall pk coins).1)))
  rw [F.eufCmaGame_dvsEncoded_eq_wordROMScheme] at hworld
  have hord0 : (F.order (description n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (F.prime_order _).ne_zero
  have hdiv : (1 : ℝ≥0∞) / F.order (description n) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top hord0
  have h2pow : (1 : ℝ≥0∞) / 2 ^ width n ≠ ⊤ := by simp
  have hsucc : 2 * (F.dvsBranchGame (description n) (width n) machine c e keyC keyD n true) +
      (1 / F.order (description n) + 1 / 2 ^ width n : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hfs := F.succProbability_eufCmaGame_dvsWordROMScheme_sampled_le n (description n) (width n)
    (F.dvsDecodedForger (description n) forger) (F.callBounded_dvsDecodedForger _ hcall) hsucc
    (F.fork_isSome_le_dvsBranchGame (description n) (width n) machine c e keyC keyD n)
  have hdlog := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (F.closeTo_dvsForkingAdversary_branch (description n) machine c e keyC keyD width n).symm))
  simp only [discreteLogGame, Game.coe_succProbability, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_ofNat] at hdlog
  have htoReal : (2 * (F.dvsBranchGame (description n) (width n) machine c e keyC keyD n true) +
      (1 / F.order (description n) + 1 / 2 ^ width n : ℝ≥0∞)).toReal ≤
      2 * ((Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
        (F.dvsForkingAdversary machine c e keyC keyD width) n) : ℝ) + (1 : ℝ) / 2 ^ n) +
      (1 / (F.order (description n) : ℝ) + 1 / 2 ^ width n) := by
    simp only [discreteLogGame, Game.coe_succProbability]
    ennreal_to_real
    linarith
  have hsqrt :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htoReal (by positivity : (0 : ℝ) ≤ B + 1))
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast] at hworld
  have h1 : (B : ℝ) * (B + B) / F.order (description n) =
      2 * B * B / F.order (description n) := by ring
  have h2 : (3 * (B : ℝ) + 2) / 2 ^ n + 3 * (B + B) / 2 ^ n = (9 * B + 2) / 2 ^ n := by ring
  dsimp only [B] at hworld hsqrt h1 h2 ⊢
  cast_linarith

/-- **EUF-CMA security of `dvsNativeROMScheme` under `DiscreteLog`.**
Every uniform oracle-PPT word forger (without `skV`) against `dvsNativeROMScheme` succeeds with
only negligible probability when `F.DiscreteLog` holds on `description`, the group description
length is polynomially bounded, `width` is polynomial-time computable in unary, and
`1 / 2 ^ width n` is negligible. -/
theorem DiscreteLog.eufCma_dvsNativeROMScheme {F : PrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hDesc : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hWidthNeg : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.dvsNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨keyC, keyD, hkeyLen⟩ := F.exists_dvsNativeKeyGen_length_bound description hDesc
  obtain ⟨k, Control, hfinite, machine, c, e, -, hgame⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyLen hprogram
  have hadv := F.isPPTOn_dvsForkingAdversary machine c e keyC keyD hWidth
  have hbreak := hDL _ hadv
  have hinv := F.negligible_inv_order_of_discreteLog description hDL
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (width n))
      (F.dvsNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤ _ := fun n => by
    have hpt := F.eufCma_dvsNative_pointwise_le description machine c e keyC keyD width n
    dsimp only at hpt
    refine le_of_eq_of_le ?_ hpt
    rw [(hgame n (BitString (width n)) (encBitString (width n))
      (F.dvsNativeROMScheme n (description n) (width n)) rfl).2]
  negligible using hbound

/-! ### 4. Adaptive interactive non-transferability -/

/-- Combined adaptive signing-and-RO oracle backed by a shared stateful RO handler `reply`. -/
@[expose] noncomputable def dvsSignOrROOracle {Store : Type} (w : ℕ)
    (reply : List Bool → StateT Store PMF (BitString w))
    (signComp : List Bool → FunctionOracleComp Unit (List Bool)) :
    (q : List Bool ⊕ List Bool) →
      StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w) q)
  | Sum.inl msg => ProbOracleComp.runWith
      (fun q st => (reply q.2 st).map (Prod.map List.ofFn id)) (signComp msg)
  | Sum.inr pt => reply pt

/-- On `Sum.inl msg`, `dvsSignOrROOracle` runs `signComp msg` against the RO handler `reply`. -/
@[simp] theorem dvsSignOrROOracle_inl {Store : Type} (w : ℕ)
    (reply : List Bool → StateT Store PMF (BitString w))
    (signComp : List Bool → FunctionOracleComp Unit (List Bool)) (msg : List Bool) :
    dvsSignOrROOracle w reply signComp (Sum.inl msg) =
      ProbOracleComp.runWith
        (fun q st => (reply q.2 st).map (Prod.map List.ofFn id)) (signComp msg) := rfl

/-- On `Sum.inr pt`, `dvsSignOrROOracle` forwards the RO query `pt` directly to `reply`. -/
@[simp] theorem dvsSignOrROOracle_inr {Store : Type} (w : ℕ)
    (reply : List Bool → StateT Store PMF (BitString w))
    (signComp : List Bool → FunctionOracleComp Unit (List Bool)) (pt : List Bool) :
    dvsSignOrROOracle w reply signComp (Sum.inr pt) = reply pt := rfl

/-- **Adaptive interactive non-transferability.** Any distinguisher making at most `Q` adaptive
signing queries (and arbitrarily many adaptive queries to an arbitrary stateful random oracle
`reply`) distinguishes `dvsROMSign` from the designated-verifier simulator `dvsROMSimSign` with
probability advantage at most `6 * Q / 2 ^ n`. -/
theorem advantage_dvsROMSign_simSign_le (n : ℕ) (d : F.Desc) (w Q : ℕ)
    (skS skV : ZMod (F.order d)) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (st₀ : Store)
    (D : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString w)) Bool)
    (hQ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool))) D Q) :
    let pkSWord := F.encode d (skS • F.generator d)
    let pkVWord := F.encode d (skV • F.generator d)
    let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
    let skWord := encDVSSecretKey ⟨F.encScalar d skS, pkSWord, pkVWord⟩
    let realOracle := dvsSignOrROOracle w reply (F.dvsROMSign n d w skWord)
    let simOracle := dvsSignOrROOracle w reply (F.dvsROMSimSign n d w (F.encScalar d skV) pkWord)
    Game.advantage ((ProbOracleComp.runWith realOracle D st₀).map Prod.fst)
        ((ProbOracleComp.runWith simOracle D st₀).map Prod.fst) ≤
      6 * (Q : ℝ≥0) / 2 ^ n := by
  intro pkSWord pkVWord pkWord skWord realOracle simOracle
  refine Game.closeTo_iff_advantage_le.mp ?_
  rw [show (↑(6 * (Q : ℝ≥0) / 2 ^ n) : ℝ≥0∞) = ↑Q * ↑(6 / 2 ^ n : ℝ≥0) by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    congr 1
    ring]
  refine CloseTo.map ?_ Prod.fst
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    ← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hQ.closeTo_runWith ?_ st₀
  rintro (m | (msg | pt)) st
  · simp only [Sum.elim_inl, OracleComp.sumHandler, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _
  · simp only [Sum.elim_inr, OracleComp.sumHandler, signingCost,
      realOracle, simOracle, dvsSignOrROOracle, Nat.cast_one, one_mul]
    exact F.closeTo_runWith_dvsROMSign_dvsROMSimSign n d w skS skV msg reply st
  · simp only [Sum.elim_inr, OracleComp.sumHandler, signingCost,
      realOracle, simOracle, dvsSignOrROOracle, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _

end Cslib.Crypto.PrimeOrderGroupFamily
