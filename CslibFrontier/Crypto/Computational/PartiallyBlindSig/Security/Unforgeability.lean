/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.ForkPass
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Unblinded static-info ROM EUF-CMA step for Abe–Okamoto signatures under `DiscreteLog`

This module establishes an unblinded static-info ROM EUF-CMA step under `F.DiscreteLog` for the
fixed-tag Abe–Okamoto Schnorr-OR signature scheme `pbsStaticInfoNativeROMScheme`—not interactive
blind-signature one-more unforgeability (OMUF, left open under `#5293`; concurrent poly-many
interactive OMUF is strictly stronger and broken under plain `DiscreteLog` by ROS attacks)—along
with a boundary refutation showing that fixing a constant group description `d₀` refutes
`ROMSignature.EUFCMA`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsForkOutput`: two-branch discrete-logarithm witness
  extractor operating on two native `pbsForkPass` outputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsForkingAdversary`: uniform strict-PPT coin-flipped
  two-branch discrete-logarithm adversary constructed from a replay machine.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pbsForkingAdversary`: uniform strict-PPT
  certificate for `pbsForkingAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_eufCmaGame_pbsWordROMScheme_sampled_le`:
  concrete word-ROM EUF-CMA bound for `pbsWordROMScheme` targeting `pbsSampledSimulate`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le`:
  generic two-pass coin-flipped forking reduction bound for `pbsWordROMScheme` against
  `F.discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme`:
  asymptotic unblinded static-info ROM EUF-CMA step for
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme` under `F.DiscreteLog`
  (not interactive OMUF; `#5293`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_eufCma_pbsStaticInfo_const_group`: boundary
  refutation showing `ROMSignature.EUFCMA` fails over any fixed constant group description `d₀`.

## Implementation notes

The forking adversary `pbsForkingAdversary` flips a single fair bit `coin` to embed its
discrete-logarithm challenge `u` into either the public key `pk` (`coin = false`) or the public
tag `z` (`coin = true`), sampling the complementary exponent `β ← F.sampleExp n d`. When two
replayed `pbsForkPass` runs fork on the same random-oracle query with distinct challenges,
`pbsWordSigma_specialSoundness` guarantees at least one of the two OR-branches (`ω₁ ≠ ω₂` or
`δ₁ ≠ δ₂`) extracts a valid discrete logarithm (`pbsFork_pointwise_le`), losing at most a factor
of `2` in extraction probability (`fork_twoPass_le_two_mul_ideal`).

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Two-branch forking adversary and strict-PPT certificate -/

section ForgingAdversary

/-- Output witness extracted from two native `pbsForkPass` runs: if the fork condition holds,
`coin = false` extracts the `pk`-witness `(ω₁ - ω₂)⁻¹ (ρ₂ - ρ₁)` and `coin = true` extracts the
`z`-witness `(δ₁ - δ₂)⁻¹ (σ₂ - σ₁)`. -/
@[expose] def pbsForkOutput (d : F.Desc) (coin : Bool) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × PbsSignatureWord) : List Bool :=
  let (index, _, sig₁) := first
  let (index', _, sig₂) := second
  let q := F.order d
  if index ≠ 0 ∧ index' = index ∧ answers.getD (index - 1) [] ≠ answers'.getD (index - 1) [] then
    if coin then
      if ofBits sig₁.delta % q ≠ ofBits sig₂.delta % q then
        (extractNat q (ofBits sig₁.delta) (ofBits sig₂.sigma)
          (ofBits sig₂.delta) (ofBits sig₁.sigma)).bits
      else []
    else
      if ofBits sig₁.omega % q ≠ ofBits sig₂.omega % q then
        (extractNat q (ofBits sig₁.omega) (ofBits sig₂.rho)
          (ofBits sig₂.omega) (ofBits sig₁.rho)).bits
      else []
  else []

/-- Two-pass native execution from fixed `(n, d, pkz, coin)`. -/
private noncomputable def pbsForkPairFromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkz : List Bool) (coin : Bool) :
    ProbComp (List Bool) := do
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (pbsSampledTranscript F n d pkz (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← pbsForkPass F machine c e keyC keyD d ⟨n, pkz, tape, ⟨transcripts, answers⟩⟩
  let second ← pbsForkPass F machine c e keyC keyD d
    ⟨n, pkz, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.pbsForkOutput d coin answers answers' first second

/-- **The native coin-flipped two-branch forking discrete-logarithm adversary** constructed from
any replay machine `machine`. -/
noncomputable def pbsForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, uWord) := input
  let coinWord ← BitString.sampleList 1
  let coin := coinWord == [true]
  let β ← F.sampleExp n d
  let vWord := F.smul (d, β, F.encode d (F.generator d))
  let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
  F.pbsForkPairFromKey machine c e keyC keyD width n d pkz coin

attribute [local fun_prop] IsPPTOn.replicate PrimeOrderGroupFamily.isPPTOn_sampleExp
  ComputableInPolyTime.binary_mod'

/-- Polynomial-time computability of `pbsForkOutput`. -/
theorem computableInPolyTime_pbsForkOutput :
    ComputableInPolyTime
      (fun ((d, coin, answers, answers', first, second) :
          F.Desc × Bool × List (List Bool) × List (List Bool) ×
          (ℕ × List Bool × PbsSignatureWord) × (ℕ × List Bool × PbsSignatureWord)) =>
        F.pbsForkOutput d coin answers answers' first second)
      (encProd F.encDesc (encProd encBool (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encProd encUnary (encProd encBits encPbsSignatureWord))
          (encProd encUnary (encProd encBits encPbsSignatureWord))))))) encBits := by
  have := ComputableInPolyTime.bitsToNat
  have := ComputableInPolyTime.natBits
  unfold pbsForkOutput
  refine .ite_decide (.decide_and (.decide_ne (encB := encUnary) (by realize_ppt) (by realize_ppt))
      (.decide_and (.decide_eq' (encB := encUnary) (by realize_ppt) (by realize_ppt))
        (.decide_ne (encB := encBits) (by realize_ppt) (by realize_ppt))))
    (.ite (by realize_ppt)
      (.ite_decide (.decide_ne (encB := encNat) (by realize_ppt) (by realize_ppt))
        (by realize_ppt) (by realize_ppt))
      (.ite_decide (.decide_ne (encB := encNat) (by realize_ppt) (by realize_ppt))
        (by realize_ppt) (by realize_ppt)))
    (by realize_ppt)

/-- `pbsForkingAdversary` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_pbsForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.pbsForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have := computableInPolyTime_pbsForkOutput F
  have := isPPTOn_pbsSampledTranscript F
  have := isPPTOn_pbsForkPass F machine c e keyC keyD
  realize_ppt [pbsForkingAdversary, pbsForkPairFromKey]

end ForgingAdversary

/-! ### Adversary law and static-info ROM EUF-CMA reduction -/

section Law

variable {F}

/-- Evaluate `OracleComp.forkingAlgorithm` on the `pbsWordSigma` Fiat–Shamir forking program. -/
private noncomputable abbrev pbsForkEval {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers : Fin q → BitString m) :=
  OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) q
    (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A) s answers

/-- Tag a scalar word guess with the branch selected by `coin`. -/
private def pbsTaggedGuess (d : F.Desc) (coin : Bool) (guess : List Bool) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let g : ZMod (F.order d) := ofBits guess
  if coin then .inr g else .inl g

private noncomputable def pbsBranchExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (coin : Bool) (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if coin then
    .inr (if s₁.delta ≠ s₂.delta then extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta else 0)
  else
    .inl (if s₁.omega ≠ s₂.omega then extractDlog s₁.rho s₁.omega s₂.rho s₂.omega else 0)

private theorem pbsForkOutput_eq_fork {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (y : F.Carrier d × F.Carrier d) (coins : A.Coins)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    pbsTaggedGuess d coin
      (F.pbsForkOutput d coin ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkRunWords (pbsForkEval d hm A (y, coins, trs) answers))
        (forkRunWords (pbsForkEval d hm A (y, coins, trs)
          (Probability.Forking.splice ((pbsForkEval d hm A (y, coins, trs) answers).1.getD 0)
            answers answers')))) =
      (Forking.onTapes (pbsForkEval d hm A) (y, coins, trs) answers answers').elim
        (if coin then .inr 0 else .inl 0) fun (_, ((_, o₁), _), ((_, o₂), _)) =>
          pbsBranchExtract d hm coin y o₁.commitment o₁.challenge o₁.response o₂.challenge
            o₂.response := by
  unfold Forking.onTapes
  rcases h₁ : pbsForkEval d hm A (y, coins, trs) answers with ⟨_ | j, ⟨_, o₁⟩, _⟩
  · cases coin <;> simp [pbsTaggedGuess, pbsForkOutput, forkRunWords, forkIndexCode, ofBits]
  · simp only [Option.getD_some]
    rcases h₂ : pbsForkEval d hm A (y, coins, trs) (Probability.Forking.splice j answers answers')
        with ⟨_ | j', ⟨_, o₂⟩, _⟩
    · cases coin <;> simp [pbsTaggedGuess, pbsForkOutput, forkRunWords, forkIndexCode, ofBits, h₂]
    · have hget (a : Fin (q + 1) → BitString m) :
          ((List.ofFn a).map List.ofFn).getD j.val [] = List.ofFn (a j) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
        simp [j.isLt]
      by_cases h : j' = j ∧ answers j ≠ answers' j
      · rcases h with ⟨rfl, hne⟩
        have hextr (a₁ b₁ a₂ b₂ : List Bool) :
            (ofBits (if ofBits a₁ % F.order d ≠ ofBits a₂ % F.order d then
                (extractNat (F.order d) (ofBits a₁) (ofBits b₂) (ofBits a₂) (ofBits b₁)).bits
              else []) : ZMod (F.order d)) =
              if (ofBits a₁ : ZMod (F.order d)) ≠ ofBits a₂ then
                extractDlog (ofBits b₁) (ofBits a₁) (ofBits b₂) (ofBits a₂) else 0 := by
          by_cases hc : (ofBits a₁ : ZMod (F.order d)) = ofBits a₂
          · simp [hc, (ZMod.natCast_eq_natCast_iff' ..).mp hc,
              show (ofBits [] : ZMod (F.order d)) = 0 by simp [ofBits]]
          · simp [hc, mt (ZMod.natCast_eq_natCast_iff' ..).mpr hc, ofBits_bits, extractNat_cast,
              extractDlog]
        cases coin <;>
          simp only [pbsTaggedGuess, pbsForkOutput, forkRunWords, forkIndexCode, Nat.add_sub_cancel,
            hget, h₂, hne, List.ofFn_injective.ne hne, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
            and_self, ↓reduceIte, Bool.false_eq_true, pbsBranchExtract, decodePbsSignature] <;>
          exact congrArg _ (hextr _ _ _ _)
      · cases coin <;>
          simp only [pbsTaggedGuess, pbsForkOutput, forkRunWords, forkIndexCode, Nat.add_sub_cancel,
            hget, h₂, Option.some.injEq, Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and,
            Nat.add_right_cancel_iff, Fin.val_inj, List.ofFn_injective.eq_iff, h, ↓reduceIte,
            Bool.false_eq_true] <;>
          simp [ofBits]

private noncomputable def pbsForkBranchPMF (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (n : ℕ) (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) (y : F.Carrier d × F.Carrier d) :
    PMF (ZMod (F.order d) ⊕ ZMod (F.order d)) :=
  (Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) y)
    (pbsForkEval (q := Qro + 1) d hm A)).map fun result =>
      result.elim (if coin then .inr 0 else .inl 0) fun (_, ((_, o₁), _), ((_, o₂), _)) =>
        pbsBranchExtract d hm coin y o₁.commitment o₁.challenge o₁.response o₂.challenge
          o₂.response

private noncomputable abbrev pbsSavedForger {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) :=
  F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)

/-- Embed the discrete-logarithm challenge exponent `α` into `pk` (`coin = false`) or `z`
(`coin = true`), pairing it with the auxiliary exponent `β`. -/
private def pbsEmbedKeyPair (d : F.Desc) (coin : Bool) (α β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d :=
  if coin then (β • F.generator d, α • F.generator d)
  else (α • F.generator d, β • F.generator d)

section ReplayLaw

private noncomputable def pbsIdealTwoPassGame (d : F.Desc)
    (pairFromKey : List Bool → Bool → ProbComp (List Bool)) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let coin ← PMF.uniformOfFintype Bool
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let y := pbsEmbedKeyPair d coin α β
  let guess ← ProbComp.eval (pairFromKey
    (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)
  return decide ((ofBits guess : ZMod (F.order d)) = α)

private theorem fork_isSome_le_sum_pbsForkBranchPMF (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (pbsForkBranchPMF d hm n false A Qs Qro (x • F.generator d, α • F.generator d)).map
          fun g => decide (g = .inl x)) true +
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (pbsForkBranchPMF d hm n true A Qs Qro (x • F.generator d, α • F.generator d)).map
          fun g => decide (g = .inr α)) true := by
  rw [show Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (pbsForkEval (q := Qro + 1) d hm A) = (F.pbsIdealWitnessKeyGen d).bind fun key =>
        Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
          (pbsForkEval (q := Qro + 1) d hm A) by simp only [Forking.fork, pmf_norm]]
  simp only [pbsIdealWitnessKeyGen, pbsForkBranchPMF, pmf_norm, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_le_add_on_support _ _ fun x _ =>
    Probability.PMF.bind_apply_le_add_on_support _ _ fun α _ =>
      Probability.PMF.bind_apply_le_add_on_support _ _ fun result hresult => ?_
  rcases result with _ | ⟨j, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩⟩
  · simp
  · obtain ⟨s, hs, hpt, hne, hv₁, hv₂⟩ := ForkingReduction.exists_of_mem_support_fork
      (first := FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro)
        (x • F.generator d, α • F.generator d))
      (FiatShamir.signer (F.pbsHashPointEmbedding d))
      (fun s => FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) s.1)
      (fun _ => FiatShamir.rejectsProgrammed (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) _)
      (fun (y, coins, _) => A.forge y coins) (fun (_, _, trs) => trs) hresult
    supp_cases hs [FiatShamir.coins]
    have hw := F.pbsWordSigma_specialSoundness d hm (x • F.generator d, α • F.generator d)
      o₁.commitment o₁.challenge o₁.response o₂.challenge o₂.response hne hv₁
      ((Prod.mk.inj ((F.pbsHashPointEmbedding d).injective hpt)).2 ▸ hv₂)
    simp only [Option.elim_some, pbsBranchExtract, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    simp only [pbsWordExtract] at hw
    by_cases hω : (F.decodePbsSignature d o₁.response).omega ≠
        (F.decodePbsSignature d o₂.response).omega
    · simp_all [PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff]
    · have hδ : (F.decodePbsSignature d o₁.response).delta ≠
          (F.decodePbsSignature d o₂.response).delta := fun h =>
        (F.challengeEmbedding d hm).injective.ne hne <| by
          rw [← ((F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₁).2.2.2,
            ← ((F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₂).2.2.2, not_not.mp hω, h]
      simp_all [PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff]

section TwoPassBinders

variable (n clock q Qs m : ℕ) (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
variable (forge : F.Carrier d × F.Carrier d → List Bool →
  OracleComp (ForgerSpec (List Bool) (List Bool)
    ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
    (List Bool × ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)))
variable (pass : List Bool → List Bool → PbsForkBanks → ProbComp (ℕ × List Bool × PbsSignatureWord))
variable (pairFromKey : List Bool → Bool → ProbComp (List Bool))
variable (hpair : ∀ pkz coin, pairFromKey pkz coin = do
  let tape ← BitString.sampleList clock
  let transcripts ← OracleComp.replicate (Qs + q) (pbsSampledTranscript F n d pkz m)
  let answers ← OracleComp.replicate (q + 1) (BitString.sampleList m)
  let answers' ← OracleComp.replicate (q + 1) (BitString.sampleList m)
  let first ← pass pkz tape ⟨transcripts, answers⟩
  let second ← pass pkz tape
    ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩
  return F.pbsForkOutput d coin answers answers' first second)
variable (hpass : ∀ (y : F.Carrier d × F.Carrier d) (tape : List Bool), tape.length = clock →
  ∀ (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)),
    Qs + q ≤ trs.length →
    ∀ (answers : Fin (q + 1) → BitString m) (default : BitString m),
      ProbComp.eval (pass (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) tape
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩) =
        PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
          (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
            ⟨List Bool, BitString.uniformList clock, forge⟩)
          (y, tape, trs) answers)))
include n clock q Qs m d hm forge pass pairFromKey hpair hpass

private theorem map_eval_twoPassPairFromKey (y : F.Carrier d × F.Carrier d) (coin : Bool) :
    (ProbComp.eval (pairFromKey (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).map
        (pbsTaggedGuess d coin) =
      pbsForkBranchPMF d hm n coin ⟨List Bool, BitString.uniformList clock, forge⟩ Qs q y := by
  rw [hpair]
  simp only [pbsForkBranchPMF, pmf_norm, BitString.eval_sampleList, Probability.Forking.fork,
    ProbComp.eval_replicate_sampleList, FiatShamir.coins]
  simp only [ProbComp.eval_replicate_iid, eval_pbsSampledTranscript F n d hm,
    Probability.PMF.iid_map, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape =>
    congrArg _ (funext fun trs => congrArg _ (funext fun ans => congrArg _ (funext fun ans' => ?_)))
  have hc := BitString.length_of_mem_support_uniformList htape
  rw [show (List.ofFn fun i => F.pbsTranscriptWords d (trs i)) =
      (List.ofFn trs).map (pbsTranscriptWords F d) from
      (List.map_ofFn (f := trs) (g := pbsTranscriptWords F d)).symm,
    hpass y tape hc (List.ofFn trs) (by simp) ans (Classical.arbitrary _), PMF.pure_bind,
    take_append_drop_forkRunWords,
    hpass y tape hc (List.ofFn trs) (by simp) _ (Classical.arbitrary _), PMF.pure_bind]
  exact congrArg PMF.pure (pbsForkOutput_eq_fork d hm coin
    ⟨List Bool, BitString.uniformList clock, forge⟩ y tape (List.ofFn trs) ans ans')

private theorem pbsIdealTwoPassGame_branch (coin : Bool) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (ProbComp.eval (pairFromKey
          (encPbsKeyPairWord
            (F.encode d (pbsEmbedKeyPair d coin α β).1,
              F.encode d (pbsEmbedKeyPair d coin α β).2)) coin)).map fun g =>
          decide ((ofBits g : ZMod (F.order d)) = α)) =
    if coin then
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n true ⟨List Bool, BitString.uniformList clock, forge⟩
            Qs q (x • F.generator d, α • F.generator d)).map fun g => decide (g = .inr α)
    else
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n false ⟨List Bool, BitString.uniformList clock, forge⟩
            Qs q (x • F.generator d, α • F.generator d)).map fun g => decide (g = .inl x) := by
  cases coin <;> simp only [pbsEmbedKeyPair, Bool.false_eq_true, ↓reduceIte]
  on_goal 2 => pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (F.order d)))
  all_goals
    pmf_swap with x α
    rw [← map_eval_twoPassPairFromKey n clock q Qs m d hm forge pass pairFromKey hpair hpass,
      PMF.map_comp]
    simp [pbsTaggedGuess, Function.comp_def]

private theorem fork_twoPass_le_two_mul_ideal :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm)
          ⟨List Bool, BitString.uniformList clock, forge⟩ (Qs + q) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          ⟨List Bool, BitString.uniformList clock, forge⟩))).map
      Option.isSome true ≤
      2 * (pbsIdealTwoPassGame d pairFromKey true) := by
  refine (fork_isSome_le_sum_pbsForkBranchPMF n d hm _ Qs q).trans_eq ?_
  simp only [pbsIdealTwoPassGame, pmf_norm]
  pmf_hoist (PMF.uniformOfFintype Bool)
  conv_rhs =>
    rw [PMF.bind_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool,
      mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num), one_mul]
  have hbr (c : Bool) := congrArg (· true)
    (pbsIdealTwoPassGame_branch n clock q Qs m d hm forge pass pairFromKey hpair hpass c)
  simpa only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp, Function.comp_def] using
    congrArg₂ (· + ·) (hbr false).symm (hbr true).symm

end TwoPassBinders

end ReplayLaw

/-- Concrete word-ROM EUF-CMA bound for `pbsWordROMScheme` targeting the strict-PPT simulator
`pbsSampledSimulate` and an arbitrary upper bound `succ ≠ ⊤` on the fork probability of
`FiatShamir.forkingProgram`. -/
theorem succProbability_eufCmaGame_pbsWordROMScheme_sampled_le (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) {succ : ℝ≥0∞} (hsucc : succ ≠ ⊤)
    (hfork : (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤ succ) :
    (Game.succProbability (eufCmaGame (F.pbsWordROMScheme d hm) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + (Qs + Qro) * (3 / 2 ^ n) + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * succ.toReal) := by
  simpa [pbsWordROMScheme, div_eq_mul_inv] using
    succProbability_eufCmaGame_le_fork_of_closeTo (P := F.pbsWordSigma d hm)
      (δ := (F.order d : ℝ≥0)⁻¹) (δsim := 3 / 2 ^ n) (F.pbsHashPointEmbedding d)
      (fun _ hkey => F.mem_support_pbsIdealWitnessKeyGen d hkey)
      (F.pbsWordSigma_specialHVZK d hm)
      (fun key _ => closeTo_simulateConversation_pbsSampledSimulate F n d hm key.2)
      (fun key _ t => by
        rw [ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero), ENNReal.coe_natCast]
        exact F.pbsWordSigma_commit_map_fst_le d hm key.1 key.2 t)
      A hA hsucc hfork

/-- Generic two-pass coin-flipped forking bound for `pbsWordROMScheme`: any `Forger` backed by a
native two-pass `pass` and coin-flipped `adv` reduces its `pbsWordROMScheme` EUF-CMA success
probability to `F.discreteLogGame (fun _ => PMF.pure d) (fun _ input => adv input) n`. -/
theorem succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le (F : PrimeOrderGroupFamily)
    (n clock q Qs m : ℕ) (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (forge : F.Carrier d × F.Carrier d → List Bool →
      OracleComp (ForgerSpec (List Bool) (List Bool)
        ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
        (List Bool × ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)))
    (hA : (⟨List Bool, BitString.uniformList clock, forge⟩ :
      Forger (F.Carrier d × F.Carrier d) (List Bool)
        ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool)
        (BitString m)).CallBounded Qs q)
    (pass : List Bool → List Bool → PbsForkBanks → ProbComp (ℕ × List Bool × PbsSignatureWord))
    (pairFromKey : List Bool → Bool → ProbComp (List Bool))
    (hpair : ∀ pkz coin, pairFromKey pkz coin = do
      let tape ← BitString.sampleList clock
      let transcripts ← OracleComp.replicate (Qs + q) (pbsSampledTranscript F n d pkz m)
      let answers ← OracleComp.replicate (q + 1) (BitString.sampleList m)
      let answers' ← OracleComp.replicate (q + 1) (BitString.sampleList m)
      let first ← pass pkz tape ⟨transcripts, answers⟩
      let second ← pass pkz tape
        ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩
      return F.pbsForkOutput d coin answers answers' first second)
    (adv : F.Desc × List Bool → ProbComp (List Bool))
    (hadv : ∀ uWord, adv (d, uWord) = do
      let coinWord ← BitString.sampleList 1
      let coin := coinWord == [true]
      let β ← F.sampleExp n d
      let vWord := F.smul (d, β, F.encode d (F.generator d))
      let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
      pairFromKey pkz coin)
    (hpass : ∀ (y : F.Carrier d × F.Carrier d) (tape : List Bool), tape.length = clock →
      ∀ (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)),
        Qs + q ≤ trs.length →
        ∀ (answers : Fin (q + 1) → BitString m) (default : BitString m),
          ProbComp.eval (pass (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) tape
              ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩) =
            PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
              (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
                ⟨List Bool, BitString.uniformList clock, forge⟩)
              (y, tape, trs) answers))) :
    (Game.succProbability (eufCmaGame (F.pbsWordROMScheme d hm)
        ⟨List Bool, BitString.uniformList clock, forge⟩) : ℝ) ≤
      Qs * (Qs + q) / F.order d + (Qs + q) * (3 / 2 ^ n) + (q + 1) / 2 ^ m +
        √((q + 1) * (2 * Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
          (fun _ input => adv input) n) + 2 / 2 ^ n)) := by
  have hforgery := F.succProbability_eufCmaGame_pbsWordROMScheme_sampled_le n d hm
    ⟨List Bool, BitString.uniformList clock, forge⟩ hA
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _))
    (fork_twoPass_le_two_mul_ideal n clock q Qs m d hm forge pass pairFromKey hpair hpass)
  have hcoin : (ProbComp.eval (BitString.sampleList 1)).map (fun w => w == [true]) =
      PMF.uniformOfFintype Bool := by
    rw [BitString.eval_sampleList 1, BitString.uniformList]
    relabel_uniform (Equiv.funUnique (Fin 1) Bool) with b
    cases hb : b 0 <;> simp [List.ofFn_succ, hb]
  have hclose : CloseTo (pbsIdealTwoPassGame d pairFromKey)
      (F.discreteLogGame (fun _ => PMF.pure d) (fun _ input => adv input) n) (1 / 2 ^ n : ℝ≥0) := by
    simp only [pbsIdealTwoPassGame, discreteLogGame, hadv, ← hcoin, pmf_norm]
    peel_binds α coinWord
    generalize (coinWord == [true]) = c
    cases c <;>
      simpa [pbsEmbedKeyPair, F.smul_encode, pmf_norm, ← PMF.bind_pure_comp] using
        (F.closeTo_uniform_sampleExp n d).bind_left fun β =>
          (ProbComp.eval (pairFromKey _ _)).map fun g => decide ((ofBits g : ZMod (F.order d)) = α)
  have hdl := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] at hdl
  refine hforgery.trans ?_
  gcongr
  rw [← Game.coe_succProbability_ennreal]
  ennreal_to_real
  linarith [show (2 : ℝ) * (1 / 2 ^ n) = 2 / 2 ^ n by ring]

/-- Concrete single-parameter reduction bound from `wordEufCmaGame` on
`pbsStaticInfoNativeROMScheme` to `F.discreteLogGame` via `pbsForkingAdversary`. -/
private theorem succProbability_wordEufCmaGame_pbsStaticInfo_le
    {F : DecodablePrimeOrderGroupFamily} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) (n : ℕ)
    (hwq : 2 ^ width n ≤ F.order (description n))
    (hcall : (savedCoinForger machine (encBitString (width n)) c e keyC keyD n).CallBounded
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n))
    (hclose : CloseTo
      (wordEufCmaGame (encBitString (width n))
        (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n))
      (eufCmaGame (F.pbsWordROMScheme (description n) hwq)
        (pbsSavedForger (F := F.toPrimeOrderGroupFamily) machine c e keyC keyD width
          (description n) n))
      (((3 * savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) :
    (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) * (3 / 2 ^ n) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          (2 * Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
            (F.pbsForkingAdversary machine c e keyC keyD width) n) + 2 / 2 ^ n)) +
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n := by
  set B := savedCoinBudget c e keyC keyD n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hforgery := succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le
    F.toPrimeOrderGroupFamily n B B B (width n)
    (description n) hwq
    (pbsSavedForger (F := F.toPrimeOrderGroupFamily) machine c e keyC keyD width
      (description n) n).forge
    (F.callBounded_pbsDecodedForger (description n) hcall)
    (fun pkz tape bk =>
      pbsForkPass F.toPrimeOrderGroupFamily machine c e keyC keyD (description n)
        ⟨n, pkz, tape, bk⟩)
    (fun pkz coin =>
      F.toPrimeOrderGroupFamily.pbsForkPairFromKey machine c e keyC keyD width n (description n)
        pkz coin)
    (fun _ _ => rfl) (F.pbsForkingAdversary machine c e keyC keyD width n) (fun _ => rfl)
    (fun y tape _ trs htrs answers default =>
      eval_pbsForkPass F.toPrimeOrderGroupFamily machine c e keyC keyD n (description n) hwq y tape
        trs (by omega) answers default)
  have hq : (B * (B + B) : ℝ) / F.order (description n) ≤ B * (B + B) / 2 ^ width n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwq)
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_one_div] at hworld
  change (Game.succProbability (eufCmaGame (F.pbsWordROMScheme (description n) hwq)
    (pbsSavedForger (F := F.toPrimeOrderGroupFamily) machine c e keyC keyD width
      (description n) n)) : ℝ) ≤ _ at hforgery
  simp only [discreteLogGame] at hforgery ⊢
  linarith

/-- Unblinded static-info `ROMSignature.EUFCMA` step for the fixed-tag signature scheme
`pbsStaticInfoNativeROMScheme` under `F.DiscreteLog`, not interactive blind-signature one-more
unforgeability (OMUF; left open under `#5293`).

Proved as an intermediate step after Abe-Okamoto (CRYPTO 2000), [BonehShoup2023], Section 19.6,
and [BellareNeven2006], Lemma 1: flipping a coin to embed the discrete-logarithm challenge into
either `pk` or the shared public tag `z` reduces any native oracle-PPT EUF-CMA forger on
`pbsStaticInfoNativeROMScheme` to the strict-PPT solver `pbsForkingAdversary`. Unlike interactive
OMUF in Abe-Okamoto (CRYPTO 2000) (whose concurrent poly-many variant is strictly stronger and
broken under plain `DiscreteLog` by ROS attacks), signing queries here are unblinded on a single
static tag `z`. -/
theorem DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme {F : DecodablePrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.pbsStaticInfoNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme description hdescription width hwq
      hprogram
  have hbreak := hDL _ (F.isPPTOn_pbsForkingAdversary machine c e keyC keyD hwidth)
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using fun n =>
    succProbability_wordEufCmaGame_pbsStaticInfo_le machine c e keyC keyD description width
      program n (hwq n) (hgame n).1 (hgame n).2

end Law

/-! ### Constant-group EUF-CMA boundary refutation -/

/-- Hash query issued by `pbsConstGroupForger` on tag word `z` for the empty message. -/
private def constGroupQuery (d₀ : F.Desc) (z : List Bool) : List Bool :=
  encPbsHashInput (F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩, z, [])

/-- Forged signature constructed from the recovered secret key and random-oracle answer `eps`. -/
private def constGroupSig (d₀ : F.Desc) (pk : List Bool) (eps : List Bool) : PbsSignatureWord :=
  let resp := F.pbsSignerRespondWord d₀ (F.findExpAux d₀ pk (F.order d₀ - 1)) eps ⟨[], [], []⟩
  ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Explicit 1-query fixed-group key-exhaustion word forger for `pbsStaticInfoNativeROMScheme`. -/
@[expose] noncomputable def pbsConstGroupForger (d₀ : F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pkz : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let k := F.findExpAux d₀ pk (F.order d₀ - 1)
  let scW : PbsSignerCoinsWord := ⟨[], [], []⟩
  let cmW := F.pbsSignerCommitWord d₀ z scW
  let eps ← List.take (width n) <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (true, encPbsHashInput (cmW, z, []))
  let resp := F.pbsSignerRespondWord d₀ k eps scW
  return ([], encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩)

/-- `pbsConstGroupForger` is uniform strict oracle PPT for poly-time `width`. -/
theorem isOraclePPT_pbsConstGroupForger (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (pbsConstGroupForger F d₀ width) := by
  have _ := F.computableInPolyTime_findExpAux (F.order d₀ - 1)
  realize_ppt [pbsConstGroupForger]

private theorem constGroupForger_verify (d₀ : F.Desc) (x α : ZMod (F.order d₀)) (w : ℕ)
    (eps : BitString w) :
    F.pbsReconCommitWord d₀ (F.encode d₀ (x • F.generator d₀)) (F.encode d₀ (α • F.generator d₀))
        (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)) =
      F.pbsSignerCommitWord d₀ (F.encode d₀ (α • F.generator d₀)) ⟨[], [], []⟩ ∧
    F.pbsVerifyWord d₀
        (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps))
        (List.ofFn eps) = true := by
  have hv := (F.pbsViewValidWord_eq_true_iff d₀ _ _ _ _ _).mp <| by
    simpa only [F.pbsSignerCommitWord_encode] using
      F.pbsViewValidWord_honest d₀ _ (x • F.generator d₀) (α • F.generator d₀)
        (congrArg (· • F.generator d₀)
          (F.ofBits_findExpAux_eq d₀ x (F.order d₀ - 1) (Nat.le_sub_one_of_lt (ZMod.val_lt x))))
        ⟨[], [], []⟩ (List.ofFn eps)
  rw [F.pbsReconCommitWord_encode, F.pbsSignerCommitWord_encode, F.pbsVerifyWord_eq_true_iff]
  exact ⟨congrArg (F.toPbsCommitPairWord d₀) (CommitPair.ext hv.commitA_eq.symm hv.commitB_eq.symm),
    F.pbsSigCanonical_pbsSignerRespondWord d₀ _ _ _, hv.chal_eq⟩

private theorem constGroupForger_route (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (x α : ZMod (F.order d₀)) :
    routeWordProgram (encBitString (width n))
        (pbsConstGroupForger F d₀ width n
          (encPbsKeyPairWord (F.encode d₀ (x • F.generator d₀),
            F.encode d₀ (α • F.generator d₀)))) =
      liftOracleForger
        ((fun eps =>
            ([], encPbsSignatureWord
              (constGroupSig F d₀ (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)))) <$>
          OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool)
            (BitString (width n)))
            (.inr (constGroupQuery F d₀ (F.encode d₀ (α • F.generator d₀))))) := by
  unfold pbsConstGroupForger
  rw [Decoder.decode_enc (Decoder.bits.pair Decoder.bits) _]
  simp only [routeWordProgram, liftOracleForger, wordQuery, ProbOracleComp.query,
    OracleComp.interpret_map, OracleComp.interpret_query, bind_pure_comp, Functor.map_map]
  exact congrArg (· <$> OracleComp.query (Sum.inr (Sum.inr _))) (funext fun eps => by
    simp [constGroupSig, List.take_of_length_le (List.length_ofFn (f := eps)).le])

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open Protocols.SigmaProtocol Protocols.ROMSignature PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-- On fixed group `d₀`, `pbsConstGroupForger` wins `wordEufCmaGame` with probability `1`. -/
theorem wordEufCmaGame_pbsConstGroupForger_eq_true (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    wordEufCmaGame (encBitString (width n)) (F.pbsStaticInfoNativeROMScheme n d₀ (width n))
      (F.pbsConstGroupForger d₀ width n) = PMF.pure true := by
  simp only [wordEufCmaGame, worldGame, pbsStaticInfoNativeROMScheme, PMF.monad_bind_eq_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  supp_cases hkeys [pbsStaticInfoEncodedROMScheme, pbsStaticInfoKeyGen, ProbComp.eval_bind,
    eval_schnorrSigKeyGen, ProbComp.eval_pure] with ⟨_, ⟨x, -, rfl⟩, _, ⟨α, -, rfl⟩, rfl⟩
  rw [eval_world_worldRealize, F.toPrimeOrderGroupFamily.constGroupForger_route]
  simp only [runLoggedForger, liftOracleForger, forgerWorldImpl, OracleComp.interpret_map,
    OracleComp.interpret_query]
  change (((oracle (BitString (width n)) _).run []).map fun p =>
    ((([], encPbsSignatureWord
        (PrimeOrderGroupFamily.constGroupSig F.toPrimeOrderGroupFamily d₀ _ (List.ofFn p.1))), []),
      p.2)).bind _ = _
  rw [run_oracle_of_lookup_eq_none rfl]
  simp only [pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun eps _ => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hrecon, hver⟩ := F.toPrimeOrderGroupFamily.constGroupForger_verify d₀ x α (width n) eps
  have hcan : F.pbsSigCanonical d₀
      (PrimeOrderGroupFamily.constGroupSig F.toPrimeOrderGroupFamily d₀
        (F.encode d₀ (x • F.generator d₀)) (List.ofFn eps)) = true :=
    (F.pbsVerifyWord_eq_true_iff d₀ _ (List.ofFn eps)).mp hver |>.1
  simp only [pbsStaticInfoEncodedROMScheme, Decoder.decode_enc, beq_self_eq_true, F.isElem_encode,
    hcan, Bool.and_self, ↓reduceIte, hrecon, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, pmf_norm, List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true]
  rw [show (oracle (BitString (width n)) _).run [(_, eps)] = PMF.pure (eps, _) from
    run_oracle_of_lookup_eq_some (by simp [List.lookup, PrimeOrderGroupFamily.constGroupQuery])]
  simp only [pmf_norm, hver]

/-- **Necessity of an asymptotic group family for EUF-CMA**: over any fixed constant group
description `d₀`, `pbsStaticInfoNativeROMScheme` fails `ROMSignature.EUFCMA`. -/
theorem not_eufCma_pbsStaticInfo_const_group (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
        (fun n => F.pbsStaticInfoNativeROMScheme n d₀ (width n)) := by
  intro heuf
  apply not_negligible_const one_ne_zero
  refine (heuf.negligible (F.pbsConstGroupForger d₀ width)
    (F.isOraclePPT_pbsConstGroupForger d₀ hwidth)).congr fun n => ?_
  simp [F.wordEufCmaGame_pbsConstGroupForger_eq_true, Game.succProbability]

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
