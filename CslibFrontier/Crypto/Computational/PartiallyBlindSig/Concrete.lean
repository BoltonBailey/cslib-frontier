/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security for computational partially blind signatures

This module complements `CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security` with
concrete, non-asymptotic security theorems across the interactive word-level privacy games
(`pbsWitnessIndistIdealGame`, `pbsWitnessIndistWordGame`, `pbsTwoSessionDiffTagWordView`) and the
unblinded static-info ROM EUF-CMA step (`pbsStaticInfoNativeROMScheme`, rather than interactive
blind-signature one-more unforgeability OMUF; left open under `#5293`) of the Abe–Okamoto
partially blind signature scheme, together with explicit `< 1` parameter regimes, without
re-quantifying an abstract `Polynomial` over every statement.

Note on resource model (tracked under `#5285`): `ComputesOracleInTime` and `ComputesInTimeOn`
charge halting step counts on an explicit `MultiTapePTM` without bounding finite-control size
`(k, |Control|)`. In `exists_computesInTimeOn_pbsConcreteForkingAdversary` and
`exists_pbsConcreteForkingReduction_of_computesOracleInTime`, the realizing machine of
`ComputesInTimeOn` is quantified inside `∀ clock q pkLen` / `∀ n clock` (so `(C, D)` are
parameter-independent, while the realizing machine's control size is neither bounded nor fixed
across `n`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsSlack`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsConcreteError`: non-extraction and total concrete ROM
  EUF-CMA error surfaces without `NNReal.sqrt` hypotheses in threshold lemmas.
* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordWitnessDistinguisher`: adaptive word-level
  witness-indistinguishability distinguisher family.
* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindnessAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSessionWordExperiment`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsDiffTagAdversary`: concrete adaptive concurrent
  two-session partial blindness adversary, experiment, and distinct-tag separator.
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsConcreteForkingAdversary`: concrete `(clock, q, pkLen)`
  coin-flipped two-branch ROM forking discrete-logarithm adversary backed by
  `MultiTapePTM.runCoins`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.pbsSlack_lt_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsConcreteError_lt_one`: explicit `< 1` regime criteria.
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsWitnessIndistIdeal_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pbsWitnessIndist_indistinguishableWithin`: concrete
  ideal (`0`) and word-level (`≤ 6 / 2 ^ n`) witness indistinguishability.
* `Cslib.Crypto.PrimeOrderGroupFamily.pbsTwoSession_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pbsDiffTagAdversary_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_pbsDiffTag_indistinguishableWithin`: concrete concurrent
  two-session partial blindness (`≤ 16 / 2 ^ n`, arbitrary interleaving, no `ViewValid` restriction)
  and exact `1` distinct-tag separation.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_computesInTimeOn_pbsConcreteForkingAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pbsConcreteForkingAdversary`,
  `succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le`,
  `exists_pbsConcreteForkingReduction_of_computesOracleInTime`,
  `eufCma_pbsStaticInfoNativeROMScheme_of_discreteLogControlWithin`:
  concrete unblinded static-info ROM EUF-CMA bounds, runtime certificates, and
  asymptotic EUF-CMA recovery under `WithinDiscreteLogControl`.
* `Cslib.Crypto.PrimeOrderGroupFamily.withinAllQueries_pbsConstGroupForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.wordEufCmaGame_pbsConstGroupForger_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_wordEufCma_pbsStaticInfo_succWithin_const_group`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_wordEufCma_pbsStaticInfo_withinAllQueries_const_group`:
  explicit `1`-query constant-group refutations for any error bound `< 1`.

## References

* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006].
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.PartiallyBlindSig
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Concrete error surface and `< 1` regime criteria -/

/-- Non-extraction statistical and birthday slack for `pbsStaticInfoNativeROMScheme`:
`(9 * q + 2) / 2 ^ n + (2 * q ^ 2 + q + 1) / 2 ^ m`. -/
@[expose] noncomputable def pbsSlack (q n m : ℕ) : ℝ≥0 :=
  ((9 * q + 2 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)

/-- Concrete ROM EUF-CMA error bound for `pbsStaticInfoNativeROMScheme` at query budget `q`,
scalar-sampling parameter `n`, challenge width `m`, and discrete-logarithm advantage `ε_DL`:
`pbsSlack q n m + √((q + 1) * (2 * ε_DL + 2 / 2 ^ n))`. -/
@[expose] noncomputable def pbsConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) : ℝ≥0 :=
  pbsSlack q n m + NNReal.sqrt ((q + 1 : ℝ≥0) * (2 * ε_DL + 2 / (2 ^ n : ℝ≥0)))

/-- Elementary threshold ensuring `pbsSlack q n m < 1`: `2 * (9 * q + 2) < 2 ^ n` gives `< 1 / 2`
and `2 * (2 * q ^ 2 + q + 1) ≤ 2 ^ m` gives `≤ 1 / 2`. -/
theorem pbsSlack_lt_one {q n m : ℕ} (hn : 2 * (9 * q + 2) < 2 ^ n)
    (hm : 2 * (2 * q ^ 2 + q + 1) ≤ 2 ^ m) : pbsSlack q n m < 1 := by
  have h1 : (((9 * q + 2 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (9 * q + 2) * 2 < 1 * 2 ^ n)
  have h2 : (((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (2 * q ^ 2 + q + 1) * 2 ≤ 1 * 2 ^ m)
  refine (add_lt_add_of_lt_of_le h1 h2).trans_eq (by norm_num)

/-- Elementary `< 1` regime for `pbsConcreteError` without `NNReal.sqrt` in the hypotheses. -/
theorem pbsConcreteError_lt_one {q n m : ℕ} {ε_DL : ℝ≥0} (hslack : pbsSlack q n m < 1)
    (hdlog : (q + 1 : ℝ≥0) * (2 * ε_DL + 2 / (2 ^ n : ℝ≥0)) < (1 - pbsSlack q n m) ^ 2) :
    pbsConcreteError q n m ε_DL < 1 := by
  rw [← NNReal.coe_lt_coe]
  have hslack' : (pbsSlack q n m : ℝ) < 1 := NNReal.coe_lt_coe.mpr hslack
  have hsub : (0 : ℝ) < 1 - (pbsSlack q n m : ℝ) := sub_pos.mpr hslack'
  have hdlog' : ((q : ℝ) + 1) * (2 * (ε_DL : ℝ) + 2 / 2 ^ n) <
      (1 - (pbsSlack q n m : ℝ)) ^ 2 := by
    simpa [NNReal.coe_sub hslack.le] using NNReal.coe_lt_coe.mpr hdlog
  have hsqrt : √(((q : ℝ) + 1) * (2 * (ε_DL : ℝ) + 2 / 2 ^ n)) <
      1 - (pbsSlack q n m : ℝ) := (Real.sqrt_lt' hsub).mpr hdlog'
  unfold pbsConcreteError
  cast_linarith

/-! ### Concrete interactive witness indistinguishability -/

/-- Family of adaptive word-level witness-indistinguishability distinguishers with public pair
`(pk n, z n)` and claimed witness pair `(sk n, α n)`. -/
structure PbsWordWitnessDistinguisher (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) where
  /-- Public key `pk`. -/
  pk : ∀ n, F.Carrier (d n)
  /-- Info-tag group element `z`. -/
  z : ∀ n, F.Carrier (d n)
  /-- Claimed discrete logarithm of `pk`. -/
  sk : ∀ n, ZMod (F.order (d n))
  /-- Claimed discrete logarithm of `z`. -/
  α : ∀ n, ZMod (F.order (d n))
  /-- Adaptive state type passed from first to second distinguishing stage. -/
  State : ℕ → Type
  /-- First distinguishing stage receiving the signer commitment and producing `(e, state)`. -/
  query : ∀ n, PbsCommitPairWord → PMF (List Bool × State n)
  /-- Second distinguishing stage receiving `state` and signer response. -/
  distinguish : ∀ n, State n → PbsSignerRespWord → PMF Bool

/-- **Concrete ideal witness indistinguishability**: `0` advantage for all resource predicates
`Within` enforcing `sk n • g = pk n` and `α n • g = z n`. -/
theorem pbsWitnessIndistIdeal_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Resource : Type*}
    (Within : ℕ → Resource → PbsWordWitnessDistinguisher F d → Prop)
    (hValid : ∀ n r adv, Within n r adv →
      adv.sk n • F.generator (d n) = adv.pk n ∧ adv.α n • F.generator (d n) = adv.z n) :
    Game.IndistinguishableWithin
      (fun adv n => F.pbsWitnessIndistIdealGame (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n)
        (fun cm => (adv.query n (F.toPbsCommitPairWord (d n) cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => adv.distinguish n st (F.toPbsSignerRespWord (d n) resp)) false)
      (fun adv n => F.pbsWitnessIndistIdealGame (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n)
        (fun cm => (adv.query n (F.toPbsCommitPairWord (d n) cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => adv.distinguish n st (F.toPbsSignerRespWord (d n) resp)) true)
      Within (fun _ _ => 0) := by
  intro n r adv hw
  obtain ⟨hsk, hα⟩ := hValid n r adv hw
  dsimp only
  rw [F.pbsWitnessIndistIdealGame_eq (d n) hsk hα, Game.advantage_self]

/-- **Concrete word-level witness indistinguishability**: at every `n`, Mode `0` and Mode `1` of
`pbsWitnessIndistWordGame` have distinguishing advantage at most `6 / 2 ^ n` over arbitrary
resource predicates `Within` enforcing `sk n • g = pk n` and `α n • g = z n`. -/
theorem pbsWitnessIndist_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Resource : Type*}
    (Within : ℕ → Resource → PbsWordWitnessDistinguisher F d → Prop)
    (hValid : ∀ n r adv, Within n r adv →
      adv.sk n • F.generator (d n) = adv.pk n ∧ adv.α n • F.generator (d n) = adv.z n) :
    Game.IndistinguishableWithin
      (fun adv n => F.pbsWitnessIndistWordGame n (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n) (adv.query n) (adv.distinguish n) false)
      (fun adv n => F.pbsWitnessIndistWordGame n (d n) (adv.pk n) (adv.z n)
        (adv.sk n) (adv.α n) (adv.query n) (adv.distinguish n) true)
      Within (fun n _ => (6 / 2 ^ n : ℝ≥0)) := by
  intro n r adv hw
  obtain ⟨hsk, hα⟩ := hValid n r adv hw
  exact F.advantage_pbsWitnessIndistWordGame_le n (d n) hsk hα (adv.query n) (adv.distinguish n)

/-! ### Concrete adaptive two-session partial blindness and distinct-tag refutation -/

/-- Combined two-session malicious signer, hash function, tag pair `(z₀, z₁)`, and distinguisher
for computational word-level partial blindness. -/
structure PbsWordBlindnessAdversary (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) where
  /-- Public key. -/
  pk : ∀ n, F.Carrier (d n)
  /-- First-session info tag. -/
  z₀ : ∀ n, F.Carrier (d n)
  /-- Second-session info tag. -/
  z₁ : ∀ n, F.Carrier (d n)
  /-- First message word. -/
  m₀ : ℕ → List Bool
  /-- Second message word. -/
  m₁ : ℕ → List Bool
  /-- Hash function supplied to the user blinding step. -/
  H : ℕ → List Bool → List Bool
  /-- Initial signer state type. -/
  St₀ : ℕ → Type
  /-- Inter-session signer state type. -/
  St₁ : ℕ → Type
  /-- Final signer state type exposed to the distinguisher. -/
  St₂ : ℕ → Type
  /-- Arbitrary concurrent/interleaved stateful signer (no `ViewValid` requirement). -/
  signer : ∀ n, PbsWordBlindSigner (F.Carrier (d n)) (St₀ n) (St₁ n) (St₂ n)
  /-- Distinguisher receiving the signer/adversary two-session view `(chal₀, chal₁, st, sigs)`
  (excluding the user's blinding coins and swap bit). -/
  distinguish : ∀ n, PbsWordBlindnessView (St₂ n) → Game

/-- Two-session word-level partial-blindness distinguishing experiment for swap bit `b`. -/
@[expose] noncomputable def pbsTwoSessionWordExperiment (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (adv : PbsWordBlindnessAdversary F d) (b : Bool) (n : ℕ) : Game :=
  (F.pbsTwoSessionDiffTagWordView n (d n) (adv.pk n) (adv.z₀ n) (adv.z₁ n)
    (adv.m₀ n) (adv.m₁ n) (adv.H n) (adv.signer n) b).bind (adv.distinguish n)

/-- **Concrete word-level adaptive concurrent two-session partial blindness**: without any
`ViewValid` hypothesis or sequential-scheduling restriction on the signer, any resource predicate
`Within` enforcing matching info tags `z₀ = z₁` yields distinguishing advantage at most `16 / 2 ^ n`
(strictly `< 1` for `n ≥ 5`). -/
theorem pbsTwoSession_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {Resource : Type*} (Within : ℕ → Resource → PbsWordBlindnessAdversary F d → Prop)
    (hTag : ∀ n r adv, Within n r adv → adv.z₀ n = adv.z₁ n) :
    Game.IndistinguishableWithin
      (pbsTwoSessionWordExperiment F d · false)
      (pbsTwoSessionWordExperiment F d · true)
      Within (fun n _ => (16 / 2 ^ n : ℝ≥0)) := by
  intro n r adv hw
  have hz := hTag n r adv hw
  simpa only [pbsTwoSessionWordExperiment, ← hz, pbsTwoSessionWordView, pbsTwoSessionWordGame] using
    F.advantage_pbsTwoSessionWordGame_le n (d n) (adv.pk n) (adv.z₀ n) (adv.m₀ n) (adv.m₁ n)
      (adv.H n) (adv.signer n) (adv.distinguish n)

/-- Explicit concrete adversary separating `pbsTwoSessionWordExperiment` whenever `z₀ ≠ z₁`. -/
@[expose] noncomputable def pbsDiffTagAdversary (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z₀ z₁ : ∀ n, F.Carrier (d n)) : PbsWordBlindnessAdversary F d where
  pk _ := 0
  z₀ := z₀
  z₁ := z₁
  m₀ _ := []
  m₁ _ := []
  H n := F.pbsDiffTagHash (d n) (z₀ n)
  St₀ _ := Unit
  St₁ _ := List Bool
  St₂ _ := Unit
  signer n := F.pbsDiffTagSigner (d n)
  distinguish n := F.pbsDiffTagDistinguisher (d n)

/-- Exact distinguishing advantage `1` of `pbsDiffTagAdversary` whenever `z₀ n ≠ z₁ n`. -/
theorem advantage_pbsDiffTagAdversary_eq_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {z₀ z₁ : ∀ n, F.Carrier (d n)} {n : ℕ} (hz : z₀ n ≠ z₁ n) :
    Game.advantage
      (pbsTwoSessionWordExperiment F d (pbsDiffTagAdversary F d z₀ z₁) false n)
      (pbsTwoSessionWordExperiment F d (pbsDiffTagAdversary F d z₀ z₁) true n) = 1 :=
  F.advantage_pbsDiffTag_eq_one n (d n) hz

/-- **Concrete refutation of distinct-tag partial blindness**: for any resource predicate `Within`
satisfied at `(n, r)` by `pbsDiffTagAdversary` with `z₀ n ≠ z₁ n` and bound `ε n r < 1`, concrete
partial blindness fails. -/
theorem not_pbsDiffTag_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {z₀ z₁ : ∀ n, F.Carrier (d n)} {Resource : Type*}
    {Within : ℕ → Resource → PbsWordBlindnessAdversary F d → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hz : z₀ n ≠ z₁ n)
    (hw : Within n r (pbsDiffTagAdversary F d z₀ z₁)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (pbsTwoSessionWordExperiment F d · false)
        (pbsTwoSessionWordExperiment F d · true) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r (pbsDiffTagAdversary F d z₀ z₁) hw ?_
  rwa [advantage_pbsDiffTagAdversary_eq_one F d hz]

/-! ### Concrete `(clock, q, pkLen)` ROM forking reduction -/

section ConcreteForkPass

private abbrev encPbsConcretePassArgs : ((ℕ × ℕ × ℕ) × PbsForkPassInput) ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary)) encPbsForkPassInput

private theorem encPbsConcretePassArgs_banks_length_le
    (args : (ℕ × ℕ × ℕ) × PbsForkPassInput) :
    (encPbsForkBanks args.2.banks).length ≤ (encPbsConcretePassArgs args).length := by
  enc_len [encPbsConcretePassArgs, encPbsForkPassInput_apply]

private noncomputable def pbsConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (d : F.Desc)
    (args : (ℕ × ℕ × ℕ) × PbsForkPassInput) : ProbComp (ℕ × List Bool × PbsSignatureWord) :=
  let ((clock, q, pkLen), inp) := args
  pbsForkFinish F d inp.publicKey inp.banks.answers <$>
    concreteForkRun machine SchnorrForkState.used (pbsForkStep inp.banks) ⟨[], [], 0, 0⟩
      pkLen clock q inp.secParam inp.publicKey inp.tape

private theorem isPPTOn_pbsConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encProd F.encDesc encPbsConcretePassArgs)
      (encProd encUnary (encProd encBits encPbsSignatureWord))
      (fun (d, args) => pbsConcreteForkPass F machine d args) := by
  have _ := computableInPolyTime_pbsForkStep
  have _ : IsPPTOn encPbsConcretePassArgs
      (encProd (encProd encBits encBits) encSchnorrForkState)
      (fun ((clock, q, pkLen), inp) =>
        concreteForkRun machine SchnorrForkState.used (pbsForkStep inp.banks) ⟨[], [], 0, 0⟩
          pkLen clock q inp.secParam inp.publicKey inp.tape) :=
    isPPTOn_concreteForkRun machine (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun a st => PbsForkInvariant a.2.banks st) (fun _ _ => by simp) 60 1 fun a req st hst => by
        obtain ⟨hinv, _, hgrowth⟩ := forkInvariant_pbsForkStep a.2.banks req st hst
        have hbanks := encPbsConcretePassArgs_banks_length_le a
        rw [pow_one]
        exact ⟨hinv, by omega⟩
  realize_ppt [pbsConcreteForkPass, pbsForkFinish]

private theorem run_interpret_handler_concreteForge (F : PrimeOrderGroupFamily) {m k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (pkLen clock q n : ℕ) (d : F.Desc) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (st : PbsTypedState F m d) :
    let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
    (OracleComp.interpret
        (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
        ((F.pbsDecodedForger d
          (concreteCoinForger machine (encBitString m) pkLen clock q n)).forge y coins)).run st =
      Prod.map (Prod.map id (fun rawSig =>
        let sigW := decoderPbsSignatureWord.decode rawSig
        ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))) id <$>
        (OracleComp.interpret (pbsTypedRawStep F d)
          (concreteRawProg machine pkLen q n pkz coins)).run st := by
  intro pkz
  unfold pbsTypedRawStep
  simp only [pbsDecodedForger, concreteCoinForger_forge_eq_interpret_concreteRawProg,
    OracleComp.interpret_map, OracleComp.interpret_interpret, StateT.run_map]
  rfl

private theorem eval_pbsConcreteForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (n clock q pkLen : ℕ) (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d)
    (coins : List Bool) (hcoins : coins.length = clock)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : q ≤ trs.length) (answers : Fin (q + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (pbsConcreteForkPass F machine d
        ((clock, q, pkLen), ⟨n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2), coins,
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩⟩)) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          (F.pbsDecodedForger d (concreteCoinForger machine (encBitString m) pkLen clock q n)))
        (y, coins, trs) answers)) := by
  let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
  rw [pbsConcreteForkPass,
    concreteForkRun_eq_run_interpret machine SchnorrForkState.used (pbsForkStep _)
      (pbsForkStep_used _) rfl pkLen clock q n pkz coins hcoins.le]
  exact eval_pbsForkPass_of_raw F d hm
    (F.pbsDecodedForger d (concreteCoinForger machine (encBitString m) pkLen clock q n))
    y coins trs htrs answers default (concreteRawProg machine pkLen q n pkz coins)
    (isQueryBounded_concreteRawProg machine pkLen q n pkz coins)
    (run_interpret_handler_concreteForge F machine pkLen clock q n d y coins)

end ConcreteForkPass

section ConcreteAdversary

private noncomputable def pbsConcreteForkPairFromKey (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (params : ℕ × ℕ × ℕ) (n : ℕ) (d : F.Desc) (pkz : List Bool) (coin : Bool) :
    ProbComp (List Bool) := do
  let tape ← BitString.sampleList params.1
  let transcripts ← OracleComp.replicate (params.2.1 + params.2.1)
    (pbsSampledTranscript F n d pkz (width n))
  let answers ← OracleComp.replicate (params.2.1 + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (params.2.1 + 1) (BitString.sampleList (width n))
  let first ← pbsConcreteForkPass F machine d (params, ⟨n, pkz, tape, ⟨transcripts, answers⟩⟩)
  let second ← pbsConcreteForkPass F machine d
    (params, ⟨n, pkz, tape,
      ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩)
  return F.pbsForkOutput d coin answers answers' first second

private noncomputable def pbsConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (args : (ℕ × ℕ × ℕ) × ℕ × F.Desc × List Bool) : ProbComp (List Bool) := do
  let (params, (n, d, uWord)) := args
  let coinWord ← BitString.sampleList 1
  let coin := coinWord == [true]
  let β ← F.sampleExp n d
  let vWord := F.smul (d, β, F.encode d (F.generator d))
  let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
  pbsConcreteForkPairFromKey F machine width params n d pkz coin

/-- **Concrete parameter-indexed two-branch forking discrete-logarithm adversary** backed by
an explicit `MultiTapePTM` machine `machine` (run for at most `clock` steps via `args.2.tape.take
clock`, without an external halting hypothesis), query budget `q`, and key-pair length `pkLen`. -/
noncomputable def pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock q pkLen : ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  pbsConcreteForkCore F machine width ((clock, q, pkLen), (n, input))

attribute [local fun_prop] IsPPTOn.replicate PrimeOrderGroupFamily.isPPTOn_sampleExp

private theorem isPPTOn_pbsConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput)
      encBits (pbsConcreteForkCore F machine width) := by
  have _ := F.computableInPolyTime_pbsForkOutput
  have hpair : IsPPTOn
      (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd encUnary (encProd F.encDesc (encProd encBits encBool))))
      encBits
      (fun (params, n, d, pkz, coin) =>
        pbsConcreteForkPairFromKey F machine width params n d pkz coin) := by
    have _ : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encPbsForkTranscript
        (fun p => pbsSampledTranscript F p.1 p.2.1 p.2.2 (width p.1)) := by
      have _ := F.isPPTOn_pbsSampledTranscript
      realize_ppt
    have _ := isPPTOn_pbsConcreteForkPass F machine
    realize_ppt [pbsConcreteForkPairFromKey]
  realize_ppt [pbsConcreteForkCore]

/-- **Parameter-independent polynomial runtime bound** for `pbsConcreteForkingAdversary`:
constants `(C, D)` depend only on `(F, machine, width)` and hold for every `(clock, q, pkLen)`.
Per `#5285`, `ComputesInTimeOn` charges halting step counts without bounding the realizing
machine's finite-control size `(k, |Control|)` inside `∀ clock q pkLen`. -/
theorem exists_computesInTimeOn_pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ C D : ℕ, ∀ clock q pkLen : ℕ,
      ComputesInTimeOn F.encDiscreteLogInput encBits
        (fun (n, d, pk) =>
          C * (n + (F.encDesc d).length + pk.length + clock + q + pkLen + 1) ^ D)
        (fun (n, d, pk) =>
          F.pbsConcreteForkingAdversary machine width clock q pkLen n (d, pk)) :=
  F.exists_computesInTimeOn_of_isPPTOn_tripleUnary _ (isPPTOn_pbsConcreteForkCore F machine hwidth)

end ConcreteAdversary

section ConcreteSecurity

/-- **Uniform strict PPT certificate** for `pbsConcreteForkingAdversary`. -/
@[program_certificate]
theorem isPPTOn_pbsConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) (clock q pkLen : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input =>
        F.pbsConcreteForkingAdversary machine width clock q pkLen input.1 input.2) := by
  have _ := isPPTOn_pbsConcreteForkCore F machine hwidth
  realize_ppt [pbsConcreteForkingAdversary]

private theorem coe_pbsConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) :
    (pbsConcreteError q n m ε_DL : ℝ) =
      ((9 * q + 2 : ℕ) : ℝ) / 2 ^ n + ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / 2 ^ m +
        √(((q : ℝ) + 1) * (2 * (ε_DL : ℝ) + 2 / 2 ^ n)) := by
  unfold pbsConcreteError pbsSlack
  push_cast
  rfl

private theorem keyGen_length_le_of_pair_le (F : PrimeOrderGroupFamily) (n pkLen m : ℕ)
    (d : F.Desc)
    (hpk : ∀ u v : F.Carrier d,
      (encPbsKeyPairWord (F.encode d u, F.encode d v)).length ≤ pkLen) :
    ∀ keys ∈ (F.pbsStaticInfoNativeROMScheme n d m).keyGen.support, keys.1.length ≤ pkLen := by
  intro keys hkeys
  unfold pbsStaticInfoNativeROMScheme pbsStaticInfoEncodedROMScheme pbsStaticInfoKeyGen at hkeys
  simp only [ProbComp.eval_bind, eval_schnorrSigKeyGen, ProbComp.eval_pure] at hkeys
  supp_cases hkeys with ⟨_, ⟨x, -, rfl⟩, _, ⟨α, -, rfl⟩, rfl⟩
  exact hpk (x • F.generator d) (α • F.generator d)

/-- **Unblinded static-info concrete ROM EUF-CMA bound** for `pbsStaticInfoNativeROMScheme`
(not interactive OMUF; `#5293`): any oracle adversary realized within `clock` steps and `q` oracle
calls on key-pair words up to length `pkLen` has EUF-CMA success probability at most
`pbsConcreteError q n (width n) ε_DL`, where `ε_DL` is the success probability of
`pbsConcreteForkingAdversary machine width clock q pkLen` on `d`. -/
theorem succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le
    (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (n clock q pkLen : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (hpk : ∀ u v : F.Carrier d,
      (encPbsKeyPairWord (F.encode d u, F.encode d v)).length ≤ pkLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hq : ∀ pkz : List Bool, pkz.length ≤ pkLen → (adv pkz).IsQueryBounded q)
    (hadv : ∀ pkz : List Bool, pkz.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pkz) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pkz))) s) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.pbsStaticInfoNativeROMScheme n d (width n)) adv) ≤
      pbsConcreteError q n (width n) (Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure d)
          (F.pbsConcreteForkingAdversary machine width clock q pkLen) n)) := by
  let A := concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have heq := wordEufCmaGame_eq_concreteCoinForger (encBitString (width n))
    (F.pbsStaticInfoNativeROMScheme n d (width n)) machine
    (keyGen_length_le_of_pair_le F n pkLen (width n) d hpk) hq hadv
  have hcall := callBounded_concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (F.closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme n d hm A hcall)))
  have hforgery := F.succProbability_eufCmaGame_pbsWordROMScheme_twoPass_le n clock q q (width n)
    d hm (F.pbsDecodedForger d A).forge (F.callBounded_pbsDecodedForger d hcall)
    (fun pkz tape banks =>
      pbsConcreteForkPass F machine d ((clock, q, pkLen), ⟨n, pkz, tape, banks⟩))
    (pbsConcreteForkPairFromKey F machine width (clock, q, pkLen) n d)
    (fun _ _ => rfl)
    (F.pbsConcreteForkingAdversary machine width clock q pkLen n)
    (fun _ => rfl)
    (fun y tape hcoins trs htrs answers default =>
      eval_pbsConcreteForkPass F machine n clock q pkLen d hm y tape hcoins trs (by omega)
        answers default)
  have hq_le : (q * (q + q) : ℝ) / F.order d ≤ q * (q + q) / 2 ^ width n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hm)
  rw [← NNReal.coe_le_coe, coe_pbsConcreteError, heq]
  have hδ : ((((3 * q + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
      (3 * q + 2 : ℝ) / 2 ^ n := by push_cast; ring
  rw [hδ] at hworld
  have hnum1 : ((9 * q + 2 : ℕ) : ℝ) / 2 ^ n =
      (q + q : ℝ) * (3 / 2 ^ n) + (3 * q + 2 : ℝ) / 2 ^ n := by push_cast; ring
  have hnum2 : ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / 2 ^ width n =
      (q * (q + q) : ℝ) / 2 ^ width n + (q + 1 : ℝ) / 2 ^ width n := by push_cast; ring
  change (Game.succProbability (eufCmaGame (F.pbsWordROMScheme d hm)
    (F.pbsDecodedForger d A)) : ℝ) ≤ _ at hforgery
  simp only [discreteLogGame] at hforgery ⊢
  linarith

/-- **Unblinded static-info one-shot concrete forking reduction** from any halting oracle machine
specification `ComputesOracleInTime (encProd encBits encBits) t adv` on
`pbsStaticInfoNativeROMScheme` (not interactive OMUF; `#5293`) across all security parameters `n`
and clocks `clock` covering `t n m` for `m ≤ pkLen n`. Per `#5285`, the realizing machine inside
`ComputesInTimeOn` is quantified under `∀ n clock` without control-size bounds. -/
theorem exists_pbsConcreteForkingReduction_of_computesOracleInTime (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width q pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u v : F.Carrier (description n)),
      (encPbsKeyPairWord (F.encode (description n) u, F.encode (description n) v)).length ≤
        pkLen n)
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv)
    (hq : ∀ n (pkz : List Bool), pkz.length ≤ pkLen n → (adv n pkz).IsQueryBounded (q n)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (C D : ℕ),
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C * (n' + (F.encDesc d').length + pk'.length + clock + q n + pkLen n + 1) ^ D)
          (fun (n', d', pk') =>
            F.pbsConcreteForkingAdversary machine width clock (q n) (pkLen n) n' (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits
          (fun input =>
            F.pbsConcreteForkingAdversary machine width clock (q n) (pkLen n) input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (adv n)) ≤
          pbsConcreteError (q n) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure (description n))
              (F.pbsConcreteForkingAdversary machine width clock (q n) (pkLen n)) n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨C, D, htime⟩ := F.exists_computesInTimeOn_pbsConcreteForkingAdversary machine hwidth
  refine ⟨k, Control, hfin, machine, C, D, fun n clock hclock => ?_⟩
  refine ⟨htime clock (q n) (pkLen n),
    F.isPPTOn_pbsConcreteForkingAdversary machine hwidth clock (q n) (pkLen n),
    F.succProbability_wordEufCmaGame_pbsStaticInfoNativeROMScheme_le machine width n clock (q n)
      (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n)
      fun pkz hpkz State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach (n, pkz) State oracle s
  rw [hlaw, ← run_interpret_runOracle_eq_of_halted machine oracle _ (hclock pkz.length hpkz) s
    hhalt]

/-- **Concrete-to-asymptotic EUF-CMA bridge**: concrete `WithinDiscreteLogControl` bounds with
negligible error along polynomially bounded `ControlProfile`s imply asymptotic unblinded
static-info `ROMSignature.EUFCMA` for `pbsStaticInfoNativeROMScheme` (not interactive OMUF;
`#5293`). -/
theorem eufCma_pbsStaticInfoNativeROMScheme_of_discreteLogControlWithin (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {ε_DL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame (fun k => PMF.pure (description k)))
      (F.WithinDiscreteLogControl) ε_DL)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_DL n b) :
    EUFCMA (fun n => encBitString (width n))
      (fun n => F.pbsStaticInfoNativeROMScheme n (description n) (width n)) :=
  DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme (F.discreteLog_of_controlWithin hdlog hneg)
    hdescription hwidth hwq hchallenge

end ConcreteSecurity

/-! ### Explicit `1`-query fixed-group concrete refutation -/

section ConcreteRefutation

/-- `pbsConstGroupForger` makes at most `1` external random-oracle query on every input key word. -/
theorem withinAllQueries_pbsConstGroupForger (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (width : ℕ → ℕ) (n : ℕ) :
    Game.WithinAllQueries n 1 (F.pbsConstGroupForger d₀ width) := by
  intro pkz
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0

/-- Exact forgery probability `1` for `pbsConstGroupForger` on constant group `d₀`. -/
theorem wordEufCmaGame_pbsConstGroupForger_eq_one (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (width : ℕ → ℕ) (n : ℕ) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n d₀ (width n)) (F.pbsConstGroupForger d₀ width n)) = 1 :=
  Game.succProbability_eq_one_iff.mpr (F.wordEufCmaGame_pbsConstGroupForger_eq_true d₀ width n)

/-- **Concrete fixed-group EUF-CMA refutation**: for any resource predicate `Within` satisfied at
`(n, r)` by `pbsConstGroupForger` with error bound `ε n r < 1`, concrete `Game.SuccWithin` fails
over any fixed constant group description `d₀`. -/
theorem not_wordEufCma_pbsStaticInfo_succWithin_const_group (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (width : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (F.pbsConstGroupForger d₀ width)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun forger k => wordEufCmaGame (encBitString (width k))
          (F.pbsStaticInfoNativeROMScheme k d₀ (width k)) (forger k))
        Within ε := by
  refine Game.SuccWithin.not_of_lt n r (F.pbsConstGroupForger d₀ width) hwithin ?_
  rwa [F.wordEufCmaGame_pbsConstGroupForger_eq_one d₀ width n]

/-- **Runtime-unbounded `1`-query refutation**: since `Game.WithinAllQueries` imposes no running
time bound, no error bound satisfying `ε n 1 < 1` at any parameter `n` holds for
`pbsStaticInfoNativeROMScheme` (unlike the PPT constant-group break
`not_eufCma_pbsStaticInfo_const_group`, this runtime-unbounded break applies to arbitrary group
schedules, instantiated here at fixed constant `d₀`). -/
theorem not_wordEufCma_pbsStaticInfo_withinAllQueries_const_group (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (width : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 1 < 1) :
    ¬ Game.SuccWithin
        (fun forger k => wordEufCmaGame (encBitString (width k))
          (F.pbsStaticInfoNativeROMScheme k d₀ (width k)) (forger k))
        Game.WithinAllQueries ε :=
  F.not_wordEufCma_pbsStaticInfo_succWithin_const_group d₀ width
    (F.withinAllQueries_pbsConstGroupForger d₀ width n) hlt

end ConcreteRefutation

end Cslib.Crypto.PrimeOrderGroupFamily
