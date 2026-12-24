/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.Defs
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSign
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtractor
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtract
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkReplay
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level LSAG unforgeability and linkability in the random-oracle model

This module formalizes an **unregistered intermediate step** toward Liu, Wei, and Wong (*Linkable
Spontaneous Anonymous Group Signature for Ad Hoc Groups*, ACISP 2004, tracked in `#5293`, `#640`),
re-exporting the word-level ROM definitions, adaptive ideal-signing closeness, standalone PPT
ideal sampler, and length bounds from:

* `CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.Defs`: shared ROM handlers,
  ideal signing, and EUF-CMA / witnessed `t`-linkability security games.
* `CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSign`: adaptive
  ideal-signing closeness (`closeTo_bind_lsagRestrictedWordROHandler_ideal`) and key-generation
  closeness (`closeTo_lsagKeysGen_ideal`), backed by private proof modules `IdealSignCache`,
  `IdealSignSim`, and `IdealGame`.
* `CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtractor`: standalone
  strict-PPT ideal signing sampler (`lsagSampleIdealSign`) and public request/input length
  bounds, backed by private proof modules `ForkMachine`, `ForkVerify`, and `ForkBanks`.
* `CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkWalk`, `ForkProg`,
  `ForkExtract`, and `ForkReplay` (proof-side): verification-walk invariants, typed forking
  program (`lsagTypedForkProg`), `runWithAnswers` correspondence, two-equation discrete-logarithm
  extraction, and simulation-bank equivalence.

This top-level module defines the strict-PPT two-pass discrete-logarithm extractor
(`lsagGenericDLAdversary`, `isPPTOn_lsagGenericDLAdversary`), completes the unified game-to-fork
reduction over `LSAGGameSpec`, and proves both non-asymptotic bounds
(`lsagEufCmaGame_succProb_le`, `lsagLinkabilityGame_succProb_le`) and asymptotic security under
`DiscreteLog` (`DiscreteLog.lsagFixedBaseHonestRingEufCmaSecure`,
`DiscreteLog.lsagFixedBaseWitnessedLinkableSecure`).

## Scope and fixed-order groups

* **Growing-order requirement for asymptotic theorems:**
  `DiscreteLog.lsagFixedBaseHonestRingEufCmaSecure` and
  `DiscreteLog.lsagFixedBaseWitnessedLinkableSecure` are asymptotic (`Negligible`) theorems over
  a growing-order `DecodablePrimeOrderGroupFamily` (such as `schnorrDecodableGroups` with
  `2 ^ chalBits n ≤ F.order d` and `Negligible (1 / 2 ^ chalBits n)`). On any fixed-order curve
  (`setup := fun _ => PMF.pure d₀`, including `ristretto255DecodableGroupFamily`,
  `P256.p256DecodableGroupFamily`, and `P384.p384DecodableGroupFamily`), `DiscreteLog`,
  `hchal_ord ∧ hchal_neg`, and both asymptotic `Negligible` conclusions are provably `False` (see
  `not_lsagFixedBaseHonestRingEufCmaSecure_of_smallOrder` and
  `not_lsagFixedBaseHonestRingEufCmaSecure_of_zeroQueryChallenge` in
  `CslibFrontier.Crypto.Computational.LinkableRingSig.Concrete`).
* **Non-asymptotic reductions and fixed-curve scope:** Pointwise non-asymptotic reductions are
  given by `lsagEufCmaGame_succProb_le` and `lsagLinkabilityGame_succProb_le`, lifted in
  `CslibFrontier.Crypto.Computational.LinkableRingSig.Concrete` to zero-existential
  `Game.SuccWithin` transfers (`lsagEufCma_succWithin_of_withinDiscreteLogControl`,
  `lsagLinkability_succWithin_of_withinDiscreteLogControl`) taking an explicit `ControlProfile` `B`
  and to hoisted growing-family transfers (`exists_lsagEufCma_succWithin_of_machine`,
  `exists_lsagLinkability_succWithin_of_machine`). Obtaining non-vacuous `< 1` concrete security on
  fixed-order curves requires explicit quantitative bounds on `B` strictly below `F.order ()`
  (tracked in `#5285`) or a bounded-width concrete model, rather than an unquantified existential
  `PolynomiallyBounded B.profile`.
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal DecodablePrimeOrderGroupFamily
open Cslib.Encoding Cslib.Probability
open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encNat encUnary ofBits)

/-- Pre-sampled key/index/coin-tape record drawn in the first stage of `lsagGenericDLAdversary`. -/
@[ext]
private structure LSAGSampledKeys where
  /-- Guessed honest-key embedding position `iTarget`. -/
  iTarget : ℕ
  /-- Tag-base exponent `β`. -/
  beta : ℕ
  /-- Sampled honest key exponents. -/
  sks : List ℕ
  /-- Saved random coin tape for the adversary machine. -/
  tape : List Bool
  deriving DecidableEq

/-- Framed word encoding of `LSAGSampledKeys`. -/
private enc_structure encLSAGSampledKeys : LSAGSampledKeys where
  iTarget : encUnary, beta : encNat, sks : (encList encNat), tape : encBits

/-- Pre-sampled simulation banks, answer tapes, and fork-index guesses drawn in the second stage
of `lsagGenericDLAdversary`. -/
@[ext]
private structure LSAGSampledBanks where
  /-- Pre-sampled `Sign` simulation banks. -/
  simBanks : List WordLSAGSignBank
  /-- First-pass external `Hash` answer tape. -/
  answers : List (List Bool)
  /-- Second-pass replacement external `Hash` answer tape. -/
  answers' : List (List Bool)
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGSampledBanks`. -/
private enc_structure encLSAGSampledBanks : LSAGSampledBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits),
  answers' : (encList encBits), kStarGuess : encUnary, qNextGuess : encUnary

namespace DecodablePrimeOrderGroupFamily

/-- Sample target index, tag-base exponent, honest key exponents, and adversary coin tape. -/
private noncomputable def lsagSampleKeys (F : DecodablePrimeOrderGroupFamily)
    (ringSize coinBudget : ℕ → ℕ) (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledKeys := do
  let iTarget ← ProbComp.sampleDyadicIndex (ringSize n)
  let beta ← F.sampleExp n d
  let sks ← OracleComp.replicate (ringSize n) (F.sampleExp n d)
  (fun tape => (⟨iTarget, beta, sks, tape⟩ : LSAGSampledKeys)) <$>
    BitString.sampleList (coinBudget n)

/-- Sample simulation banks, two external `Hash` answer tapes, and fork-index guesses. -/
private noncomputable def lsagSampleBanks (F : DecodablePrimeOrderGroupFamily)
    (chalBits Q_adv ringMax maxVerify Q_fork : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledBanks := do
  let simBanks ← OracleComp.replicate (Q_adv n)
    (F.lsagSampleBank n d (chalBits n) (ringMax n))
  let answers ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let answers' ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let kStarGuess ← ProbComp.sampleDyadicIndex (maxVerify n)
  (fun qNextGuess => (⟨simBanks, answers, answers', kStarGuess, qNextGuess⟩ : LSAGSampledBanks)) <$>
    ProbComp.sampleDyadicIndex (Q_fork n)

/-- Generic two-pass forking discrete-logarithm extractor targeting EUF-CMA (`isLink = false`) or
`t`-linkability (`isLink = true`) adversaries over explicit step and query budgets. -/
noncomputable def lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (n : ℕ) (du : F.Desc × List Bool) : ProbComp (List Bool) := do
  let keys ← F.lsagSampleKeys ringSize coinBudget n du.1
  let banks ← F.lsagSampleBanks chalBits Q_adv ringMax maxVerify Q_fork n du.1
  F.lsagTwoForkPasses isLink machine c dm pubC pubD
    (F.lsagBuildForkContext n du.1 (chalBits n) du.2
      keys.beta keys.iTarget (maxVerify n) banks.kStarGuess banks.qNextGuess keys.sks)
    keys.tape banks.simBanks banks.answers banks.answers'

/-- `lsagGenericDLAdversary` is uniform strict PPT (`IsPPTOn`) on `F.encDiscreteLogInput`
whenever all ring, challenge, query, verification, and coin-budget schedules are polynomial-time
computable. -/
theorem isPPTOn_lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hQadv : ComputableInPolyTime Q_adv encUnary encUnary)
    (hrmax : ComputableInPolyTime ringMax encUnary encUnary)
    (hmver : ComputableInPolyTime maxVerify encUnary encUnary)
    (hQfork : ComputableInPolyTime Q_fork encUnary encUnary)
    (hcoins : ComputableInPolyTime coinBudget encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax maxVerify
        Q_fork coinBudget machine c dm pubC pubD x.1 x.2) := by
  have _ := F.isPPTOn_lsagSampleBank
  have _ := F.isPPTOn_lsagGenericForkPass isLink machine c dm pubC pubD
  have _ := @Cslib.Probability.isPPTOn_sampleDyadicIndex
  realize_ppt [lsagGenericDLAdversary, lsagSampleKeys, lsagSampleBanks, lsagTwoForkPasses,
    lsagBuildForkContext]

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Unified game specification for EUF-CMA and witnessed linkability -/

/-- Bundled interface parameterizing the shared game-to-fork reduction across EUF-CMA
(`isLink = false`) and witnessed `t`-linkability (`isLink = true`). -/
private structure LSAGGameSpec where
  isLink : Bool
  Out : Type
  Ver : Type
  encOut : Out ↪ List Bool
  decOut : Decoder encOut
  sigsOf : Out → List WordLSAGForge
  verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver
  verOkOf : Ver → Bool
  accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool
  acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool
  acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool
  haccFunc : ∀ d pkList out st ver,
    accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver
  haccEq : ∀ d pkList out st ver,
    accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver)
  hverEq : ∀ out m d hWord tbl,
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
      tbl).map (fun r => (r.1.all id, r.2))
  hselAcc : ∀ ctx out st,
    ctx.tagBase = F.encode ctx.desc ((ctx.beta : ZMod (F.order ctx.desc)) • F.generator ctx.desc) →
    (∀ fg ∈ sigsOf out,
      F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
    acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
    let sel := F.lsagSelectTarget isLink ctx (encOut out) st
    sel.preOk = true ∧ sel.verifySigs = sigsOf out ∧ 0 < sel.target.ring.length
  haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false
  hlenVer : ∀ out, lsagTotalVerifyLen (sigsOf out) ≤ (encOut out).length

private theorem ring_length_le_lsagTotalVerifyLen_of_mem {sigs : List WordLSAGForge}
    {fg : WordLSAGForge} (hmem : fg ∈ sigs) :
    fg.ring.length ≤ lsagTotalVerifyLen sigs := by
  induction sigs with
  | nil => cases hmem
  | cons hd rest ih =>
    have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
      simp [lsagTotalVerifyLen_eq_sum]
    rw [hsum]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact (ih hrest).trans (Nat.le_add_left _ _)

private theorem le_dyadicSize_mul_bind {bound t : ℕ} (ht : t < bound) (f : ℕ → PMF Bool) :
    f t true ≤ (dyadicSize bound : ℝ≥0∞) *
      ((ProbComp.eval (ProbComp.sampleDyadicIndex bound)).bind f) true := by
  have h1 : (dyadicSize bound : ℝ≥0∞)⁻¹ * f t true ≤
      ((ProbComp.eval (ProbComp.sampleDyadicIndex bound)).bind f) true := by
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (⟨t, lt_trans ht (Probability.lt_dyadicSize bound)⟩ :
      Fin (dyadicSize bound)))
    simp [PMF.uniformOfFintype_apply]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ≥0∞) ≤ dyadicSize bound)
  rwa [← mul_assoc, ENNReal.mul_inv_cancel
    (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos bound).ne') (ENNReal.natCast_ne_top _),
    one_mul] at h2

private theorem bind_apply_le_const_mul {α : Type} (μ : PMF α) (f g : α → PMF Bool)
    (C : ℝ≥0∞) (h : ∀ a ∈ μ.support, f a true ≤ C * g a true) :
    (μ.bind f) true ≤ C * (μ.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · calc μ a * f a true ≤ μ a * (C * g a true) := mul_le_mul_of_nonneg_left (h a ha) (by positivity)
      _ = C * (μ a * g a true) := mul_left_comm _ _ _

private theorem lsagVerifyWord_mapM_singleton_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (tbl : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) tbl).map (fun r => (r.1, r.2)) =
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      ([fg].mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) tbl).map
      (fun r => (r.1.all id, r.2)) := by
  have hm : ([fg].mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) =
      (fun b => [b]) <$> F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig := by
    simp [List.mapM_cons, List.mapM_nil, bind_pure_comp]
  rw [hm, ProbOracleComp.runWith_map, PMF.map_comp]
  dsimp only [Function.comp_def, Prod.map]
  simp only [id_eq, List.all_cons, List.all_nil, Bool.and_true]

private noncomputable def lsagEufCmaSpec : F.LSAGGameSpec where
  isLink := false
  Out := WordLSAGForge
  Ver := Bool
  encOut := encWordLSAGForge
  decOut := decoderWordLSAGForge
  sigsOf := fun fg => [fg]
  verifyProg := fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig
  verOkOf := id
  accept := fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok
  acceptBool := fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok
  acceptFunc := fun _ => lsagEufCmaAcceptFunc
  haccFunc := fun _ _ _ _ _ => rfl
  haccEq := fun _ _ _ _ _ => rfl
  hverEq := fun fg m d hWord tbl => F.lsagVerifyWord_mapM_singleton_eq d m hWord fg tbl
  hselAcc := fun ctx fg st _ hfmt hacc =>
    F.lsagSelectTarget_of_eufCmaAccept ctx fg st (hfmt fg (List.mem_singleton_self _)) hacc
  haccFalse := fun _ pkList fg st => lsagEufCmaAccept_false pkList fg st
  hlenVer := lsagTotalVerifyLen_le_encForge

private noncomputable def lsagLinkabilitySpec : F.LSAGGameSpec where
  isLink := true
  Out := WordLSAGLinkOut
  Ver := List Bool
  encOut := encWordLSAGLinkOut
  decOut := decoderWordLSAGLinkOut
  sigsOf := WordLSAGLinkOut.sigs
  verifyProg := F.lsagVerifyListProg
  verOkOf := fun v => v.all id
  accept := fun d pkList out st ver => F.lsagLinkabilityAcceptOk d pkList out st (ver.all id)
  acceptBool := fun d pkList out st ok => F.lsagLinkabilityAcceptOk d pkList out st ok
  acceptFunc := fun d pkList out st ver =>
    F.lsagLinkabilityAcceptFunc d pkList out st (ver.all id)
  haccFunc := fun _ _ _ _ _ => rfl
  haccEq := fun _ _ _ _ _ => rfl
  hverEq := fun _ _ _ _ _ => rfl
  hselAcc := fun ctx out st htb hfmt hacc => by
    have hall : (out.sigs.all fun _ : WordLSAGForge => true) = true :=
      List.all_eq_true.mpr fun _ _ => rfl
    exact F.lsagSelectTarget_of_linkAccept ctx out st htb hfmt
      (by simpa only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, List.length_map,
        beq_self_eq_true, Bool.and_true, List.all_map, Function.comp_def, id_eq, hall] using hacc)
  haccFalse := fun _ _ _ _ => by simp [lsagLinkabilityAcceptOk]
  hlenVer := lsagTotalVerifyLen_le_encLinkOut

/-! ### Ideal-game to typed forking reduction -/

private theorem lsagTypedVerifyList_accept_eq (spec : F.LSAGGameSpec)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (out : spec.Out) (runSt : WordLSAGForkState) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (spec.verifyProg out m d hWord) (lsagForkEraseState runSt).table).bind
        (fun ver => PMF.pure (spec.accept d pkList out (lsagForkEraseState runSt) ver.1)) =
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyList d m hWord runSt.table runSt.hashCount (spec.sigsOf out))).bind
        (fun ver => PMF.pure (spec.acceptBool d pkList out (lsagForkEraseState runSt) ver.ok)) := by
  have h1 := congrArg (fun μ => μ.bind fun ver =>
      PMF.pure (spec.acceptBool d pkList out (lsagForkEraseState runSt) ver.1))
    ((spec.hverEq out m d hWord (lsagForkEraseState runSt).table).trans
      (by
        simpa only [Bool.true_and, lsagForkEraseState] using (F.lsagTypedVerifyList_interpret_eq d m
          hWord (spec.sigsOf out) ⟨true, runSt.table, runSt.hashCount⟩).symm))
  simpa only [lsagTypedVerifyList, PMF.bind_map, Function.comp_def, spec.haccEq] using h1

private def lsagGameCoreProg (spec : F.LSAGGameSpec) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) Bool := do
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  let run ← (OracleComp.interpret
    (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
    (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
    (F.lsagReplayCore M ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩
  let out := spec.decOut.decode run.1
  let sigs := spec.sigsOf out
  if decide (run.1 = spec.encOut out) && decide (lsagTotalVerifyLen sigs ≤ maxVerify) then
    let ver ← F.lsagTypedVerifyList ctx.desc m ctx.tagBase run.2.table run.2.hashCount sigs
    return spec.acceptBool ctx.desc ctx.pkList out (lsagForkEraseState run.2) ver.ok
  else
    return false

private theorem isQueryBounded_lsagGameCoreProg (spec : F.LSAGGameSpec) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify : ℕ) (hadv : M.stepBudget n ≤ Q_adv)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    (F.lsagGameCoreProg spec M n m ringSize Q_adv maxVerify s).IsQueryBounded
      (Q_adv + maxVerify) := by
  unfold lsagGameCoreProg
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  have hrep : ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
        (F.lsagReplayCore M ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩).IsQueryBounded Q_adv :=
    ((F.isQueryBounded_lsagReplayCore M ctx s.tape).mono hadv).run_interpret
      (fun q st => F.isQueryBounded_lsagTypedForkStep ctx (List.ofFn s.simBanks) m q st)
      ⟨[], [], [], 0, 0, 0⟩
  refine hrep.bind fun run => ?_
  dsimp only
  split_ifs with hguard
  · have hle : lsagTotalVerifyLen (spec.sigsOf (spec.decOut.decode run.1)) ≤ maxVerify := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact hguard.2
    exact ((F.isQueryBounded_lsagTypedVerifyList _ m _ run.2.table run.2.hashCount _).mono
      hle).bind fun _ => .pure _ 0
  · exact .pure _ maxVerify

private theorem lsag_interpret_gameCoreProg_eq (spec : F.LSAGGameSpec)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool spec.Out}
    (M : LSAGReplayMachine) (n m ringSize ringMax : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F, a.1 = n →
      (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ M.pubC * (a.1 + 1) ^ M.pubD →
      M.RunsProgram spec.encOut program a)
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin ringSize → ZMod (F.order d))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
      List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ M.pubC * (n + 1) ^ M.pubD)
    (hqSat : ∀ tape, (F.lsagReplayCore M
      (F.lsagTypedSeedCtx n (M.stepBudget n)
        (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
          LSAGTypedSeed F m ringSize (M.stepBudget n))) tape).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    let Q_adv := M.stepBudget n
    let hWord := F.encode d (beta • F.generator d)
    let pkList := List.ofFn fun i : Fin ringSize => F.encode d (sks i • F.generator d)
    ((ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (spec.verifyProg res.1 m d hWord) res.2.table).bind fun ver =>
        PMF.pure (spec.accept d pkList res.1 res.2 ver.1)) =
    ((BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
        OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagGameCoreProg spec M n m ringSize Q_adv Q_adv
            ⟨d, beta, sks, tape, simBanks, 0, 0⟩)) := by
  intro Q_adv hWord pkList
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let ctx0 := F.lsagTypedSeedCtx n Q_adv
    (⟨d, beta, sks, [], fun _ => ⟨[], []⟩, 0, 0⟩ : LSAGTypedSeed F m ringSize Q_adv)
  have hbetaEq : (beta.val : ZMod (F.order d)) = beta := ZMod.natCast_zmod_val beta
  have hroEq : F.lsagIdealROHandler ctx0.desc ctx0.chalBits ctx0.tagBase ctx0.pkList
      (ctx0.beta : ZMod (F.order ctx0.desc)) = F.lsagIdealROHandler d m hWord pkList beta := by
    dsimp only [ctx0, lsagTypedSeedCtx]
    congr 1
  have hlen0 : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx0.secParam, ⟨ctx0.desc, ctx0.tagBase, ctx0.pkList⟩)).length ≤
      M.pubC * (ctx0.secParam + 1) ^ M.pubD := by
    simpa [ctx0, lsagTypedSeedCtx, hWord, pkList, hbetaEq] using hlen
  have hcore' := F.lsagReplayCore_guard_eq_program spec.decOut M ctx0 (hrun _ rfl hlen0) hlen0
  rw [hroEq] at hcore'
  dsimp only [ctx0, lsagTypedSeedCtx] at hcore'
  change ((ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind _) = _
  rw [hcore', PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Prod.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hbank := F.lsag_idealRO_eq_bankReplay (m := m) ctx0 beta
    (by simp [ctx0, lsagTypedSeedCtx]) (F.isQueryBounded_lsagReplayCore M ctx0 tape) (hqSat tape)
  simp only [ctx0, lsagTypedSeedCtx] at hbank
  rw [← hbank, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Prod.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun simBanks hsim => ?_
  simp only [lsagGameCoreProg, lsagTypedSeedCtx, OracleComp.interpret_bind, PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun run hrunRun => ?_
  have hmemRun : (run.1, lsagForkEraseState run.2) ∈
      (ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q)
          (F.lsagReplayCore M ctx0 tape)) {}).support := by
    dsimp only [ctx0, lsagTypedSeedCtx, hWord, pkList]
    rw [← hbank]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨simBanks, hsim,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨run, hrunRun, rfl⟩⟩
  obtain ⟨hrawEq, hrawLen⟩ := F.lsagReplayCore_ideal_support_enc spec.decOut M ctx0
    (hrun _ rfl hlen0) hlen0 tape htape run.1 (lsagForkEraseState run.2) (by rwa [hroEq])
  have hguardTrue : (decide (run.1 = spec.encOut (spec.decOut.decode run.1)) &&
      decide (lsagTotalVerifyLen (spec.sigsOf (spec.decOut.decode run.1)) ≤ Q_adv)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hrawEq,
      (spec.hlenVer (spec.decOut.decode run.1)).trans
        (by simpa [← hrawEq, Q_adv, ctx0, lsagTypedSeedCtx] using hrawLen)⟩
  simp only [hguardTrue, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  dsimp only [id_eq, hWord, pkList]
  exact F.lsagTypedVerifyList_accept_eq spec d m hWord pkList (spec.decOut.decode run.1) run.2

/-- Per-description outer seed distribution shared by `lsagTypedForkSeedPMF` and the two-pass
extractor reduction. -/
private noncomputable def lsagPerDescSeedPMF (d : F.Desc)
    (m ringSize Q_adv ringMax maxVerify Q_fork : ℕ) :
    PMF (LSAGTypedSeed F m ringSize Q_adv) := do
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize
  let tape ← BitString.uniformList Q_adv
  let simBanks ← PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv
  let kStarGuess ← ProbComp.eval (ProbComp.sampleDyadicIndex maxVerify)
  let qNextGuess ← ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)
  return ⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩

private noncomputable def lsagTypedForkSeedPMF (setup : PMF F.Desc)
    (m ringSize Q_adv ringMax maxVerify Q_fork : ℕ) :
    PMF (LSAGTypedSeed F m ringSize Q_adv) :=
  setup.bind fun d => F.lsagPerDescSeedPMF d m ringSize Q_adv ringMax maxVerify Q_fork

/-- Bundled fixed-tape trial inputs for `lsagGameCoreProg` and `lsagTypedForkProg`. -/
private structure LSAGCoreTrial where
  M : LSAGReplayMachine
  n : ℕ
  m : ℕ
  ringSize : ℕ
  Q_adv : ℕ
  Q_fork : ℕ
  d : F.Desc
  beta : ZMod (F.order d)
  sks : Fin ringSize → ZMod (F.order d)
  tape : List Bool
  simBanks : Fin Q_adv → WordLSAGSignBank
  ansVec : Fin Q_fork → BitString m

private def LSAGCoreTrial.seed {F : DecodablePrimeOrderGroupFamily} (t : F.LSAGCoreTrial)
    (kStar qNext : ℕ) : LSAGTypedSeed F t.m t.ringSize t.Q_adv :=
  ⟨t.d, t.beta, t.sks, t.tape, t.simBanks, kStar, qNext⟩

private def LSAGCoreTrial.ctx0 {F : DecodablePrimeOrderGroupFamily} (t : F.LSAGCoreTrial) :
    WordLSAGForkContext F :=
  F.lsagTypedSeedCtx t.n t.Q_adv (t.seed 0 0)

private def LSAGCoreTrial.answers {F : DecodablePrimeOrderGroupFamily} (t : F.LSAGCoreTrial) :
    List (List Bool) :=
  List.ofFn fun i : Fin t.Q_fork => List.ofFn (t.ansVec i)

private def LSAGCoreTrial.detRun {F : DecodablePrimeOrderGroupFamily} (t : F.LSAGCoreTrial) :
    List Bool × WordLSAGForkState :=
  F.lsagDetRun t.ctx0 ⟨List.ofFn t.simBanks, t.answers⟩
    (F.lsagReplayCore t.M t.ctx0 t.tape) ⟨[], [], [], 0, 0, 0⟩

private def LSAGCoreTrial.ver {F : DecodablePrimeOrderGroupFamily} (spec : F.LSAGGameSpec)
    (t : F.LSAGCoreTrial) : LSAGVerifyRes :=
  F.lsagVerifyListDet t.ctx0.desc t.m t.ctx0.tagBase t.answers
    t.detRun.2.table t.detRun.2.hashCount (spec.sigsOf (spec.decOut.decode t.detRun.1))

private def LSAGCoreTrial.sel {F : DecodablePrimeOrderGroupFamily} (spec : F.LSAGGameSpec)
    (t : F.LSAGCoreTrial) : LSAGTargetSelection :=
  F.lsagSelectTarget spec.isLink t.ctx0 t.detRun.1 t.detRun.2

private def LSAGCoreTrial.wc {F : DecodablePrimeOrderGroupFamily} (spec : F.LSAGGameSpec)
    (t : F.LSAGCoreTrial) : List ℕ × List (List Bool) :=
  F.lsagWalkTags (t.ver spec).table t.ctx0.desc t.m t.ctx0.tagBase (t.sel spec).target

private structure LSAGCoreDetHit (spec : F.LSAGGameSpec) (t : F.LSAGCoreTrial) : Prop where
  raw_eq : t.detRun.1 = spec.encOut (spec.decOut.decode t.detRun.1)
  totalVer_le : lsagTotalVerifyLen (spec.sigsOf (spec.decOut.decode t.detRun.1)) ≤ t.Q_adv
  hashCnt_le : t.detRun.2.hashCount ≤ t.Q_adv
  ver_ok : (t.ver spec).ok = true
  sel_preOk : (t.sel spec).preOk = true
  sel_sigs : (t.sel spec).verifySigs = spec.sigsOf (spec.decOut.decode t.detRun.1)
  ring_pos : 0 < (t.sel spec).target.ring.length
  tableSpec : ∃ qs, LSAGTableQuerySpec qs t.answers (t.ver spec).table (t.ver spec).count
  ver_cnt_le : (t.ver spec).count ≤
    t.detRun.2.hashCount + lsagTotalVerifyLen (spec.sigsOf (spec.decOut.decode t.detRun.1))

private theorem lsag_gameCoreProg_det_sel (spec : F.LSAGGameSpec) (t : F.LSAGCoreTrial)
    (hqFork : t.Q_adv + t.Q_adv + 1 = t.Q_fork)
    (hadv : (F.lsagReplayCore t.M t.ctx0 t.tape).IsQueryBounded t.Q_adv)
    (hcore : (OracleComp.runWithAnswers (fun _ : Fin t.m => false)
      (F.lsagGameCoreProg spec t.M t.n t.m t.ringSize t.Q_adv t.Q_adv (t.seed 0 0))
      (List.ofFn t.ansVec)).1 = true) :
    F.LSAGCoreDetHit spec t := by
  let defaultAns : BitString t.m := fun _ => false
  have hrep := F.lsagReplayCore_runWithAnswers t.ctx0 (List.ofFn t.simBanks)
    t.ansVec (F.lsagReplayCore t.M t.ctx0 t.tape) t.Q_adv hadv
    ⟨[], [], [], 0, 0, 0⟩ [] ⟨rfl, Nat.zero_le _, fun _ h _ => by cases h⟩
    (by change 0 + t.Q_adv ≤ t.Q_fork; omega)
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hrep
  have hctx : F.lsagTypedSeedCtx t.n t.Q_adv (t.seed 0 0) = t.ctx0 := rfl
  dsimp only [lsagGameCoreProg] at hcore
  simp only [hctx, show (t.seed 0 0).simBanks = t.simBanks from rfl,
    show (t.seed 0 0).tape = t.tape from rfl] at hcore
  rw [OracleComp.runWithAnswers_bind] at hcore
  generalize OracleComp.runWithAnswers defaultAns
    ((OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString t.m)))
      (F.lsagTypedForkStep t.ctx0 (List.ofFn t.simBanks) t.m)
      (F.lsagReplayCore t.M t.ctx0 t.tape)).run ⟨[], [], [], 0, 0, 0⟩)
    (List.ofFn t.ansVec) = r0 at hrep hcore
  rcases r0 with ⟨⟨out0, st0⟩, qs0⟩
  obtain ⟨hr0Eq, hr0Spec, hr1Cnt⟩ := hrep
  have hr0Eq' : (out0, st0) = t.detRun := hr0Eq
  have hstEq : st0 = t.detRun.2 := congrArg Prod.snd hr0Eq'
  have hr1Cnt' : t.detRun.2.hashCount ≤ t.Q_adv := by
    rw [← hstEq]
    simpa only [Nat.zero_add] using hr1Cnt
  rw [hr0Eq'] at hcore
  dsimp only at hcore
  split_ifs at hcore with hguard
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨hrawEq, hlenVer⟩ := hguard
    rw [OracleComp.runWithAnswers_bind] at hcore
    obtain ⟨hvEq, hvSpec, hvCnt⟩ := F.lsagTypedVerifyList_runWithAnswers t.ctx0.desc t.ctx0.tagBase
      t.ansVec (spec.sigsOf (spec.decOut.decode t.detRun.1))
      ⟨true, t.detRun.2.table, t.detRun.2.hashCount⟩ qs0 (hstEq ▸ hr0Spec) (by dsimp only; omega)
    simp only [lsagTypedVerifyList] at hcore
    rw [hvEq, OracleComp.runWithAnswers_pure] at hcore
    have hcoreVer : spec.acceptBool t.ctx0.desc t.ctx0.pkList (spec.decOut.decode t.detRun.1)
        (lsagForkEraseState t.detRun.2) (t.ver spec).ok = true := by
      simpa only [LSAGCoreTrial.ver, LSAGCoreTrial.answers, lsagVerifyListDet] using hcore
    have hver1 : (t.ver spec).ok = true := by
      cases h : (t.ver spec).ok
      · rw [h, spec.haccFalse] at hcoreVer
        exact absurd hcoreVer Bool.false_ne_true
      · rfl
    have hfmt : ∀ fg ∈ spec.sigsOf (spec.decOut.decode t.detRun.1),
        F.lsagVerifyFormat t.ctx0.desc t.m t.ctx0.tagBase fg.ring fg.sig = true := fun fg hfg =>
      (F.lsagVerifyListDet_mem_spec t.ctx0.desc t.m t.ctx0.tagBase t.answers
        (spec.sigsOf (spec.decOut.decode t.detRun.1)) t.detRun.2.table t.detRun.2.hashCount
        (by dsimp only [LSAGCoreTrial.answers]; simp only [List.length_ofFn]; omega) hver1 hfg).1
    obtain ⟨hs1, hs2, hs3⟩ := spec.hselAcc t.ctx0 (spec.decOut.decode t.detRun.1) t.detRun.2
      (congrArg (fun b : ZMod (F.order t.d) => F.encode t.d (b • F.generator t.d))
        (ZMod.natCast_zmod_val t.beta).symm)
      hfmt (by simpa only [hver1] using hcoreVer)
    rw [← hrawEq] at hs1 hs2 hs3
    have hvEq' : _ = t.ver spec := hvEq
    rw [hvEq'] at hvSpec hvCnt
    exact ⟨hrawEq, hlenVer, hr1Cnt', hver1, hs1, hs2, hs3, ⟨_, hvSpec⟩, hvCnt⟩
  · rw [OracleComp.runWithAnswers_pure] at hcore
    exact False.elim (Bool.false_ne_true hcore)

private theorem lsag_gameCoreProg_argmax_witness (spec : F.LSAGGameSpec) (t : F.LSAGCoreTrial)
    (hqFork : t.Q_adv + t.Q_adv + 1 = t.Q_fork) (hhit : F.LSAGCoreDetHit spec t) :
    let wc := t.wc spec
    let kStar := lsagArgmaxTag wc.1
    let maxTag := wc.1.getD kStar 0
    let qNextTag := wc.1.getD ((kStar + 1) % (t.sel spec).target.ring.length) 0
    kStar < t.Q_adv ∧ qNextTag - 1 < t.Q_fork ∧ 0 < maxTag ∧ 0 < qNextTag ∧
      qNextTag ≤ maxTag ∧ maxTag ≤ (t.ver spec).count := by
  have hr1Cnt := hhit.hashCnt_le
  have hlenVer := hhit.totalVer_le
  have hvCnt := hhit.ver_cnt_le
  obtain ⟨qs, hvSpec⟩ := hhit.tableSpec
  have hmemSel : (t.sel spec).target ∈ spec.sigsOf (spec.decOut.decode t.detRun.1) := by
    rw [← hhit.sel_sigs]
    exact F.lsagSelectTarget_mem spec.isLink t.ctx0 t.detRun.1 t.detRun.2 hhit.sel_preOk
  obtain ⟨_, hwcLen, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec t.ctx0.desc t.m t.ctx0.tagBase
    t.answers (spec.sigsOf (spec.decOut.decode t.detRun.1)) t.detRun.2.table t.detRun.2.hashCount
    (by dsimp only [LSAGCoreTrial.answers]; simp only [List.length_ofFn]; omega) hhit.ver_ok
    hmemSel
  set wc := t.wc spec
  set kStar := lsagArgmaxTag wc.1
  set maxTag := wc.1.getD kStar 0
  set nextIdx := (kStar + 1) % (t.sel spec).target.ring.length
  set qNextTag := wc.1.getD nextIdx 0
  have hwcLen' : wc.1.length = (t.sel spec).target.ring.length := hwcLen
  have hklt : kStar < (t.sel spec).target.ring.length :=
    hwcLen' ▸ lsagArgmaxTag_lt (by have := hhit.ring_pos; omega)
  have hkAdv : kStar < t.Q_adv :=
    hklt.trans_le ((ring_length_le_lsagTotalVerifyLen_of_mem hmemSel).trans hlenVer)
  have hinv : F.LSAGZeroTagInv t.ctx0 t.detRun.2 :=
    F.lsagDetRun_zeroTagInv t.ctx0 ⟨List.ofFn t.simBanks, t.answers⟩ _ ⟨[], [], [], 0, 0, 0⟩
      (fun _ h _ => by cases h)
  obtain ⟨eMax, heMaxF, heMaxTag, _⟩ := hwalk kStar hklt
  obtain ⟨eNext, heNextF, heNextTag, _⟩ := hwalk nextIdx (Nat.mod_lt _ hhit.ring_pos)
  have hcb : t.ctx0.chalBits = t.m := rfl
  have hss : (F.lsagSelectTarget spec.isLink t.ctx0 t.detRun.1 t.detRun.2).verifySigs =
      spec.sigsOf (spec.decOut.decode t.detRun.1) := hhit.sel_sigs
  have hposTag : ∀ {idx : ℕ} {e : WordLSAGForkEntry},
      List.find? (fun y => y.point == F.lsagStepPt t.ctx0.desc t.ctx0.tagBase (t.sel spec).target
        (wc.2.getD idx []) idx) (t.ver spec).table = some e → 0 < e.tag := fun {idx e} heF => by
    have hf := List.find?_some heF
    rw [beq_iff_eq] at hf
    exact F.lsag_entry_tag_pos_of_sel spec.isLink t.ctx0 t.detRun.1 t.detRun.2 hinv t.answers
      hhit.sel_preOk
      (by simpa [LSAGCoreTrial.ver, hss, hcb] using List.mem_of_find?_eq_some heF)
      (by simpa [wc, LSAGCoreTrial.wc, LSAGCoreTrial.ver, LSAGCoreTrial.sel, hss, hcb] using hf)
  have hposMax : 0 < maxTag := by
    rw [show maxTag = eMax.tag from heMaxTag]
    exact hposTag heMaxF
  have hposNext : 0 < qNextTag := by
    rw [show qNextTag = eNext.tag from heNextTag]
    exact hposTag heNextF
  have hqnLe : qNextTag ≤ maxTag :=
    lsagArgmaxTag_getD_ge nextIdx (by rw [hwcLen']; exact Nat.mod_lt _ hhit.ring_pos)
  have hmaxVer : maxTag ≤ (t.ver spec).count := by
    have hmaxEq : maxTag = eMax.tag := heMaxTag
    rw [hmaxEq] at hposMax ⊢
    have hspecMax := (hvSpec.2.2 eMax (List.mem_of_find?_eq_some heMaxF) hposMax).2.1
    rw [← hvSpec.1] at hspecMax
    exact hspecMax
  exact ⟨hkAdv, by dsimp only [qNextTag, nextIdx, kStar, maxTag] at hposNext hqnLe hmaxVer ⊢; omega,
    hposMax, hposNext, hqnLe, hmaxVer⟩

private theorem lsag_forkProg_valid_of_argmax (spec : F.LSAGGameSpec) (t : F.LSAGCoreTrial)
    (hqFork : t.Q_adv + t.Q_adv + 1 = t.Q_fork)
    (hadv : (F.lsagReplayCore t.M t.ctx0 t.tape).IsQueryBounded t.Q_adv)
    (hhit : F.LSAGCoreDetHit spec t)
    (hposMax : 0 < (t.wc spec).1.getD (lsagArgmaxTag (t.wc spec).1) 0)
    (hposNext : 0 < (t.wc spec).1.getD
      ((lsagArgmaxTag (t.wc spec).1 + 1) % (t.sel spec).target.ring.length) 0)
    (hmaxVer : (t.wc spec).1.getD (lsagArgmaxTag (t.wc spec).1) 0 ≤ (t.ver spec).count) :
    let wc := t.wc spec
    let kStar := lsagArgmaxTag wc.1
    let qNextTag := wc.1.getD ((kStar + 1) % (t.sel spec).target.ring.length) 0
    let rw := OracleComp.runWithAnswers (fun _ : Fin t.m => false)
      (F.lsagTypedForkProg spec.isLink t.M t.n t.m t.ringSize t.Q_adv t.Q_adv
        (t.seed kStar (qNextTag - 1)))
      (List.ofFn t.ansVec)
    (OracleComp.validIndex t.Q_fork rw.2.length (OracleComp.forkNamedPosition rw)).isSome =
      true := by
  dsimp only
  generalize hkStar : lsagArgmaxTag (t.wc spec).1 = kStar at hposMax hposNext hmaxVer ⊢
  generalize hqNext : (t.wc spec).1.getD ((kStar + 1) % (t.sel spec).target.ring.length) 0 =
    qNextTag at hposNext ⊢
  generalize hmax : (t.wc spec).1.getD kStar 0 = maxTag at hposMax hmaxVer
  let s := t.seed kStar (qNextTag - 1)
  have hadv' : (F.lsagReplayCore t.M (F.lsagTypedSeedCtx t.n t.Q_adv s) s.tape).IsQueryBounded
      t.Q_adv := hadv
  obtain ⟨_, _, hcoreBody⟩ := F.lsagTypedForkCore_runWithAnswers spec.isLink t.M
    t.n t.m t.ringSize t.Q_adv t.Q_adv t.Q_fork s t.ansVec hadv' (by omega)
  have hselSame : F.lsagSelectTarget spec.isLink (F.lsagTypedSeedCtx t.n t.Q_adv s)
      t.detRun.1 t.detRun.2 = t.sel spec :=
    F.lsagSelectTarget_congr_guess spec.isLink (ctx1 := F.lsagTypedSeedCtx t.n t.Q_adv s)
      (ctx2 := t.ctx0) rfl rfl rfl rfl t.detRun.1 t.detRun.2
  have hdetSame : F.lsagDetRun (F.lsagTypedSeedCtx t.n t.Q_adv s)
      ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (t.ansVec i)⟩
      (F.lsagReplayCore t.M (F.lsagTypedSeedCtx t.n t.Q_adv s) s.tape) ⟨[], [], [], 0, 0, 0⟩ =
      t.detRun :=
    F.lsagDetRun_congr_guess (ctx1 := F.lsagTypedSeedCtx t.n t.Q_adv s) (ctx2 := t.ctx0)
      rfl rfl rfl rfl _ _ _
  have hguardS : ((t.sel spec).preOk && decide (0 < (t.sel spec).target.ring.length) &&
      decide (lsagTotalVerifyLen (t.sel spec).verifySigs ≤ t.Q_adv)) = true := by
    simp only [hhit.sel_preOk, hhit.ring_pos, hhit.sel_sigs, hhit.totalVer_le, decide_true,
      Bool.and_true]
  rw [hdetSame, hselSame] at hcoreBody
  simp only [hguardS, ↓reduceIte] at hcoreBody
  rcases hcoreBody with ⟨hcore1, hverEqCnt⟩
  rw [hhit.sel_sigs] at hcore1 hverEqCnt
  have hverSame : F.lsagVerifyListDet (F.lsagTypedSeedCtx t.n t.Q_adv s).desc t.m
      (F.lsagTypedSeedCtx t.n t.Q_adv s).tagBase
      (List.ofFn fun i => List.ofFn (t.ansVec i)) t.detRun.2.table t.detRun.2.hashCount
      (spec.sigsOf (spec.decOut.decode t.detRun.1)) = t.ver spec := rfl
  have hwcSame : F.lsagWalkTags (t.ver spec).table (F.lsagTypedSeedCtx t.n t.Q_adv s).desc t.m
      (F.lsagTypedSeedCtx t.n t.Q_adv s).tagBase (t.sel spec).target = t.wc spec := rfl
  rw [hverSame] at hcore1 hverEqCnt
  rw [hwcSame, hkStar, hmax, hqNext] at hcore1
  dsimp only [lsagTypedForkProg]
  rw [OracleComp.runWithAnswers_bind]
  generalize hcoreRw : OracleComp.runWithAnswers (fun _ : Fin t.m => false)
    (F.lsagTypedForkCore spec.isLink t.M t.n t.m t.ringSize t.Q_adv t.Q_adv s)
    (List.ofFn t.ansVec) = coreRw at hcore1 hverEqCnt ⊢
  rw [hcore1]
  have hcntLe := hhit.ver_cnt_le
  have hr1Cnt := hhit.hashCnt_le
  have hlenVer := hhit.totalVer_le
  dsimp only [s, LSAGCoreTrial.seed]
  simp only [hhit.ver_ok, beq_self_eq_true, decide_true, decide_eq_true hposMax,
    decide_eq_true hposNext, Bool.and_true, ↓reduceIte, OracleComp.runWithAnswers_pure,
    List.append_nil, OracleComp.forkNamedPosition, OracleComp.validIndex, Option.bind_some,
    dite_eq_left (⟨by omega, by omega⟩ : maxTag - 1 < t.Q_fork ∧ maxTag - 1 < coreRw.2.length),
    Option.isSome_some]

private theorem lsag_gameCoreProg_runWithAnswers_to_fork (spec : F.LSAGGameSpec)
    (t : F.LSAGCoreTrial) (hqFork : t.Q_adv + t.Q_adv + 1 = t.Q_fork)
    (hadv : (F.lsagReplayCore t.M t.ctx0 t.tape).IsQueryBounded t.Q_adv)
    (hcore : (OracleComp.runWithAnswers (fun _ : Fin t.m => false)
      (F.lsagGameCoreProg spec t.M t.n t.m t.ringSize t.Q_adv t.Q_adv (t.seed 0 0))
      (List.ofFn t.ansVec)).1 = true) :
    ∃ (kStar qNextIdx : ℕ), kStar < t.Q_adv ∧ qNextIdx < t.Q_fork ∧
      let rw := OracleComp.runWithAnswers (fun _ : Fin t.m => false)
        (F.lsagTypedForkProg spec.isLink t.M t.n t.m t.ringSize t.Q_adv t.Q_adv
          (t.seed kStar qNextIdx))
        (List.ofFn t.ansVec)
      (OracleComp.validIndex t.Q_fork rw.2.length (OracleComp.forkNamedPosition rw)).isSome =
        true := by
  have hhit := F.lsag_gameCoreProg_det_sel spec t hqFork hadv hcore
  obtain ⟨hkAdv, hqnFork, hposMax, hposNext, _, hmaxVer⟩ :=
    F.lsag_gameCoreProg_argmax_witness spec t hqFork hhit
  exact ⟨lsagArgmaxTag (t.wc spec).1,
    (t.wc spec).1.getD ((lsagArgmaxTag (t.wc spec).1 + 1) % (t.sel spec).target.ring.length) 0 - 1,
    hkAdv, hqnFork,
    F.lsag_forkProg_valid_of_argmax spec t hqFork hadv hhit hposMax hposNext hmaxVer⟩

private theorem lsag_idealGame_toReal_le_fork (spec : F.LSAGGameSpec)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool spec.Out}
    (M : LSAGReplayMachine) (n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F, a.1 = n →
      (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ M.pubC * (a.1 + 1) ^ M.pubD →
      M.RunsProgram spec.encOut program a)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits ringMax : ℕ → ℕ)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          M.pubC * (n + 1) ^ M.pubD)
    (hqSat : ∀ d ∈ (setup n).support, ∀ (beta : ZMod (F.order d))
      (sks : Fin (ringSize n) → ZMod (F.order d)) (tape : List Bool),
      (F.lsagReplayCore M
        (F.lsagTypedSeedCtx n (M.stepBudget n)
          (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
            LSAGTypedSeed F (chalBits n) (ringSize n) (M.stepBudget n)))
        tape).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax n)) :
    let Q_adv := M.stepBudget n
    let Q_fork := Q_adv + Q_adv + 1
    let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) Q_adv
      (ringMax n) Q_adv Q_fork
    (Game.succProbability
      (F.lsagGenericGameIdeal setup ringSize chalBits program spec.verifyProg spec.accept n) :
        ℝ≥0∞) ≤
      (dyadicSize Q_adv * dyadicSize Q_fork : ℕ) *
        (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform
          (F.lsagTypedForkProg spec.isLink M n (chalBits n) (ringSize n)
            Q_adv Q_adv s)).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex Q_fork run.2
            (OracleComp.forkNamedPosition run)).isSome) true := by
  intro Q_adv Q_fork first
  let defaultAns : BitString (chalBits n) := fun _ => false
  rw [Game.coe_succProbability_ennreal]
  conv_lhs =>
    unfold lsagGenericGameIdeal
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  conv_rhs =>
    simp only [first, lsagTypedForkSeedPMF, lsagPerDescSeedPMF, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine bind_apply_le_const_mul _ _ _ _ fun d hd =>
    bind_apply_le_const_mul _ _ _ _ fun beta _ =>
    bind_apply_le_const_mul _ _ _ _ fun sks _ => ?_
  rw [F.lsag_interpret_gameCoreProg_eq spec M n (chalBits n) (ringSize n) (ringMax n)
    hrun d beta sks (hlenIdeal d hd beta sks) (hqSat d hd beta sks)]
  refine bind_apply_le_const_mul _ _ _ _ fun tape _ =>
    bind_apply_le_const_mul _ _ _ _ fun simBanks _ => ?_
  have hqb := F.isQueryBounded_lsagGameCoreProg spec M n (chalBits n) (ringSize n)
    Q_adv Q_adv le_rfl ⟨d, beta, sks, tape, simBanks, 0, 0⟩
  rw [OracleComp.interpret_uniform_eq defaultAns _ (hqb.mono (by omega : Q_adv + Q_adv ≤ Q_fork)),
    ← PMF.bind_pure_comp]
  conv_rhs =>
    enter [2, 1, 2, kStar, 2, qNext]
    rw [OracleComp.run_interpret_countingUniform_eq defaultAns _
      (F.isQueryBounded_lsagTypedForkProg spec.isLink M n (chalBits n)
        (ringSize n) Q_adv Q_adv le_rfl ⟨d, beta, sks, tape, simBanks, kStar, qNext⟩) 0,
      PMF.bind_map]
  simp only [zero_add, Function.comp_def]
  conv_rhs =>
    enter [2, 1, 2, kStar]
    rw [PMF.bind_comm]
  conv_rhs =>
    enter [2, 1]
    rw [PMF.bind_comm]
  refine bind_apply_le_const_mul _ _ _ _ fun ansVec _ => ?_
  let t : F.LSAGCoreTrial :=
    ⟨M, n, chalBits n, ringSize n, Q_adv, Q_fork, d, beta, sks, tape, simBanks, ansVec⟩
  set b := (OracleComp.runWithAnswers defaultAns
    (F.lsagGameCoreProg spec M n (chalBits n) (ringSize n) Q_adv Q_adv (t.seed 0 0))
    (List.ofFn ansVec)).1
  change (PMF.pure b) true ≤ _
  cases hval : b with
  | false => simp
  | true =>
    obtain ⟨kStar, qNextIdx, hk, hq, hvalid⟩ := F.lsag_gameCoreProg_runWithAnswers_to_fork spec
      t rfl (F.isQueryBounded_lsagReplayCore M t.ctx0 tape) hval
    let g : ℕ → ℕ → PMF Bool := fun k q =>
      let rw := OracleComp.runWithAnswers defaultAns
        (F.lsagTypedForkProg spec.isLink M n (chalBits n) (ringSize n) Q_adv Q_adv (t.seed k q))
        (List.ofFn ansVec)
      PMF.pure (OracleComp.validIndex Q_fork rw.2.length (OracleComp.forkNamedPosition rw)).isSome
    have hg1 : g kStar qNextIdx true = 1 := by
      simpa only [g, t, defaultAns, hvalid] using (PMF.pure_apply_self true)
    have hstep := (le_dyadicSize_mul_bind hq (g kStar)).trans
      (mul_le_mul_of_nonneg_left
        (le_dyadicSize_mul_bind hk fun k =>
          (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind (g k))
        (by positivity))
    rw [hg1, ← mul_assoc, mul_comm (dyadicSize Q_fork : ℝ≥0∞), ← Nat.cast_mul] at hstep
    simpa only [PMF.pure_apply, ↓reduceIte, g, t, LSAGCoreTrial.seed] using hstep

/-! ### Fork-to-DiscreteLog reduction -/

private noncomputable def lsagTwoPassDLTargetInner (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv ringMax maxVerify Q_fork coinBudget : ℕ)
    (d : F.Desc) (uWord : List Bool) (iTarget : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
  (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks0 =>
  (BitString.uniformList coinBudget).bind fun tape =>
  (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
  (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
  (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
  (ProbComp.eval (ProbComp.sampleDyadicIndex maxVerify)).bind fun kStarGuess =>
  (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
    ProbComp.eval (F.lsagTwoForkPasses isLink M.machine M.c M.dm M.pubC M.pubD
      (F.lsagBuildForkContext n d m uWord beta.val iTarget maxVerify
        kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val))
      tape (List.ofFn simBanks)
      (List.ofFn fun i => List.ofFn (ans1 i)) (List.ofFn fun i => List.ofFn (ans2 i)))

private theorem closeTo_lsagGenericDLAdversary_ideal (isLink : Bool)
    (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    (M : LSAGReplayMachine) (n : ℕ) (d : F.Desc) (uWord : List Bool) :
    CloseTo
      (ProbComp.eval (F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax
        maxVerify Q_fork coinBudget M.machine M.c M.dm M.pubC M.pubD n (d, uWord)))
      ((ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
        F.lsagTwoPassDLTargetInner isLink M n (chalBits n) (ringSize n) (Q_adv n) (ringMax n)
          (maxVerify n) (Q_fork n) (coinBudget n) d uWord iTarget)
      (((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
  have hbeta := F.lsag_closeTo_sampleExp_val n d
  have hsks0 := hbeta.iid (ringSize n)
  have hbanks0 := (F.closeTo_lsagSampleBank_ideal n d (chalBits n) (ringMax n)).iid (Q_adv n)
  have hans : PMF.iid (BitString.uniformList (chalBits n)) (Q_fork n) =
      (PMF.uniformOfFintype (Fin (Q_fork n) → BitString (chalBits n))).map
        fun ans i => List.ofFn (ans i) := by
    rw [BitString.uniformList, PMF.iid_map, PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype]
  simp only [lsagGenericDLAdversary, lsagSampleKeys, lsagSampleBanks, ProbComp.eval_bind,
    ProbComp.eval_map, BitString.eval_sampleList, ProbComp.eval_replicate_iid, hans, pmf_norm]
  have herr : ((((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) :
      ℝ≥0∞) = (1 / 2 ^ n : ℝ≥0) + ((ringSize n : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) +
        (Q_adv n : ℝ≥0∞) * (((ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0)) := by
    push_cast
    ring
  rw [herr]
  refine CloseTo.bind_right _ fun iTarget _ => ?_
  refine Eq.subst (motive := fun q => CloseTo _ q _) (?_ : _ =
    F.lsagTwoPassDLTargetInner isLink M n (chalBits n) (ringSize n) (Q_adv n) (ringMax n)
      (maxVerify n) (Q_fork n) (coinBudget n) d uWord iTarget)
    (CloseTo.bind hbeta fun _ _ => CloseTo.bind hsks0 fun _ _ =>
      CloseTo.bind_right _ fun _ _ => by
        simpa only [add_zero] using CloseTo.bind hbanks0 fun _ _ => CloseTo.refl _)
  simp only [lsagTwoPassDLTargetInner, PMF.iid_map, PMF.bind_map, Function.comp_def]

private theorem lsag_fork_dl_per_iTarget (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv ringMax Q_fork : ℕ) (d : F.Desc) (iTarget : ℕ) (hi : iTarget < ringSize) :
    ((F.lsagPerDescSeedPMF d m ringSize Q_adv ringMax Q_adv Q_fork).bind fun s =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        (ProbComp.eval (F.lsagTwoForkPasses isLink M.machine M.c M.dm M.pubC M.pubD
          (F.lsagTypedSeedCtx n Q_adv s) s.tape (List.ofFn s.simBanks)
          (List.ofFn fun i => List.ofFn (ans1 i)) (List.ofFn fun i => List.ofFn (ans2 i)))).map
          fun guess => decide ((ofBits guess : ZMod (F.order s.desc)) = s.sks ⟨iTarget, hi⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.lsagTwoPassDLTargetInner isLink M n m ringSize Q_adv ringMax Q_adv Q_fork Q_adv d
          (F.encode d (α • F.generator d)) iTarget).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = α) := by
  simp only [lsagPerDescSeedPMF, lsagTwoPassDLTargetInner, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  conv_lhs =>
    arg 2; ext beta
    rw [← PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (F.order d))) ⟨iTarget, hi⟩]
    simp only [pmf_norm, Function.update_self]
    rw [PMF.bind_comm (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize)]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun beta =>
    congrArg (PMF.bind _) (funext fun sks0 => congrArg (PMF.bind _) (funext fun tape =>
    congrArg (PMF.bind _) (funext fun simBanks => ?_)))))
  conv_lhs =>
    arg 2; ext kStar; arg 2; ext qNext; arg 2; ext ans1; arg 2; ext ans2
    rw [← F.lsagBuildForkContext_update_eq n d m α beta sks0 hi Q_adv kStar qNext Q_adv tape
      simBanks]
  pmf_swap with ans1 ans2 kStar qNext
  rfl

private noncomputable def lsagForkHitPMF (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (s : LSAGTypedSeed F m ringSize Q_adv)
    (ans1 ans2 : Fin Q_fork → BitString m) (iTarget : ℕ) : PMF Bool :=
  if hi : iTarget < ringSize then
    (ProbComp.eval (F.lsagTwoForkPasses isLink M.machine M.c M.dm M.pubC M.pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape (List.ofFn s.simBanks)
      (List.ofFn fun i => List.ofFn (ans1 i)) (List.ofFn fun i => List.ofFn (ans2 i)))).map
      fun guess => decide ((ofBits guess : ZMod (F.order s.desc)) = s.sks ⟨iTarget, hi⟩)
  else PMF.pure false

private theorem lsag_fork_dl_per_d (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv ringMax Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (d : F.Desc) (hmOrd : 2 ^ m ≤ F.order d)
    (hadv : ∀ (s : LSAGTypedSeed F m ringSize Q_adv), s.desc = d →
      (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv) :
    ((F.lsagPerDescSeedPMF d m ringSize Q_adv ringMax Q_adv Q_fork).bind fun s =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        PMF.pure (Probability.Forking.onTapes
          (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
            (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
          s ans1 ans2).isSome) true ≤
      (dyadicSize ringSize : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex ringSize)).bind fun iTarget =>
        (F.lsagTwoPassDLTargetInner isLink M n m ringSize Q_adv ringMax Q_adv Q_fork Q_adv d
          (F.encode d (α • F.generator d)) iTarget).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  let seedPMF := F.lsagPerDescSeedPMF d m ringSize Q_adv ringMax Q_adv Q_fork
  have hsd : ∀ s ∈ seedPMF.support, s.desc = d := fun s hs => by
    simp only [seedPMF, lsagPerDescSeedPMF, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hs
    rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    rfl
  have hpoint : (seedPMF.bind fun s =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        PMF.pure (Probability.Forking.onTapes
          (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
            (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
          s ans1 ans2).isSome) true ≤
      (dyadicSize ringSize : ℝ≥0∞) *
        ((ProbComp.eval (ProbComp.sampleDyadicIndex ringSize)).bind fun iTarget =>
        seedPMF.bind fun s =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
          F.lsagForkHitPMF isLink M n m ringSize Q_adv Q_fork s ans1 ans2 iTarget) true := by
    have hpull : ∀ f : LSAGTypedSeed F m ringSize Q_adv → (Fin Q_fork → BitString m) →
        (Fin Q_fork → BitString m) → ℕ → PMF Bool,
        (seedPMF.bind fun s => (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
          (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
          (ProbComp.eval (ProbComp.sampleDyadicIndex ringSize)).bind (f s ans1 ans2)) =
        (ProbComp.eval (ProbComp.sampleDyadicIndex ringSize)).bind fun iTarget =>
          seedPMF.bind fun s => (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
          (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
            f s ans1 ans2 iTarget := fun f => by
      pmf_swap with iTarget
      rfl
    rw [← hpull]
    refine bind_apply_le_const_mul _ _ _ _ fun s hs =>
      bind_apply_le_const_mul _ _ _ _ fun ans1 _ =>
      bind_apply_le_const_mul _ _ _ _ fun ans2 _ => ?_
    cases hon : Probability.Forking.onTapes
        (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
          (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv)) s ans1 ans2 with
    | none => simp
    | some val =>
      rcases val with ⟨j, ⟨⟨idx1, f1⟩, q1⟩, ⟨⟨idx2, f2⟩, q2⟩⟩
      obtain ⟨i₀, hi₀⟩ := F.lsag_extractNat_of_onTapes isLink M n m ringSize Q_adv Q_fork hle s
        (hsd s hs ▸ hmOrd) (hadv s (hsd s hs)) ans1 ans2 j hon
      have hpass := F.lsagTwoForkPasses_eq_onTapes_of_fork isLink M n m ringSize Q_adv Q_fork hle
        s ans1 ans2 j (hadv s (hsd s hs)) hon
      have hle' := le_dyadicSize_mul_bind i₀.isLt
        (F.lsagForkHitPMF isLink M n m ringSize Q_adv Q_fork s ans1 ans2)
      simpa [lsagForkHitPMF, i₀.isLt, hpass, PMF.pure_map, hi₀] using hle'
  refine hpoint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  conv_rhs => rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun iTarget _ => ?_
  by_cases hi : iTarget < ringSize
  · simp only [lsagForkHitPMF, hi, ↓reduceDIte]
    rw [F.lsag_fork_dl_per_iTarget isLink M n m ringSize Q_adv ringMax Q_fork d iTarget hi]
  · simp only [lsagForkHitPMF, hi, ↓reduceDIte, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, zero_le]

private theorem lsag_forkSucc_le_discreteLogGame (isLink : Bool) (M : LSAGReplayMachine)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits Q_adv ringMax : ℕ → ℕ) (n : ℕ)
    (hqAdv : Q_adv n = M.stepBudget n)
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) :
    let Q_fork := Q_adv n + Q_adv n + 1
    let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) (Q_adv n)
      (ringMax n) (Q_adv n) Q_fork
    let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv
      (fun m => Q_adv m + Q_adv m + 1) Q_adv M.machine M.c M.dm M.pubC M.pubD
    let errDL : ℝ≥0 := ((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)
    ((Probability.Forking.fork first (OracleComp.forkingAlgorithm
        (fun _ : Fin (chalBits n) => false) Q_fork
        (F.lsagTypedForkProg isLink M n (chalBits n) (ringSize n)
          (Q_adv n) (Q_adv n)))).map Option.isSome true) ≤
      (dyadicSize (ringSize n) : ℝ≥0∞) *
        (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) +
          (errDL : ℝ≥0∞)) := by
  intro Q_fork first dlAdv errDL
  let idealDL : PMF Bool := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
    (F.lsagTwoPassDLTargetInner isLink M n (chalBits n) (ringSize n) (Q_adv n) (ringMax n)
      (Q_adv n) Q_fork (Q_adv n) d (F.encode d (α • F.generator d)) iTarget).map
      fun guess => decide ((ofBits guess : ZMod (F.order d)) = α)
  have hcloseDL : CloseTo (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) idealDL
      (errDL : ℝ≥0∞) := by
    unfold PrimeOrderGroupFamily.discreteLogGame
    simp only [idealDL, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
      Function.comp_def]
    refine CloseTo.bind_right _ fun d _ => CloseTo.bind_right _ fun α _ => ?_
    simpa only [PMF.bind_bind] using
      (F.closeTo_lsagGenericDLAdversary_ideal isLink ringSize chalBits Q_adv ringMax Q_adv
        (fun m => Q_adv m + Q_adv m + 1) Q_adv M n d
        (F.encode d (α • F.generator d))).bind_left
        fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α))
  have hleIdeal : ((Probability.Forking.fork first (OracleComp.forkingAlgorithm
      (fun _ : Fin (chalBits n) => false) Q_fork
      (F.lsagTypedForkProg isLink M n (chalBits n) (ringSize n)
        (Q_adv n) (Q_adv n)))).map Option.isSome true) ≤
      (dyadicSize (ringSize n) : ℝ≥0∞) * idealDL true := by
    simp only [Probability.Forking.fork, first, lsagTypedForkSeedPMF, idealDL,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_map]
    refine bind_apply_le_const_mul _ _ _ _ fun d hd => ?_
    exact F.lsag_fork_dl_per_d isLink M n (chalBits n) (ringSize n)
      (Q_adv n) (ringMax n) Q_fork (by omega) d (hord d hd) fun s _ =>
      (F.isQueryBounded_lsagReplayCore M (F.lsagTypedSeedCtx n (Q_adv n) s) s.tape).mono
        (by dsimp only [lsagTypedSeedCtx]; exact hqAdv.symm.le)
  refine hleIdeal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcloseDL.symm))
  rw [← NNReal.coe_add, NNReal.coe_le_coe] at h1
  simpa only [Game.coe_succProbability_ennreal, ENNReal.coe_add] using ENNReal.coe_le_coe.mpr h1

/-! ### Quantitative and asymptotic generic security bounds -/

private theorem lsag_realGame_succProb_arith
    (n ringSizeN chalBitsN Q_realN ringMaxRealN Q_adv ringMax Q_fork : ℕ)
    (pReal pIdeal pDL : ℝ≥0)
    (hworld : (pReal : ℝ) ≤ (pIdeal : ℝ) + ((((1 + ringSizeN : ℕ) : ℝ≥0) / 2 ^ n +
      (Q_realN : ℝ≥0) * (((ringMaxRealN + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMaxRealN * (Q_realN * max 1 ringMaxRealN + ringMaxRealN) : ℕ) : ℝ≥0) /
          ((2 ^ chalBitsN : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ))
    (htr : ((pIdeal : ℝ≥0∞) / (dyadicSize Q_adv * dyadicSize Q_fork : ℕ)).toReal ≤
      (Q_fork : ℝ) / (Fintype.card (Fin chalBitsN → Bool) : ℝ) +
        √((Q_fork : ℝ) * (((dyadicSize ringSizeN : ℝ≥0∞) *
          ((pDL : ℝ≥0∞) + ((((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ≥0) *
            (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞))).toReal)) + (0 : ℝ≥0∞).toReal) :
    (pReal : ℝ) ≤ ((1 + ringSizeN : ℕ) : ℝ) / 2 ^ n +
      (Q_realN : ℝ) * (((ringMaxRealN + 1 : ℕ) : ℝ) / 2 ^ n +
        ((ringMaxRealN * (Q_realN * max 1 ringMaxRealN + ringMaxRealN) : ℕ) : ℝ) /
          2 ^ chalBitsN) +
      (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) * ((Q_fork : ℝ) / 2 ^ chalBitsN +
        √((Q_fork : ℝ) * (dyadicSize ringSizeN : ℝ) *
          ((pDL : ℝ) + ((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  have hKmul := mul_le_mul_of_nonneg_left htr
    (by positivity : (0 : ℝ) ≤ (dyadicSize Q_adv * dyadicSize Q_fork : ℕ))
  rw [ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_zero, add_zero, Nat.cast_mul,
    mul_div_cancel₀ _ (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q_adv).ne')
      (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q_fork).ne')),
    show (Fintype.card (Fin chalBitsN → Bool) : ℝ) = 2 ^ chalBitsN by simp [Fintype.card_bool]]
    at hKmul
  push_cast at hworld hKmul ⊢
  calc (pReal : ℝ)
      ≤ (pIdeal : ℝ) + _ := hworld
    _ ≤ _ + _ := add_le_add hKmul le_rfl
    _ = _ := by
        rw [add_comm, ← mul_assoc (Q_fork : ℝ) (dyadicSize ringSizeN : ℝ), mul_one_div]

private theorem lsag_realGame_succProb_le (spec : F.LSAGGameSpec)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool spec.Out}
    (M : LSAGReplayMachine) (dc dd n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F, a.1 = n →
      (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ M.pubC * (a.1 + 1) ^ M.pubD →
      M.RunsProgram spec.encOut program a)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd)
    (Q_real ringMaxReal : ℕ → ℕ)
    (hqbReal : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (F.lsagReplayGuardProg spec.decOut program M.pubC M.pubD
        (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (F.lsagReplayGuardProg spec.decOut program M.pubC M.pubD
        (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          M.pubC * (n + 1) ^ M.pubD) :
    let Q_adv := M.stepBudget n
    let ringMax := dc * (Q_adv + 1) ^ dd
    let Q_fork := Q_adv + Q_adv + 1
    let dlAdv := F.lsagGenericDLAdversary spec.isLink ringSize chalBits
      (fun m => M.stepBudget m) (fun m => dc * (M.stepBudget m + 1) ^ dd)
      (fun m => M.stepBudget m) (fun m => M.stepBudget m + M.stepBudget m + 1)
      (fun m => M.stepBudget m) M.machine M.c M.dm M.pubC M.pubD
    (Game.succProbability
      (F.lsagGenericGameReal setup ringSize chalBits program spec.verifyProg spec.accept n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
          ((Q_fork : ℝ) / 2 ^ chalBits n +
            √((Q_fork : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  intro Q_adv ringMax Q_fork dlAdv
  let ringMaxFn : ℕ → ℕ := fun m => dc * (M.stepBudget m + 1) ^ dd
  have hrealEq := F.lsagGenericGameReal_guard_eq spec.decOut setup ringSize chalBits program
    spec.verifyProg spec.accept M.pubC M.pubD n fun d hd _ hh _ hkp =>
    F.encWordLSAGPublicInput_real_length_le_of_ideal (hlenIdeal d hd) hh hkp
  have hclose := F.closeTo_lsagGenericGame_ideal setup ringSize chalBits
    (F.lsagReplayGuardProg spec.decOut program M.pubC M.pubD) spec.verifyProg spec.acceptFunc
    spec.accept spec.haccFunc n (Q_real n) (ringMaxReal n) hqbReal (2 ^ chalBits n) hord
    (pow_pos (by decide) _)
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  rw [← hrealEq] at hworld
  have hqSat : ∀ d ∈ (setup n).support, ∀ (beta : ZMod (F.order d))
      (sks : Fin (ringSize n) → ZMod (F.order d)) (tape : List Bool),
      (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv
        (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
          LSAGTypedSeed F (chalBits n) (ringSize n) Q_adv)) tape).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :=
    fun d _ beta sks tape => (F.queriesSatisfy_lsagReplayCore M
      (F.lsagTypedSeedCtx n Q_adv (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
        LSAGTypedSeed F (chalBits n) (ringSize n) Q_adv)) tape).mono fun q hql _ => by
      dsimp only [lsagTypedSeedCtx] at hql
      exact (hreqLen q.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
  have hideal := F.lsag_idealGame_toReal_le_fork spec M n hrun setup ringSize chalBits ringMaxFn
    hlenIdeal hqSat
  have hforkSuc := F.lsag_forkSucc_le_discreteLogGame spec.isLink M setup ringSize chalBits
    M.stepBudget ringMaxFn n rfl hord
  let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) Q_adv ringMax Q_adv Q_fork
  have haccDiv : (Game.succProbability
      (F.lsagGenericGameIdeal setup ringSize chalBits program spec.verifyProg spec.accept n) :
        ℝ≥0∞) / (dyadicSize Q_adv * dyadicSize Q_fork : ℕ) ≤
      (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform
        (F.lsagTypedForkProg spec.isLink M n (chalBits n) (ringSize n)
          Q_adv Q_adv s)).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex Q_fork run.2
          (OracleComp.forkNamedPosition run)).isSome) true + 0 := by
    rw [add_zero]
    exact ENNReal.div_le_of_le_mul' (by simpa only [first, Q_adv, Q_fork, ringMax, ringMaxFn] using
      hideal)
  have htr := OracleComp.toReal_le_add_sqrt_fork_of_le first
    (F.lsagTypedForkProg spec.isLink M n (chalBits n) (ringSize n) Q_adv Q_adv)
    (fun _ => false) (fun s => F.isQueryBounded_lsagTypedForkProg spec.isLink M
      n (chalBits n) (ringSize n) Q_adv Q_adv le_rfl s) (ε := 0) (by simp) haccDiv
    (by simpa only [ringMaxFn, dlAdv] using hforkSuc)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩))
  have hidealG : F.lsagGenericGameIdeal setup ringSize chalBits
      (F.lsagReplayGuardProg spec.decOut program M.pubC M.pubD) spec.verifyProg spec.accept n =
      F.lsagGenericGameIdeal setup ringSize chalBits program spec.verifyProg spec.accept n := by
    unfold lsagGenericGameIdeal
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
      Probability.PMF.bind_congr_on_support _ _ _ fun beta _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun sks _ => ?_
    simp only [lsagReplayGuardProg, hlenIdeal d hd beta sks, ↓reduceIte]
  rw [hidealG] at hworld
  exact lsag_realGame_succProb_arith n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
    Q_adv ringMax Q_fork _ _ _ hworld htr

private theorem discreteLog_lsagGenericSecure (spec : F.LSAGGameSpec)
    (setup : ℕ → PMF F.Desc) (hDL : F.toPrimeOrderGroupFamily.DiscreteLog setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool spec.Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) spec.encOut program) :
    Negligible fun n => Game.succProbability
      (F.lsagGenericGameReal setup ringSize chalBits program spec.verifyProg spec.accept n) := by
  obtain ⟨pubC, pubD, _, hlenIdeal⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨Q_real, ringMaxReal, hQrealP, hrmRealP, hqbReal⟩ :=
    F.lsagReplayGuardProg_query_bounds spec.decOut hprog pubC pubD
  obtain ⟨k, Control, _, machine, c, dm, _, hrun⟩ := hprog.exists_savedCoins
  obtain ⟨dc, dd, hreqLen⟩ := length_decoderWordLSAGSignReq_ring_le
  let M : LSAGReplayMachine := ⟨k, Control, machine, c, dm, pubC, pubD⟩
  let Q_adv : ℕ → ℕ := fun n => M.stepBudget n
  let ringMax : ℕ → ℕ := fun n => dc * (Q_adv n + 1) ^ dd
  let Q_fork : ℕ → ℕ := fun n => Q_adv n + Q_adv n + 1
  let dlAdv := F.lsagGenericDLAdversary spec.isLink ringSize chalBits Q_adv ringMax Q_adv Q_fork
    Q_adv machine c dm pubC pubD
  have hQadvP : ComputableInPolyTime Q_adv encUnary encUnary := by
    dsimp only [Q_adv, LSAGReplayMachine.stepBudget, M]
    fun_prop
  have hrmP : ComputableInPolyTime ringMax encUnary encUnary := by
    dsimp only [ringMax]
    fun_prop
  have hQforkP : ComputableInPolyTime Q_fork encUnary encUnary := by
    dsimp only [Q_fork]
    fun_prop
  have hdlNeg := hDL dlAdv
    (F.isPPTOn_lsagGenericDLAdversary spec.isLink hring hchal hQadvP hrmP hQadvP hQforkP hQadvP
      machine c dm pubC pubD)
  have hbound : ∀ n, (Game.succProbability
      (F.lsagGenericGameReal setup ringSize chalBits program spec.verifyProg spec.accept n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize (Q_adv n) * dyadicSize (Q_adv n + Q_adv n + 1) : ℝ) *
          ((Q_adv n + Q_adv n + 1 : ℝ) / 2 ^ chalBits n +
            √((Q_adv n + Q_adv n + 1 : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ) / 2 ^ n))) := fun n => by
    have h := F.lsag_realGame_succProb_le spec setup ringSize chalBits M dc dd n
      (fun _ _ _ Store oracle s => hrun _ Store oracle s) hreqLen Q_real ringMaxReal
      (fun d _ => hqbReal n d) (hchal_ord n) (hlenIdeal n)
    dsimp only [Q_adv, ringMax, Q_fork, dlAdv, M] at h ⊢
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hQrealPB := hQrealP.polynomiallyBounded
  have hrmRealPB := hrmRealP.polynomiallyBounded
  have hringPB := hring.polynomiallyBounded
  have hQadvPB := hQadvP.polynomiallyBounded
  have hrmPB := hrmP.polynomiallyBounded
  negligible using hbound

/-! ### Non-asymptotic EUF-CMA and witnessed `t`-linkability reduction bounds -/

/-- Intermediate non-asymptotic fixed-tag-base honest-ring EUF-CMA reduction bound (step toward
Liu–Wei–Wong, ACISP 2004, tracked in `#5293`, `#640`; with explicit `MultiTapePTM.runOracle`
realization hypothesis `hrun` rather than `IsPPT`, tracked in `#5285`): bounds the success
probability of `lsagEufCmaGame` at security parameter `n` on bounded-length ideal public inputs
(`≤ pubC * (n + 1) ^ pubD`) via the two-pass forking extractor `lsagGenericDLAdversary false`. -/
theorem lsagEufCmaGame_succProb_le
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD dc dd n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encWordLSAGForge <$> program a) s =
        ProbOracleComp.runWith oracle
          (_root_.Turing.MultiTapePTM.runOracle machine
            (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
            (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd)
    (Q_real ringMaxReal : ℕ → ℕ)
    (hqbReal : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let ringMax := dc * (Q_adv + 1) ^ dd
    let Q_fork := Q_adv + Q_adv + 1
    let dlAdv := F.lsagGenericDLAdversary false ringSize chalBits
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => dc * (c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
        c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      machine c dm pubC pubD
    (Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
          ((Q_fork : ℝ) / 2 ^ chalBits n +
            √((Q_fork : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  have hguard := F.lsagReplayGuardProg_query_bounds_of_bounded decoderWordLSAGForge pubC pubD setup
    Q_real ringMaxReal n hqbReal
  let M : LSAGReplayMachine := ⟨k, Control, machine, c, dm, pubC, pubD⟩
  simpa only [F.lsagEufCmaGame_eq_genericReal setup ringSize chalBits program, lsagEufCmaSpec,
    M, LSAGReplayMachine.stepBudget] using
    F.lsag_realGame_succProb_le F.lsagEufCmaSpec setup ringSize chalBits M
      dc dd n (fun a ha1 hlen Store oracle s =>
        (hrun a ha1 hlen Store oracle s).trans (machine.runOracle_eq_bind_runCoins oracle _ _ s))
      hreqLen Q_real ringMaxReal hguard hord hlenIdeal

/-- Intermediate non-asymptotic fixed-tag-base witnessed `t`-linkability reduction bound (step
toward Liu–Wei–Wong, ACISP 2004, tracked in `#5293`, `#640`; with explicit `MultiTapePTM.runOracle`
realization hypothesis `hrun` rather than `IsPPT`, tracked in `#5285`): bounds the success
probability of `lsagLinkabilityGame` at security parameter `n` on bounded-length ideal public
inputs (`≤ pubC * (n + 1) ^ pubD`) via the two-pass forking extractor
`lsagGenericDLAdversary true`. -/
theorem lsagLinkabilityGame_succProb_le
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD dc dd n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encWordLSAGLinkOut <$> program a) s =
        ProbOracleComp.runWith oracle
          (_root_.Turing.MultiTapePTM.runOracle machine
            (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
            (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd)
    (Q_real ringMaxReal : ℕ → ℕ)
    (hqbReal : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let ringMax := dc * (Q_adv + 1) ^ dd
    let Q_fork := Q_adv + Q_adv + 1
    let dlAdv := F.lsagGenericDLAdversary true ringSize chalBits
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => dc * (c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
        c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      machine c dm pubC pubD
    (Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
          ((Q_fork : ℝ) / 2 ^ chalBits n +
            √((Q_fork : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  have hguard := F.lsagReplayGuardProg_query_bounds_of_bounded decoderWordLSAGLinkOut pubC pubD
    setup Q_real ringMaxReal n hqbReal
  let M : LSAGReplayMachine := ⟨k, Control, machine, c, dm, pubC, pubD⟩
  simpa only [F.lsagLinkabilityGame_eq_genericReal setup ringSize chalBits program,
    lsagLinkabilitySpec, M, LSAGReplayMachine.stepBudget] using
    F.lsag_realGame_succProb_le F.lsagLinkabilitySpec setup ringSize chalBits M
      dc dd n (fun a ha1 hlen Store oracle s =>
        (hrun a ha1 hlen Store oracle s).trans (machine.runOracle_eq_bind_runCoins oracle _ _ s))
      hreqLen Q_real ringMaxReal hguard hord hlenIdeal

end DecodablePrimeOrderGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePrimeOrderGroupFamily

/-- **Intermediate step toward Liu-Wei-Wong (ACISP 2004, `#5293`, `#640`): asymptotic word-level
LSAG honest-ring, fixed-tag-base EUF-CMA security in the random-oracle model under `DiscreteLog`.**
Any uniform oracle-PPT forger making adaptive `Hash` and `Sign` queries against `lsagKeysGen` and
fixed `lsagTagBaseGen` (without a `Corrupt` oracle) produces a fresh forgery over a ring of honest
setup keys `pkList` with negligible probability.

Requires a growing-order `DecodablePrimeOrderGroupFamily` so that `DiscreteLog`, `hchal_ord`, and
`hchal_neg` are jointly satisfiable; on any fixed-order curve (`ristretto255`, `P-256`, `P-384`),
both premises and asymptotic conclusion are refuted, and fixed-curve `< 1` security requires
explicit quantitative profile bounds strictly below `F.order ()` supplied to
`lsagEufCma_succWithin_of_withinDiscreteLogControl` (or `lsagEufCmaGame_succProb_le`) or a
bounded-width concrete model. -/
theorem DiscreteLog.lsagFixedBaseHonestRingEufCmaSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.toPrimeOrderGroupFamily.DiscreteLog setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := by
  intro program hprog
  simpa only [F.lsagEufCmaGame_eq_genericReal setup ringSize chalBits program, lsagEufCmaSpec] using
    F.discreteLog_lsagGenericSecure F.lsagEufCmaSpec setup hDL hring hchal hchal_ord hchal_neg
      hdesc hprog

/-- **Intermediate step toward Liu-Wei-Wong (ACISP 2004, `#5293`, `#640`): asymptotic word-level
LSAG fixed-tag-base computational `t`-linkability against adversary-supplied witnessed `(pk, sk)`
pairs in the random-oracle model under `DiscreteLog`.** Any uniform oracle-PPT adversary returning
valid witnessed `(pk, sk)` pairs chosen at game end (`lsagValidCorruptPairs`) and strictly more
valid pairwise-unlinked signatures over `pkList ∪ corruptPks` than distinct corrupted or
`Sign`-queried honest keys appearing across `out.sigs` (`usedPks`) succeeds with negligible
probability (against fixed setup tag base `h` vs. `H₂(ring)`).

Requires a growing-order `DecodablePrimeOrderGroupFamily` so that `DiscreteLog`, `hchal_ord`, and
`hchal_neg` are jointly satisfiable; on any fixed-order curve (`ristretto255`, `P-256`, `P-384`),
both premises and asymptotic conclusion are refuted, and fixed-curve `< 1` security requires
explicit quantitative profile bounds strictly below `F.order ()` supplied to
`lsagLinkability_succWithin_of_withinDiscreteLogControl` (or `lsagLinkabilityGame_succProb_le`) or
a bounded-width concrete model. -/
theorem DiscreteLog.lsagFixedBaseWitnessedLinkableSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.toPrimeOrderGroupFamily.DiscreteLog setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := by
  intro program hprog
  simpa only [F.lsagLinkabilityGame_eq_genericReal setup ringSize chalBits program,
    lsagLinkabilitySpec] using
    F.discreteLog_lsagGenericSecure F.lsagLinkabilitySpec setup hDL hring hchal hchal_ord hchal_neg
      hdesc hprog

end PrimeOrderGroupFamily
end Cslib.Crypto
