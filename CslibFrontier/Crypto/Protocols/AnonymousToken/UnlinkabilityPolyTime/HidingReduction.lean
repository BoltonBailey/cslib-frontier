/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.ZKDistinguisher
import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Pause simulators, hiding reduction `unlinkHidingReductionWord`, and unlinkability security

Certifies `unlinkHidingReductionWord` (`isPPT_unlinkHidingReductionWord`), its exact hiding
advantage transfer (`advantage_hidingGame_unlinkHidingReductionWord_eq`), and the concrete and
asymptotic malicious-issuer unlinkability theorems (`unlinkabilityWordGame_advantage_le` and
`negligible_unlinkabilityWordGame_of_wordMultiProofZK`).

## Implementation notes

- **Pause-loop certification:** `simPauseStepWord` and `runSimPauseWord` mirror the unified
  pre-challenge (`isChal = false`) and challenge (`isChal = true`) loops of `SimLoops`, stopping
  at commitment slot `a.cutoff` and returning a `WordPauseResult`. They reuse `SimLoopWithin`,
  `exists_simLoopSpendBounds`, and `length_encCommitMsg_zero_le` to bound each pause-result branch.
- **Dyadic slot padding:** `unlinkHidingReductionWord` wraps `unlinkHidingReduction` directly in
  both stages, sampling a padded slot via `ProbComp.sampleDyadicIndex` (uniform over
  `Fin (dyadicSize (2 + preRounds n + challengeSpends n))`) and returning a dummy `.done false`
  state outside `2 + preRounds n + challengeSpends n`. `eval_wordHidingGame_eq_padded` rewrites the
  word hiding game directly as a padded uniform mixture of the typed hiding experiment and
  `PMF.pure false`, allowing `mul_uniform_eq_padded_ite` to equate the scaled advantages in
  `advantage_hidingGame_unlinkHidingReductionWord_eq`; `isPPT_unlinkHidingReductionWord` certifies
  PPT against the word-level `runPauseWord`/`resumeAfterComWord` realization via
  `bind_sampleDyadicIndex_eq_bind_uniform` and `resumeAfterCom_cutoff_min_eq`.
- **Asymptotic composition:** `unlinkabilityWordGame_advantage_le` transfers the finite advantage
  bound from `Unlinkability.unlinkabilityExperiment_advantage_le` via
  `eval_multiProofZKWordGame_eq` and `advantage_hidingGame_unlinkHidingReductionWord_eq`, and
  `negligible_unlinkabilityWordGame_of_wordMultiProofZK` closes the asymptotic bound via
  `negligible`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Encryption

section HidingReduction

/-! ##### 4c. Pause simulators and hiding reduction -/

/-- Convert a typed `PauseResult` into its `WordPauseResult` view. -/
private def PauseResult.toWord {preRounds challengeSpends : ℕ}
    (r : PauseResult (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends) : WordPauseResult :=
  ⟨r.msgReal, r.msgDummy, r.cont.toWord⟩

private theorem length_encWordPauseResult_le
    (mReal mDummy : CommitMsg (List Bool) (List Bool)) (cont : WordSimContinuation) :
    (encWordPauseResult ⟨mReal, mDummy, cont⟩).length =
      2 * (encCommitMsg mReal).length + 2 * (encCommitMsg mDummy).length +
        (encWordSimContinuation cont).length + 2 := by
  enc_len [encWordPauseResult_apply]

private theorem length_encWordSimContinuation_done_le (g : Bool) :
    (encWordSimContinuation (.done g)).length = 5 := by
  enc_len [encWordSimContinuation_apply, encWordSimContinuation_toSum]

private theorem length_encWordSimContinuation_chal_le
    (pk ctx : List Bool) (noteAct : SimNote (List Bool)) (balOther refOther : ℕ)
    (st : List Bool) (d : ℕ) (nfPrime : List Bool) (tPrime j : ℕ) :
    (encWordSimContinuation
        (.chal ⟨pk, ctx, noteAct, balOther, refOther, st, d, nfPrime, tPrime, j⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote noteAct).length +
        2 * (encNat balOther).length + 2 * (encNat refOther).length + 2 * st.length +
        2 * (encNat d).length + 2 * nfPrime.length + 2 * (encNat tPrime).length + j + 15 := by
  enc_len [encWordSimContinuation_apply, encWordSimContinuation_toSum, encWordContChal_apply]

private theorem length_encWordSimContinuation_pre_le
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (st nfPrime : List Bool) (tPrime i : ℕ) :
    (encWordSimContinuation
        (.pre ⟨b, pk, ctx, note0, note1, cClient, d, st, nfPrime, tPrime, i⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote note0).length +
        2 * (encSimNote note1).length + 2 * (encNat d).length + 2 * st.length +
        2 * nfPrime.length + 2 * (encNat tPrime).length + i + 20 := by
  enc_len [encWordSimContinuation_apply, encWordSimContinuation_toSum, encWordContPre_apply]

private def simPauseResMax (pkLen ctxLen nfCap noteMax balCap refCap stMax roundMax : ℕ) : ℕ :=
  12 * ctxLen + 4 * pkLen + 12 * nfCap + 6 * noteMax + 8 * balCap + 2 * refCap +
    2 * stMax + roundMax + 80

private theorem encWordPauseResult_done_false_le {dummyNf ctx pk ctxInit : List Bool}
    {nfCap noteMax balCap refCap stMax roundMax : ℕ}
    (hctx : ctx.length = ctxInit.length) (hdn : dummyNf.length ≤ nfCap) :
    (encWordPauseResult ⟨⟨dummyNf, ctx, 0⟩, ⟨dummyNf, ctx, 0⟩, .done false⟩).length ≤
      simPauseResMax pk.length ctxInit.length nfCap noteMax balCap refCap stMax roundMax := by
  have hdm := length_encCommitMsg_zero_le dummyNf ctx
  have htot := length_encWordPauseResult_le ⟨dummyNf, ctx, 0⟩ ⟨dummyNf, ctx, 0⟩ (.done false)
  have hdl := length_encWordSimContinuation_done_le false
  dsimp only [simPauseResMax]
  omega

private theorem pauseStepBody_invariant {State Choice : Type}
    {chooseComp : ProbComp Choice} {guard : Choice → Bool}
    {nfComp : ProbComp (List Bool)} {hitCutoff : Prop} [Decidable hitCutoff]
    {pauseRes : Choice → List Bool → WordPauseResult}
    {openComp : ProbComp (List Bool)}
    {afterOpen : Choice → List Bool → List Bool → ProbComp (Option State)}
    {doneFalse : WordPauseResult}
    {merge : Option State → State ⊕ WordPauseResult}
    {stateP : State → Prop} {resP : WordPauseResult → Prop}
    {next : State ⊕ WordPauseResult}
    (hnext : next ∈ (ProbComp.eval do
      let choice ← chooseComp
      if !guard choice then
        return .inr doneFalse
      else
        let nfPrime ← nfComp
        if hitCutoff then
          return .inr (pauseRes choice nfPrime)
        else
          let rPrime ← openComp
          let next? ← afterOpen choice nfPrime rPrime
          pure (merge next?)).support)
    (hmergeNone : merge none = .inr doneFalse)
    (hmergeSome : ∀ s, merge (some s) = .inl s)
    (hdone : resP doneFalse)
    (hpause : ∀ choice ∈ (ProbComp.eval chooseComp).support, guard choice = true →
      ∀ nfPrime ∈ (ProbComp.eval nfComp).support,
        hitCutoff → resP (pauseRes choice nfPrime))
    (hcont : ∀ choice ∈ (ProbComp.eval chooseComp).support, guard choice = true →
      ∀ nfPrime ∈ (ProbComp.eval nfComp).support,
        ¬ hitCutoff →
        ∀ rPrime ∈ (ProbComp.eval openComp).support,
        ∀ nextSt, some nextSt ∈ (ProbComp.eval (afterOpen choice nfPrime rPrime)).support →
          stateP nextSt) :
    Sum.elim stateP resP next := by
  simp only [pmf_norm, PMF.mem_support_bind_iff] at hnext
  rcases hnext with ⟨choice, hch, hnext⟩
  cases hguard : guard choice with
  | false =>
    simp only [hguard, Bool.not_false, ↓reduceIte, pmf_norm, PMF.mem_support_pure_iff] at hnext
    subst hnext
    exact hdone
  | true =>
    simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnext
    simp only [pmf_norm, PMF.mem_support_bind_iff] at hnext
    rcases hnext with ⟨nfPrime, hnfP, hnext⟩
    by_cases hcut : hitCutoff
    · simp only [hcut, ↓reduceIte, pmf_norm, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact hpause choice hch hguard nfPrime hnfP hcut
    · simp only [hcut, ↓reduceIte, pmf_norm, PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rPrime, hrP, next?, hnext?, hmatch⟩
      cases next? with
      | none =>
        rw [hmergeNone, PMF.mem_support_pure_iff] at hmatch
        subst hmatch
        exact hdone
      | some nextSt =>
        rw [hmergeSome, PMF.mem_support_pure_iff] at hmatch
        subst hmatch
        exact hcont choice hch hguard nfPrime hnfP hcut rPrime hrP nextSt hnext?

private theorem isPPTOn_pauseLoop {Args State : Type}
    {encArgs : Args ↪ List Bool} {encState : State ↪ List Bool}
    {rem : Args → ℕ} {init : Args → State}
    {step : Args → State ⊕ WordPauseResult → ProbComp (State ⊕ WordPauseResult)}
    {stepBody : Args → State → ProbComp (State ⊕ WordPauseResult)}
    {finish : Args → State → ProbComp WordPauseResult}
    (hrem : ComputableInPolyTime rem encArgs encUnary)
    (hinit : ComputableInPolyTime init encArgs encState)
    (hstepBody : IsPPTOn (encProd encArgs encState) (encSum encState encWordPauseResult)
      (fun p => stepBody p.1 p.2))
    (hstepInl : ∀ a s, step a (.inl s) = stepBody a s)
    (hstepInr : ∀ a res, step a (.inr res) = pure (.inr res))
    (hfinish : IsPPTOn (encProd encArgs encState) encWordPauseResult (fun p => finish p.1 p.2))
    (stateInv : Args → ℕ → State → Prop)
    (stateSize pauseResSize : Args → ℕ)
    (hstateSizePoly : ComputableInPolyTime stateSize encArgs encUnary)
    (hpauseResSizePoly : ComputableInPolyTime pauseResSize encArgs encUnary)
    (hbase : ∀ a, stateInv a 0 (init a))
    (hstateLen : ∀ a idx s, idx ≤ rem a → stateInv a idx s → (encState s).length ≤ stateSize a)
    (hpreserveInl : ∀ a idx s, idx < rem a → stateInv a idx s →
      ∀ next ∈ (ProbComp.eval (stepBody a s)).support,
        Sum.elim (stateInv a (idx + 1))
          (fun res => (encWordPauseResult res).length ≤ pauseResSize a) next) :
    IsPPTOn encArgs encWordPauseResult (fun a => do
      let s ← OracleComp.iterate (rem a) (step a) (.inl (init a))
      Sum.elim (finish a) pure s) := by
  let sumSize : Args → ℕ := fun a => max (stateSize a) (pauseResSize a) + 1
  let inv : Args → ℕ → State ⊕ WordPauseResult → Prop := fun a idx s =>
    Sum.elim (stateInv a idx) (fun res => (encWordPauseResult res).length ≤ pauseResSize a) s
  -- Certify the tagged sum step function and its invariant preservation.
  have hstep : IsPPTOn (encProd encArgs (encSum encState encWordPauseResult))
      (encSum encState encWordPauseResult) (fun p => step p.1 p.2) := by
    apply (by realize_ppt : IsPPTOn (encProd encArgs (encSum encState encWordPauseResult))
      (encSum encState encWordPauseResult)
      (fun p => Sum.elim (stepBody p.1) (fun res => pure (.inr res)) p.2)).congr
    rintro ⟨a, s | res⟩
    · exact congrArg ProbComp.eval (hstepInl a s).symm
    · exact congrArg ProbComp.eval (hstepInr a res).symm
  have hpreserve : ∀ a idx s, idx < rem a → inv a idx s →
      ∀ next ∈ (ProbComp.eval (step a s)).support, inv a (idx + 1) next := by
    intro a idx s hidx hs next hnext
    cases s with
    | inr res =>
      rw [hstepInr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact hs
    | inl st =>
      rw [hstepInl] at hnext
      exact hpreserveInl a idx st hidx hs next hnext
  -- Bound the encoded sum-state length along the loop and apply `iterateWith_spec`.
  have hsize : PolyBounded (fun a => (encArgs a).length) sumSize :=
    (by realize_ppt : ComputableInPolyTime sumSize encArgs encUnary).polyBounded
  have hboundInv : ∀ a idx s, idx ≤ rem a → inv a idx s →
      (encSum encState encWordPauseResult s).length ≤ sumSize a := by
    intro a idx s hidx hs
    rw [length_encSum]
    cases s with
    | inr res =>
      dsimp only [Sum.elim, sumSize]
      have : (encWordPauseResult res).length ≤ pauseResSize a := hs
      omega
    | inl st =>
      have hst : (encState st).length ≤ stateSize a := hstateLen a idx st hidx hs
      dsimp only [Sum.elim, sumSize]
      omega
  have := (IsPPTOn.iterateWith_spec hrem (initial := fun a => Sum.inl (init a))
    (by realize_ppt) hstep inv hbase hpreserve hsize hboundInv).1
  realize_ppt

section PauseLoops

variable (isChal : Bool) (preRounds : ℕ → ℕ)
  (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
  (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)

/-- Unified pause-step body for pre-challenge (`isChal = false`) and challenge (`isChal = true`)
spend loops, pausing immediately before commitment slot `a.cutoff`. -/
private noncomputable def simPauseStepBody (a : WordSimLoopArgs) (s : WordSimLoopState) :
    ProbComp (WordSimLoopState ⊕ WordPauseResult) := do
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, s.ctx, 0⟩
  let doneFalse : WordSimLoopState ⊕ WordPauseResult :=
    .inr ⟨dummyMsg, dummyMsg, .done false⟩
  let chooseComp :=
    if isChal then adv.chooseChallenge a.n s.round s.st
    else adv.choosePre a.n s.round s.st
  let choiceWord ← chooseComp
  let choice : PreSpendChoice (List Bool) :=
    if isChal then
      let c := challengeChoiceDecoder.decode choiceWord
      ⟨false, c.debit, c.st⟩
    else
      preSpendChoiceDecoder.decode choiceWord
  let noteSel := if !isChal && choice.client then s.note1 else s.note0
  let ok := spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
    (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)
  if !ok then
    return doneFalse
  else
    let nfPrime ← nfGen a.n
    let idx := 2 + (if isChal then preRounds a.n else 0) + s.round
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    if idx = a.cutoff then
      let cont : WordSimContinuation :=
        if isChal then
          .chal ⟨s.pk, s.ctx, s.note0, s.note1.bal, s.note1.ref, choice.st, choice.debit,
            nfPrime, tPrime, s.round⟩
        else
          .pre ⟨a.b, s.pk, s.ctx, s.note0, s.note1, choice.client, choice.debit, choice.st,
            nfPrime, tPrime, s.round⟩
      return .inr ⟨⟨nfPrime, s.ctx, tPrime⟩, dummyMsg, cont⟩
    else
      let rPrime ← Com.openSample a.n
      let next? ← simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
        ⟨a, s, choice, nfPrime, rPrime⟩
      pure (match next? with
      | none => doneFalse
      | some nextSt => .inl nextSt)

private theorem isPPTOn_simPauseStepBody
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (hnfGen : IsPPTOn encUnary encBits nfGen) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState)
      (encSum encWordSimLoopState encWordPauseResult)
      (fun p => simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have := isPPTOn_simLoopStepAfterOpen isChal preRounds Com tag S bound sys hpreRounds htag
    hbound adv hadv
  cases isChal <;> realize_ppt [simPauseStepBody]

private noncomputable def simPauseStepWord (a : WordSimLoopArgs) :
    WordSimLoopState ⊕ WordPauseResult → ProbComp (WordSimLoopState ⊕ WordPauseResult)
  | .inl s => simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv a s
  | .inr res => return .inr res

private noncomputable def runSimPauseWord
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (a : WordSimLoopArgs) : ProbComp WordPauseResult := do
  let s ← OracleComp.iterate a.rem
    (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv a) (.inl a.init)
  match s with
  | .inr res => return res
  | .inl st => finish a st

private theorem isPPTOn_runSimPauseWord
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (hnfGen : IsPPTOn encUnary encBits nfGen) (hadv : adv.IsPPT)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (hfinish : IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState) encWordPauseResult
      (fun p => finish p.1 p.2)) :
    IsPPTOn encWordSimLoopArgs encWordPauseResult
      (runSimPauseWord isChal preRounds Com tag S bound sys nfGen adv finish) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simLoopSpendBounds isChal preRounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let pauseResSize (a : WordSimLoopArgs) : ℕ :=
    simPauseResMax a.init.pk.length a.init.ctx.length (caps.nf a) (caps.noteSize a)
      (caps.bal a) (caps.ref a) (a.init.st.length + a.rem * caps.step a) (a.init.round + a.rem)
  refine (isPPTOn_pauseLoop (rem := fun a => a.rem) (init := fun a => a.init)
    (step := simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv)
    (stepBody := simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv) (finish := finish)
    (by realize_ppt) (by realize_ppt)
    (isPPTOn_simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv hpreRounds htag hbound
      hnfGen hadv)
    (fun _ _ => rfl) (fun _ _ => rfl) hfinish (SimLoopWithin caps) (simLoopStateSize caps)
    pauseResSize (by realize_ppt [simLoopStateSize, SimLoopBounds.noteSize])
    (by realize_ppt [pauseResSize, simPauseResMax, SimLoopBounds.noteSize])
    (fun a => (hcaps a).init_within) (fun _ _ _ hidx hs => hs.length_le hidx) ?_).congr
    fun a => ?_
  · -- Verify invariant preservation across one pause step via `pauseStepBody_invariant`.
    intro a idx s hidx hs next hnext
    have hspend := (hcaps a).step_bounds idx s hidx hs
    obtain ⟨hpk, hctx, hround, hn0, hn1, hst⟩ := hs
    dsimp only [simPauseStepBody] at hnext
    refine pauseStepBody_invariant hnext rfl (fun _ => rfl)
      (encWordPauseResult_done_false_le (congrArg List.length hctx) (hcaps a).dummyNf_le)
      (fun choiceWord hchW hguard nfPrime hnfP _ => ?_)
      (fun choiceWord hchW hguard nfPrime hnfP _ rPrime hrP nextSt hnext =>
        (hspend choiceWord hchW hguard nfPrime hnfP).next_within rPrime hrP nextSt hnext)
    obtain ⟨hnfPLen, htPLen, hdebLen, hchSt, _⟩ := hspend choiceWord hchW hguard nfPrime hnfP
    have hdm := length_encCommitMsg_zero_le a.dummyNf s.ctx
    have hpkL : s.pk.length = a.init.pk.length := congrArg List.length hpk
    have hctxL : s.ctx.length = a.init.ctx.length := congrArg List.length hctx
    have hdn := (hcaps a).dummyNf_le
    have hsn0 := hn0.length_encSimNote_le
    have hsn1 := hn1.length_encSimNote_le
    rw [length_encWordPauseResult_le]
    cases isChal with
    | false =>
      set c := preSpendChoiceDecoder.decode choiceWord
      set tPrime := (if c.client then s.note1 else s.note0).bal +
        (if c.client then s.note1 else s.note0).ref - c.debit
      have hreal := length_encCommitMsg_le nfPrime s.ctx tPrime
      have hp := length_encWordSimContinuation_pre_le a.b s.pk s.ctx s.note0 s.note1
        c.client c.debit c.st nfPrime tPrime s.round
      simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, c, tPrime]
        at hp hchSt hreal htPLen hdebLen ⊢
      dsimp only [pauseResSize, simPauseResMax, SimLoopBounds.noteSize]
      omega
    | true =>
      set c := challengeChoiceDecoder.decode choiceWord
      set tPrime := s.note0.bal + s.note0.ref - c.debit
      have hreal := length_encCommitMsg_le nfPrime s.ctx tPrime
      have hc := length_encWordSimContinuation_chal_le s.pk s.ctx s.note0 s.note1.bal
        s.note1.ref c.st c.debit nfPrime tPrime s.round
      have ⟨_, hbal1, href1⟩ := hn1
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, c, tPrime]
        at hc hchSt hreal htPLen hdebLen ⊢
      dsimp only [pauseResSize, simPauseResMax, SimLoopBounds.noteSize]
      omega
  · simp only [runSimPauseWord, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun s => by cases s <;> rfl)

private theorem simPauseStepWord_eq (a b : WordSimLoopArgs) (hn : a.n = b.n) (hck : a.ck = b.ck)
    (hdnf : a.dummyNf = b.dummyNf) (hb : a.b = b.b) (hcut : a.cutoff = b.cutoff) :
    simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv a =
      simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv b := by
  funext s
  cases s with
  | inr res => rfl
  | inl st =>
    dsimp only [simPauseStepWord, simPauseStepBody, simLoopStepAfterOpen]
    simp only [hn, hck, hdnf, hb, hcut]

end PauseLoops

section PauseRunners

variable (preRounds : ℕ → ℕ)
  (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
  (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)

private noncomputable def runChalPauseWord (a : WordSimLoopArgs) : ProbComp WordPauseResult :=
  runSimPauseWord true preRounds Com tag S bound sys nfGen adv
    (fun a cs => do
      let g ← adv.guess a.n cs.st
      let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
      return ⟨dummyMsg, dummyMsg, .done g⟩) a

private theorem isPPTOn_runChalPauseWord
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (hnfGen : IsPPTOn encUnary encBits nfGen) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopArgs encWordPauseResult
      (runChalPauseWord preRounds Com tag S bound sys nfGen adv) :=
  isPPTOn_runSimPauseWord true preRounds Com tag S bound sys nfGen adv hpreRounds htag hbound
    hnfGen hadv _ (by realize_ppt)

end PauseRunners

private def typedPauseLoop {preRounds challengeSpends : ℕ}
    (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adv : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) preRounds challengeSpends)
    (pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ) (isChal : Bool)
    (hrem : rem ≤ if isChal then challengeSpends else preRounds)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp (PauseResult (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends) :=
  if h : isChal then
    challengeLoopPause env adv pk ctx cutoff rem (by simpa [h] using hrem)
      note0 note1.bal note1.ref st
  else
    preLoopPause env adv pk ctx b cutoff rem (by simpa [h] using hrem) note0 note1 st

private structure WordRunPauseArgs where
  n : ℕ
  ck : List Bool
  dummyNf : List Bool
  b : Bool
  pauseSlot : ℕ

private enc_structure encWordRunPauseArgs : WordRunPauseArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, pauseSlot : encUnary

attribute [local fun_prop] encWordRunPauseArgs_n_polyTime encWordRunPauseArgs_ck_polyTime
  encWordRunPauseArgs_dummyNf_polyTime encWordRunPauseArgs_b_polyTime
  encWordRunPauseArgs_pauseSlot_polyTime encWordRunPauseArgs_mk_polyTime

private structure WordPauseAfterPi0Ctx where
  args : WordRunPauseArgs
  initOut : InitOutput (List Bool) (List Bool) (List Bool)
  nf0 : List Bool
  c0 : List Bool
  pi0 : List Bool

private enc_structure encWordPauseAfterPi0Ctx : WordPauseAfterPi0Ctx where
  args : encWordRunPauseArgs, initOut : encInitOutput, nf0 : encBits, c0 : encBits, pi0 : encBits

attribute [local fun_prop] encWordPauseAfterPi0Ctx_args_polyTime
  encWordPauseAfterPi0Ctx_initOut_polyTime encWordPauseAfterPi0Ctx_nf0_polyTime
  encWordPauseAfterPi0Ctx_c0_polyTime encWordPauseAfterPi0Ctx_pi0_polyTime
  encWordPauseAfterPi0Ctx_mk_polyTime

section HidingReductionMain

variable (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
  (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
  (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
  (adv : WordUnlinkAdversary)

private noncomputable def runPrePauseWord (a : WordSimLoopArgs) : ProbComp WordPauseResult :=
  runSimPauseWord false preRounds Com tag S bound sys nfGen adv
    (fun a ps => runChalPauseWord preRounds Com tag S bound sys nfGen adv
      (a.toChalArgs (challengeSpends a.n) ps)) a

private theorem isPPTOn_runPrePauseWord
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopArgs encWordPauseResult
      (runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have := isPPTOn_runChalPauseWord preRounds Com tag S bound sys nfGen adv hpreRounds htag hbound
    hnfGen hadv
  exact isPPTOn_runSimPauseWord false preRounds Com tag S bound sys nfGen adv hpreRounds htag
    hbound hnfGen hadv _ (by realize_ppt [WordSimLoopArgs.toChalArgs])

private theorem eval_simPause_notCutoff_eq (isChal : Bool)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem' round : ℕ)
    (hrem' : rem' ≤ if isChal then challengeSpends n else preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool)
    (choice : PreSpendChoice (List Bool)) (nfPrime : List Bool)
    (hnext : ∀ resp : SpendResp (List Bool) (List Bool),
      let sel1 := !isChal && choice.client
      let noteSel := if sel1 then note1 else note0
      let noteUpdated : SimNote (List Bool) :=
        ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
      let note0' := if sel1 then note0 else noteUpdated
      let note1' :=
        if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
        else if choice.client then noteUpdated else note1
      ProbComp.eval (runSimPauseWord isChal preRounds Com tag S bound sys nfGen adv finish
        ⟨n, ck, dummyNf, b, cutoff, rem', ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩) =
        (ProbComp.eval (typedPauseLoop
          (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
          (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem' isChal hrem'
          note0' note1' resp.st)).map PauseResult.toWord) :
    let sel1 := !isChal && choice.client
    let noteSel := if sel1 then note1 else note0
    let idx := 2 + (if isChal then preRounds n else 0) + round
    let args : WordSimLoopArgs :=
      ⟨n, ck, dummyNf, b, cutoff, rem' + 1, ⟨pk, ctx, note0, note1, st, round⟩⟩
    let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨dummyNf, ctx, 0⟩
    (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
      (ProbComp.eval (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
        ⟨args, args.init, choice, nfPrime, rPrime⟩)).bind (fun next? =>
        (ProbComp.eval (OracleComp.iterate rem'
          (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv args)
          (match next? with
          | none => .inr ⟨dummyMsg, dummyMsg, .done false⟩
          | some nextSt => .inl nextSt))).bind fun s =>
          ProbComp.eval (match s with | .inr res => pure res | .inl st' => finish args st'))) =
    (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
      let tPrime := noteSel.bal + noteSel.ref - choice.debit
      let cPrime := Com.eval n ck (encCommitMsg
        (if idx < cutoff then dummyMsg else ⟨nfPrime, ctx, tPrime⟩)) rPrime
      (ProbComp.eval (sys.simulate n ck
        (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)))).bind
        (fun pi =>
          (ProbComp.eval (if isChal then
              adv.finalizeChallenge n round choice.st noteSel.nf choice.debit cPrime pi
            else
              adv.finalizePre n round choice.st noteSel.nf choice.debit cPrime pi)).bind
            (fun rawResp =>
              let resp := spendRespDecoder.decode rawResp
              let noteUpdated : SimNote (List Bool) := ⟨nfPrime, tPrime, resp.refund⟩
              let note0' := if sel1 then note0 else noteUpdated
              let note1' :=
                if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
                else if choice.client then noteUpdated else note1
              (ProbComp.eval (if !(resp.refund < bound n &&
                  (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
                pure ⟨dummyMsg, dummyMsg, .done false⟩
              else typedPauseLoop
                (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
                (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem' isChal hrem'
                note0' note1' resp.st)).map PauseResult.toWord))) := by
  intro sel1 noteSel idx args dummyMsg
  have hfix (res : WordPauseResult) : OracleComp.iterate rem'
      (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv args)
      (.inr res) = pure (.inr res) :=
    OracleComp.iterate_eq_pure _ _ _ rfl
  dsimp only [args] at hfix
  simp only [simLoopStepAfterOpen, args, pmf_norm]
  peel_binds rPrime pi rawResp
  set resp := spendRespDecoder.decode rawResp
  set cPrime := Com.eval n ck (encCommitMsg
    (if idx < cutoff then dummyMsg else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩))
    rPrime
  -- Split on refund-bound and issuer-signature verification.
  cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig with
  | false =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte]
    simp [hfix, PauseResult.toWord, SimContinuation.toWord, pmf_norm]
  | true =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pmf_norm]
    let noteUpdated : SimNote (List Bool) :=
      ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
    let note0' := if sel1 then note0 else noteUpdated
    let note1' :=
      if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
      else if choice.client then noteUpdated else note1
    have hstepEq := simPauseStepWord_eq isChal preRounds Com tag S bound sys nfGen adv args
      ⟨n, ck, dummyNf, b, cutoff, rem', ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩
      rfl rfl rfl rfl rfl
    have hih := hnext resp
    simp only [runSimPauseWord, pmf_norm] at hih
    dsimp only [args] at hstepEq ⊢
    rw [hstepEq]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) hih
    cases x with
    | inr res => rfl
    | inl s' => exact congrArg ProbComp.eval (hfinEq _ _ s' rfl rfl rfl rfl rfl)

private theorem run_simPauseIterate_eq (isChal : Bool)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff : ℕ)
    (hzero : ∀ note0 note1 st,
      ProbComp.eval (finish
        ⟨n, ck, dummyNf, b, cutoff, 0,
          ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩⟩
        ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩) =
      (ProbComp.eval (typedPauseLoop
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff 0 isChal (Nat.zero_le _)
        note0 note1 st)).map PauseResult.toWord)
    (rem : ℕ) (hrem : rem ≤ if isChal then challengeSpends n else preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runSimPauseWord isChal preRounds Com tag S bound sys nfGen adv finish
      ⟨n, ck, dummyNf, b, cutoff, rem,
        ⟨pk, ctx, note0, note1, st,
          (if isChal then challengeSpends n else preRounds n) - rem⟩⟩) =
      (ProbComp.eval (typedPauseLoop
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem isChal hrem
        note0 note1 st)).map PauseResult.toWord := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simpa [runSimPauseWord, OracleComp.iterate_zero, pmf_norm] using hzero note0 note1 st
  | succ rem' ih =>
    have hfix (res : WordPauseResult) := OracleComp.iterate_eq_pure rem'
      (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b, cutoff, rem' + 1, ⟨pk, ctx, note0, note1, st,
          (if isChal then challengeSpends n else preRounds n) - (rem' + 1)⟩⟩) (.inr res) rfl
    simp only [runSimPauseWord, OracleComp.iterate_succ_bind, ProbComp.eval_bind]
    -- Split into pre-challenge (`false`) and challenge (`true`) pause steps and peel the choice.
    cases isChal
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hrem hfix ⊢
      dsimp only [typedPauseLoop, preLoopPause, challengeLoopPause, simPauseStepWord,
        simPauseStepBody, WordUnlinkAdversary.toTyped]
      simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pmf_norm]
      peel_binds choiceWord
    · set choice := preSpendChoiceDecoder.decode choiceWord
      set noteSel := if choice.client then note1 else note0
      by_cases hguard : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
      · simp only [hguard, Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true,
          Bool.not_true, Bool.false_eq_true, Nat.add_zero, ↓reduceIte, noteSel, pmf_norm]
        peel_binds nfPrime
        by_cases hcut : 2 + (preRounds n - (rem' + 1)) = cutoff
        · simp [hcut, hfix, PauseResult.toWord, SimContinuation.toWord, pmf_norm]
        · simp only [hcut, ↓reduceIte, wordSimEnv, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, pmf_norm]
          have hstep := eval_simPause_notCutoff_eq Com tag S bound sys nfGen preRounds
            challengeSpends adv false finish hfinEq n ck dummyNf pk ctx b cutoff rem'
            (preRounds n - (rem' + 1)) (Nat.le_of_succ_le hrem) note0 note1 st choice nfPrime
            fun resp => by
              have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
              simpa [hsub] using ih (by omega) _ _ resp.st
          dsimp only [typedPauseLoop, wordSimEnv, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped] at hstep
          simp only [Nat.add_zero, Bool.false_eq_true, Bool.not_false, Bool.true_and,
            ↓reduceIte, ↓reduceDIte] at hstep
          exact hstep
      · simp [hguard, hfix, PauseResult.toWord, SimContinuation.toWord, noteSel, pmf_norm]
    · set choice := challengeChoiceDecoder.decode choiceWord
      by_cases hguard : spendAdmissible (bound n) note0.bal note0.ref choice.debit &&
          spendAdmissible (bound n) note1.bal note1.ref choice.debit
      · simp only [hguard, Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, pmf_norm]
        peel_binds nfPrime
        by_cases hcut : 2 + preRounds n + (challengeSpends n - (rem' + 1)) = cutoff
        · simp [hcut, hfix, PauseResult.toWord, SimContinuation.toWord, pmf_norm]
        · simp only [hcut, ↓reduceIte, wordSimEnv, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, pmf_norm]
          have hstep := eval_simPause_notCutoff_eq Com tag S bound sys nfGen preRounds
            challengeSpends adv true finish hfinEq n ck dummyNf pk ctx b cutoff rem'
            (challengeSpends n - (rem' + 1)) (Nat.le_of_succ_le hrem) note0 note1 st
            ⟨false, choice.debit, choice.st⟩ nfPrime fun resp => by
              have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
              simpa [hsub] using ih (by omega) _ _ resp.st
          dsimp only [typedPauseLoop, wordSimEnv, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped] at hstep
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            ↓reduceDIte] at hstep
          exact hstep
      · simp [hguard, hfix, PauseResult.toWord, SimContinuation.toWord, pmf_norm]

private theorem run_chalPauseIterate_eq
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ challengeSpends n) (noteAct : SimNote (List Bool))
    (balOther refOther : ℕ) (st : List Bool) :
    ProbComp.eval (runChalPauseWord preRounds Com tag S bound sys nfGen adv
      ⟨n, ck, dummyNf, false, cutoff, rem,
        ⟨pk, ctx, noteAct, ⟨[], balOther, refOther⟩, st, challengeSpends n - rem⟩⟩) =
      (ProbComp.eval (challengeLoopPause
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx cutoff rem hrem noteAct balOther refOther st)).map PauseResult.toWord :=
  run_simPauseIterate_eq Com tag S bound sys nfGen preRounds challengeSpends adv true
    (fun a cs => do
      let g ← adv.guess a.n cs.st
      let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
      return ⟨dummyMsg, dummyMsg, .done g⟩)
    (fun _ _ _ hn _ hdnf _ _ => by simp only [hn, hdnf])
    n ck dummyNf pk ctx false cutoff
    (fun _ _ _ => by
      simp [typedPauseLoop, challengeLoopPause, WordUnlinkAdversary.toTyped,
        PauseResult.toWord, SimContinuation.toWord, pmf_norm])
    rem hrem noteAct ⟨[], balOther, refOther⟩ st

private theorem run_prePauseIterate_eq
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ preRounds n) (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩) =
      (ProbComp.eval (preLoopPause
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx b cutoff rem hrem note0 note1 st)).map PauseResult.toWord :=
  run_simPauseIterate_eq Com tag S bound sys nfGen preRounds challengeSpends adv false
    (fun a ps => runChalPauseWord preRounds Com tag S bound sys nfGen adv
      (a.toChalArgs (challengeSpends a.n) ps))
    (fun _ _ _ hn hck hdnf hb hcut => by
      simp only [WordSimLoopArgs.toChalArgs, hn, hck, hdnf, hb, hcut])
    n ck dummyNf pk ctx b cutoff
    (fun note0 note1 st => by
      simp only [typedPauseLoop, preLoopPause, Bool.false_eq_true, ↓reduceDIte]
      cases b <;>
        simpa [WordSimLoopArgs.toChalArgs] using
          run_chalPauseIterate_eq Com tag S bound sys nfGen preRounds challengeSpends adv n ck
            dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st)
    rem hrem note0 note1 st

private noncomputable def runPauseAfterNf1Word
    (p : WordPauseAfterPi0Ctx × List Bool) : ProbComp WordPauseResult := do
  let u := p.1.args
  let initOut := p.1.initOut
  let nf1 := p.2
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨u.dummyNf, initOut.ctx, 0⟩
  let r1 ← Com.openSample u.n
  let c1 := Com.eval u.n u.ck (encCommitMsg dummyMsg) r1
  let stmt1 := encProofStatement (.issue ⟨initOut.ctx, c1, initOut.t1⟩)
  let pi1 ← sys.simulate u.n u.ck stmt1
  let rawIss ← adv.issue u.n initOut.st p.1.c0 p.1.pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify initOut.pk (tag u.n p.1.c0 0) issResp.s0 &&
      S.verify initOut.pk (tag u.n c1 0) issResp.s1) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let preInit : WordSimLoopState := {
      pk := initOut.pk, ctx := initOut.ctx,
      note0 := ⟨p.1.nf0, initOut.t0, 0⟩, note1 := ⟨nf1, initOut.t1, 0⟩,
      st := issResp.st, round := 0
    }
    runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      { n := u.n, ck := u.ck, dummyNf := u.dummyNf, b := u.b, cutoff := u.pauseSlot,
        rem := preRounds u.n, init := preInit }

private noncomputable def runPauseWord (u : WordRunPauseArgs) : ProbComp WordPauseResult := do
  let rawInit ← adv.init u.n u.ck
  let initOut := initOutputDecoder.decode rawInit
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨u.dummyNf, initOut.ctx, 0⟩
  if !(0 < initOut.t0 && initOut.t0 < bound u.n &&
      0 < initOut.t1 && initOut.t1 < bound u.n) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let nf0 ← nfGen u.n
    if 0 = u.pauseSlot then
      return ⟨⟨nf0, initOut.ctx, initOut.t0⟩, dummyMsg,
        .issue0 ⟨u.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, nf0⟩⟩
    else
      let r0 ← Com.openSample u.n
      let c0 := Com.eval u.n u.ck (encCommitMsg dummyMsg) r0
      let stmt0 := encProofStatement (.issue ⟨initOut.ctx, c0, initOut.t0⟩)
      let pi0 ← sys.simulate u.n u.ck stmt0
      let nf1 ← nfGen u.n
      if 1 = u.pauseSlot then
        return ⟨⟨nf1, initOut.ctx, initOut.t1⟩, dummyMsg,
          .issue1 ⟨u.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, nf0, c0, pi0,
            nf1⟩⟩
      else
        runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv
          (⟨u, initOut, nf0, c0, pi0⟩, nf1)

section PausePPT

variable (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
    encSecParamKeyBound encBits)
  (hbound : ComputableInPolyTime bound encUnary encNat)
  (hnfGen : IsPPTOn encUnary encBits nfGen)
  (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
  (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
  (hadv : adv.IsPPT)

include htag hbound hnfGen hpreRounds hchallengeSpends hadv in
private theorem isPPTOn_runPauseAfterNf1Word :
    IsPPTOn (encProd encWordPauseAfterPi0Ctx encBits) encWordPauseResult
      (runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have := isPPTOn_runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
    htag hbound hnfGen hpreRounds hchallengeSpends hadv
  realize_ppt [runPauseAfterNf1Word]

include htag hbound hnfGen hpreRounds hchallengeSpends hadv in
private theorem isPPTOn_runPauseWord :
    IsPPTOn encWordRunPauseArgs encWordPauseResult
      (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have := isPPTOn_runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv
    htag hbound hnfGen hpreRounds hchallengeSpends hadv
  realize_ppt [runPauseWord]

end PausePPT

private theorem eval_runPauseWord_eq
    (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (cutoff : ℕ) :
    ProbComp.eval (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, ck, dummyNf, b, cutoff⟩) =
      (ProbComp.eval (Unlinkability.runPause
        (wordSimEnv Com tag S bound sys nfGen n ck dummyNf)
        (adv.toTyped (preRounds n) (challengeSpends n) n) b cutoff)).map PauseResult.toWord := by
  simp only [runPauseWord, runPause, WordUnlinkAdversary.toTyped, pmf_norm]
  peel_binds rawInit
  set initOut := initOutputDecoder.decode rawInit
  cases hbounds :
      0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n with
  | false =>
    simp [PauseResult.toWord, SimContinuation.toWord]
  | true =>
    -- Check issuance slot 0, issuance slot 1, and issuance signature verification before looping.
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    peel_binds nf0
    by_cases h0 : 0 = cutoff
    · simp [h0, PauseResult.toWord, SimContinuation.toWord]
    · simp only [h0, ↓reduceIte, wordSimEnv, WordOpeningCommitment.openingCommitment,
        WordProverSystem.prover, pmf_norm]
      peel_binds r0 pi0 nf1
      by_cases h1 : 1 = cutoff
      · simp [h1, PauseResult.toWord, SimContinuation.toWord]
      · simp only [h1, ↓reduceIte, runPauseAfterNf1Word, pmf_norm]
        peel_binds r1 pi1 rawIss
        set issResp := issueRespDecoder.decode rawIss
        set c0 := Com.eval n ck (encCommitMsg ⟨dummyNf, initOut.ctx, 0⟩) r0
        set c1 := Com.eval n ck (encCommitMsg ⟨dummyNf, initOut.ctx, 0⟩) r1
        cases hiss : S.verify initOut.pk (tag n c0 0) issResp.s0 &&
            S.verify initOut.pk (tag n c1 0) issResp.s1 with
        | false =>
          dsimp only [issResp, c0, c1] at hiss ⊢
          simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte]
          simp [PauseResult.toWord, SimContinuation.toWord, pmf_norm]
        | true =>
          dsimp only [issResp, c0, c1] at hiss ⊢
          simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          simpa only [Nat.sub_self, wordSimEnv, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped] using
            run_prePauseIterate_eq Com tag S bound sys nfGen preRounds challengeSpends adv n ck
              dummyNf initOut.pk initOut.ctx b cutoff (preRounds n) (le_refl _)
              ⟨nf0, initOut.t0, 0⟩ ⟨nf1, initOut.t1, 0⟩ issResp.st

private theorem challengeLoopSim_cutoff_ge_total {pR cS : ℕ}
    (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (advT : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) pR cS)
    (pk ctx : List Bool) (hop₁ hop₂ rem : ℕ) (hrem : rem ≤ cS)
    (h1 : 2 + pR + cS ≤ hop₁) (h2 : 2 + pR + cS ≤ hop₂)
    (noteAct : SimNote (List Bool)) (balOther refOther : ℕ) (st : List Bool) :
    challengeLoopSim env advT pk ctx hop₁ rem hrem noteAct balOther refOther st =
      challengeLoopSim env advT pk ctx hop₂ rem hrem noteAct balOther refOther st := by
  induction rem generalizing noteAct balOther refOther st with
  | zero => rfl
  | succ rem' ih =>
    have ht1 : 2 + pR + (cS - (rem' + 1)) < hop₁ := by omega
    have ht2 : 2 + pR + (cS - (rem' + 1)) < hop₂ := by omega
    simp only [challengeLoopSim, ht1, ht2, ↓reduceIte]
    congr 1 with choice
    split_ifs
    · rfl
    · congr 1 with nfPrime
      congr 1 with rPrime
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ => ih (by omega) _ _ _ _

private theorem preLoopSim_cutoff_ge_total {pR cS : ℕ}
    (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (advT : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) pR cS)
    (pk ctx : List Bool) (b : Bool) (hop₁ hop₂ rem : ℕ) (hrem : rem ≤ pR)
    (h1 : 2 + pR + cS ≤ hop₁) (h2 : 2 + pR + cS ≤ hop₂)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    preLoopSim env advT pk ctx b hop₁ rem hrem note0 note1 st =
      preLoopSim env advT pk ctx b hop₂ rem hrem note0 note1 st := by
  induction rem generalizing note0 note1 st with
  | zero =>
    cases b <;>
      exact challengeLoopSim_cutoff_ge_total env advT pk ctx hop₁ hop₂ cS (le_refl _) h1 h2
        _ _ _ _
  | succ rem' ih =>
    have ht1 : 2 + (pR - (rem' + 1)) < hop₁ := by omega
    have ht2 : 2 + (pR - (rem' + 1)) < hop₂ := by omega
    simp only [preLoopSim, ht1, ht2, ↓reduceIte]
    congr 1 with choice
    cases spendAdmissible env.bound (if choice.client then note1 else note0).bal
        (if choice.client then note1 else note0).ref choice.debit
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      congr 1 with nfPrime
      congr 1 with rPrime
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ => ih (by omega) _ _ _

private theorem resumeAfterCom_cutoff_min_eq {pR cS : ℕ}
    (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (advT : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) pR cS)
    (hop : ℕ)
    (cont : SimContinuation (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      pR cS) (cStar : List Bool) :
    resumeAfterCom env advT (min hop (2 + pR + cS - 1)) cont cStar =
      resumeAfterCom env advT hop cont cStar := by
  by_cases hlt : hop < 2 + pR + cS
  · rw [Nat.min_eq_left (by omega)]
  · have hge1 : 2 + pR + cS ≤ min hop (2 + pR + cS - 1) + 1 := by omega
    have hge2 : 2 + pR + cS ≤ hop + 1 := by omega
    cases cont with
    | done res => rfl
    | issue0 b pk ctx t0 t1 st nf0 =>
      simp only [resumeAfterCom]
      congr 1 with pi0
      congr 1 with nf1
      congr 1 with r1
      congr 1 with pi1
      congr 1 with issResp
      exact ite_congr rfl (fun _ => rfl) fun _ =>
        preLoopSim_cutoff_ge_total env advT pk ctx b _ _ pR (le_refl _) hge1 hge2 _ _ _
    | issue1 b pk ctx t0 t1 st nf0 c0 pi0 nf1 =>
      simp only [resumeAfterCom]
      congr 1 with pi1
      congr 1 with issResp
      exact ite_congr rfl (fun _ => rfl) fun _ =>
        preLoopSim_cutoff_ge_total env advT pk ctx b _ _ pR (le_refl _) hge1 hge2 _ _ _
    | pre b pk ctx note0 note1 cClient d st nfPrime tPrime i hi =>
      simp only [resumeAfterCom]
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ =>
        preLoopSim_cutoff_ge_total env advT pk ctx b _ _ (pR - (i + 1)) (by omega) hge1 hge2 _ _ _
    | chal pk ctx noteAct balOther refOther st d nfPrime tPrime j hj =>
      simp only [resumeAfterCom]
      congr 1 with pi
      congr 1 with resp
      exact ite_congr rfl (fun _ => rfl) fun _ =>
        challengeLoopSim_cutoff_ge_total env advT pk ctx _ _ (cS - (j + 1)) (by omega)
          hge1 hge2 _ _ _ _

/-- Word-level `Encryption.WordAdversary` hiding reduction realizing
`Unlinkability.unlinkHidingReduction` via dyadic slot sampling (`sampleDyadicIndex`). -/
noncomputable def unlinkHidingReductionWord : Encryption.WordAdversary where
  choose n keyWord := do
    let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    let total := 2 + preRounds n + challengeSpends n
    let hop ← ProbComp.sampleDyadicIndex total
    if hop < total then
      let (msgs, st) ←
        (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)).choose ck
      return
        { msg₀ := encCommitMsg msgs.msg₀, msg₁ := encCommitMsg msgs.msg₁,
          state := encWordUnlinkHidingState
            ⟨st.ck, st.dummyNf, st.b, st.hop.val, st.cont.toWord⟩ }
    else
      let dummyMsg := encCommitMsg ⟨[], [], 0⟩
      return
        { msg₀ := dummyMsg, msg₁ := dummyMsg,
          state := encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩ }
  guess n stateWord cStar :=
    let st := wordUnlinkHidingStateDecoder.decode stateWord
    (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
      (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)).guess
      ⟨st.ck, st.dummyNf, st.b,
        ⟨min st.hop (2 + preRounds n + challengeSpends n - 1), by omega⟩,
        st.cont.toTyped (preRounds n) (challengeSpends n)⟩ cStar

private theorem eval_wordHidingGame_eq_padded (n : ℕ) (bHide : Bool) :
    Com.toCommitmentScheme.hidingGame Com.keyDist
        (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
        bHide n =
      (PMF.uniformOfFintype (Fin (dyadicSize (2 + preRounds n + challengeSpends n)))).bind
        fun h =>
          if h.val < 2 + preRounds n + challengeSpends n then
            ProbComp.eval ((Com.openingCommitment n).toScheme.hidingExperiment
              (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
                (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) bHide)
          else PMF.pure false := by
  dsimp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
    WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme,
    unlinkHidingReductionWord]
  simp only [ProbComp.eval_sampleDyadicIndex, Decoder.decode_enc, and_true, pmf_norm]
  peel_binds h
  by_cases hlt : h.val < 2 + preRounds n + challengeSpends n
  · simp only [hlt, ↓reduceIte, Commitment.Scheme.hidingExperiment, lrExperiment,
      OpeningCommitment.toScheme, Commitment.Scheme.commitment,
      WordOpeningCommitment.openingCommitment, wordUnlinkHidingStateDecoder.decode_enc, pmf_norm]
    peel_binds ck pair r
    rcases pair with ⟨msgs, st⟩
    have hsel : (if bHide then encCommitMsg msgs.msg₁ else encCommitMsg msgs.msg₀) =
        encCommitMsg (msgs.select bHide) := by
      cases bHide <;> rfl
    have hhop : (⟨min st.hop.val (2 + preRounds n + challengeSpends n - 1),
        by omega⟩ : Fin (2 + preRounds n + challengeSpends n)) = st.hop :=
      Fin.ext (Nat.min_eq_left (by omega))
    simp only [hsel, hhop, SimContinuation.toWord_toTyped]
  · simp only [hlt, ↓reduceIte, wordUnlinkHidingStateDecoder.decode_enc,
      unlinkHidingReduction, WordSimContinuation.toTyped, resumeAfterCom, pmf_norm, PMF.bind_const,
      Bool.false_eq_true, decide_false]

/-- Exact scaled hiding-advantage correspondence between `Unlinkability.unlinkHidingReduction`
and `unlinkHidingReductionWord` at security parameter `n`. -/
theorem advantage_hidingGame_unlinkHidingReductionWord_eq (n : ℕ) :
    ((2 + preRounds n + challengeSpends n : ℕ) : ℝ) *
        (Experiment.advantage
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) false)
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) true) :
          ℝ) =
      ((dyadicSize (2 + preRounds n + challengeSpends n) : ℕ) : ℝ) *
        (Game.advantage
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            false n)
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            true n) : ℝ) := by
  let N : ℕ := 2 + preRounds n + challengeSpends n
  let D : ℕ := dyadicSize N
  have hNpos : 0 < N := Nat.add_pos_left (Nat.add_pos_left (by decide) _) _
  have hle : N ≤ D := (lt_dyadicSize N).le
  let gTyped (bHide : Bool) : Game :=
    ProbComp.eval ((Com.openingCommitment n).toScheme.hidingExperiment
      (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
        (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) bHide)
  let dVal : ℝ := (Game.succProbability (gTyped false) : ℝ) - Game.succProbability (gTyped true)
  have hdiff (i : Fin D) :
      (Game.succProbability (if i.val < N then gTyped false else PMF.pure false) : ℝ) -
        Game.succProbability (if i.val < N then gTyped true else PMF.pure false) =
      if i.val < N then dVal else 0 := by
    split_ifs <;> simp [dVal, Game.succProbability]
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_advantage,
    eval_wordHidingGame_eq_padded, eval_wordHidingGame_eq_padded]
  simp only [Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast,
    Fintype.card_fin]
  dsimp only [N, D, gTyped] at hdiff ⊢
  simp only [← sub_div, ← Finset.sum_sub_distrib, hdiff]
  have hpad := congrArg abs (mul_uniform_eq_padded_ite N D hNpos hle fun _ => dVal)
  have hconst : (∑ _ : Fin N, dVal) / (N : ℝ) = dVal := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ dVal (Nat.cast_ne_zero.mpr hNpos.ne')
  rw [hconst, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at hpad
  simpa only [dVal, gTyped, N, D] using hpad

end HidingReductionMain

/-- Replacing a slot-dependent branch under `ProbComp.sampleDyadicIndex N` (`[NeZero N]`) by its
uniform average over `Fin N` preserves the exact `PMF` law on every active index `i < N`. -/
private theorem bind_sampleDyadicIndex_eq_bind_uniform {β : Type} {N : ℕ} [NeZero N]
    (f : Fin N → PMF β) (q : PMF β) :
    (ProbComp.eval (ProbComp.sampleDyadicIndex N)).bind
        (fun i => if h : i < N then f ⟨i, h⟩ else q) =
      (ProbComp.eval (ProbComp.sampleDyadicIndex N)).bind
        (fun i => if i < N then (PMF.uniformOfFintype (Fin N)).bind f else q) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hle : N ≤ dyadicSize N := (lt_dyadicSize N).le
  have hNne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  ext y
  simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype, ← Finset.mul_sum,
    Function.comp_apply]
  congr 1
  have hl := sum_fin_dyadic_split hle (fun i : Fin N => f i y) (q y)
  have hr := sum_fin_dyadic_split hle (fun _ : Fin N => (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, f i y) (q y)
  have hL : (∑ x : Fin (dyadicSize N), (if h : x.val < N then f ⟨x.val, h⟩ else q) y) =
      ∑ x : Fin (dyadicSize N), if h : x.val < N then f ⟨x.val, h⟩ y else q y :=
    Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  have hR : (∑ x : Fin (dyadicSize N),
        (if x.val < N then (PMF.uniformOfFintype (Fin N)).bind f else q) y) =
      ∑ x : Fin (dyadicSize N),
        if h : x.val < N then (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, f i y else q y :=
    Finset.sum_congr rfl fun x _ => by
      by_cases h : x.val < N
      · simp only [h, ↓reduceIte, ↓reduceDIte, PMF.bind_apply, PMF.uniformOfFintype_apply,
          Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
      · simp only [h, ↓reduceIte, ↓reduceDIte]
  rw [hL, hR, hl, hr]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hNne hNtop, one_mul]

/-- `unlinkHidingReductionWord` is uniform strict PPT (`Encryption.WordAdversary.IsPPT`). -/
theorem isPPT_unlinkHidingReductionWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv).IsPPT := by
  constructor
  · have := isPPTOn_runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      htag hbound hnfGen hpreRounds hchallengeSpends hadv
    have hchoose : IsPPTOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
        (fun p => do
          let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode p.2).2
          let total := 2 + preRounds p.1 + challengeSpends p.1
          let hop ← ProbComp.sampleDyadicIndex total
          if hop < total then
            let dummyNf ← nfGen p.1
            let b ← ProbComp.uniform Bool
            let res ← runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
              ⟨p.1, ck, dummyNf, b, hop⟩
            return
              { msg₀ := encCommitMsg res.msgReal, msg₁ := encCommitMsg res.msgDummy,
                state := encWordUnlinkHidingState ⟨ck, dummyNf, b, hop, res.cont⟩ }
          else
            let dummyMsg := encCommitMsg ⟨[], [], 0⟩
            return
              { msg₀ := dummyMsg, msg₁ := dummyMsg,
                state := encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩ }) := by
      realize_ppt
    refine hchoose.congr fun ⟨n, keyWord⟩ => ?_
    set ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    set total := 2 + preRounds n + challengeSpends n
    have htotPos : 0 < total := by omega
    have : NeZero total := ⟨htotPos.ne'⟩
    dsimp only [unlinkHidingReductionWord]
    simp only [ProbComp.eval_bind]
    let f (h : Fin total) : PMF (Encryption.ChoiceOut (List Bool)) :=
      (ProbComp.eval (nfGen n)).bind fun dummyNf =>
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun b =>
          (ProbComp.eval (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
            ⟨n, ck, dummyNf, b, h.val⟩)).map fun res =>
              { msg₀ := encCommitMsg res.msgReal, msg₁ := encCommitMsg res.msgDummy,
                state := encWordUnlinkHidingState ⟨ck, dummyNf, b, h.val, res.cont⟩ }
    let q : PMF (Encryption.ChoiceOut (List Bool)) :=
      PMF.pure
        { msg₀ := encCommitMsg ⟨[], [], 0⟩, msg₁ := encCommitMsg ⟨[], [], 0⟩,
          state := encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩ }
    trans (ProbComp.eval (ProbComp.sampleDyadicIndex total)).bind
        (fun hop => if h : hop < total then f ⟨hop, h⟩ else q)
    · refine congrArg (PMF.bind _) (funext fun hop => ?_)
      by_cases h : hop < total
      · simp only [h, ↓reduceIte, ↓reduceDIte, f, pmf_norm, PMF.map]
      · simp only [h, ↓reduceIte, ↓reduceDIte, q, pmf_norm]
    · rw [bind_sampleDyadicIndex_eq_bind_uniform f q]
      refine congrArg (PMF.bind _) (funext fun hop => ?_)
      by_cases h : hop < total
      · simp only [total, h, ↓reduceIte, f, unlinkHidingReduction, ProbComp.eval_uniform, pmf_norm]
        pmf_swap with dummyNf b slot
        rw [eval_runPauseWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv n ck
          dummyNf b slot.val, PMF.map_comp, ← PMF.bind_pure_comp]
        rfl
      · dsimp only [total] at h ⊢
        simp only [h, ↓reduceIte, q, ck, pmf_norm]
  · have := isPPTOn_resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv
      htag hbound hnfGen hpreRounds hchallengeSpends hadv
    have hguess : IsPPTOn Encryption.encGuessInput encBool
        (fun p => do
          let st := wordUnlinkHidingStateDecoder.decode p.2.1
          let g ← resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv
            p.1 st p.2.2
          return decide (g = st.b)) := by
      realize_ppt
    refine hguess.congr fun ⟨n, stateWord, cStar⟩ => ?_
    set st := wordUnlinkHidingStateDecoder.decode stateWord
    dsimp only [unlinkHidingReductionWord, unlinkHidingReduction]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [eval_resumeAfterComWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv n st
      cStar, ← resumeAfterCom_cutoff_min_eq]

end HidingReduction

/-! ### 5. Word-level unlinkability game and concrete/asymptotic security -/

section WordUnlinkabilityGame

variable (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
  (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
  (bound : ℕ → ℕ) (sys : WordProverSystem)

/-- Word-level adaptive malicious-issuer unlinkability experiment at security parameter `n`. -/
@[expose] noncomputable def unlinkabilityWordGame
    (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (b : Bool) (n : ℕ) : Game :=
  unlinkabilityExperiment (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
    (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n) b

/-- Concrete adaptive malicious-issuer unlinkability advantage bound for `unlinkabilityWordGame`
via `zkDistinguisherWord` against `multiProofZKWordGame` and `unlinkHidingReductionWord` against
`Com.toCommitmentScheme.hidingGame`. -/
theorem unlinkabilityWordGame_advantage_le (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary) (n : ℕ) :
    (Game.advantage
      (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv false n)
      (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv true n) :
        ℝ) ≤
      2 * (Game.advantage
        (multiProofZKWordGame Com tag S bound sys
          (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
          true n)
        (multiProofZKWordGame Com tag S bound sys
          (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
          false n) : ℝ) +
        2 * ((dyadicSize (2 + preRounds n + challengeSpends n) : ℕ) : ℝ) *
          (Game.advantage
            (Com.toCommitmentScheme.hidingGame Com.keyDist
              (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
              false n)
            (Com.toCommitmentScheme.hidingGame Com.keyDist
              (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
              true n) : ℝ) := by
  have hbase := unlinkabilityExperiment_advantage_le (Com.openingCommitment n) (nfGen n) (tag n)
    (S.toScheme n) (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)
  have hzkT := eval_multiProofZKWordGame_eq Com nfGen tag S bound sys proofBound hproofBoundP
    hproofBoundS hproofMono preRounds challengeSpends adv true n
  have hzkF := eval_multiProofZKWordGame_eq Com nfGen tag S bound sys proofBound hproofBoundP
    hproofBoundS hproofMono preRounds challengeSpends adv false n
  simp only [↓reduceIte, Bool.false_eq_true] at hzkT hzkF
  have hhide := advantage_hidingGame_unlinkHidingReductionWord_eq Com tag S bound sys nfGen
    preRounds challengeSpends adv n
  rw [← hzkT, ← hzkF] at hbase
  rw [mul_assoc, hhide, ← mul_assoc] at hbase
  exact hbase

end WordUnlinkabilityGame

/-- Asymptotic adaptive malicious-issuer unlinkability for uniform strict-PPT word adversaries with
additive per-round state growth: assuming polynomial-time `Com`, `nfGen`, `tag`, `bound`,
`preRounds`, `challengeSpends`, a polynomial-time valid-signature length bound for `S`, multi-proof
computational zero knowledge (`WordMultiProofZK`), and commitment hiding
(`Com.toCommitmentScheme.ComputationalHiding`), every uniform strict-PPT `WordUnlinkAdversary`
with additive per-round state growth has negligible advantage in `unlinkabilityWordGame`. -/
theorem negligible_unlinkabilityWordGame_of_wordMultiProofZK
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (hsigVerify : ∃ sigVerifyBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2) encNatPair encUnary ∧
      ∀ n pk msg sig, S.verify pk msg sig = true →
        sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (hzk : WordMultiProofZK Com tag S bound sys)
    (hhide : Com.toCommitmentScheme.ComputationalHiding Com.keyDist)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    Negligible fun n =>
      Game.advantage
        (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv false n)
        (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv true n) := by
  obtain ⟨proofBound, hproofPoly, hproofMono, hproofP, hproofS⟩ := sys.exists_proof_length_bound
  obtain ⟨sigVerifyBound, hsigPoly, hsigBound⟩ := hsigVerify
  have hZK := hzk (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends
      adv)
    (isOraclePPT_zkDistinguisherWord Com nfGen hnfGen tag htag S sigVerifyBound hsigPoly hsigBound
      bound hbound proofBound hproofPoly preRounds challengeSpends hpreRounds hchallengeSpends
      adv hadv)
  have hHide := hhide
    (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
    (isPPT_unlinkHidingReductionWord Com tag htag S bound hbound sys nfGen hnfGen preRounds
      challengeSpends hpreRounds hchallengeSpends adv hadv)
  negligible using fun n => unlinkabilityWordGame_advantage_le Com nfGen tag S bound sys
    proofBound hproofP hproofS hproofMono preRounds challengeSpends adv n

end Cslib.Crypto.AnonymousToken.Unlinkability
