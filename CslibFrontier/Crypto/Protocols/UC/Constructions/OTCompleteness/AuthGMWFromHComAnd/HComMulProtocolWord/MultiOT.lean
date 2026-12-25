/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.MulOTWord
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulReal
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fMulOTWord`

Defines the word-state counterpart `fMulOTWord len` of the `MulOTSID`-indexed dynamic multi-session
fixed-length string-OT functionality `(fotFixedLen len).multiSession MulOTSID`, proves exact UC
execution equivalence (`eval_exec_fMulOTWord_eq`), and certifies both `IdealFunctionality.IsPPT`
(`fMulOTWord_isPPT`) and an explicit linear-in-request certificate behind `corruptRouter`
(`fMulOTWord_exists_linear_cert`) for downstream heterogeneous composition (#1212).

## Lazy width normalization

`IdealFunctionality.PPTCertificate.preserve_onInput` bounds additive encoded-state growth by a
function of the request word alone (independent of `κ` and the stored state). Eagerly storing
`fitOTMessages msgLen msgs` on `OTInput.send ⟨[], []⟩` would grow the state by `2 * msgLen` bits.
Instead, the private word state pairs `msgLen` in unary (`Decoder.unary`) with the shared
four-table `MulOTWordState` from `AuthGMWFromHComAnd.MulOTWord` and steps with `eagerNorm := false`,
recording raw submitted `OTMessages (List Bool)` in `ot.msgs` and truncating / `false`-padding the
selected message to `msgLen` bits lazily on receiver `OTInput.query` via `MulOTWordState.recvOut`
and `BitString.listRow`. Because `OTState.status` and `fotFixedLenBackdoor` inspect only
`senderMsgs.isSome`, this is observationally identical to
`(fotFixedLen len).multiSession MulOTSID`, while keeping per-step state growth `O(|req|)` and
receiver reply length bounded by `|enc s| + O(1)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fMulOTWord`: association-list word-state counterpart of
  `(fotFixedLen len).multiSession MulOTSID`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fMulOTWord_eq`: exact UC execution equivalence between
  `fMulOTWord len` and `(fotFixedLen len).multiSession MulOTSID`.
* `Cslib.Crypto.Protocols.UC.fMulOTWord_isPPT`: uniform strict-PPT certificate for `fMulOTWord len`
  whenever `len` is computable in polynomial time from unary `κ` to unary `len κ`.
* `Cslib.Crypto.Protocols.UC.fMulOTWord_exists_linear_cert`: uniform strict-PPT certificate for
  `corruptRouter C ((fMulOTWord len).toProtocol κ C)` with explicit linear-in-request reply and
  encoded-state growth bounds (`16 * |req| + 64`).

## Scope and guarantees

All results live in this library's static-corruption, two-party, pull-based word-port UC model
(`UC.WordInterface`, `UC.PPT`). No equivalence with interactive Turing machine UC [Canetti2020] is
claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer (with explicit abort following `UC.fot`).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Lazy width normalization and private fixed-length wrapper state -/

private structure FixedLenMulOTWordState : Type where
  msgLen : ℕ := 0
  ot : MulOTWordState := {}
  deriving DecidableEq

private dec_structure encFixedLenMulOTWordState fixedLenMulOTWordStateDecoder :
    FixedLenMulOTWordState where
  msgLen : Decoder.unary,
  ot : mulOTWordStateDecoder

private def FixedLenMulOTWordState.toSession (s : FixedLenMulOTWordState) (sid : MulOTSID) :
    FixedLenOTState :=
  s.ot.toSession s.msgLen sid

private def FixedLenMulOTWordState.stepInput (s : FixedLenMulOTWordState) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    Option (OTOutput (List Bool)) × FixedLenMulOTWordState :=
  let res := s.ot.stepIn s.msgLen false i req
  (res.1, { s with ot := res.2 })

private def FixedLenMulOTWordState.stepBackdoor (s : FixedLenMulOTWordState)
    (req : SubSessionBackdoor MulOTSID OTBackdoor) :
    OTBackdoorReply × FixedLenMulOTWordState :=
  let res := s.ot.stepBack req
  (res.1, { s with ot := res.2 })

/-- Association-list word-state counterpart of `(fotFixedLen len).multiSession MulOTSID`, storing
`msgLen := len κ` in unary and normalizing submitted sender messages lazily on receiver `query`. -/
def fMulOTWord (len : ℕ → ℕ) :
    IdealFunctionality 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply where
  State := FixedLenMulOTWordState
  init κ _ := pure { msgLen := len κ }
  onInput i req s := pure (s.stepInput i req)
  onBackdoor req s := pure (s.stepBackdoor req)

/-! ### Exact UC execution equivalence with `(fotFixedLen len).multiSession MulOTSID` -/

private theorem stepInput_toSession (s : FixedLenMulOTWordState) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    ((s.stepInput i req).1, (s.stepInput i req).2.toSession) =
      multiOTStepIn i req s.toSession :=
  MulOTWordState.stepIn_toSession s.msgLen false i req s.ot

private theorem stepBackdoor_toSession (s : FixedLenMulOTWordState)
    (req : SubSessionBackdoor MulOTSID OTBackdoor) :
    ((s.stepBackdoor req).1, (s.stepBackdoor req).2.toSession) =
      multiOTStepBack req s.toSession :=
  MulOTWordState.stepBack_toSession s.msgLen req s.ot

private def eagerMulOT (len : ℕ → ℕ) :
    Protocol 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply :=
  fun κ _ =>
    { State := MulOTSID → FixedLenOTState
      init := pure fun _ => { msgLen := len κ }
      handle
        | .inl (i, req) => fun ot => pure (multiOTStepIn i req ot)
        | .inr req => fun ot => pure (multiOTStepBack req ot) }

private theorem eval_exec_fMulOTWord_eq_eager (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (SubSessionBackdoor MulOTSID OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
    (κ : ℕ) (z : List Bool) :
    (exec (fMulOTWord len).toProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (eagerMulOT len) (dummyAdversary 2 _ _) C Z κ z).eval := by
  have hInd := kernel_ucDummy_exact_indistinguishableWithin
    (π₁ := (fMulOTWord len).toProtocol) (π₂ := eagerMulOT len)
    (fun _ _ _ => True) (fun _ _ s => PMF.pure s.toSession)
    (fun κ C => by
      simp only [IdealFunctionality.toProtocol, fMulOTWord, eagerMulOT, ProbComp.eval_pure,
        PMF.pure_bind]
      rfl)
    (fun _ _ _ _ => trivial)
    (fun κ C q s _ => by
      rcases q with ⟨i, req⟩ | req
      · simp only [IdealFunctionality.toProtocol, fMulOTWord, eagerMulOT, StateT.run,
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
        exact congrArg PMF.pure (stepInput_toSession s i req)
      · simp only [IdealFunctionality.toProtocol, fMulOTWord, eagerMulOT, StateT.run,
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
        exact congrArg PMF.pure (stepBackdoor_toSession s req))
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ (_ : Unit) _ => True)
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (hInd κ () ⟨C, Z, z⟩ trivial))

private theorem eval_exec_multiSession_fotFixedLen_eq_eager (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (SubSessionBackdoor MulOTSID OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
    (κ : ℕ) (z : List Bool) :
    (exec ((fotFixedLen len).multiSession MulOTSID).toProtocol
        (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (eagerMulOT len) (dummyAdversary 2 _ _) C Z κ z).eval := by
  have hInd := kernel_ucDummy_exact_indistinguishableWithin
    (π₁ := ((fotFixedLen len).multiSession MulOTSID).toProtocol) (π₂ := eagerMulOT len)
    (fun κ _ s => s.secParam = κ)
    (fun κ _ s => PMF.pure fun sid => (s.sessions sid).getD { msgLen := len κ })
    (fun κ C => by
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, eagerMulOT,
        ProbComp.eval_pure, PMF.pure_bind]
      rfl)
    (fun κ C s hs => by
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession,
        ProbComp.eval_pure] at hs
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := s)).mp hs
      rfl)
    (fun κ C q s hs => by
      rcases q with ⟨i, req⟩ | req <;>
        simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
          eagerMulOT, StateT.run, hs, lazySessionStep_pure rfl (fun _ => rfl),
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map,
          multiOTStepIn, multiOTStepBack, fun_getD_update])
    (fun κ C q s hs y hy => by
      rcases q with ⟨i, req⟩ | req <;>
        (simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
          StateT.run, lazySessionStep_pure rfl (fun _ => rfl), ProbOracleComp.sample_pure,
          Machine.closeEval_pure] at hy
         obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := y)).mp hy
         exact hs))
    (fun _ (_ : Unit) _ => True)
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (hInd κ () ⟨C, Z, z⟩ trivial))

/-- Exact UC execution equivalence between `fMulOTWord len` and
`(fotFixedLen len).multiSession MulOTSID` for every adversary, static corruption set, environment,
security parameter, and auxiliary input. -/
theorem eval_exec_fMulOTWord_eq (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fMulOTWord len).toProtocol A C Z κ z).eval =
      (exec ((fotFixedLen len).multiSession MulOTSID).toProtocol A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (fMulOTWord len).toProtocol,
    exec_eq_exec_dummy ((fotFixedLen len).multiSession MulOTSID).toProtocol,
    eval_exec_fMulOTWord_eq_eager, ← eval_exec_multiSession_fotFixedLen_eq_eager]

/-! ### Polynomial-time step certificates -/

private structure MulOTInCtx : Type where
  party : Fin 2
  sid : MulOTSID
  inp : OTInput (List Bool)
  st : FixedLenMulOTWordState

private dec_structure encMulOTInCtx mulOTInCtxDecoder : MulOTInCtx where
  party : (WordPort.finDecoder 2),
  sid : mulOTSIDDecoder,
  inp : otBitsInputDecoder,
  st : fixedLenMulOTWordStateDecoder

private theorem computable_otInputEquiv :
    ComputableInPolyTime (otInputEquiv (List Bool)) encOTBitsInput
      (encSum encOTBitsMsgs (encSilentOption encBool)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private def otInputTag (x : OTInput (List Bool)) : Fin 3 :=
  Sum.elim (fun _ => 0) (fun o => if o.isSome then 1 else 2) (otInputEquiv (List Bool) x)

private def otInputMsgs (x : OTInput (List Bool)) : OTMessages (List Bool) :=
  Sum.elim id (fun _ => ⟨[], []⟩) (otInputEquiv (List Bool) x)

private def otInputChoice (x : OTInput (List Bool)) : Bool :=
  Sum.elim (fun _ => false) (fun o => o.getD false) (otInputEquiv (List Bool) x)

@[local fun_prop] private theorem computable_otInputTag :
    ComputableInPolyTime otInputTag encOTBitsInput (encFinEnum (Fin 3)) := by
  have h : ComputableInPolyTime
      (Sum.elim (fun _ : OTMessages (List Bool) => (0 : Fin 3))
        (fun o : Option Bool => if o.isSome then (1 : Fin 3) else 2))
      (encSum encOTBitsMsgs (encSilentOption encBool)) (encFinEnum (Fin 3)) := by
    realize_ppt
  exact h.comp computable_otInputEquiv

@[local fun_prop] private theorem computable_otInputMsgs :
    ComputableInPolyTime otInputMsgs encOTBitsInput encOTBitsMsgs := by
  have h : ComputableInPolyTime
      (Sum.elim (fun m : OTMessages (List Bool) => m)
        (fun _ : Option Bool => (⟨[], []⟩ : OTMessages (List Bool))))
      (encSum encOTBitsMsgs (encSilentOption encBool)) encOTBitsMsgs := by
    realize_ppt
  exact h.comp computable_otInputEquiv

@[local fun_prop] private theorem computable_otInputChoice :
    ComputableInPolyTime otInputChoice encOTBitsInput encBool := by
  have h : ComputableInPolyTime
      (Sum.elim (fun _ : OTMessages (List Bool) => false)
        (fun o : Option Bool => o.getD false))
      (encSum encOTBitsMsgs (encSilentOption encBool)) encBool := by
    realize_ppt
  exact h.comp computable_otInputEquiv

private theorem computable_listRow_zero_with {α : Type} {ea : α ↪ List Bool}
    {l : α → ℕ} {bs : α → List Bool}
    (hl : ComputableInPolyTime l ea encUnary) (hbs : ComputableInPolyTime bs ea encBits) :
    ComputableInPolyTime (fun a => BitString.listRow (l a) 0 (bs a)) ea encBits :=
  (ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hbs ((ComputableInPolyTime.bitsReplicate false).comp hl))
    hl).of_enc_eq (fun _ => by
      simp only [BitString.listRow, Nat.zero_mul, List.drop_zero, Function.comp_apply])

private theorem computable_mulOT_queryOut :
    ComputableInPolyTime (fun c : MulOTInCtx => c.st.ot.recvOut c.st.msgLen c.sid)
      encMulOTInCtx (encSilentOption encOTBitsOutput) := by
  have hsel : ComputableInPolyTime (fun c : MulOTInCtx =>
      let m := (c.st.ot.msgs.lookup c.sid).getD ⟨[], []⟩
      let b := (c.st.ot.choice.lookup c.sid).getD false
      if b then m.m₁ else m.m₀) encMulOTInCtx encBits := by
    realize_ppt
  have hfit := computable_listRow_zero_with (l := fun c : MulOTInCtx => c.st.msgLen)
    (by realize_ppt) hsel
  have hraw : ComputableInPolyTime (fun c : MulOTInCtx =>
      if c.st.ot.abort.contains c.sid then some (none : Option (List Bool))
      else if c.st.ot.deliv.contains c.sid && (c.st.ot.msgs.lookup c.sid).isSome &&
          (c.st.ot.choice.lookup c.sid).isSome then
        some (some (BitString.listRow c.st.msgLen 0
          (let m := (c.st.ot.msgs.lookup c.sid).getD ⟨[], []⟩
           let b := (c.st.ot.choice.lookup c.sid).getD false
           if b then m.m₁ else m.m₀)))
      else none)
      encMulOTInCtx (encSilentOption (encSilentOption encBits)) := by
    realize_ppt
  refine hraw.of_enc_eq fun c => ?_
  dsimp only [MulOTWordState.recvOut, OTMessages.select]
  cases c.st.ot.abort.contains c.sid <;> cases c.st.ot.deliv.contains c.sid <;>
    cases c.st.ot.msgs.lookup c.sid <;> cases c.st.ot.choice.lookup c.sid <;> rfl

private theorem computable_mulOTWord_stepInput_ctx :
    ComputableInPolyTime (fun c : MulOTInCtx => c.st.stepInput c.party ⟨c.sid, c.inp⟩)
      encMulOTInCtx (encProd mulOTPartyPort.reply encFixedLenMulOTWordState) := by
  have hq := computable_mulOT_queryOut
  let branch : Fin 3 → MulOTInCtx → Option (OTOutput (List Bool)) × FixedLenMulOTWordState
    | 0 => fun c =>
      if c.party == 0 && (c.st.ot.msgs.lookup c.sid).isNone then
        (none, { c.st with
          ot := { c.st.ot with msgs := (c.sid, otInputMsgs c.inp) :: c.st.ot.msgs } })
      else (none, c.st)
    | 1 => fun c =>
      if !(c.party == 0) && (c.st.ot.choice.lookup c.sid).isNone then
        (none, { c.st with
          ot := { c.st.ot with choice := (c.sid, otInputChoice c.inp) :: c.st.ot.choice } })
      else (none, c.st)
    | 2 => fun c =>
      if !(c.party == 0) then (c.st.ot.recvOut c.st.msgLen c.sid, c.st) else (none, c.st)
  refine (ComputableInPolyTime.finite_cases
    (output := encProd mulOTPartyPort.reply encFixedLenMulOTWordState)
    (tagEncoding := encFinEnum (Fin 3))
    (tag := fun c : MulOTInCtx => otInputTag c.inp) (branch := branch)
    (by realize_ppt) fun t => ?_).of_enc_eq fun c => ?_
  · fin_cases t <;> dsimp only [branch]
    · realize_ppt
    · realize_ppt
    · realize_ppt
  · have h00 : ((0 : Fin 2) == 0) = true := rfl
    have h10 : ((1 : Fin 2) == 0) = false := rfl
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    rcases c with ⟨i, sid, inp, s⟩
    congr 1
    fin_cases i <;> cases inp <;>
      simp only [FixedLenMulOTWordState.stepInput, MulOTWordState.stepIn,
        branch, otInputTag, otInputMsgs, otInputChoice, otInputEquiv,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Option.isSome_some, Option.isSome_none, Option.getD_some,
        Fin.zero_eta, Fin.mk_one, h00, h10, h1ne,
        Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
    · by_cases hm : (s.ot.msgs.lookup sid).isNone = true <;>
        simp only [hm, ↓reduceIte, Bool.false_eq_true]
      rfl
    · by_cases hc : (s.ot.choice.lookup sid).isNone = true <;>
        simp only [hc, ↓reduceIte, Bool.false_eq_true]

private theorem computable_mulOTWord_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) ×
          FixedLenMulOTWordState =>
        p.2.stepInput p.1.1 p.1.2)
      (encProd mulOTPartyPort.query encFixedLenMulOTWordState)
      (encProd mulOTPartyPort.reply encFixedLenMulOTWordState) := by
  have hprep : ComputableInPolyTime
      (fun p : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) ×
          FixedLenMulOTWordState =>
        let q := p.1
        (⟨q.1, q.2.ssid, q.2.input, p.2⟩ : MulOTInCtx))
      (encProd mulOTPartyPort.query encFixedLenMulOTWordState) encMulOTInCtx := by
    dsimp only [mulOTPartyPort, WordPort.party, subSessionInputPort, fotBitsIn, WordPort.ofDecoder]
    realize_ppt
  exact (computable_mulOTWord_stepInput_ctx.comp hprep).of_enc_eq fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl

private theorem computable_mulOTWord_stepBackdoor :
    ComputableInPolyTime
      (fun p : SubSessionBackdoor MulOTSID OTBackdoor × FixedLenMulOTWordState =>
        p.2.stepBackdoor p.1)
      (encProd mulOTBackPort.query encFixedLenMulOTWordState)
      (encProd mulOTBackPort.reply encFixedLenMulOTWordState) := by
  have _ : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  have := finite_otStatus
  have hstat : ComputableInPolyTime OTBackdoorReply.status encOTStatus fotBoolBackPort.reply :=
    ComputableInPolyTime.of_finite _
  have htag : ComputableInPolyTime
      (fun p : SubSessionBackdoor MulOTSID OTBackdoor × FixedLenMulOTWordState => p.1.query)
      (encProd mulOTBackPort.query encFixedLenMulOTWordState) fotBoolBackPort.query := by
    dsimp only [mulOTBackPort, subSessionBackdoorPort]
    realize_ppt
  let branch : OTBackdoor → SubSessionBackdoor MulOTSID OTBackdoor × FixedLenMulOTWordState →
      OTBackdoorReply × FixedLenMulOTWordState
    | .query => fun p => (.status (p.2.ot.statusOf p.1.ssid), p.2)
    | .deliver => fun p =>
      if (p.2.ot.msgs.lookup p.1.ssid).isSome && (p.2.ot.choice.lookup p.1.ssid).isSome &&
          !p.2.ot.abort.contains p.1.ssid then
        (.ack, { p.2 with ot := { p.2.ot with deliv := p.1.ssid :: p.2.ot.deliv } })
      else (.ack, p.2)
    | .abort => fun p =>
      if !p.2.ot.deliv.contains p.1.ssid then
        (.ack, { p.2 with ot := { p.2.ot with abort := p.1.ssid :: p.2.ot.abort } })
      else (.ack, p.2)
  refine (ComputableInPolyTime.finite_cases
    (output := encProd mulOTBackPort.reply encFixedLenMulOTWordState)
    (tagEncoding := fotBoolBackPort.query)
    (tag := fun p => p.1.query) (branch := branch) htag fun q => ?_).of_enc_eq fun p => ?_
  · dsimp only [branch, mulOTBackPort, subSessionBackdoorPort, MulOTWordState.statusOf]
    cases q with
    | query => realize_ppt
    | deliver => realize_ppt
    | abort => realize_ppt
  · rcases p with ⟨⟨sid, q⟩, s⟩
    congr 1
    dsimp only [branch, FixedLenMulOTWordState.stepBackdoor, MulOTWordState.stepBack]
    cases q with
    | query => rfl
    | deliver =>
      by_cases hd : ((s.ot.msgs.lookup sid).isSome && (s.ot.choice.lookup sid).isSome &&
          !s.ot.abort.contains sid) = true
      · simp only [hd, ↓reduceIte]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    | abort =>
      by_cases ha : (!s.ot.deliv.contains sid) = true
      · simp only [ha, ↓reduceIte]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]

/-! ### Encoded-state and reply growth bounds -/

private theorem length_mulOT_stepInput_le
    (q : Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) (s : FixedLenMulOTWordState) :
    (encFixedLenMulOTWordState (s.stepInput q.1 q.2).2).length ≤
      (encFixedLenMulOTWordState s).length + 16 * (mulOTPartyPort.query q).length + 64 := by
  rcases q with ⟨i, ⟨sid, inp⟩⟩
  dsimp only [FixedLenMulOTWordState.stepInput, MulOTWordState.stepIn]
  have hq : (encMulOTSID sid).length + (encOTBitsInput inp).length ≤
      (mulOTPartyPort.query (i, ⟨sid, inp⟩)).length := by
    change _ ≤ (encProd (encFinEnum (Fin 2))
      (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput)
      (i, ⟨sid, inp⟩)).length
    enc_len [encSubSessionInput_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    cases inp with
    | send msgs =>
      dsimp only
      by_cases hm0 : (s.ot.msgs.lookup sid).isNone = true
      · simp only [hm0, ↓reduceIte, Bool.false_eq_true]
        have hm : (encOTBitsMsgs msgs).length ≤ (encOTBitsInput (.send msgs)).length := by
          change _ ≤ (encSum encOTBitsMsgs (encSilentOption encBool) (.inl msgs)).length
          enc_len
        enc_len [encFixedLenMulOTWordState_apply, encMulOTWordState_apply, hq, hm]
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        enc_len [encFixedLenMulOTWordState_apply]
    | choose _ | query =>
      enc_len [encFixedLenMulOTWordState_apply]
  · simp only [hi, ↓reduceIte]
    cases inp with
    | choose b =>
      dsimp only
      by_cases hc0 : (s.ot.choice.lookup sid).isNone = true
      · simp only [hc0, ↓reduceIte]
        enc_len [encFixedLenMulOTWordState_apply, encMulOTWordState_apply, hq]
      · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
        enc_len [encFixedLenMulOTWordState_apply]
    | send _ | query =>
      enc_len [encFixedLenMulOTWordState_apply]

private theorem length_mulOT_stepBackdoor_le
    (q : SubSessionBackdoor MulOTSID OTBackdoor) (s : FixedLenMulOTWordState) :
    (encFixedLenMulOTWordState (s.stepBackdoor q).2).length ≤
      (encFixedLenMulOTWordState s).length + 16 * (mulOTBackPort.query q).length + 64 := by
  rcases q with ⟨sid, cmd⟩
  have hq : (encMulOTSID sid).length ≤ (mulOTBackPort.query ⟨sid, cmd⟩).length := by
    change _ ≤ (encSubSessionBackdoor MulOTSID OTBackdoor encMulOTSID fotBoolBackPort.query
      ⟨sid, cmd⟩).length
    enc_len [encSubSessionBackdoor_apply]
  dsimp only [FixedLenMulOTWordState.stepBackdoor, MulOTWordState.stepBack]
  cases cmd with
  | query =>
    enc_len [encFixedLenMulOTWordState_apply]
  | deliver =>
    dsimp only
    by_cases hd : ((s.ot.msgs.lookup sid).isSome && (s.ot.choice.lookup sid).isSome &&
        !s.ot.abort.contains sid) = true
    · simp only [hd, ↓reduceIte]
      enc_len [encFixedLenMulOTWordState_apply, encMulOTWordState_apply, hq]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      enc_len [encFixedLenMulOTWordState_apply]
  | abort =>
    dsimp only
    by_cases ha : (!s.ot.deliv.contains sid) = true
    · simp only [ha, ↓reduceIte]
      enc_len [encFixedLenMulOTWordState_apply, encMulOTWordState_apply, hq]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      enc_len [encFixedLenMulOTWordState_apply]

private theorem length_reply_mulOT_stepInput_le
    (q : Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) (s : FixedLenMulOTWordState) :
    (mulOTPartyPort.reply (s.stepInput q.1 q.2).1).length ≤
      (encFixedLenMulOTWordState s).length + 16 := by
  have hlen : s.msgLen ≤ (encFixedLenMulOTWordState s).length := by
    enc_len [encFixedLenMulOTWordState_apply]
  rcases q with ⟨i, ⟨sid, inp⟩⟩
  dsimp only [FixedLenMulOTWordState.stepInput, MulOTWordState.stepIn]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    cases inp <;> dsimp only <;> (try split_ifs) <;> exact Nat.zero_le _
  · simp only [hi, ↓reduceIte]
    cases inp with
    | send _ => exact Nat.zero_le _
    | choose _ =>
      dsimp only
      split_ifs <;> exact Nat.zero_le _
    | query =>
      dsimp only [MulOTWordState.recvOut]
      split_ifs
      · change 1 ≤ _
        omega
      · cases s.ot.msgs.lookup sid <;> cases s.ot.choice.lookup sid
        all_goals try exact Nat.zero_le _
        change (true :: true :: BitString.listRow s.msgLen 0 _).length ≤ _
        simp only [List.length_cons, BitString.length_listRow]
        omega
      · exact Nat.zero_le _

private theorem length_reply_mulOT_stepBackdoor_le
    (q : SubSessionBackdoor MulOTSID OTBackdoor) (s : FixedLenMulOTWordState) :
    (mulOTBackPort.reply (s.stepBackdoor q).1).length ≤ 16 := by
  have hst : ∀ r : OTBackdoorReply, (fotBoolBackPort.reply r).length ≤ 16 := by
    rintro (⟨a, b, c, d⟩ | _)
    · cases a <;> cases b <;> cases c <;> cases d <;> decide
    · decide
  exact hst _

/-! ### Strict-PPT and linear-growth certificates -/

private noncomputable def fMulOTWordCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (fMulOTWord len).PPTCertificate mulOTPartyPort mulOTBackPort :=
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ msgLen := len p.1 } : FixedLenMulOTWordState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encFixedLenMulOTWordState := by
    realize_ppt
  { stateCodec := WordCodec.ofDecoder fixedLenMulOTWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fMulOTWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn fixedLenMulOTWordStateDecoder
      (fun p : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) ×
          FixedLenMulOTWordState =>
        p.2.stepInput p.1.1 p.1.2)
      (fun q => (fMulOTWord len).onInput q.1 q.2) (fun _ _ => rfl)
      computable_mulOTWord_stepInput
    onBackdoor := IdealFunctionality.wordStep_isPPTOn fixedLenMulOTWordStateDecoder
      (fun p : SubSessionBackdoor MulOTSID OTBackdoor × FixedLenMulOTWordState =>
        p.2.stepBackdoor p.1)
      (fMulOTWord len).onBackdoor (fun _ _ => rfl)
      computable_mulOTWord_stepBackdoor
    normalize := fixedLenMulOTWordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req =>
      16 * ((mulOTPartyPort.query (mulOTPartyPort.queryDecoder.decode req)).length +
        (mulOTBackPort.query (mulOTBackPort.queryDecoder.decode req)).length) + 64
    growth_poly := ((PolyBounded.const 16).mul
      (mulOTPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        mulOTBackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 64)
    preserve_onInput := fun req s result hres => by
      simp only [fMulOTWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_mulOT_stepInput_le _ s).trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fMulOTWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_mulOT_stepBackdoor_le _ s).trans (by
        dsimp only
        omega) }

/-- In the word-port UC model over `(mulOTPartyPort, mulOTBackPort)`, `fMulOTWord len` is uniform
strict PPT whenever `len` is computable in polynomial time from unary `κ` to unary `len κ`. -/
theorem fMulOTWord_isPPT {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (fMulOTWord len).IsPPT mulOTPartyPort mulOTBackPort :=
  ⟨fMulOTWordCert hlen⟩

/-- Uniform strict-PPT certificate for `corruptRouter C ((fMulOTWord len).toProtocol κ C)` with
explicit linear-in-request reply and encoded-state growth bounds for downstream
`PPTCertificate.isPPT_comp_of_steady` consumers. -/
theorem fMulOTWord_exists_linear_cert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    ∃ cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fMulOTWord len).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol mulOTPartyPort (WordPort.sum mulOTPartyPort mulOTBackPort)),
      ∀ (p : PPTParam 2) q s
        (y : protocolSpec 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
          (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
            (SubSessionBackdoor MulOTSID OTBackdoor))
          (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) q ×
          ((fMulOTWord len).toProtocol p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((UC.corruptRouter p.corrupted
            ((fMulOTWord len).toProtocol p.secParam p.corrupted)).handle q).run s)) →
        ((WordInterface.protocol mulOTPartyPort
            (WordPort.sum mulOTPartyPort mulOTBackPort)).reply q y.1).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            16 * ((WordInterface.protocol mulOTPartyPort
              (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64 ∧
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            16 * ((WordInterface.protocol mulOTPartyPort
              (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64 := by
  have hparty := WordPort.computable_partyIndex (n := 2)
    (subSessionInputPort mulOTSIDDecoder fotBitsIn)
  refine ⟨(fMulOTWordCert hlen).toProtocol.routeCorrupt hparty, fun p q s y hy => ?_⟩
  have hb := routeCorrupt_step_bounds ((fMulOTWord len).toProtocol p.secParam p.corrupted)
    p.corrupted WordInterface.empty p.replyBound mulOTPartyPort mulOTBackPort
    (fun s => (encFixedLenMulOTWordState s).length) (fun L => 16 * L + 64)
    (fun _ => by omega) (by decide) hy
    (fun i x _ r s' hr => by
      dsimp only [IdealFunctionality.toProtocol, fMulOTWord, StateT.run] at hr
      rw [ProbOracleComp.sample_pure] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
      exact ⟨le_trans (length_reply_mulOT_stepInput_le (i, x) s) (by omega),
        le_trans (length_mulOT_stepInput_le (i, x) s) (by omega)⟩)
    (fun bq _ r s' hr => by
      dsimp only [IdealFunctionality.toProtocol, fMulOTWord, StateT.run,
        Functor.map, StateT.map] at hr
      rw [ProbOracleComp.sample_pure] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
      exact ⟨le_trans (length_reply_mulOT_stepBackdoor_le bq s) (by omega),
        le_trans (length_mulOT_stepBackdoor_le bq s) (by omega)⟩)
  exact ⟨hb.1.trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm),
    hb.2.trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- Concrete lazy-normalization trace: truncation, `false`-padding, write-once send, explicit abort,
and disjoint-`MulOTSID` session isolation. -/
private example :
    let sid0 : MulOTSID := ⟨⟨0, 1, 2, 3⟩, 0, 0⟩
    let sid1 : MulOTSID := ⟨⟨0, 1, 2, 3⟩, 0, 1⟩
    let s0 : FixedLenMulOTWordState := { msgLen := 3 }
    let s1 := (s0.stepInput 0 ⟨sid0, .send ⟨[true, false, true, true], [true]⟩⟩).2
    let s2 := (s1.stepInput 0 ⟨sid0, .send ⟨[false], [false]⟩⟩).2
    let s3 := (s2.stepInput 1 ⟨sid0, .choose true⟩).2
    let s4 := (s3.stepBackdoor ⟨sid0, .deliver⟩).2
    let s5 := (s4.stepBackdoor ⟨sid1, .abort⟩).2
    let sTrunc := ((s2.stepInput 1 ⟨sid0, .choose false⟩).2.stepBackdoor ⟨sid0, .deliver⟩).2
    (s5.stepInput 1 ⟨sid0, .query⟩).1 = some (.delivered [true, false, false]) ∧
      (sTrunc.stepInput 1 ⟨sid0, .query⟩).1 = some (.delivered [true, false, true]) ∧
      (s5.stepInput 1 ⟨sid1, .query⟩).1 = some .aborted :=
  ⟨rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC

end
