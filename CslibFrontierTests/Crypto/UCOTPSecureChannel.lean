/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security

/-! # Tests for the one-time-pad secure channel -/

public section

namespace Cslib.Crypto.Protocols.UC.OTPSecureChannelTests

/-! ### The XOR pad -/

/-- Masking is the pointwise exclusive or. -/
example : PadScheme.xor.mask 3 [true, false, true] [true, true, false] = [false, true, true] :=
  rfl

/-- Unmasking under the same key gives the message back. -/
example :
    PadScheme.xor.unmask 3 [true, false, true] [false, true, true] = [true, true, false] :=
  rfl

/-- The ciphertext and the message determine the key. -/
example : PadScheme.xor.unkey 3 [false, true, true] [true, true, false] = [true, false, true] :=
  rfl

/-- The domains are the words of `κ` bits. -/
example : PadScheme.xor.msgDom 3 [true, false, true] = true ∧
    PadScheme.xor.msgDom 3 [true, false] = false :=
  ⟨rfl, rfl⟩

/-! ### Steps of the protocol with the XOR pad

The key is `[true, false]` and the message is `[true, true]`, so the ciphertext is
`[false, true]`. -/

/-- The sender records its message and asks for the key, which is not out yet. -/
example :
    padRealSender .xor 2 (.send [true, true])
        ({ auth := { secParam := 2 } },
          { secParam := 2, external := false, key := some [true, false] }) =
      (({ auth := { secParam := 2 }, pending := some [true, true] } : PadState),
        ({ secParam := 2, external := false, key := some [true, false],
           req0 := true } : KeState)) :=
  rfl

/-- With its key delivered, the sender submits the masked message. -/
example :
    padRealSender .xor 2 .recv
        ({ auth := { secParam := 2 }, pending := some [true, true] },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true }) =
      (({ auth := { secParam := 2, slot := { msg := some [false, true] } },
          pending := some [true, true], sent := true } : PadState),
        ({ secParam := 2, external := false, key := some [true, false], req0 := true,
           out0 := true } : KeState)) :=
  rfl

/-- The adversary sees the ciphertext on the channel. -/
example :
    (padRealNet .xor 2 ∅ (.inl (.inr .leak))
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
            pending := some [true, true], sent := true },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true })).1 =
      .inl (.inr (some [false, true])) :=
  rfl

/-- Once the ciphertext is released and the receiver's key is delivered, the receiver outputs the
message. -/
example :
    (padRealReceiver .xor 2
        ({ auth := { secParam := 2, slot := { msg := some [false, true], released := true } },
            pending := some [true, true], sent := true },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      some [true, true] :=
  rfl

/-- Before the release the receiver outputs nothing. -/
example :
    (padRealReceiver .xor 2
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
            pending := some [true, true], sent := true },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      none :=
  rfl

/-- The word of a corrupted sender reaches the channel through the routed port. -/
example :
    padRealNet .xor 2 {0} (.inl (.inl (0, .send [true, true])))
        ({ auth := { secParam := 2 } }, { secParam := 2, external := true, key := none }) =
      (.inl (.inl none),
        (({ auth := { secParam := 2, slot := { msg := some [true, true] } } } : PadState),
          ({ secParam := 2, external := true, key := none } : KeState))) :=
  rfl

/-- The routed port of an honest sender refuses the word. -/
example :
    padRealNet .xor 2 ∅ (.inl (.inl (0, .send [true, true])))
        ({ auth := { secParam := 2 } },
          { secParam := 2, external := false, key := some [true, false] }) =
      (.inl (.inl none),
        (({ auth := { secParam := 2 } } : PadState),
          ({ secParam := 2, external := false, key := some [true, false] } : KeState))) :=
  rfl

/-! ### Steps of the simulation with the XOR pad -/

/-- Without corruption the simulator shows the ciphertext it drew, whatever the message: here the
message is `[true, true]` and the draw is `[false, false]`. -/
example :
    (padIdealNet .xor 2 ∅ [false, false] (.inl (.inr .leak))
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inl (.inr (some [false, false])) :=
  rfl

/-- With a corrupted receiver the simulator reads the message and masks it under the key the
adversary chose. -/
example :
    (padIdealNet .xor 2 {1} [] (.inl (.inr .leak))
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := true, key := some [true, false], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inl (.inr (some [false, true])) :=
  rfl

/-- When the receiver can read in the simulator's copies, the simulator has the message
delivered, and `fsmt` hands it to the receiver. -/
example :
    (match padIdealNet .xor 2 ∅ [false, false] (.inl (.inr .release))
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true, out1 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-- With a corrupted sender, once the receiver's key is out and the ciphertext `[false, true]` is
released, the simulator submits the unmasked message `[true, true]` to `fsmt` and has it delivered
so the honest receiver reads it. -/
example :
    (match padIdealNet .xor 2 {0} [] (.inl (.inr .release))
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
           ke := { secParam := 2, external := true, key := some [true, false],
                   out1 := true } },
          { secParam := 2 }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-- When both parties are corrupted, the simulator answers from its copies without writing to or
delivering through `fsmt`. -/
example :
    (match padIdealNet .xor 2 {0, 1} [] (.inl (.inr .leak))
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
           ke := { secParam := 2, external := true, key := some [true, false],
                   out1 := true } },
          { secParam := 2 }) with
      | (r, _, f) => (r, f.msg, f.delivered)) =
      (.inl (.inr (some [false, true])), none, false) :=
  rfl

/-- End-to-end execution regression through the actual execution machines and `eval_exec_pad_eq`:
a concrete environment submits `[true, true]` to the honest sender, delivers both keys, releases
the ciphertext over the routed channel, polls the honest receiver, and observes `some [true, true]`
with probability `1` in the real XOR protocol execution. -/
example :
    (exec (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
        (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← queryParty (0 : Fin 2) (.send [true, true])
          let _ ← queryAdv (.inr (.inr (.inr (.deliver 0))))
          let _ ← queryParty (0 : Fin 2) .recv
          let _ ← queryAdv (.inr (.inr (.inr (.deliver 1))))
          let _ ← queryAdv (.inr (.inl (.inr .release)))
          let out ← queryParty (1 : Fin 2) .recv
          pure (decide (out = some [true, true])))
        2 []).eval =
      PMF.pure true := by
  rw [eval_exec_pad_eq]
  change Machine.closeEval
      ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).link
        (do
          let _ ← queryParty (0 : Fin 2) (.send [true, true])
          let _ ← queryAdv (.inr (.inr (.inr (.deliver 0))))
          let _ ← queryParty (0 : Fin 2) .recv
          let _ ← queryAdv (.inr (.inr (.inr (.deliver 1))))
          let _ ← queryAdv (.inr (.inl (.inr .release)))
          let out ← queryParty (1 : Fin 2) .recv
          pure (decide (out = some [true, true])))) =
    PMF.pure true
  have hinit : (padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).init.eval =
      PMF.pure (PadSimState.initial 2 ∅, ({ secParam := 2 } : SmtState)) := by
    change ProbComp.eval
      ((pure ({ secParam := 2 } : SmtState) : ProbComp SmtState) >>= fun sP =>
        (pure (PadSimState.initial 2 ∅) : ProbComp PadSimState) >>= fun sA =>
          pure (sA, sP)) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    hinit]
  erw [PMF.pure_bind]
  have stepIn : ∀ {i : Fin 2} (hi : i ∉ (∅ : Finset (Fin 2))) (x : SmtInput)
      {s : PadSimState} {f : SmtState} {k : Option (List Bool) →
        ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool},
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (queryParty i x >>= k) (s, f)) =
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (k (SmtState.input PadScheme.xor.msgDom i x f).1)
        (s, (SmtState.input PadScheme.xor.msgDom i x f).2)) := by
    intro i hi x s f k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      padIdealMachine_handle_inl_of_notMem .xor PadScheme.xor.ctGen 2 ∅ hi x s f, pure_bind]
  have stepNet : ∀ (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      {s : PadSimState} {f : SmtState}
      {k : PadRealR → ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool},
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (queryAdv (.inr a) >>= k) (s, f)) =
      (if padDraws ∅ (s, f) then PadScheme.xor.ctGen 2 else pure []).eval.bind fun c =>
        Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
          (k (.inr (padIdealNet .xor 2 ∅ c a (s, f)).1))
          (padIdealNet .xor 2 ∅ c a (s, f)).2) := by
    intro a s f k
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      padIdealMachine_handle_net .xor PadScheme.xor.ctGen 2 ∅ a s f, PMF.bind_map]
    rfl
  have hstep1 : (PadSimState.initial 2 ∅,
      (SmtState.input PadScheme.xor.msgDom 0 (.send [true, true]) { secParam := 2 }).2) =
      (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] }) := rfl
  let st2 : PadSimState × SmtState :=
    ({ auth := { secParam := 2 },
       ke := { secParam := 2, external := false, key := some [], req0 := true, out0 := true } },
     { secParam := 2, msg := some [true, true], armed := true })
  have hdraw1 : padDraws ∅ (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] }) =
      false := rfl
  have hstep2 : (padIdealNet .xor 2 ∅ [] (.inr (.inr (.deliver 0)))
      (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] })).2 = st2 := rfl
  let st3 : PadSimState × SmtState := (st2.1, { st2.2 with live := true })
  have hstep3 : (st2.1, (SmtState.input PadScheme.xor.msgDom 0 .recv st2.2).2) = st3 := rfl
  have hdraw3 : padDraws ∅ st3 = true := rfl
  erw [stepIn (by simp), hstep1, stepNet, hdraw1]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hstep2, stepIn (by simp), hstep3, stepNet, hdraw3]
  simp only [↓reduceIte, PMF.map_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_).trans (PMF.bind_const _ _)
  have hlen : c.length = 2 := by simpa [PadScheme.xor] using PadScheme.xor.ctGen_dom 2 c hc
  let st4 : PadSimState × SmtState :=
    ({ auth := { secParam := 2, slot := { msg := some c, released := false } },
       ke := { secParam := 2, external := false, key := some [],
               req0 := true, out0 := true, out1 := true } },
     { secParam := 2, msg := some [true, true], armed := true, live := true })
  have hstep4 : (padIdealNet .xor 2 ∅ c (.inr (.inr (.deliver 1))) st3).2 = st4 := by
    simp [st2, st3, st4, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
      PadSimState.materialise, PadSimState.putCt, PadSimState.stepP, PadSimState.flush,
      PadSimState.due, AuthSlot.submit, keRouted, smtRouted, routedPure, KeState.backdoor,
      KeState.setOut, SmtState.backdoor, PadScheme.xor, hlen]
  have hdraw4 : padDraws ∅ st4 = false := rfl
  let st5 : PadSimState × SmtState :=
    ({ auth := { secParam := 2, slot := { msg := some c, released := true } },
       ke := { secParam := 2, external := false, key := some [],
               req0 := true, out0 := true, out1 := true } },
     { secParam := 2, msg := some [true, true], armed := true, live := true, delivered := true })
  have hstep5 : (padIdealNet .xor 2 ∅ [] (.inl (.inr .release)) st4).2 = st5 := by
    simp [st4, st5, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
      PadSimState.materialise, PadSimState.stepP, PadSimState.flush, PadSimState.due,
      AuthSlot.release, authRouted, smtRouted, routedPure, AuthState.backdoor, SmtState.backdoor,
      PadScheme.xor]
  erw [hstep4, stepNet, hdraw4]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hstep5, stepIn (by simp)]
  have hstep6 : (SmtState.input PadScheme.xor.msgDom 1 .recv st5.2).1 = some [true, true] := rfl
  erw [hstep6, Machine.runFrom_pure, Machine.closeEval_pure]
  simp [PMF.pure_map]

end Cslib.Crypto.Protocols.UC.OTPSecureChannelTests
