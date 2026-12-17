/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Invariant
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Realize
import CslibFrontier.Tactic.RealizePPT

/-!
# Behavioral, invariant, simulation, and codec tests for `UCAuthChannel`

Strict `module`-mode client exercising `UCAuthChannel` (`Defs.lean`, `Handlers.lean`, `Ports.lean`,
`Invariant.lean`, `Security.lean`) on the bounded-length domain
`fun κ w => decide (w.length ≤ κ)`:
* full honest (`C = ∅`) end-to-end delivery through `authChanSend`, `authChanStep`,
  `AuthChanState.clean`, and `AuthChanState.output`, plus rejection/no-op boundary cases (duplicate
  send, out-of-domain send, pre-release delivery, forged signature rejection, post-accept delivery);
* corrupted receiver (`C = {1}`), corrupted sender (`C = {0}` with adversary key registration via
  `fauth D.key` and `authChanFlush`), and both-corrupted (`C = {0, 1}`) transitions;
* pure simulator steps (`authChanObserve`, `authChanFlush`, `authIdealNet`) matching the protocol
  trace;
* concrete `authReal` simulation correspondence and `authIdealNet` `fauth` flush behavior across
  honest delivery, corrupted-sender forgery, and out-of-domain state normalization;
* concrete end-to-end UC execution equivalence (`eval_exec_authChannel_eq`) on explicit
  adversary-scheduling environments for both honest delivery (probability `1` of outputting `true`)
  and unsigned forgery rejection (probability `1` of outputting `false`);
* concrete wire-port encoding/decoding round-trips and non-codeword recovery (`authWirePort`,
  `authChanRawPort`, `authChanSubPort`, `authChannelRealNetPort`) plus state codec layout, total
  non-codeword decoding, and length (`encAuthChanState`, `authChanStateDecoder`,
  `authChanSimStateDecoder`);
* concrete UC security bounds (`authChannel_realizesWithin`,
  `authChannel_compose_indistinguishableWithin`), `D.sig`/`D.key` domain boundaries, and
  sender-corruption unforgeability separations (`authHonestDeliverEnv`, `authForgeEnv`);
* uniform strict-PPT domain-efficiency witnesses and boundary failures
  (`AuthChanDomains.Efficient`) and computational UC emulation
  (`authChannel_emulatesOn_admissible`, `authChannelWitness`, `authChannelDummyWitness`,
  `authChannelSource_eligible_dummy`, backed transitively by `isPPT_authChannelSim` and
  `isPPT_compSim_authChannelSim`) across all four static corruption sets `∅`, `{0}`, `{1}`, and
  `{0, 1}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAuthChannel

open Cslib Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-! ### Protocol and simulator traces at `κ = 1` -/

/-- No corruption: full delivery from the sender's input through key registration, signing, wire
delivery, and `fsig` verification to the receiver's output. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let sent := authChanSend D 1 (.send [true])
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let accepted := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)] onWire
    sent =
        ({ reg := { secParam := 1 }, pending := some [true] },
         { signerCorrupt := false, keyGenPending := true }) ∧
      onWire =
        ({ reg := { secParam := 1, slot := { msg := some [true] } }, pending := some [true],
           keyed := true, wire := some ([true], [false]) },
         { signerCorrupt := false, vk := some [true], sigOut := some [false],
           signedPairs := [([false], [true])] }) ∧
      (authChanStep D 1 ∅ (.inl (.inr .read)) onWire).1 =
        .inl (.inr (some ([true], [false]))) ∧
      accepted =
        ({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
           pending := some [true], keyed := true, wire := some ([true], [false]),
           latched := some [true] },
         { signerCorrupt := false, vk := some [true], sigOut := some [false],
           verifyOut := some true, signedPairs := [([false], [true])] }) ∧
      (onWire.1.clean D 1).output .recv = none ∧
      (accepted.1.clean D 1).output .recv = some [true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No corruption rejection cases: duplicate send, out-of-domain send, pre-registration and
pre-release delivery, forged message with adversary `deliverVerify true`, and post-accept
delivery. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let sent := authChanSend D 1 (.send [true]) init
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let accepted := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)] onWire
    let forged := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [false] [false])),
      .inr (.inr (.deliverVerify true)), .inl (.inr .tickReceiver)] onWire
    authChanSend D 1 (.send [false]) sent = sent ∧
      authChanSend D 1 (.send [true, true]) init = init ∧
      run [.inl (.inr (.deliver [true] [false]))] init = init ∧
      run [.inl (.inr (.deliver [true] [false]))] onWire = onWire ∧
      (forged.1.latched, forged.1.candidate, forged.2.verifyOut) = (none, none, some false) ∧
      run [.inl (.inr (.deliver [false] [false])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)] accepted = accepted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Corrupted receiver (`C = {1}`): the sender still reaches the wire while receiver steps are
ignored even after key release. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (C : Finset (Fin 2))
        (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 C a s).2) s
    let sent := authChanSend D 1 (.send [true])
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let toWire : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)]
    let released := run {1} (toWire ++ [.inl (.inl (.inr .release))]) sent
    run {1} toWire sent = run ∅ toWire sent ∧
      run {1} [.inl (.inr (.deliver [true] [false])), .inl (.inr .tickReceiver)] released =
        released :=
  ⟨rfl, rfl⟩

/-- Corrupted sender (`C = {0}`): adversary registers `[true]` on `fauth D.key`, releases it, and
delivers `([false], [true])`; the honest receiver outputs `[false]` and `authChanFlush` submits and
releases `[false]`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let s := List.foldl (fun s a => (authChanStep D 1 {0} a s).2)
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
      [.inl (.inl (.inl (0, .send [true]))), .inl (.inl (.inr .release)),
        .inl (.inr (.deliver [false] [true])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)]
    (s.1.clean D 1).output .recv = some [false] ∧
      authChanFlush {0} s = [.inl (0, .send [false]), .inr .release] :=
  ⟨rfl, rfl⟩

/-- Both parties corrupted (`C = {0, 1}`): wire queries leave the protocol, `fsig`, and ideal
`fauth` states unchanged. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
    let f0 : AuthState := { secParam := 1 }
    List.foldl (fun st a => (authChanStep D 1 {0, 1} a st).2) init
        [.inl (.inr .tickSender), .inl (.inr (.deliver [true] [false])),
          .inl (.inr .tickReceiver)] = init ∧
      authIdealNet D 1 {0, 1} (.inl (.inr .tickSender)) (init, f0) =
        (.inl (.inr none), (init, f0)) :=
  ⟨rfl, rfl⟩

/-- Simulator pure helpers (`authChanObserve`, `authChanFlush`) and `authIdealNet` on an honest
run: `authIdealNet` releases `fauth` once the receiver's copy latches the message. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let corrupt : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
    let sent := authChanSend D 1 (.send [true]) init
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let preTick := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false))] onWire
    let idealAfter := (authIdealNet D 1 ∅ (.inl (.inr .tickReceiver))
      (preTick, { secParam := 1, slot := { msg := some [true] } })).2
    authChanObserve D 1 ∅ (some [true]) init = sent ∧
      authChanObserve D 1 ∅ none sent = sent ∧
      authChanObserve D 1 {0} (some [true]) corrupt = corrupt ∧
      authChanFlush ∅ onWire = [] ∧
      authChanFlush ∅ idealAfter.1 = [.inr .release] ∧
      idealAfter.2 = { secParam := 1, slot := { msg := some [true], released := true } } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Normal form `AuthChanState.clean` normalizes `secParam` and drops out-of-domain fields. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let bad : AuthChanState :=
      { reg := { secParam := 7, slot := { msg := some [true, true] } },
        pending := some [true, false], keyed := true, wire := some ([true], [true, true]),
        candidate := some [true, false], latched := some [false] }
    bad.clean D 1 = { reg := { secParam := 1 }, keyed := true, latched := some [false] } :=
  rfl

/-! ### Word-port and state-codec round-trips -/

/-- `authWirePort` query/reply bit layouts, exact round-trips on all constructors, and total
decoding on concrete non-codeword bitstrings. -/
example :
    authWirePort.query .read = [false] ∧
      authWirePort.query (.deliver [true] [false]) = [true, false, true, true, false, false] ∧
      authWirePort.query .tickSender = [true, true, false] ∧
      authWirePort.query .tickReceiver = [true, true, true] ∧
      authWirePort.queryDecoder.decode [false] = .read ∧
      authWirePort.queryDecoder.decode [true, false, true, true, false, false] =
        .deliver [true] [false] ∧
      authWirePort.queryDecoder.decode [true, true, false] = .tickSender ∧
      authWirePort.queryDecoder.decode [true, true, true] = .tickReceiver ∧
      authWirePort.queryDecoder.decode [] = .read ∧
      authWirePort.queryDecoder.decode [true] = .deliver [] [] ∧
      authWirePort.queryDecoder.decode [true, true] = .tickSender ∧
      authWirePort.reply none = [] ∧
      authWirePort.reply (some ([true], [false])) = [true, true, true, false, false] ∧
      authWirePort.replyDecoder.decode [] = none ∧
      authWirePort.replyDecoder.decode [true, true, true, false, false] =
        some ([true], [false]) ∧
      authWirePort.replyDecoder.decode [false] = some ([], []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Composite word ports (`authChanRawPort`, `authChanSubPort`, `authChannelRealNetPort`) preserve
exact bit layouts and total decoding on routed codewords and truncated non-codewords. -/
example :
    authChanRawPort.query (.inr .tickSender) = [true, true, true, false] ∧
      authChanRawPort.queryDecoder.decode [true, true, true, false] = .inr .tickSender ∧
      authChanRawPort.queryDecoder.decode [] = .inl (.inl (0, .recv)) ∧
      authChanSubPort.query (.inl (.inr .tickSender)) = [false, true, true, true, false] ∧
      authChanSubPort.queryDecoder.decode [false, true, true, true, false] =
        .inl (.inr .tickSender) ∧
      authChanSubPort.queryDecoder.decode [true] = .inr (.inl (0, .keyGen)) ∧
      authChannelRealNetPort.query (.inr (.inl (.inr .tickSender))) =
        [true, false, true, true, true, false] ∧
      authChannelRealNetPort.queryDecoder.decode [true, false, true, true, true, false] =
        .inr (.inl (.inr .tickSender)) ∧
      authChannelRealNetPort.reply (.inr (.inl (.inr (some ([true], [false]))))) =
        [true, false, true, true, true, true, false, false] ∧
      authChannelRealNetPort.replyDecoder.decode
          [true, false, true, true, true, true, false, false] =
        .inr (.inl (.inr (some ([true], [false])))) ∧
      authChannelRealNetPort.replyDecoder.decode [false, false] = .inl (some []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `encAuthChanState` literal codeword, total non-codeword decoding, exact encoded length `49`,
and `AuthChanState` decoding round-trip on a non-empty state. -/
example :
    let s0 : AuthChanState := { reg := { secParam := 0 } }
    let bits0 : List Bool :=
      [true, false, true, false, true, false, false, false, true, false, false, false, false]
    let st : AuthChanState :=
      { reg := { secParam := 2, slot := { msg := some [true], released := true } },
        pending := some [true], keyed := true, wire := some ([true], [false]),
        candidate := some [false], latched := some [true] }
    encAuthChanState s0 = bits0 ∧
      authChanStateDecoder.decode bits0 = s0 ∧
      authChanStateDecoder.decode [] = s0 ∧
      authChanStateDecoder.decode [true] = s0 ∧
      authChanStateDecoder.decode [false, true, false, false] =
        { reg := { secParam := 0 }, pending := some [] } ∧
      authChanStateDecoder.decode (encAuthChanState st) = st ∧
      (encAuthChanState st).length = 49 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `authChanSimStateDecoder` decodes truncated non-codeword bitstrings to the default simulator
state. -/
example :
    let expected : AuthChanSimState := ({ reg := { secParam := 0 } }, { signerCorrupt := false })
    authChanSimStateDecoder.decode [] = expected ∧
      authChanSimStateDecoder.decode [true] = expected := by
  simp only [authChanSimStateDecoder, sigStateDecoder, Decoder.pair, Decoder.map, Decoder.list,
    frames_nil, Cslib.Encoding.undelimit_nil, Cslib.Encoding.undelimit_true_nil,
    Cslib.Encoding.dropDelimited_nil, Cslib.Encoding.dropDelimited_true_nil]
  exact ⟨rfl, rfl⟩

/-! ### Simulation invariant, domain closure, and end-to-end UC execution equivalence -/

/-- Replay ideal-execution invariant preservation and `authReal` correspondence across a list of
adversary network queries. -/
private theorem authIdealNet_foldl_spec (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (l : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
    (x : AuthChanSimState × AuthState) (hx : AuthChanInv D κ C x) :
    AuthChanInv D κ C (l.foldl (fun s a => (authIdealNet D κ C a s).2) x) ∧
      authReal D κ C (l.foldl (fun s a => (authIdealNet D κ C a s).2) x) =
        l.foldl (fun s a => (authChanStep D κ C a s).2) (authReal D κ C x) := by
  induction l generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons a rest ih =>
    obtain ⟨hinv, hstep⟩ := authIdealNet_spec a hx
    obtain ⟨hinv', hreal'⟩ := ih _ hinv
    exact ⟨hinv', hreal'.trans
      (congrArg (List.foldl (fun s b => (authChanStep D κ C b s).2) · rest)
        (congrArg Prod.snd hstep.symm))⟩

/-- Honest-execution `authReal` correspondence and domain normalization: starting from
`authChanInv_init`, submitting `[true]` at `fauth` and advancing `authIdealNet` through key
generation, signing, release, verification, and receiver tick matches the protocol trace at
`authReal` (`some [true]`), flushes release to `fauth` on `tickReceiver`, and normalizes malformed
out-of-domain words via `authChanObserve` to `{ reg := { secParam := 1 } }`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let x₀ : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1 } }, { signerCorrupt := false }), { secParam := 1 })
    let x₁ : AuthChanSimState × AuthState := (x₀.1, (AuthState.input D.msg 0 (.send [true]) x₀.2).2)
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender),
        .inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
        .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)]
    let xFinal := qs.foldl (fun x a => (authIdealNet D 1 ∅ a x).2) x₁
    let xPreAccept : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
          pending := some [true], keyed := true, wire := some ([true], [false]),
          candidate := some [true] },
        { signerCorrupt := false, vk := some [true], sigOut := some [false],
          verifyOut := some true, signedPairs := [([false], [true])] }),
       { secParam := 1, slot := { msg := some [true] } })
    let bad : AuthChanState :=
      { reg := { secParam := 0, slot := { msg := some [true, false] } },
        pending := some [true, false], candidate := some [true, false] }
    (authReal D 1 ∅ xFinal).1.output .recv = some [true] ∧
      (authIdealNet D 1 ∅ (.inl (.inr .tickReceiver)) xPreAccept).2.2.slot.read = some [true] ∧
      (authChanObserve D 1 ∅ none (bad, { signerCorrupt := false })).1 =
        { reg := { secParam := 1 } } := by
  intro lenDom D x₀ x₁ qs xFinal xPreAccept bad
  have hx₀ : AuthChanInv D 1 ∅ x₀ := authChanInv_init
  have hx₁ : AuthChanInv D 1 ∅ x₁ := (authReal_sender (by decide) hx₀ (.send [true])).2.1
  obtain ⟨-, hreal⟩ := authIdealNet_foldl_spec D 1 ∅ qs x₁ hx₁
  exact ⟨(congrArg (fun s => s.1.output .recv) hreal).trans rfl, rfl, rfl⟩

/-- Corrupted-sender (`C = {0}`) ideal-run `authReal` correspondence: the adversary registers
`[true]`, releases it, and delivers forged message `[false]`; `authReal` agrees with the honest
receiver output `[false]`, and `authIdealNet` flushes the forged word and release to `fauth` on
`tickReceiver`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let x₀ : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1 } }, { signerCorrupt := true }), { secParam := 1 })
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inl (.inl (.inl (0, .send [true]))), .inl (.inl (.inr .release)),
        .inl (.inr (.deliver [false] [true])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)]
    let xFinal := qs.foldl (fun x a => (authIdealNet D 1 {0} a x).2) x₀
    let xPreAccept : AuthChanSimState × AuthState :=
      (({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
          candidate := some [false] },
        { signerCorrupt := true, verifyOut := some true }),
       { secParam := 1 })
    (authReal D 1 {0} xFinal).1.output .recv = some [false] ∧
      (authIdealNet D 1 {0} (.inl (.inr .tickReceiver)) xPreAccept).2.2.slot.read =
        some [false] := by
  intro lenDom D x₀ qs xFinal xPreAccept
  obtain ⟨-, hreal⟩ := authIdealNet_foldl_spec D 1 {0} qs x₀ authChanInv_init
  exact ⟨(congrArg (fun s => s.1.output .recv) hreal).trans rfl, rfl⟩

/-- Replay a finite list of adversary-scheduled network queries in a UC execution environment. -/
private def runAuthNetActs :
    List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) →
      ProbOracleComp (execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← queryAdv (.inr a)
    runAuthNetActs rest

/-- Closed evaluation of `runAuthNetActs` against `authRealMachine` folds `authChanStep`. -/
private theorem closeEval_runAuthNetActs (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (acts : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)) (st : AuthChanState × SigState) :
    Machine.closeEval ((authRealMachine D κ C).runFrom (runAuthNetActs acts) st) =
      PMF.pure ((), acts.foldl (fun s a => (authChanStep D κ C a s).2) st) := by
  induction acts generalizing st with
  | nil =>
    dsimp only [runAuthNetActs, List.foldl]
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  | cons a rest ih =>
    dsimp only [runAuthNetActs, List.foldl, queryAdv]
    have hstep : ((authRealMachine D κ C).handle (.inr (.inr a))).run st =
        pure ((Sum.inr (authChanStep D κ C a st).1 : AuthChanRealR),
          (authChanStep D κ C a st).2) := by
      rcases st with ⟨p, e⟩
      exact authRealMachine_handle_net D κ C a p e
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hstep,
      Machine.closeEval_pure, PMF.pure_bind]
    exact ih _

/-- A concrete UC environment: party `0` sends `z`, the adversary executes `acts`, party `1` is
polled via `.recv`, and the environment outputs whether party `1` returned `some z`. -/
private def authTestEnv (acts : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)) :
    Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR := fun _ z => do
  let _ ← queryParty 0 (.send z)
  runAuthNetActs acts
  let o ← queryParty 1 .recv
  return o == some z

/-- Exact closed output distribution of `authTestEnv acts` against `authRealMachine` for honest
parties `0` and `1`. -/
private theorem eval_exec_authTestEnv (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (acts : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)) (z : List Bool) :
    (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) C
        (authTestEnv acts) κ z).eval =
      PMF.pure (((acts.foldl (fun s a => (authChanStep D κ C a s).2)
        (authChanSend D κ (.send z)
          ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }))).1.clean
            D κ).output .recv == some z) := by
  rw [exec_dummyAdversary]
  change Machine.closeEval ((authRealMachine D κ C).link (authTestEnv acts κ z)) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  erw [authRealMachine_init, PMF.pure_bind]
  dsimp only [authTestEnv, queryParty]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    authRealMachine_handle_sender D κ C h0, Machine.closeEval_pure, PMF.pure_bind,
    Machine.runFrom_bind, Machine.closeEval_bind, closeEval_runAuthNetActs, PMF.pure_bind]
  set s₁ := acts.foldl (fun s a => (authChanStep D κ C a s).2)
    (authChanSend D κ (.send z)
      ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }))
  have hrecv : ((authRealMachine D κ C).handle (.inl (1, .recv))).run s₁ =
      pure ((s₁.1.clean D κ).output .recv, (s₁.1.clean D κ, s₁.2)) := by
    rcases s₁ with ⟨p₁, e₁⟩
    exact authRealMachine_handle_receiver D κ C h1 .recv p₁ e₁
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hrecv,
    Machine.closeEval_pure, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]

/-- End-to-end UC execution equivalence (`eval_exec_authChannel_eq`):
1. Under the honest delivery schedule, both the real protocol and `(fauth D.msg, authChannelSim D)`
   output `true` with probability `1` when party `0` sends `[true]`.
2. When the adversary delivers an unsigned forgery `[false]` and proposes `deliverVerify true`,
   both the real and ideal executions reject it and output `false` with probability `1`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let honestActs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender),
        .inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
        .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)]
    let forgedActs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender),
        .inl (.inl (.inr .release)), .inl (.inr (.deliver [false] [false])),
        .inr (.inr (.deliverVerify true)), .inl (.inr .tickReceiver)]
    ((exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
        (authTestEnv honestActs) 1 [true]).eval = PMF.pure true ∧
      (exec (fauth D.msg).toProtocol (authChannelSim D) ∅
        (authTestEnv honestActs) 1 [true]).eval = PMF.pure true) ∧
      ((exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
          (authTestEnv forgedActs) 1 [true]).eval = PMF.pure false ∧
        (exec (fauth D.msg).toProtocol (authChannelSim D) ∅
          (authTestEnv forgedActs) 1 [true]).eval = PMF.pure false) := by
  intro lenDom D honestActs forgedActs
  have h1 : (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
      (authTestEnv honestActs) 1 [true]).eval = PMF.pure true :=
    (eval_exec_authTestEnv D 1 ∅ (by decide) (by decide) honestActs [true]).trans rfl
  have h2 : (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
      (authTestEnv forgedActs) 1 [true]).eval = PMF.pure false :=
    (eval_exec_authTestEnv D 1 ∅ (by decide) (by decide) forgedActs [true]).trans rfl
  exact ⟨⟨h1, (eval_exec_authChannel_eq D ∅ _ 1 [true]).symm.trans h1⟩,
    ⟨h2, (eval_exec_authChannel_eq D ∅ _ 1 [true]).symm.trans h2⟩⟩

section ConcreteBounds

open Cslib.Crypto
open scoped NNReal

-- Realization and polynomial simulator call overhead check (`pS.eval 1 ≤ 11`, advantage `0`).
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let A := dummyAdversary 2 AuthChanRealQ AuthChanRealR
    let env := authHonestDeliverEnv [true] [false] [true] false
    ∃ S pS, S.PolyBounded pS ∧ pS.eval 1 ≤ 11 ∧
      advantage (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        A S ∅ env 1 [] = 0 := by
  intro lenDom D A env
  obtain ⟨S, pS, hSB, hSP, hAdv⟩ := authChannel_realizesWithin D _ _ A 1
    (dummyAdversary_polyBounded 2 AuthChanRealQ AuthChanRealR)
  have hZ : env.PolyBounded (Polynomial.C 10) := fun κ z => by
    simpa [env, ucWithinCalls] using
      authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false κ z
  have hP1 : pS.eval 1 ≤ 11 := by
    have h := hSP 1
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat] using h
  exact ⟨S, pS, hSB, hP1, nonpos_iff_eq_zero.mp (hAdv ∅ env (Polynomial.C 10) hZ 1 [])⟩

-- Budget arithmetic and modular composition check for `authChannel_compose_indistinguishableWithin`
-- instantiated on self-realizing `fsig.toProtocol` (`ucCompSimBound 3 2 = 11`,
-- `ucAbsorbBound 10 2 = 43`, `43 / 100 < 1`).
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let S_Sig := dummyAdversary 2 (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)
    let εSig : ℕ → ℕ → ℝ≥0 := fun _ q => (q : ℝ≥0) / 100
    ucCompSimBound 3 2 = 11 ∧
      ucAbsorbBound 10 2 = 43 ∧
      εSig 1 (ucAbsorbBound 10 2) < 1 ∧
      (compSim (authChannelSim D) (hybridSim S_Sig) 1 ∅).IsBounded 11 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true] false
              aux := [] } 1).advantage
          (ucGame (fauth D.msg).toProtocol (compSim (authChannelSim D) (hybridSim S_Sig))
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true] false
              aux := [] } 1) ≤
        εSig 1 (ucAbsorbBound 10 2) := by
  intro lenDom D S_Sig εSig
  have hSSig : ∀ (κ : ℕ) (C : Finset (Fin 2)), (S_Sig κ C).IsBounded ((fun _ => 1) κ) :=
    fun κ C => by
      simpa [S_Sig] using dummyAdversary_polyBounded 2
        (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR) κ C
  have hSig :
      Game.IndistinguishableWithin (ucDummyGame fsig.toProtocol)
        (ucGame fsig.toProtocol S_Sig) ucWithinCalls εSig := by
    intro κ qZ test _
    change (ucDummyGame fsig.toProtocol test κ).advantage
        (ucDummyGame fsig.toProtocol test κ) ≤ εSig κ qZ
    rw [Game.advantage_self]
    exact zero_le
  obtain ⟨hCompB, hCompInd⟩ := authChannel_compose_indistinguishableWithin D fsig.toProtocol S_Sig
    hSSig hSig ucWithinCalls (fun _ q => q) (fun _ _ _ h => h)
  refine ⟨rfl, rfl, ?_, hCompB 1 ∅, ?_⟩
  · simp [εSig, ucAbsorbBound]
    norm_num
  · exact hCompInd 1 10
      { corrupted := ∅
        env := authHonestDeliverEnv [true] [false] [true] false
        aux := [] }
      (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false 1 [])

-- Honest completeness holds even when `D.sig 1 σ = false` (`σ = [true, false]`), while an
-- out-of-domain key (`pk = [true, false]`) or rejected ideal domain (`dom'`) gives `0` and breaks
-- `IndistinguishableWithin` at `3 / 4 < 1`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let dom' : ℕ → List Bool → Bool := fun _ w => decide (w.length = 0)
    let ε : ℕ → ℕ → ℝ≥0 := fun _ q => if q ≤ 10 then (3 : ℝ≥0) / 4 else 1
    D.sig 1 [true, false] = false ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := ∅
          env := authHonestDeliverEnv [true] [false] [true, false] false
          aux := [] } 1).succProbability = 1 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := {(0 : Fin 2)}
          env := authHonestDeliverEnv [true] [true, false] [true, false] false
          aux := [] } 1).succProbability = 0 ∧
      (ucGame (fauth dom').toProtocol (authChannelSim D)
        { corrupted := {(0 : Fin 2)}
          env := authHonestDeliverEnv [true] [false] [true] false
          aux := [] } 1).succProbability = 0 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true, false] false
              aux := [] } 1).advantage
          (ucGame (fauth dom').toProtocol (authChannelSim D)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true, false] false
              aux := [] } 1) = 1 ∧
      ε 1 10 < 1 ∧
      ¬Game.IndistinguishableWithin
          (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
          (ucGame (fauth dom').toProtocol (authChannelSim D)) ucWithinCalls ε := by
  intro lenDom D dom' ε
  have hOk := succProbability_authChannel_honestDeliver_eq_one D 1 ∅ (by decide) (by decide)
    [true] [false] [true, false] false (by decide) (by decide) []
  have hBadKey := succProbability_authChannel_honestDeliver_invalidKey_eq_zero D 1 {(0 : Fin 2)}
    [true] [true, false] [true, false] false (by decide) []
  have hIdeal := succProbability_fauth_honestDeliver_eq_zero dom' 1 {(0 : Fin 2)}
    (authChannelSim D) [true] [false] [true] false (by decide) []
  have hAdv := advantage_authChannel_domainMismatch_eq_one D dom' 1 ∅ (by decide) (by decide)
    (authChannelSim D) [true] [false] [true, false] false (by decide) (by decide) (by decide) []
  have hEps : ε 1 10 < 1 := by
    simp [ε]
    norm_num
  have hNot : ¬Game.IndistinguishableWithin
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
      (ucGame (fauth dom').toProtocol (authChannelSim D)) ucWithinCalls ε := by
    refine Game.IndistinguishableWithin.not_of_lt 1 10
      ⟨∅, authHonestDeliverEnv [true] [false] [true, false] false, []⟩
      (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true, false] false 1 []) ?_
    simpa [hAdv] using hEps
  exact ⟨rfl, hOk, hBadKey, hIdeal, hAdv, hEps, hNot⟩

-- Corruption boundary separation via `authForgeEnv`: honest sender `0 ∉ C` gives `0` even for
-- out-of-domain `(m₀, m, pk)`, while corrupted sender `0 ∈ C` (`C = {0}`) with valid `(m, pk)`
-- gives `succProbability = 1`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    ucWithinCalls 1 9
      { corrupted := ∅
        env := authForgeEnv [true, false] [true, false] [true, false] [true]
        aux := [] } ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := ∅
          env := authForgeEnv [true, false] [true, false] [true, false] [true]
          aux := [] } 1).succProbability = 0 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := {(0 : Fin 2)}
          env := authForgeEnv [true] [false] [false] [true]
          aux := [] } 1).succProbability = 1 := by
  intro lenDom D
  have hCalls := authForgeEnv_withinCalls ∅ [true, false] [true, false] [true, false] [true] 1 []
  have hHonest := succProbability_authChannel_forge_honestSender_eq_zero D 1 ∅
    (by decide) (by decide) [true, false] [true, false] [true, false] [true] []
  have hCorrupt := succProbability_authChannel_forge_corruptSender_eq_one D 1 {(0 : Fin 2)}
    (by decide) (by decide) [true] [false] [false] [true] (by decide) (by decide) []
  exact ⟨hCalls, hHonest, hCorrupt⟩

end ConcreteBounds

section ComputationalEmulation

open Cslib.Crypto Cslib.Probability

-- Boundary failure: unrestricted accept-all domain violates `AuthChanDomains.Efficient` because
-- `dom_length` rejects arbitrarily long words at `κ = 0`.
example :
    ¬ ({ msg := fun _ _ => true, key := fun _ _ => true, sig := fun _ _ => true } :
        AuthChanDomains).Efficient := by
  rintro ⟨_, _, _, ⟨ℓ, hℓ⟩⟩
  have h := hℓ 0 (List.replicate (ℓ.eval 0 + 1) false) (.inl rfl)
  simp only [List.length_replicate] at h
  omega

-- Passing `AuthChanDomains.Efficient` witness (`lenDom κ w := decide (w.length ≤ κ)`) and
-- `module`-mode usability of `authChannel_emulatesOn_admissible`, `authChannelWitness`,
-- `authChannelDummyWitness`, and `authChannelSource_eligible_dummy`.
example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let Z₀ : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR :=
      fun _ _ => pure true
    D.Efficient ∧
      Computational.EmulatesOn authPartyPort control (authChannelSource control)
          (authChannelTarget Q R) (compose (authChannelProtocol D) fsig.toProtocol)
          (fauth D.msg).toProtocol ∧
        (authChannelTarget AuthChanRealQ AuthChanRealR).Eligible authChannelRealNetPort
            (authChannelSim D) ∧
          (authChannelTarget AuthChanRealQ AuthChanRealR).Eligible authChannelRealNetPort
            (compSim (authChannelSim D) (dummyAdversary 2 AuthChanRealQ AuthChanRealR)) ∧
          (authChannelTarget AuthChanRealQ AuthChanRealR).Tests authPartyPort
            authChannelRealNetPort (authChannelSim D) C Z₀ ∧
          Game.Indistinguishable
            (Computational.sampled
              (exec (compose (authChannelProtocol D) fsig.toProtocol)
                (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀))
            (Computational.sampled
              (exec (fauth D.msg).toProtocol (authChannelSim D) C Z₀))
            (IsPPTOn encUnary encBits) ∧
          Game.Indistinguishable
            (Computational.sampled
              (exec (compose (authChannelProtocol D) fsig.toProtocol)
                (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀))
            (Computational.sampled
              (exec (fauth D.msg).toProtocol
                (compSim (authChannelSim D)
                  (dummyAdversary 2 AuthChanRealQ AuthChanRealR)) C Z₀))
            (IsPPTOn encUnary encBits) := by
  intro lenDom D Z₀
  have hDom : ComputableInPolyTime (fun x : ℕ × List Bool => lenDom x.1 x.2)
      (encProd encUnary encBits) encBool := by
    realize_ppt [lenDom]
  have hD : D.Efficient :=
    ⟨hDom, hDom, hDom, ⟨Polynomial.X, fun κ w hw => by
      rcases hw with h | h | h <;> simp only [D, lenDom, decide_eq_true_eq] at h <;>
        simpa only [Polynomial.eval_X] using h⟩⟩
  have hZ₀ : Z₀.IsPPT authPartyPort authChannelRealNetPort :=
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
      true).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have wA := authChannelWitness D hD authChannelRealNetPort
    (dummyAdversary 2 AuthChanRealQ AuthChanRealR) authChannelSource_eligible_dummy
  have wD := authChannelDummyWitness D hD
  have hDummy : (authChannelSource authChannelRealNetPort).Tests authPartyPort
      authChannelRealNetPort (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z₀ :=
    ⟨hZ₀, trivial⟩
  exact ⟨hD, authChannel_emulatesOn_admissible D hD control, wD.eligible, wA.eligible,
    wD.carry C Z₀ hDummy, wD.close C Z₀ hDummy, wA.close C Z₀ hDummy⟩

end ComputationalEmulation

end CslibFrontierTests.Crypto.UCAuthChannel
