/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature

/-! # Tests for the joint-state signature construction -/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateSignatureTests

/-! ### Tags -/

/-- A tag is the session index in unary, the separator `false`, and the message. -/
example : tagSession (1 : Fin 3) [true] = [true, false, true] := rfl

/-- A tag is read back. -/
example : untagSession (m := 3) [true, false, true] = some (1, [true]) := rfl

/-- A word that names a session beyond the number of sessions is not a tagged message. -/
example : untagSession (m := 2) [true, true, false, true] = none := rfl

/-- A word without the separator is not a tagged message. -/
example : untagSession (m := 2) [true] = none := rfl

/-- A message is tagged differently in different sessions. -/
example (msg : List Bool) : tagSession (0 : Fin 2) msg ≠ tagSession (1 : Fin 2) msg :=
  fun h => absurd (tagSession_injective h).1 (by decide)

/-! ### The shared key reaches every session

The adversary schedules the signer's key requests with `JucNetQ.key` and registers the key
`[true]` with the shared functionality. -/

/-- The signer of the first session that asks for a key obtains the key that the adversary
registers with the shared functionality. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩
              (({} : JucState 2), { signerCorrupt := false })).2).2).2).2).1 =
      some (.key [true]) :=
  rfl

/-- A later session obtains the same key from the shared functionality, with no new key
generation: here the shared key `[true]` is registered already. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 1)))
        (jucRealParty ∅ 0 ⟨1, .keyGen⟩
          (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).2).1 =
      some (.key [true]) :=
  rfl

/-- Until the adversary schedules the request, the session has no key. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealParty ∅ 0 ⟨1, .keyGen⟩
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).1 = none :=
  rfl

/-- On the same scheduling query, the simulator delivers the key of its shared copy to the copy
of the session. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inl (.key 1)))
        (({ signerCorrupt := false, vk := some [true] } : SigState),
          (jucMultiInput 0 ⟨1, .keyGen⟩
            ({ secParam := 0, corrupted := ∅, sessions := fun _ => none } :
              MultiSessionState 2 (Fin 2) SigState)).2) with
      | (_, _, t) => (jucMultiInput 0 ⟨1, .pollKey⟩ t).1) =
      some (.key [true]) :=
  rfl

/-! ### A signature of one session does not verify in another

The shared functionality has the key `[true]` and has delivered the signature `[false]` on the
message `[true, true]` of session `0`, that is, on `tagSession 0 [true, true]`. The verifier of a
session asks for the verification of that signature on that message, the adversary schedules the
request and proposes a verdict to the shared functionality, and the verifier polls. -/

/-- In session `0` the signature is accepted, even if the adversary proposes to reject it. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- In session `1` the same signature on the same message is rejected, even if the adversary
proposes to accept it: the signer is honest and has signed nothing in session `1`. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified false) :=
  rfl

/-- With a corrupted signer nothing is promised: the adversary's proposal decides in session
`1`. -/
example :
    (jucRealParty (m := 2) {0} 1 ⟨1, .pollVerify⟩
      (jucRealNet {0} (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet {0} (.inr (.inl (.submit 1 1)))
          (jucRealParty {0} 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := true, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- The multi-session functionality with the simulator rejects in session `1` as well: the
simulator passes the verdict of its shared copy on, and the copy of session `1`, in which nothing
was signed, rejects by its own rule. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 1)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨1, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨1, .pollVerify⟩ t).1) =
      some (.verified false) :=
  rfl

/-- The multi-session functionality with the simulator accepts in session `0`, even if the
adversary proposes to reject. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 0)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨0, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨0, .pollVerify⟩ t).1) =
      some (.verified true) :=
  rfl

/-! ### What the simulator forwards -/

/-- The simulator passes the verdict of its shared copy on to the copy of the session named by
the tag. Here the request is for session `1` and the adversary proposes to accept; the shared
copy rejects, because the honest signer signed the message in session `0` only. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          signedPairs := [([false], tagSession (0 : Fin 2) [true, true])],
          pendingVerify := some ([true], tagSession (1 : Fin 2) [true, true], [false]) }
        (.inr (.deliverVerify true)) =
      some ⟨1, .deliverVerify false⟩ :=
  rfl

/-- A signature that the shared copy accepts for an honest signer goes to the copy of the
session named by the tag of the signed message. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      some ⟨1, .deliverSign [false]⟩ :=
  rfl

/-- A signature that the shared copy refuses, because it rejected the same triple before, is not
forwarded. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]),
          verifyTable := [(false, [true], tagSession (1 : Fin 2) [true, true], [false])] }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-- For a corrupted signer the simulator forwards no signature: the adversary acts for the signer
in every session itself. -/
example :
    jucForward (m := 2) {0}
        { signerCorrupt := true, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-! ### Honest and corrupted signer on the routed port of the shared functionality -/

/-- A corrupted signer reaches the shared functionality directly and can ask for a signature on
any word, tagged or not. -/
example :
    (match jucRealNet (m := 2) {0} (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := true, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      some [true] :=
  rfl

/-- The direct input of an honest signer is refused. -/
example :
    (match jucRealNet (m := 2) ∅ (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      none :=
  rfl

/-! ### End-to-end execution of `jucSigProtocol` and `jucSigSim`

From the initial state with two sessions and no corrupted parties, the environment drives key
generation for session `0`, signs `[true, true]` in session `0`, and verifies the resulting
signature in session `0` (adversary proposes `false`, accepted by completeness) and in session `1`
(adversary proposes `true`, rejected by cross-session isolation). Both the real execution of
`jucSigProtocol 2` with the dummy adversary and the ideal execution of
`(fsig.multiSession (Fin 2)).toProtocol` with `jucSigSim 2` evaluate to `PMF.pure true`. -/

/-- The environment driving the end-to-end keyGen, sign, and cross-session verify scenario. -/
def endToEndEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun _ _ => do
    let _ ← queryParty 0 ⟨0, .keyGen⟩
    let _ ← queryAdv (.inr (.inl (.key 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverKeyGen [true]))))
    let _ ← queryAdv (.inr (.inl (.key 0)))
    let k0 ← queryParty 0 ⟨0, .pollKey⟩
    let _ ← queryParty 0 ⟨0, .sign [true, true]⟩
    let _ ← queryAdv (.inr (.inl (.submit 0 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverSign [false]))))
    let s0 ← queryParty 0 ⟨0, .pollSign⟩
    let _ ← queryParty 1 ⟨0, .verify [true] [true, true] [false]⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify false))))
    let v0 ← queryParty 1 ⟨0, .pollVerify⟩
    let _ ← queryParty 1 ⟨1, .verify [true] [true, true] [false]⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 1)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify true))))
    let v1 ← queryParty 1 ⟨1, .pollVerify⟩
    return decide (k0 = some (.key [true]) ∧ s0 = some (.signature [false]) ∧
      v0 = some (.verified true) ∧ v1 = some (.verified false))

private theorem jucSide_eq {a b : JucSide 2} (hs : ∀ j, a.slots j = b.slots j)
    (ha : a.active = b.active) : a = b := by
  cases a; cases b; congr 1; funext j; exact hs j

private theorem jucState_eq {a b : JucState 2}
    (hs : ∀ i j, (a.side i).slots j = (b.side i).slots j)
    (ha : ∀ i, (a.side i).active = (b.side i).active)
    (hk : ∀ j, a.keys j = b.keys j) : a = b := by
  cases a; cases b; congr 1
  · funext i; exact jucSide_eq (hs i) (ha i)
  · funext j; exact hk j

/-- Running `exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []` from the initial
state outputs `PMF.pure true`. -/
private theorem endToEnd_real_eval :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  have stepIn : ∀ (i : Fin 2) (req : SubSessionInput (Fin 2) SigInput)
      {st : JucState 2 × SigState}
      {k : Option SigOutput →
        ProbOracleComp
          (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
          Bool},
      (jucRealMachine 2 0 ∅).runFrom (queryParty i req >>= k) st =
        (jucRealMachine 2 0 ∅).runFrom
          (k (jucRealParty ∅ i req st).1) (jucRealParty ∅ i req st).2 := by
    intro i req ⟨s, e⟩ k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      jucRealMachine_handle_inl_of_notMem 2 0 ∅ (Finset.notMem_empty i) req s e, pure_bind]
  have stepNet : ∀ (q : JucRoutedQ 2) {st : JucState 2 × SigState}
      {k : JucRoutedR →
        ProbOracleComp
          (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
          Bool},
      (jucRealMachine 2 0 ∅).runFrom (queryAdv q >>= k) st =
        (jucRealMachine 2 0 ∅).runFrom
          (k (jucRealNet ∅ q st).1) (jucRealNet ∅ q st).2 := by
    intro q ⟨s, e⟩ k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      jucRealMachine_handle_net 2 0 ∅ q s e, pure_bind]
  let st0 : JucState 2 × SigState := ({}, { signerCorrupt := false })
  let st1 : JucState 2 × SigState :=
    ({ side := fun _ => {}, keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true] })
  let st2 : JucState 2 × SigState :=
    ({ side := fun i => if i = 0 then
          { slots := fun j => if j = 0 then { sigOut := some [false] } else {} }
        else {}
       keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true],
        sigOut := some [false],
        signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })
  let st3 : JucState 2 × SigState :=
    ({ side := fun i => if i = 0 then
          { slots := fun j => if j = 0 then { sigOut := some [false] } else {} }
        else
          { slots := fun j => if j = 0 then { verifyOut := some true } else {} }
       keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true],
        sigOut := some [false],
        verifyOut := some true,
        signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })
  have hk0 : (jucRealParty ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩ st0).2).2).2).2).1 = some (.key [true]) := rfl
  have hst1 : (jucRealParty ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩ st0).2).2).2).2).2 = st1 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hs0 : (jucRealParty ∅ 0 ⟨0, .pollSign⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign [false]))))
        (jucRealNet ∅ (.inr (.inl (.submit 0 0)))
          (jucRealParty ∅ 0 ⟨0, .sign [true, true]⟩ st1).2).2).2).1 =
      some (.signature [false]) := rfl
  have hst2 : (jucRealParty ∅ 0 ⟨0, .pollSign⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign [false]))))
        (jucRealNet ∅ (.inr (.inl (.submit 0 0)))
          (jucRealParty ∅ 0 ⟨0, .sign [true, true]⟩ st1).2).2).2).2 = st2 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hv0 : (jucRealParty ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩ st2).2).2).2).1 =
      some (.verified true) := rfl
  have hst3 : (jucRealParty ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩ st2).2).2).2).2 = st3 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hv1 : (jucRealParty ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩ st3).2).2).2).1 =
      some (.verified false) := rfl
  have hlink : ∀ (p : ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
      Bool),
      (jucRealMachine 2 0 ∅).link p = Prod.fst <$> (jucRealMachine 2 0 ∅).runFrom p st0 :=
    fun _ => rfl
  have hval : Prod.fst <$> (jucRealMachine 2 0 ∅).runFrom (endToEndEnv 0 []) st0 = pure true := by
    dsimp only [endToEndEnv]
    erw [stepIn, stepNet, stepNet, stepNet, stepIn, hk0, hst1,
         stepIn, stepNet, stepNet, stepIn, hs0, hst2,
         stepIn, stepNet, stepNet, stepIn, hv0, hst3,
         stepIn, stepNet, stepNet, stepIn, hv1,
         Machine.runFrom_pure]
    rfl
  have hrun : (jucRealMachine 2 0 ∅).run (endToEndEnv 0 []) = pure true :=
    congrArg Machine.closeProgram ((hlink (endToEndEnv 0 [])).trans hval)
  rw [hrun]
  exact ProbComp.eval_pure true

/-- End-to-end real execution on `endToEndEnv` evaluates to `PMF.pure true`. -/
example :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []).eval = PMF.pure true :=
  endToEnd_real_eval

/-- By `eval_exec_jucSig_eq`, the ideal execution of `(fsig.multiSession (Fin 2)).toProtocol` with
`jucSigSim 2` on `endToEndEnv` evaluates to `PMF.pure true` as well. -/
example :
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ endToEndEnv 0 []).eval =
      PMF.pure true :=
  (eval_exec_jucSig_eq 2 ∅ endToEndEnv 0 []).symm.trans endToEnd_real_eval

end Cslib.Crypto.Protocols.UC.JointStateSignatureTests
