/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Joint-state signatures emulate multi-session signatures computationally

The joint-state signature protocol `jucSigProtocol m` of [CanettiRabin2003] has the same output
law as the multi-session signature functionality `fsig.multiSession (Fin m)` run with the
simulator `jucSigSim m`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean`). This module adds the
strict polynomial-time side and states the result as `Computational.EmulatesOn`, the computational
notion of emulation of this library. There is no hardness assumption: the two experiments are
identically distributed.

For the dummy adversary the simulator is `jucSigSim m` itself, with the certificate
`jucSigSimCertificate`. For another adversary `A` the simulator is `compSim (jucSigSim m) A`, and
it has to be strict polynomial time as well. This does not follow from the certificates of `A`
and of `jucSigSim m` alone. A certificate bounds the growth of the state word in one activation
by an additive term, which may depend on the reply bound: the replies that a machine reads from
its network are cut at that bound. Inside `compSim (jucSigSim m) A` the replies of `jucSigSim m`
reach `A` uncut, and `jucSigSim m` stores what `A` sends and repeats stored words in its replies.

For example (an informal remark; nothing about this adversary is proved here), let the signer be
corrupted and a key be registered. In one activation `A` can deliver a signature for the pending
signing request, send its whole state `s` to the shared copy as the next signing request, read
`s` back with the backdoor poll for that request, and append the reply to its state. Read through
the cut, the reply adds a number of bits that the reply bound limits. Inside the composed
simulator the reply is `s` in full, and the state doubles in every activation.

`JucSigAdversaryAdmissible` is a condition on `A` alone that excludes this: the growth bound of
some certificate of `A` does not depend on the reply bound, and what `A` sends in one activation
is polynomial in the security parameter and in the request that it received. The dummy adversary
satisfies it. Removing the restriction to admissible adversaries is tracked in #5293. As the
example indicates, the growth bound of a certificate, which is additive per activation, is not
kept when an adversary is composed with a simulator that returns stored words uncut, so some
condition of this kind is needed as long as certificates have this form.

The model is that of the library: a fixed number `m ≥ 1` of sessions, static corruption and
pulled messages (#8377), and polynomial time on word interfaces (#5293), not on the interactive
Turing machines of [Canetti2020], Section 3.2.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JucSigAdversaryAdmissible`: the condition on adversaries.
* `Cslib.Crypto.Protocols.UC.jucSigSource`, `Cslib.Crypto.Protocols.UC.jucSigTarget`: the classes
  of adversaries and of simulators on the two sides.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSigAdversaryAdmissible_dummy`: the dummy adversary is admissible.
* `Cslib.Crypto.Protocols.UC.jucSig_dummy_witness`: the dummy adversary is simulated by
  `jucSigSim m` itself.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_jucSigSim`: the composed simulator of an admissible
  adversary is strict polynomial time.
* `Cslib.Crypto.Protocols.UC.jucSig_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.jucSig_emulatesOn_admissible`: the protocol emulates the
  multi-session functionality on admissible adversaries.
* `Cslib.Crypto.Protocols.UC.fsig_multiSession_isPPT`: uniform strict-PPT certificate for
  `fsig.multiSession (Fin m)`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Admissible adversaries -/

/-- Library definition (no cited definition): the adversaries against the joint-state signature
protocol for which this module certifies the composed simulator `compSim (jucSigSim m) A`. The
condition speaks about `A` alone. It is needed because `jucSigSim m` stores what `A` sends and
repeats stored words in its replies: an adversary that sends its whole state and stores the reply
doubles the joint state in every activation. -/
structure JucSigAdversaryAdmissible (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R) :
    Prop where
  /-- Some strict polynomial-time certificate of `A` has a growth bound that does not increase
  when the reply bound of the parameter changes: the state of `A` does not grow with the length
  of the replies that it reads. -/
  steady : ∃ a : PPTCertificate A (WordInterface.net (jucRealNetPort m))
      (WordInterface.net control), ∀ (p : PPTParam 2) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w
  /-- In one activation, from every state, the network requests that `A` sends have total length
  (counting one more per request) at most a polynomial of the security parameter and of the
  length of the request that `A` received. -/
  sends : ∃ c k : ℕ, ∀ (κ : ℕ) (C : Finset (Fin 2)) (q : Q) (s : (A κ C).State),
      OracleComp.IsCostBounded (WordInterface.net (jucRealNetPort m)).requestCost
        (((A κ C).handle q).run s) (c * (κ + (control.query q).length + 1) ^ k)

/-- Library infrastructure (no cited result): the dummy adversary is admissible. It keeps no
state, and in an activation it sends exactly the request that it received. -/
theorem jucSigAdversaryAdmissible_dummy (m : ℕ) [NeZero m] :
    JucSigAdversaryAdmissible m (jucRealNetPort m)
      (dummyAdversary 2 (JucRoutedQ m) JucRoutedR) where
  steady := by
    obtain ⟨a⟩ := Adversary.isPPT_dummyAdversary 2 (jucRealNetPort m)
    exact a.exists_steady_of_subsingleton fun _ _ => (inferInstance : Subsingleton PUnit)
  sends := ⟨1, 1, fun κ C q s => by
    have h : OracleComp.IsCostBounded (WordInterface.net (jucRealNetPort m)).requestCost
        (((dummyAdversary 2 (JucRoutedQ m) JucRoutedR κ C).handle q).run s)
        (((jucRealNetPort m).query q).length + 1 + 0) :=
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q))
        fun a => OracleComp.IsCostBounded.pure (a, s) 0
    refine h.mono ?_
    rw [Nat.pow_one]
    omega⟩

/-- Library infrastructure (no cited result): for an admissible adversary `A`, the composed
simulator `compSim (jucSigSim m) A` is strict polynomial time in the word model of this library.
The proof combines the certificate of `A` whose growth bound ignores the reply bound, the bound
on what `A` sends, and `jucSigSim_activation_le`: the joint state then grows by a polynomial of
the parameter and of the request in every activation. -/
theorem isPPT_compSim_jucSigSim (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : JucSigAdversaryAdmissible m control A) :
    (compSim (jucSigSim m) A).IsPPT (jucIdealNetPort m) control := by
  obtain ⟨⟨a, hsteady⟩, c, k, hsends⟩ := hA
  obtain ⟨K, hK, hstep⟩ := jucSigSim_activation_le m
  exact a.isPPT_comp_of_steady (jucSigSimCertificate m) hsteady
    (fun p w => c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ k)
    (by realize_ppt)
    (fun p req s => hsends p.secParam p.corrupted (control.queryDecoder.decode req.2) s)
    K hK hstep

/-! ### The emulation statements -/

/-- Library definition (no cited definition): the class of adversaries on the side of the
joint-state signature protocol. An adversary is strict polynomial time over the network port
`jucRealNetPort m` and admissible (`JucSigAdversaryAdmissible`); an environment is any strict
polynomial-time environment. -/
@[expose] def jucSigSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Q R where
  network := jucRealNetPort m
  adversary A := JucSigAdversaryAdmissible m control A
  tester _ _ _ := True

/-- Library definition (no cited definition): the class of simulators on the side of the
multi-session signature functionality. A simulator is strict polynomial time over the network
port `jucIdealNetPort m`; nothing else is asked of it or of the environment. -/
@[expose] def jucSigTarget (m : ℕ) [NeZero m] (Q R : Type) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R :=
  Computational.Profile.all (jucIdealNetPort m)

/-- Library construction (not the cited theorem, which is stated in another model): the simulator
`jucSigSim m` itself is a witness that the joint-state signature protocol `jucSigProtocol m`
emulates the multi-session signature functionality against the dummy adversary, at the control
port `jucRealNetPort m`, for every strict polynomial-time environment. There is no assumption:
the simulator is strict polynomial time (`isPPT_jucSigSim`) and the two executions have the same
output law (`eval_exec_jucSig_eq`). After the joint-state theorem for signatures of
[CanettiRabin2003], in the model of this library (#8377, #5293). -/
theorem jucSig_dummy_witness (m : ℕ) [NeZero m] :
    Computational.Witness (jucPartyPort m) (jucRealNetPort m)
      (jucSigSource m (jucRealNetPort m)) (jucSigTarget m _ _)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucSigSim m) where
  eligible := ⟨isPPT_jucSigSim m, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := Computational.Close.of_eval_eq fun κ z => eval_exec_jucSig_eq m C Z κ z

/-- Library construction (not the cited theorem, which is stated in another model): for an
adversary `A` that is strict polynomial time and admissible, the composed simulator
`compSim (jucSigSim m) A` is a witness that `jucSigProtocol m` emulates the multi-session
signature functionality against `A`, for every strict polynomial-time environment. There is no
hardness assumption: the composed simulator is strict polynomial time
(`isPPT_compSim_jucSigSim`) and the two executions have the same output law (`jucSig_close`). -/
theorem jucSig_admissible_witness (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hA : (jucSigSource m control).Eligible control A) :
    Computational.Witness (jucPartyPort m) control (jucSigSource m control) (jucSigTarget m Q R)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol A
      (compSim (jucSigSim m) A) where
  eligible := ⟨isPPT_compSim_jucSigSim m hA.2, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := jucSig_close m A C Z

/-- Library construction (not the cited theorem, which is stated in another model): the
joint-state signature protocol `jucSigProtocol m` emulates the multi-session signature
functionality `fsig.multiSession (Fin m)` computationally, from the class `jucSigSource m control`
of strict polynomial-time admissible adversaries to the class `jucSigTarget m Q R` of strict
polynomial-time simulators, for every number `m ≥ 1` of sessions and every control port. No
hardness assumption is used. This is the joint-state theorem for signatures of [CanettiRabin2003]
in the model of this library: a fixed number of sessions, static corruption, pulled messages and
polynomial time on word interfaces (#8377, #5293). The restriction to admissible adversaries is
a limitation of this statement, not of the cited theorem. Removing it is tracked in #5293: the
growth bound of a certificate is additive per activation, and the module docstring describes,
informally, an adversary whose composed simulator does not keep such a bound. -/
theorem jucSig_emulatesOn_admissible (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control (jucSigSource m control)
      (jucSigTarget m Q R) (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol :=
  fun A hA => ⟨_, jucSig_admissible_witness m control A hA⟩

/-! ### Uniform strict-PPT certificate for `fsig.multiSession (Fin m)` -/

private theorem length_encSigState_init (b : Bool) :
    (encSigState ({ signerCorrupt := b } : SigState)).length = 18 := by
  cases b <;> rfl

private def corruptToPair (C : Finset (Fin 2)) : Bool × Bool :=
  (decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C))

private def pairToCorrupt (p : Bool × Bool) : Finset (Fin 2) :=
  (if p.1 then {(0 : Fin 2)} else ∅) ∪ (if p.2 then {(1 : Fin 2)} else ∅)

private theorem pairToCorrupt_corruptToPair (C : Finset (Fin 2)) :
    pairToCorrupt (corruptToPair C) = C := by
  ext i
  fin_cases i <;>
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp [corruptToPair, pairToCorrupt, h0, h1]

private theorem corruptToPair_pairToCorrupt (p : Bool × Bool) :
    corruptToPair (pairToCorrupt p) = p := by
  cases p with
  | mk b0 b1 => cases b0 <;> cases b1 <;> decide

private def multiSigEquiv (m : ℕ) :
    MultiSessionState 2 (Fin m) SigState ≃ ℕ × (Bool × Bool) × (Fin m → Option SigState) where
  toFun s := (s.secParam, corruptToPair s.corrupted, s.sessions)
  invFun t := { secParam := t.1, corrupted := pairToCorrupt t.2.1, sessions := t.2.2 }
  left_inv s := by
    cases s
    simp [pairToCorrupt_corruptToPair]
  right_inv t := by
    rcases t with ⟨sec, cor, sess⟩
    simp [corruptToPair_pairToCorrupt]

private def encMultiSigTuple (m : ℕ) :
    (ℕ × (Bool × Bool) × (Fin m → Option SigState)) ↪ List Bool :=
  encProd encUnary (encProd (encProd encBool encBool) (encFinFn m (encSilentOption encSigState)))

private def multiSigDecoder (m : ℕ) :
    Decoder ((multiSigEquiv m).toEmbedding.trans (encMultiSigTuple m)) :=
  (Decoder.unary.pair
    ((Decoder.bool.pair Decoder.bool).pair
      (Decoder.finFn m (Decoder.option sigStateDecoder)))).mapEquiv (multiSigEquiv m)

private def multiSigCodec (m : ℕ) : WordCodec (MultiSessionState 2 (Fin m) SigState) :=
  .ofDecoder (multiSigDecoder m)

private theorem length_encMultiSigState_update_le {m : ℕ}
    (s : MultiSessionState 2 (Fin m) SigState) (j : Fin m) (st' : SigState) {d : ℕ}
    (hd : (encSigState st').length ≤ (encSigState (jucCopy s j)).length + d) :
    ((multiSigCodec m).enc { s with sessions := Function.update s.sessions j (some st') }).length ≤
      ((multiSigCodec m).enc s).length + 2 * d + 38 := by
  have hopt : (encSilentOption encSigState (some st')).length ≤
      (encSilentOption encSigState (s.sessions j)).length + (d + 19) := by
    cases h : s.sessions j with
    | none =>
      rw [jucCopy_of_none h, length_encSigState_init] at hd
      enc_len at hd ⊢
    | some st =>
      rw [jucCopy_of_some h] at hd
      enc_len at hd ⊢
  have hu := Turing.MultiTapeTM.length_encFinFn_update_le (encSilentOption encSigState)
    s.sessions j (some st') hopt
  simp only [multiSigCodec, WordCodec.ofDecoder, multiSigEquiv, encMultiSigTuple,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, length_encProd]
  omega

private theorem length_sigInput_le_jucParty (m : ℕ) [NeZero m]
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    sigInputWordSize q.2.input ≤ ((jucPartyPort m).query q).length := by
  have h1 := sigInputWordSize_le_query q.2.input
  change _ ≤ (encProd (encFinEnum (Fin 2))
    (encProd (encFinEnum (Fin m)) sigIOPort.query) (q.1, (q.2.ssid, q.2.input))).length
  enc_len

private theorem length_sigBack_le_jucBack (m : ℕ) [NeZero m]
    (q : SubSessionBackdoor (Fin m) SigBackQ) :
    (sigBackPort.query q.query).length ≤ ((jucBackPort m).query q).length := by
  change (sigBackPort.query q.query).length ≤
    (encProd (encFinEnum (Fin m)) sigBackPort.query (q.ssid, q.query)).length
  enc_len

private theorem computable_multiSigEquiv (m : ℕ) :
    ComputableInPolyTime (multiSigEquiv m) (multiSigCodec m).enc (encMultiSigTuple m) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

private theorem computable_jucCopy (m : ℕ) :
    ComputableInPolyTime
      (fun p : MultiSessionState 2 (Fin m) SigState × Fin m => jucCopy p.1 p.2)
      (encProd (multiSigCodec m).enc (encFinEnum (Fin m))) encSigState := by
  have hT := computable_multiSigEquiv m
  have hsess : ComputableInPolyTime
      (fun s : MultiSessionState 2 (Fin m) SigState => s.sessions)
      (multiSigCodec m).enc (encFinFn m (encSilentOption encSigState)) :=
    ((ComputableInPolyTime.snd (encProd encBool encBool) _).comp
      (ComputableInPolyTime.snd encUnary _)).comp hT
  have hcor0 : ComputableInPolyTime
      (fun s : MultiSessionState 2 (Fin m) SigState => decide ((0 : Fin 2) ∈ s.corrupted))
      (multiSigCodec m).enc encBool :=
    ((ComputableInPolyTime.fst encBool encBool).comp
      ((ComputableInPolyTime.fst (encProd encBool encBool) _).comp
        (ComputableInPolyTime.snd encUnary _))).comp hT
  have hinit : ComputableInPolyTime
      (fun s : MultiSessionState 2 (Fin m) SigState =>
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ s.corrupted) } : SigState))
      (multiSigCodec m).enc encSigState :=
    (ComputableInPolyTime.ite hcor0 (.const ({ signerCorrupt := true } : SigState))
      (.const ({ signerCorrupt := false } : SigState))).of_enc_eq fun s => by
      cases decide ((0 : Fin 2) ∈ s.corrupted) <;> rfl
  have hlook := ComputableInPolyTime.finFn_apply'
    (hsess.comp (ComputableInPolyTime.fst (multiSigCodec m).enc (encFinEnum (Fin m))))
    (ComputableInPolyTime.snd (multiSigCodec m).enc (encFinEnum (Fin m)))
  exact ((ComputableInPolyTime.optionGetD (enc := encSigState)).comp
    (hlook.prod (hinit.comp
      (ComputableInPolyTime.fst (multiSigCodec m).enc (encFinEnum (Fin m)))))).of_enc_eq
    fun _ => rfl

private theorem computable_multiUpdate (m : ℕ) :
    ComputableInPolyTime
      (fun p : (MultiSessionState 2 (Fin m) SigState × Fin m) × SigState =>
        ({ p.1.1 with sessions := Function.update p.1.1.sessions p.1.2 (some p.2) } :
          MultiSessionState 2 (Fin m) SigState))
      (encProd (encProd (multiSigCodec m).enc (encFinEnum (Fin m))) encSigState)
      (multiSigCodec m).enc := by
  let E := encProd (encProd (multiSigCodec m).enc (encFinEnum (Fin m))) encSigState
  have hT := (computable_multiSigEquiv m).comp
    ((ComputableInPolyTime.fst (multiSigCodec m).enc (encFinEnum (Fin m))).comp
      (ComputableInPolyTime.fst (encProd (multiSigCodec m).enc (encFinEnum (Fin m))) encSigState))
  have hsess : ComputableInPolyTime
      (fun p : (MultiSessionState 2 (Fin m) SigState × Fin m) × SigState => p.1.1.sessions)
      E (encFinFn m (encSilentOption encSigState)) :=
    ((ComputableInPolyTime.snd (encProd encBool encBool) _).comp
      (ComputableInPolyTime.snd encUnary _)).comp hT
  have hsec : ComputableInPolyTime
      (fun p : (MultiSessionState 2 (Fin m) SigState × Fin m) × SigState => p.1.1.secParam)
      E encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp hT
  have hcor : ComputableInPolyTime
      (fun p : (MultiSessionState 2 (Fin m) SigState × Fin m) × SigState =>
        corruptToPair p.1.1.corrupted)
      E (encProd encBool encBool) :=
    ((ComputableInPolyTime.fst (encProd encBool encBool) _).comp
      (ComputableInPolyTime.snd encUnary _)).comp hT
  have hidx : ComputableInPolyTime
      (fun p : (MultiSessionState 2 (Fin m) SigState × Fin m) × SigState => p.1.2)
      E (encFinEnum (Fin m)) :=
    (ComputableInPolyTime.snd (multiSigCodec m).enc (encFinEnum (Fin m))).comp
      (ComputableInPolyTime.fst (encProd (multiSigCodec m).enc (encFinEnum (Fin m))) encSigState)
  have hval : ComputableInPolyTime
      (fun p : (MultiSessionState 2 (Fin m) SigState × Fin m) × SigState => some p.2)
      E (encSilentOption encSigState) :=
    (ComputableInPolyTime.optionSome encSigState).comp
      (ComputableInPolyTime.snd (encProd (multiSigCodec m).enc (encFinEnum (Fin m))) encSigState)
  have hupd := ComputableInPolyTime.finFn_update hsess hidx hval
  exact (hsec.prod (hcor.prod hupd)).of_enc_eq fun _ => rfl

private theorem computable_jucMultiOnInput (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := (jucPartyPort m).queryDecoder.decode p.1
        let s := (multiSigCodec m).decode p.2
        let r := jucMultiInput q.1 q.2 s
        ((jucPartyPort m).reply r.1, (multiSigCodec m).enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
  have hq : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((jucPartyPort m).queryDecoder.decode p.1 |>.1,
        (jucPartyPort m).queryDecoder.decode p.1 |>.2.ssid,
        (jucPartyPort m).queryDecoder.decode p.1 |>.2.input))
      (encProd encBits encBits)
      (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) sigIOPort.query)) :=
    ((jucPartyPort m).queryDecoder.computableInPolyTime.comp (.fst _ _)).of_enc_eq fun _ => rfl
  have hst := (multiSigDecoder m).computableInPolyTime.comp (.snd encBits encBits)
  have h2 := (ComputableInPolyTime.snd (encFinEnum (Fin 2)) _).comp hq
  have hssid := (ComputableInPolyTime.fst (encFinEnum (Fin m)) sigIOPort.query).comp h2
  have hstep := computable_fsigOnInput.comp
    ((((ComputableInPolyTime.fst _ _).comp hq).prod ((ComputableInPolyTime.snd _ _).comp h2)).prod
      ((computable_jucCopy m).comp (hst.prod hssid)))
  exact (((ComputableInPolyTime.fst _ _).comp hstep).encoding_comp.prod
    ((computable_multiUpdate m).comp ((hst.prod hssid).prod
      ((ComputableInPolyTime.snd sigPartyPort.reply encSigState).comp
        hstep))).encoding_comp).of_enc_eq fun _ => rfl

private theorem computable_jucMultiOnBackdoor (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := (jucBackPort m).queryDecoder.decode p.1
        let s := (multiSigCodec m).decode p.2
        let r := fsigOnBackdoor q.query (jucCopy s q.ssid)
        ((jucBackPort m).reply r.1,
          (multiSigCodec m).enc
            { s with sessions := Function.update s.sessions q.ssid (some r.2) }))
      (encProd encBits encBits) (encProd encBits encBits) := by
  have hq : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((jucBackPort m).queryDecoder.decode p.1 |>.ssid,
        (jucBackPort m).queryDecoder.decode p.1 |>.query))
      (encProd encBits encBits) (encProd (encFinEnum (Fin m)) sigBackPort.query) :=
    ((jucBackPort m).queryDecoder.computableInPolyTime.comp (.fst _ _)).of_enc_eq fun _ => rfl
  have hst := (multiSigDecoder m).computableInPolyTime.comp (.snd encBits encBits)
  have hssid := (ComputableInPolyTime.fst (encFinEnum (Fin m)) sigBackPort.query).comp hq
  have hstep := computable_fsigOnBackdoor.comp
    (((ComputableInPolyTime.snd (encFinEnum (Fin m)) sigBackPort.query).comp hq).prod
      ((computable_jucCopy m).comp (hst.prod hssid)))
  exact (((ComputableInPolyTime.fst sigBackPort.reply encSigState).comp hstep).encoding_comp.prod
    ((computable_multiUpdate m).comp ((hst.prod hssid).prod
      ((ComputableInPolyTime.snd sigBackPort.reply encSigState).comp
        hstep))).encoding_comp).of_enc_eq fun _ => rfl

private theorem multiSig_preserve_onInput (m : ℕ) [NeZero m] (req : List Bool)
    (s : MultiSessionState 2 (Fin m) SigState)
    (res : Option SigOutput × MultiSessionState 2 (Fin m) SigState)
    (hres : res ∈ (ProbComp.eval (((fsig.multiSession (Fin m)).onInput
      ((jucPartyPort m).queryDecoder.decode req).1
      ((jucPartyPort m).queryDecoder.decode req).2).run s)).support) :
    ((multiSigCodec m).enc res.2).length ≤ ((multiSigCodec m).enc s).length +
      (24 * (((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode req)).length +
        ((jucBackPort m).query ((jucBackPort m).queryDecoder.decode req)).length) + 64) := by
  let q := (jucPartyPort m).queryDecoder.decode req
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp
    (ProbComp.eval_pure _ ▸ congrArg ProbComp.eval (multi_onInput_run m q.1 q.2 s) ▸ hres)
  have h2 := length_sigInput_le_jucParty m q
  have h3 := length_encMultiSigState_update_le s q.2.ssid _
    (Nat.add_assoc _ _ _ ▸ length_encSigState_fsigOnInput_le q.1 q.2.input (jucCopy s q.2.ssid))
  dsimp only [jucMultiInput, q] at h2 h3 ⊢
  omega

private theorem multiSig_preserve_onBackdoor (m : ℕ) [NeZero m] (req : List Bool)
    (s : MultiSessionState 2 (Fin m) SigState)
    (res : SigBackR × MultiSessionState 2 (Fin m) SigState)
    (hres : res ∈ (ProbComp.eval (((fsig.multiSession (Fin m)).onBackdoor
      ((jucBackPort m).queryDecoder.decode req)).run s)).support) :
    ((multiSigCodec m).enc res.2).length ≤ ((multiSigCodec m).enc s).length +
      (24 * (((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode req)).length +
        ((jucBackPort m).query ((jucBackPort m).queryDecoder.decode req)).length) + 64) := by
  let q := (jucBackPort m).queryDecoder.decode req
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp
    (ProbComp.eval_pure _ ▸ congrArg ProbComp.eval (multi_onBackdoor_run m q s) ▸ hres)
  have h2 := length_sigBack_le_jucBack m q
  have h3 := length_encMultiSigState_update_le s q.ssid _
    (Nat.add_assoc _ _ _ ▸ length_encSigState_fsigOnBackdoor_le q.query (jucCopy s q.ssid))
  dsimp only [q] at h2 h3 ⊢
  omega

/-- Library infrastructure (no cited result): for every fixed `m ≥ 1`, the multi-session signature
functionality `fsig.multiSession (Fin m)` is uniform strict PPT in this library's word model over
`jucPartyPort m` and `jucBackPort m` (yielding `(fsig.multiSession (Fin m)).toProtocol.IsPPT` via
`IdealFunctionality.IsPPT.toProtocol`). -/
theorem fsig_multiSession_isPPT (m : ℕ) [NeZero m] :
    (fsig.multiSession (Fin m)).IsPPT (jucPartyPort m) (jucBackPort m) := by
  refine ⟨{
    stateCodec := multiSigCodec m
    init := (show ComputableInPolyTime
        (fun p : ℕ × Finset (Fin 2) =>
          (multiSigCodec m).enc { secParam := p.1, corrupted := p.2, sessions := fun _ => none })
        (encProd encUnary (encFinite (Finset (Fin 2)))) encBits from
      (ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Finset (Fin 2)))
        (tag := fun p : ℕ × Finset (Fin 2) => p.2)
        (branch := fun C p => (p.1, corruptToPair C, fun _ : Fin m => (none : Option SigState)))
        (by fun_prop) fun C =>
          (ComputableInPolyTime.fst encUnary _).prod
            ((ComputableInPolyTime.const (corruptToPair C)).prod
              (ComputableInPolyTime.finFn fun _ => .const none))).of_enc_eq
        fun _ => rfl).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.multiSession, multiSigCodec, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    onInput := (computable_jucMultiOnInput m).isPPTOn.congr fun p => by
      simp only [IdealFunctionality.wordStep, multiSigCodec, multi_onInput_run, ProbComp.eval_pure]
      rfl
    onBackdoor := (computable_jucMultiOnBackdoor m).isPPTOn.congr fun p => by
      simp only [IdealFunctionality.wordStep, multiSigCodec, multi_onBackdoor_run,
        ProbComp.eval_pure]
      rfl
    normalize := (multiSigDecoder m).computableInPolyTime.encoding_comp
    growth := fun w =>
      24 * (((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode w)).length +
        ((jucBackPort m).query ((jucBackPort m).queryDecoder.decode w)).length) + 64
    growth_poly := by
      simpa only [encBits_apply, encUnary_apply, List.length_replicate] using
        (by realize_ppt : ComputableInPolyTime
          (fun w : List Bool =>
            24 * (((jucPartyPort m).query ((jucPartyPort m).queryDecoder.decode w)).length +
              ((jucBackPort m).query ((jucBackPort m).queryDecoder.decode w)).length) + 64)
          encBits encUnary).polyBounded_length
    preserve_onInput := multiSig_preserve_onInput m
    preserve_onBackdoor := multiSig_preserve_onBackdoor m }⟩

end Cslib.Crypto.Protocols.UC
