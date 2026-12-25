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
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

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

### Uncapped target profile caveat (#10521) and `Profile.execCut` hardening

`jucSigTarget m Q R := Computational.Profile.all (jucIdealNetPort m)` enforces no
`Computational.ExecCap` (`AdversaryCap` or `ProtocolCap`) on untruncated `exec` against the
echoing functionality `fsig.multiSession (Fin m)`. Consequently, `jucSig_emulatesOn_admissible`
does not exclude self-echoing simulators (for instance, a corrupt-verifier `verify`/`pollVerify`/
`deliverVerify` doubling loop on `fsig.multiSession (Fin m)` that satisfies `Adversary.IsPPT`
under `replyBound`-truncated replies) and does not supply `Witness.isPPT_ideal_exec` or
`Computational.BoundedEmulation` (#10521; matching
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Composed/Realize.lean`).

To close that gap on the ideal target side, this module certifies `fsig_multiSession_isPPT` and
adds the `Profile.execCut`-hardened target profile `jucSigExecCutTarget` together with the
simulator-independent source profile `jucSigExecCutSource` (requiring `JucSigAdversaryAdmissible`
and a polynomial-time bound on the environment's total `WordInterface.requestCost`). On
`jucSigExecCutSource`, both `jucSigSim m` and `compSim (jucSigSim m) A` carry full ideal-side
`ExecCap` into `jucSigExecCutTarget`, yielding `isPPT_ideal_exec_jucSig_execCut` (via
`Witness.isPPT_ideal_exec`) and `isPPT_real_exec_jucSig_execCut`. Full
`Computational.BoundedEmulation` without `JucSigAdversaryAdmissible` or the environment
request-cost bound remains open under #5293 and #10521.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JucSigAdversaryAdmissible`: the condition on adversaries.
* `Cslib.Crypto.Protocols.UC.jucSigSource`, `Cslib.Crypto.Protocols.UC.jucSigTarget`: the
  uncapped classes of adversaries and simulators on the two sides.
* `Cslib.Crypto.Protocols.UC.jucSigExecCutSource`,
  `Cslib.Crypto.Protocols.UC.jucSigExecCutTarget`: the `Profile.execCut`-hardened source and
  ideal target profiles (#10521).

## Main results

* `Cslib.Crypto.Protocols.UC.jucSigAdversaryAdmissible_dummy`: the dummy adversary is admissible.
* `Cslib.Crypto.Protocols.UC.jucSig_dummy_witness`: the dummy adversary is simulated by
  `jucSigSim m` itself.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_jucSigSim`: the composed simulator of an admissible
  adversary is strict polynomial time.
* `Cslib.Crypto.Protocols.UC.jucSig_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.jucSig_emulatesOn_admissible`: the protocol emulates the
  multi-session functionality on admissible adversaries (uncapped target `jucSigTarget`, #10521).
* `Cslib.Crypto.Protocols.UC.fsig_multiSession_isPPT`: uniform strict-PPT certificate for
  `fsig.multiSession (Fin m)`.
* `Cslib.Crypto.Protocols.UC.jucSig_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.jucSig_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.jucSig_emulatesOn_execCut_admissible`: `Profile.execCut`-hardened
  witnesses and emulation carrying full ideal-side `ExecCap` (#10521).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_jucSig_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_jucSig_execCut`: uniform strict-PPT closed execution
  laws for untruncated ideal and real executions via `Witness.isPPT_ideal_exec`.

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

/-- Library definition (no cited definition): the uncapped class of simulators on the side of the
multi-session signature functionality (`Computational.Profile.all (jucIdealNetPort m)`). A
simulator is strict polynomial time over `jucIdealNetPort m`; nothing else is asked of it or of
the environment. Because this profile enforces no `Computational.ExecCap` on untruncated `exec`
against echoing `fsig.multiSession (Fin m)`, it does not exclude `#10521` self-echoing simulators
and does not by itself supply `Computational.Witness.isPPT_ideal_exec` or
`Computational.BoundedEmulation` (see `jucSigExecCutTarget`). -/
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
[CanettiRabin2003], in the model of this library (#8377, #5293). Because `jucSigTarget` is
uncapped `Profile.all` (#10521), this witness does not carry ideal-side `Computational.ExecCap`
or yield `Witness.isPPT_ideal_exec`; see `jucSig_execCut_dummy_witness` for the `Profile.execCut`
variant. -/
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
(`isPPT_compSim_jucSigSim`) and the two executions have the same output law (`jucSig_close`).
Because `jucSigTarget` is uncapped `Profile.all` (#10521), this witness does not carry ideal-side
`Computational.ExecCap` or yield `Witness.isPPT_ideal_exec`; see
`jucSig_execCut_admissible_witness`. -/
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
of strict polynomial-time admissible adversaries to the uncapped class `jucSigTarget m Q R` of
strict polynomial-time simulators, for every number `m ≥ 1` of sessions and every control port. No
hardness assumption is used. This is the joint-state theorem for signatures of [CanettiRabin2003]
in the model of this library: a fixed number of sessions, static corruption, pulled messages and
polynomial time on word interfaces (#8377, #5293). The restriction to admissible adversaries is
a limitation of this statement, not of the cited theorem. Removing it is tracked in #5293: the
growth bound of a certificate is additive per activation, and the module docstring describes,
informally, an adversary whose composed simulator does not keep such a bound. Furthermore, because
`jucSigTarget = Profile.all` enforces no `Computational.ExecCap` on untruncated `exec` against
echoing `fsig.multiSession (Fin m)`, this theorem does not exclude `#10521` self-echoing
simulators and does not yield `Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation`
(matching
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Composed/Realize.lean`); see
`jucSig_emulatesOn_execCut_admissible` and `isPPT_ideal_exec_jucSig_execCut` below for the
`Profile.execCut`-hardened ideal target. -/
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

/-! ### `ExecCap`-hardened profiles, cap-carry lemmas, and closed execution PPT (#10521) -/

/-- Library definition (no cited definition): `ExecCap`-hardened source profile for
`jucSigProtocol m` at control port `control` (#10521, #5293). Adversaries satisfy
`JucSigAdversaryAdmissible`; admitted tests carry a uniform polynomial-time computable bound on
the environment's total per-run `WordInterface.requestCost` (simulator-independent; excludes
environments whose outgoing query lengths grow exponentially against an echoing adversary or
arbitrary imported oracle). -/
@[expose] def jucSigExecCutSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Q R where
  network := jucRealNetPort m
  adversary A := JucSigAdversaryAdmissible m control A
  tester _ _ Z :=
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `ExecCap`-hardened ideal target profile for
`(fsig.multiSession (Fin m)).toProtocol` at control port `control`, built via
`Computational.Profile.execCut` (#10521). Excludes self-echoing simulators that violate
ideal-side `ProtocolCap` on `fsig.multiSession (Fin m)` and supplies the target-side `ExecCap`
required by `Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def jucSigExecCutTarget (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R :=
  Computational.Profile.execCut (jucPartyPort m) (jucBackPort m) control
    (fsig.multiSession (Fin m)).toProtocol

private theorem adversaryCap_jucSigSim_of_cost (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) (jucRealNetPort m)).requestCost (Z κ z) (B (κ, z))) :
    Computational.AdversaryCap (jucPartyPort m) (jucIdealNetPort m) (jucRealNetPort m)
      (jucSigSim m) C Z :=
  ((isPPT_jucSigSim m).liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost

private theorem adversaryCap_compSim_jucSigSim_of_cost (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hA : JucSigAdversaryAdmissible m control A) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.AdversaryCap (jucPartyPort m) (jucIdealNetPort m) control
      (compSim (jucSigSim m) A) C Z :=
  ((isPPT_compSim_jucSigSim m hA).liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost
    C Z hCost

private theorem length_jucBack_query_le (m : ℕ) [NeZero m] (j : Fin m) (b : SigBackQ) :
    ((jucIdealNetPort m).query (.inr ⟨j, b⟩)).length ≤
      2 * m + (sigBackPort.query b).length + 3 := by
  have hj := j.isLt
  change (true :: encProd (encFinEnum (Fin m)) sigBackPort.query (j, b)).length ≤ _
  enc_len [encFinEnum_fin_apply]

private theorem jucForward_query_le (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (e : SigState)
    (nq : RoutedNetQ 2 SigInput SigBackQ) (d : SubSessionBackdoor (Fin m) SigBackQ)
    (hd : jucForward C e nq = some d) :
    ((jucIdealNetPort m).query (.inr d)).length ≤
      2 * m + ((jucRealNetPort m).query (.inr (.inr nq))).length + 9 := by
  have h1 := length_jucBack_query_le m d.ssid d.query
  rcases nq with ⟨_, _⟩ | (_ | _ | _ | sig | _ | ok) <;>
    simp only [jucForward, reduceCtorEq] at hd
  · split_ifs at hd
    cases hp : e.pendingSign <;> simp only [hp, reduceCtorEq] at hd
    split_ifs at hd
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    dsimp only at h1
    change _ ≤ 2 * m + ((sigBackPort.query (.deliverSign sig)).length + 3) + 9
    omega
  · split_ifs at hd
    cases hp : e.pendingVerify <;> simp only [hp, reduceCtorEq] at hd
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    dsimp only at h1
    have h2 : ∀ b : Bool, (sigBackPort.query (.deliverVerify b)).length ≤ 6 := by decide
    exact h1.trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (h2 _) _) _) (by omega))

private theorem jucSigSim_handle_vk (m : ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : JucRoutedQ m) (e : SigState) (y : JucRoutedR × SigState)
    (hy : y ∈ OracleComp.support (((jucSigSim m κ C).handle q).run e)) (pk : List Bool)
    (hpk : y.2.vk = some pk) :
    e.vk = some pk ∨ q = .inr (.inr (.inr (.deliverKeyGen pk))) := by
  have hcall (i : Fin 2) (x : SigInput) : (sigRoutedCall C i x e).2.vk = e.vk := by
    unfold sigRoutedCall
    split_ifs <;> rfl
  rcases q with p | (j | ⟨i, j⟩) | nq
  · supp_cases hy [jucSigSim, StateT.run] with ⟨_, -, rfl⟩
    exact Or.inl hpk
  · supp_cases hy [jucSigSim, StateT.run] with ⟨r, -, ⟨-, _, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact Or.inl (hcall 0 .keyGen ▸ hpk)
    · exact Or.inl hpk
  · dsimp only [jucSigSim, StateT.run] at hy
    split_ifs at hy
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact Or.inl hpk
    · supp_cases hy with ⟨r, -, rfl⟩
      cases hr : jucReported r <;> simp only [hr, Option.map_none, Option.map_some,
        Option.elim_none, Option.elim_some, hcall] at hpk
      all_goals exact Or.inl hpk
  · have hye : y.2 = (sigRoutedNet C nq e).2 := by
      cases hf : jucForward (m := m) C e nq <;>
        simp only [jucSigSim, StateT.run, hf, pure_bind] at hy
      · exact congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hy)
      · supp_cases hy with ⟨_, -, rfl⟩
        rfl
    rw [hye] at hpk
    rcases nq with ⟨i, x⟩ | (_ | pk' | _ | _ | _ | _)
    · rw [sigRoutedNet_inl] at hpk
      split_ifs at hpk <;> exact Or.inl hpk
    all_goals simp only [sigRoutedNet_inr, fsigOnBackdoor] at hpk
    all_goals grind

private theorem jucSigSim_handle_cost (m : ℕ) [NeZero m] (κ B₀ : ℕ) (C : Finset (Fin 2))
    (q : JucRoutedQ m) (e : SigState) (hvk : ∀ pk, e.vk = some pk → pk.length ≤ B₀)
    (hq : ((jucRealNetPort m).query q).length + 1 ≤ B₀) :
    OracleComp.IsCostBounded (WordInterface.net (jucIdealNetPort m)).requestCost
      (((jucSigSim m κ C).handle q).run e) (2 * (2 * m + B₀ + 10)) := by
  have hq1 {α : Type} (q' : JucIdealQ m) (f : RoutedNetR SigOutput SigBackR → α) {M : ℕ}
      (hle : ((jucIdealNetPort m).query q').length + 1 ≤ M) :
      OracleComp.IsCostBounded (WordInterface.net (jucIdealNetPort m)).requestCost
        (queryNet (NetR := RoutedNetR SigOutput SigBackR) q' >>= fun r => pure (f r)) M :=
    ((OracleComp.IsCostBounded.query (Sum.inr q')).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero _ ▸ hle)
  rcases q with pq | (j | ⟨i, j⟩) | nq <;> dsimp only [jucSigSim, StateT.run]
  · exact hq1 (.inl pq) _ (hq.trans (by omega))
  · have hpoll : ((jucIdealNetPort m).query (.inr ⟨j, .pollKeyGen⟩)).length ≤ 2 * m + 4 :=
      length_jucBack_query_le m j .pollKeyGen
    refine ((OracleComp.IsCostBounded.query
        (Sum.inr (.inr ⟨j, .pollKeyGen⟩ : JucIdealQ m))).bind
      (m := 2 * m + B₀ + 6) fun r => ?_).mono
      ((Nat.add_le_add_right (Nat.succ_le_succ hpoll) _).trans (by omega))
    split_ifs
    · cases hk : sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 with
      | none => simpa only [pure_bind] using OracleComp.IsCostBounded.pure _ _
      | some pk =>
        have hpk : pk.length ≤ B₀ := hvk pk (by
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp [sigRoutedCall, h0, sigKeyOf] at hk
          · simpa only [sigRoutedCall, h0, ↓reduceIte, fsigOnInput_zero, SigSlots.onSigner,
              sigKeyOf_map_key] using hk)
        have hd : ((jucIdealNetPort m).query (.inr ⟨j, .deliverKeyGen pk⟩)).length ≤
            2 * m + pk.length + 5 := length_jucBack_query_le m j (.deliverKeyGen pk)
        simpa only [bind_assoc, pure_bind] using
          hq1 (M := 2 * m + B₀ + 6) (.inr ⟨j, .deliverKeyGen pk⟩) _ (by omega)
    · exact OracleComp.IsCostBounded.pure _ _
  · split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · have hp1 := length_jucBack_query_le m j (sigBackPoll i)
      have hp2 : (sigBackPort.query (sigBackPoll i)).length ≤ 5 := by fin_cases i <;> decide
      exact hq1 (.inr ⟨j, sigBackPoll i⟩) _ (by omega)
  · cases hf : jucForward (m := m) C e nq with
    | none => simpa only [pure_bind] using OracleComp.IsCostBounded.pure _ _
    | some d =>
      have hd := jucForward_query_le m C e nq d hf
      simpa only [bind_assoc, pure_bind] using
        hq1 (M := 2 * (2 * m + B₀ + 10)) (.inr d) _ (by omega)

private theorem protocolCap_multiSig_jucSigSim_of_cost (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) (jucRealNetPort m)).requestCost (Z κ z) (B (κ, z))) :
    Computational.ProtocolCap (jucPartyPort m) (jucBackPort m)
      (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ((fsig_multiSession_isPPT m).toProtocol.corruptRouter
      (WordPort.computable_partyIndex (jucIOPort m))).replyCapOn_of_cost C
    (absorbAdversary C (jucSigSim m) Z)
    ⟨fun p => B p * max 1 (2 * (2 * m + B p + 10)), by realize_ppt, fun κ z =>
      isCostBounded_absorbAdversary_of_inv (jucPartyPort m) (jucIdealNetPort m)
        (jucRealNetPort m) (jucSigSim m) C Z κ z (B (κ, z)) (2 * (2 * m + B (κ, z) + 10))
        (fun s => ∀ pk, s.vk = some pk → pk.length ≤ B (κ, z))
        (fun _ hs _ h => nomatch ((PMF.mem_support_pure_iff _ _).mp hs ▸ h))
        (fun q e hvk hq => ⟨jucSigSim_handle_cost m κ (B (κ, z)) C q e hvk hq, fun y hy pk hpk =>
          (jucSigSim_handle_vk m κ C q e y hy pk hpk).elim (hvk pk) fun hqEq => by
            subst hqEq
            exact ((Nat.le_add_right _ 2).trans (Nat.le_add_right _ 3)).trans
              (Nat.le_of_succ_le hq)⟩)
        (hZ κ z)⟩

private theorem protocolCap_multiSig_compSim_jucSigSim_of_cost (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hsends : ∃ c k : ℕ, ∀ (κ : ℕ) (C : Finset (Fin 2)) (q : Q) (s : (A κ C).State),
      OracleComp.IsCostBounded (WordInterface.net (jucRealNetPort m)).requestCost
        (((A κ C).handle q).run s) (c * (κ + (control.query q).length + 1) ^ k))
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ProtocolCap (jucPartyPort m) (jucBackPort m)
      (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z := by
  obtain ⟨c, k, hsends⟩ := hsends
  obtain ⟨B, hB, hZ⟩ := hCost
  have hAbsEq : absorbAdversary C (compSim (jucSigSim m) A) Z =
      absorbAdversary C (jucSigSim m) (absorbAdversary C A Z) := funext fun κ => funext fun z => by
    dsimp only [absorbAdversary, compSim, liftAdversary]
    rw [Machine.liftRight_comp, Machine.link_comp]
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (jucSigSim m) A) Z)
  rw [hAbsEq]
  refine protocolCap_multiSig_jucSigSim_of_cost m C (absorbAdversary C A Z)
    ⟨fun p => B p * max 1 (c * (p.1 + B p + 1) ^ k), by realize_ppt, fun κ z =>
      isCostBounded_absorbAdversary_of_inv (jucPartyPort m) (jucRealNetPort m) control A C Z
        κ z (B (κ, z)) (c * (κ + B (κ, z) + 1) ^ k) (fun _ => True)
        (fun _ _ => trivial)
        (fun q s _ hq => ⟨(hsends κ C q s).mono
          (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)), fun _ _ => trivial⟩)
        (hZ κ z)⟩

/-- Library construction (not the cited theorem, which is stated in another model):
`Profile.execCut`-hardened witness for `dummyAdversary` against `jucSigProtocol m` with simulator
`jucSigSim m`, carrying full ideal-side `Computational.ExecCap` into `jucSigExecCutTarget` (#10521,
#8377, #5293). -/
theorem jucSig_execCut_dummy_witness (m : ℕ) [NeZero m] :
    Computational.Witness (jucPartyPort m) (jucRealNetPort m)
      (jucSigExecCutSource m (jucRealNetPort m)) (jucSigExecCutTarget m (jucRealNetPort m))
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucSigSim m) where
  eligible := ⟨isPPT_jucSigSim m, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, adversaryCap_jucSigSim_of_cost m C Z hZ.2,
      protocolCap_multiSig_jucSigSim_of_cost m C Z hZ.2⟩
  close C Z _ := Computational.Close.of_eval_eq fun κ z => eval_exec_jucSig_eq m C Z κ z

/-- Library construction (not the cited theorem, which is stated in another model):
`Profile.execCut`-hardened witness for any `jucSigExecCutSource`-eligible adversary `A` with
composed simulator `compSim (jucSigSim m) A`, carrying both ideal-side `AdversaryCap` and
ideal-side `ProtocolCap` into `jucSigExecCutTarget` (#10521, #8377, #5293). -/
theorem jucSig_execCut_admissible_witness (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hA : (jucSigExecCutSource m control).Eligible control A) :
    Computational.Witness (jucPartyPort m) control
      (jucSigExecCutSource m control) (jucSigExecCutTarget m control)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol A
      (compSim (jucSigSim m) A) where
  eligible := ⟨isPPT_compSim_jucSigSim m hA.2, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, adversaryCap_compSim_jucSigSim_of_cost m control A hA.2 C Z hZ.2,
      protocolCap_multiSig_compSim_jucSigSim_of_cost m control A hA.2.sends C Z hZ.2⟩
  close C Z _ := jucSig_close m A C Z

/-- Library construction (not the cited theorem, which is stated in another model):
`Profile.execCut`-hardened computational UC emulation of `(fsig.multiSession (Fin m)).toProtocol`
by `jucSigProtocol m` from `jucSigExecCutSource m control` to `jucSigExecCutTarget m control`
(#10521, #8377, #5293). Unlike `jucSig_emulatesOn_admissible`, the target profile enforces full
ideal-side `Computational.ExecCap` (excluding self-echoing simulators against
`fsig.multiSession (Fin m)`) and supplies `Witness.isPPT_ideal_exec` (see
`isPPT_ideal_exec_jucSig_execCut`). -/
theorem jucSig_emulatesOn_execCut_admissible (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigExecCutSource m control) (jucSigExecCutTarget m control)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol :=
  fun A hA => ⟨_, jucSig_execCut_admissible_witness m control A hA⟩

/-- Under `jucSigExecCutSource`, the output law (`ProbComp.eval`) of the untruncated ideal
execution of `(fsig.multiSession (Fin m)).toProtocol` with `compSim (jucSigSim m) A` is realized
by one uniform closed strict-PPT machine in `(1^κ, z)` via `Witness.isPPT_ideal_exec` and
`fsig_multiSession_isPPT` (#10521, #8377, #5293). -/
theorem isPPT_ideal_exec_jucSig_execCut (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (jucSigExecCutSource m control).Eligible control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : (jucSigExecCutSource m control).Tests (jucPartyPort m) control A C Z) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigSim m) A) C Z κ z) :=
  (jucSig_execCut_admissible_witness m control A hA).isPPT_ideal_exec rfl
    (fun h => (Computational.Profile.tests_execCut_iff (jucPartyPort m) (jucBackPort m) control
      (fsig.multiSession (Fin m)).toProtocol _ C Z).mp h |>.2)
    (WordPort.computable_partyIndex (jucIOPort m))
    (fsig_multiSession_isPPT m).toProtocol hZ

/-- Under `jucSigExecCutSource`, the output law (`ProbComp.eval`) of the untruncated real
execution of `jucSigProtocol m` with `A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)` (#10521, #8377, #5293). -/
theorem isPPT_real_exec_jucSig_execCut (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (jucSigExecCutSource m control).Eligible control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : (jucSigExecCutSource m control).Tests (jucPartyPort m) control A C Z) :
    IsPPT encBool (fun κ z => exec (jucSigProtocol m) A C Z κ z) :=
  (isPPT_ideal_exec_jucSig_execCut m control hA C hZ).congr fun κ z =>
    (eval_exec_jucSig_compSim_eq m A C Z κ z).symm

end Cslib.Crypto.Protocols.UC
