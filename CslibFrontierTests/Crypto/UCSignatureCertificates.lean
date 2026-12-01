/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates

/-! # Tests for the word ports and the simulator certificate of the signature protocol -/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureCertificatesTests

/-! ### Sum presentations -/

/-- A verification input is the fifth summand, with its three fields in order. -/
example : sigInputEquiv (.verify [true] [] [false]) =
    .inr (.inr (.inr (.inr (.inl ([true], [], [false]))))) := rfl

/-- The third summand of the input presentation is a signing input. -/
example : sigInputEquiv.symm (.inr (.inr (.inl [true]))) = .sign [true] := rfl

/-- A verdict is the last summand of the output presentation. -/
example : sigOutputEquiv (.verified true) = .inr (.inr true) := rfl

/-- The second summand of the output presentation is a signature. -/
example : sigOutputEquiv.symm (.inr (.inl [false])) = .signature [false] := rfl

/-- The scheduling query for signing is the second summand. -/
example : sigNetQEquiv .tickSign = .inr (.inl ()) := rfl

/-- The last summand of the scheduling presentation is the query for verification. -/
example : sigNetQEquiv.symm (.inr (.inr ())) = .tickVerify := rfl

/-- The delivery of a verdict is the last summand of the backdoor queries. -/
example : sigBackQEquiv (.deliverVerify false) = .inr (.inr (.inr (.inr (.inr false)))) := rfl

/-- The second summand of the backdoor queries is the delivery of a key. -/
example : sigBackQEquiv.symm (.inr (.inl [true])) = .deliverKeyGen [true] := rfl

/-- A report of a waiting message keeps its optional payload. -/
example : sigBackREquiv (.signPending (some [true])) = .inr (.inl (some [true])) := rfl

/-- The last summand of the backdoor replies is the acknowledgement. -/
example : sigBackREquiv.symm (.inr (.inr (.inr ()))) = .ack := rfl

/-! ### Words -/

/-- The first constructor has the one-bit tag `false`. -/
example : sigIOPort.query .keyGen = [false] := rfl

/-- A signing input is its tag followed by the message, unframed as the last field. -/
example : sigIOPort.query (.sign [true, false]) = [true, true, false, true, false] := rfl

/-- The last constructor has a tag without the closing `false`. -/
example : sigIOPort.query .pollVerify = [true, true, true, true, true] := rfl

/-- In a verification input the key and the message are framed and the signature is not. -/
example : sigIOPort.query (.verify [true] [false] []) =
    [true, true, true, true, false, true, true, false, true, false, false] := rfl

/-- A key output and a verdict output. -/
example : sigIOPort.reply (.key [true]) = [false, true] ∧
    sigIOPort.reply (.verified true) = [true, true, true] := ⟨rfl, rfl⟩

/-- A scheduling query and its reply. -/
example : sigTickPort.query .tickVerify = [true, true] ∧ sigTickPort.reply () = [] := ⟨rfl, rfl⟩

/-- The delivery of a signature at the backdoor. -/
example : sigBackPort.query (.deliverSign [true]) = [true, true, true, false, true] := rfl

/-- The report of the signing slot, empty and with a message, and the acknowledgement. -/
example : sigBackPort.reply (.signPending none) = [true, false] ∧
    sigBackPort.reply (.signPending (some [true])) = [true, false, true, true] ∧
    sigBackPort.reply .ack = [true, true, true] := ⟨rfl, rfl, rfl⟩

/-- A party input carries the framed index of its party. -/
example : sigPartyPort.query (1, .pollKey) = [true, true, false, true, false] := rfl

/-- No output is the empty word; a signature costs three more bits than its length. -/
example : sigPartyPort.reply none = [] ∧
    sigPartyPort.reply (some (.signature [true])) = [true, true, false, true] := ⟨rfl, rfl⟩

/-- Behind routing, scheduling queries and backdoor queries carry the tag `true`. -/
example : sigRealNetPort.query (.inr .tickSign) = [true, true, false] ∧
    sigIdealNetPort.query (.inr (.deliverSign [true])) =
      [true, true, true, true, false, true] := ⟨rfl, rfl⟩

/-- The reply to a scheduling query, and an absent output of a corrupted party. -/
example : sigRealNetPort.reply (.inr ()) = [true] ∧ sigIdealNetPort.reply (.inl none) = [false] :=
  ⟨rfl, rfl⟩

/-! ### Decoding, also of malformed words -/

/-- A signing input is read back from its word. -/
example : sigIOPort.queryDecoder.decode [true, true, false, true, false] =
    .sign [true, false] := rfl

/-- A verification input is read back through the two frames. -/
example : sigIOPort.queryDecoder.decode (sigIOPort.query (.verify [true] [false] [])) =
    .verify [true] [false] [] := rfl

/-- The empty word decodes to the first constructor, and bits after a field-free constructor are
ignored. -/
example : sigIOPort.queryDecoder.decode [] = .keyGen ∧
    sigIOPort.queryDecoder.decode [true, true, true, true, true, false, true] = .pollVerify :=
  ⟨rfl, rfl⟩

/-- An output word that stops after its tag decodes to the default field. -/
example : sigIOPort.replyDecoder.decode [true, true] = .verified false ∧
    sigIOPort.replyDecoder.decode [] = .key [] := ⟨rfl, rfl⟩

/-- A scheduling word with trailing bits. -/
example : sigTickPort.queryDecoder.decode [true, false, true] = .tickSign := rfl

/-- Every word decodes to `()` through the shared total unit decoder. -/
example : sigTickPort.replyDecoder.decode [true, false] = () := rfl

/-- Backdoor queries: the empty word, and a delivery whose key is missing. -/
example : sigBackPort.queryDecoder.decode [] = .pollKeyGen ∧
    sigBackPort.queryDecoder.decode [true] = .deliverKeyGen [] := ⟨rfl, rfl⟩

/-- Backdoor replies: a waiting message, an empty verification slot, and an acknowledgement with
trailing bits. -/
example : sigBackPort.replyDecoder.decode [true, false, true, true] = .signPending (some [true]) ∧
    sigBackPort.replyDecoder.decode [true, true, false] = .verifyPending none ∧
    sigBackPort.replyDecoder.decode [true, true, true, false, true] = .ack := ⟨rfl, rfl, rfl⟩

/-- A party input is read back with its index, and a word without a framed index decodes to the
signer's first input. -/
example : sigPartyPort.queryDecoder.decode (sigPartyPort.query (1, .sign [true])) =
      (1, .sign [true]) ∧
    sigPartyPort.queryDecoder.decode [true] = (0, .keyGen) := ⟨rfl, rfl⟩

/-- Behind routing: the empty word, a scheduling query, and an acknowledgement of `fsig`. -/
example : sigRealNetPort.queryDecoder.decode [] = .inl (0, .keyGen) ∧
    sigRealNetPort.queryDecoder.decode [true, true, true, false] = .inr .tickVerify ∧
    sigIdealNetPort.replyDecoder.decode [true, true, true, true] = .inr .ack := ⟨rfl, rfl, rfl⟩

/-- Encoded reply lengths on concrete outputs: a signature of two bits in a word of five, and a
key of one bit in a word of three. -/
example : (sigPartyPort.reply (some (.signature [true, false]))).length = 5 ∧
    (sigPartyPort.reply (some (.key [true]))).length = 3 := ⟨rfl, rfl⟩

/-! ### Strict polynomial time and the profiles -/

/-- The simulator for the dummy adversary is a strict polynomial-time adversary for `fsig`. -/
example (S : WordSignatureScheme) :
    (compSim (sigSim S) (dummyAdversary 2 _ _)).IsPPT sigIdealNetPort sigRealNetPort :=
  compSim_sigSim_isPPT S (Adversary.isPPT_dummyAdversary 2 sigRealNetPort)

/-- The reply bound of the simulator gives it a reply cap against every environment. -/
example (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) :
    Computational.AdversaryCap sigPartyPort sigIdealNetPort sigRealNetPort (sigSim S) C Z :=
  Computational.ReplyCap.of_global Z C (sigSim_isReplyBounded S).liftRight

/-! ### A corrupted signer -/

/-- When tests are restricted to a corrupted signer, the certificate and the closeness statement
assemble into a designated-simulator statement between the protocol and `fsig`. -/
example (S : WordSignatureScheme) {Q R : Type} (ctl : WordPort Q R)
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (hA : A.IsPPT sigRealNetPort ctl) :
    Computational.Witness sigPartyPort ctl
      ({ network := sigRealNetPort, adversary := fun _ => True,
         tester := fun _ C _ => (0 : Fin 2) ∈ C } :
        Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R)
      (sigTarget Q R) (sigProtocol S) fsig.toProtocol A (compSim (sigSim S) A) where
  eligible := ⟨compSim_sigSim_isPPT S hA, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close _ Z h := Computational.Close.of_eval_eq (eval_exec_sigProtocol_of_mem S A h.2 Z)

end Cslib.Crypto.Protocols.UC.SignatureCertificatesTests
