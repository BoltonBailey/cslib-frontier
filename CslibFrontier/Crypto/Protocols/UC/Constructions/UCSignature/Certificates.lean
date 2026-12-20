/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time certificate of the signature simulator

For a signature scheme `S` over bit strings, the simulator `sigSim S` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean` generates a key pair, forwards
the inputs of corrupted parties to the functionality `fsig`, and answers the three scheduling
queries of the signature protocol by calls to the backdoor of `fsig`, signing and verifying with
its own keys. This module certifies that `sigSim S` is a strict polynomial-time machine at the
word ports of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Ports.lean`, in the
sense of `Cslib.Crypto.Protocols.UC.PPTCertificate`, and that so is its composition with every
strict polynomial-time adversary. It also fixes the profiles
(`Cslib.Crypto.Protocols.UC.Computational.Profile`) of the signature protocol and of `fsig`.

The certificate holds for every scheme, because a scheme carries the polynomial-time
certificates of its three algorithms as fields. The state of the simulator is its key pair,
which no activation changes, and each reply is the reply of `fsig`, read up to the reply bound
of the parameter, or `()`.

This is the word-interface and certificate layer consumed by the computational realization
(`sig_emulatesOn`, `sig_dummy_witness` between `sigSource` and `sigTarget`) in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean` and the EUF-CMA
converse (`eufCma_of_emulatesOn`) in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Converse.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigSimCertificate`: the strict polynomial-time certificate of
  `sigSim S`.
* `Cslib.Crypto.Protocols.UC.sigSource`, `Cslib.Crypto.Protocols.UC.sigTarget`: the profiles of
  the signature protocol (`Computational.Profile.execCut`) and of `fsig`
  (`Computational.Profile.all`).

## Main results

* `Cslib.Crypto.Protocols.UC.sigSim_isReplyBounded`: the replies of the simulator are polynomially
  bounded.
* `Cslib.Crypto.Protocols.UC.compSim_sigSim_isPPT`: the simulator composed with a strict
  polynomial-time adversary is a strict polynomial-time adversary for `fsig`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Sections 2.2 and 2.3: the
  signature functionality and its CMA equivalence.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model, the certificates and the profiles are constructions of this
  library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The simulator at the word level -/

/-- The state codec of `sigSim`: a key pair `(pk, sk)` as the framed public key followed by the
secret key. -/
private abbrev sigKeyCodec : WordCodec (List Bool × List Bool) :=
  WordCodec.ofDecoder (Decoder.bits.pair Decoder.bits)

private abbrev SigRealQ : Type := RoutedNetQ 2 SigInput SigNetQ
private abbrev SigRealR : Type := RoutedNetR SigOutput Unit
private abbrev SigIdealQ : Type := RoutedNetQ 2 SigInput SigBackQ
private abbrev SigIdealR : Type := RoutedNetR SigOutput SigBackR

/-- One call to the network port of `fsig`, lowered to words with the reply cut at `limit`
bits. -/
private abbrev simCall (limit : ℕ) (q : SigIdealQ) : FunctionOracleComp Unit SigIdealR :=
  ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort) limit (queryNet q)

/-- The reply of `sigSim` to an input of a corrupted party, from the reply of `fsig`. -/
private def simPartyReply : SigIdealR → SigRealR
  | .inl out => .inl out
  | .inr _ => .inl none

/-- The calls of a scheduling activation of `sigSim S` with the key pair `keys`, at the word
level, with replies cut at `limit` bits. -/
private def simTick (S : WordSignatureScheme) (limit : ℕ) (keys : List Bool × List Bool) :
    SigNetQ → FunctionOracleComp Unit Unit
  | .tickKeyGen => (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverKeyGen keys.1))
  | .tickSign => do
    let r ← simCall limit (Sum.inr SigBackQ.pollSign)
    (signRequest r).elim (pure ()) fun msg => do
      let sig ← ProbOracleComp.sample (S.sign keys.2 msg)
      (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverSign sig))
  | .tickVerify => do
    let r ← simCall limit (Sum.inr SigBackQ.pollVerify)
    (verifyRequest r).elim (pure ()) fun ⟨pk, msg, sig⟩ =>
      (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverVerify (S.verify pk msg sig)))

/-- The reply of an activation of `sigSim S` with the key pair `keys`, at the word level, with
replies cut at `limit` bits. -/
private def simWord (S : WordSignatureScheme) (limit : ℕ) (keys : List Bool × List Bool) :
    SigRealQ → FunctionOracleComp Unit SigRealR
  | .inl p => simPartyReply <$> simCall limit (Sum.inl p)
  | .inr t => (fun _ => Sum.inr ()) <$> simTick S limit keys t

/-- An activation of `sigSim S`, lowered to words, is its word-level reply with the key pair
unchanged. -/
private theorem lowerWith_sigSim_handle (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (q : SigRealQ) (keys : List Bool × List Bool) :
    ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort) limit
        (((sigSim S κ C).handle q).run keys) =
      (fun r => (r, keys)) <$> simWord S limit keys q := by
  obtain ⟨pk, sk⟩ := keys
  rcases q with p | (_ | _ | _) <;>
    simp only [sigSim, simWord, simTick, simCall, StateT.run, ProbOracleComp.lowerWith,
      WordInterface.net, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] <;>
    refine bind_congr fun r => ?_
  · rcases r with _ | _ <;> rfl
  · rcases r with o | (b | (_ | msg) | v | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map, uc_sig_simps,
        Option.elim_none, Option.elim_some, bind_pure_comp, map_pure, map_bind, Functor.map_map]
  · rcases r with o | (b | m | (_ | ⟨pk', msg, sig⟩) | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map, uc_sig_simps,
        Option.elim_none, Option.elim_some, bind_pure_comp, map_pure, Functor.map_map]

/-! ### Polynomial-time pieces -/

@[local fun_prop]
private theorem computable_simPartyReply :
    ComputableInPolyTime simPartyReply sigIdealNetPort.reply sigRealNetPort.reply := by
  unfold sigIdealNetPort sigRealNetPort WordPort.sum
  realize_ppt [simPartyReply]

/-- The word-level activation of `sigSim S`, with the reply and the key pair re-encoded, is strict
oracle polynomial time in the parameter, the request word and the state word. -/
private theorem isOraclePPTOn_simWord (S : WordSignatureScheme) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (fun r => (sigRealNetPort.reply r, sigKeyCodec.enc (sigKeyCodec.decode x.2.2))) <$>
          simWord S x.1.replyBound (sigKeyCodec.decode x.2.2)
            (sigRealNetPort.queryDecoder.decode x.2.1.2)) := by
  have := S.sign_ppt
  have := S.verify_polyTime
  have := computable_signRequest
  have := computable_verifyRequest
  have : Finite SigNetQ := Finite.of_equiv _ sigNetQEquiv.symm
  have htick : IsOraclePPTOn
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) sigTickPort.query)
      encUnit
      (fun z : (PPTParam 2 × (Unit × List Bool) × List Bool) × SigNetQ =>
        simTick S z.1.1.replyBound (sigKeyCodec.decode z.1.2.2) z.2) := by
    refine IsOraclePPTOn.finite_cases (tagEncoding := sigTickPort.query)
      (branch := fun t (z : (PPTParam 2 × (Unit × List Bool) × List Bool) × SigNetQ) =>
        simTick S z.1.1.replyBound (sigKeyCodec.decode z.1.2.2) t)
      (ComputableInPolyTime.snd _ sigTickPort.query) fun t => ?_
    cases t <;>
      realize_ppt [simTick, simCall, encHandlerCall, sigKeyCodec, sigIdealNetPort, sigBackPort,
        WordPort.sum, WordPort.ofDecoder]
  realize_ppt [simWord, simCall, encHandlerCall, sigKeyCodec, sigIdealNetPort, sigRealNetPort,
    WordPort.sum]

/-- A word activation of `sigSim S` under `sigKeyCodec` is its word-level reply, with the reply
and the unchanged key pair re-encoded. -/
private theorem wordHandle_sigSim (S : WordSignatureScheme) (p : PPTParam 2)
    (request : Unit × List Bool) (state : List Bool) :
    wordHandle (sigSim S) (WordInterface.net sigIdealNetPort) (WordInterface.net sigRealNetPort)
        (fun _ _ => sigKeyCodec) p request state =
      (fun r => (sigRealNetPort.reply r, sigKeyCodec.enc (sigKeyCodec.decode state))) <$>
        simWord S p.replyBound (sigKeyCodec.decode state)
          (sigRealNetPort.queryDecoder.decode request.2) :=
  (congrArg (Functor.map fun result : SigRealR × (List Bool × List Bool) =>
      (sigRealNetPort.reply result.1, sigKeyCodec.enc result.2))
    (lowerWith_sigSim_handle S p.secParam p.corrupted p.replyBound
      (sigRealNetPort.queryDecoder.decode request.2) (sigKeyCodec.decode state))).trans
    (Functor.map_map _ _ _)

/-- Every supported lowered activation of `sigSim S` leaves its key pair unchanged. -/
private theorem sigSim_lowerWith_snd_eq (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (limit : ℕ) (q : SigRealQ) (s : (sigSim S κ C).State)
    {y : SigRealR × (sigSim S κ C).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
      limit (((sigSim S κ C).handle q).run s))) :
    y.2 = s := by
  have hmem := lowerWith_sigSim_handle S κ C limit q s ▸ hy
  obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
  rfl

/-! ### The certificate -/

/-- Library construction (no cited definition): the strict polynomial-time certificate of the
simulator `sigSim S`, importing the network port of `fsig` behind static-corruption routing and
exporting that of `sigProtocol S`. The state is the key pair of the simulator, which no
activation changes, so the growth bound is `0`. The polynomial-time fields of `S` certify the
initial key generation, the signing call and the verification call. -/
def sigSimCertificate (S : WordSignatureScheme) :
    PPTCertificate (sigSim S) (WordInterface.net sigIdealNetPort)
      (WordInterface.net sigRealNetPort) where
  codec _ _ := sigKeyCodec
  init := IsPPTOn.map
    (S.isPPTOn_keyGen_comp (encIn := encPPTParam 2) (n := fun p => p.secParam) (by fun_prop))
    (ComputableInPolyTime.of_eq fun _ => rfl)
  handle := (isOraclePPTOn_simWord S).of_eq fun x => (wordHandle_sigSim S x.1 x.2.1 x.2.2).symm
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.bits.pair Decoder.bits)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve := fun p request s result hresult => by
    supp_cases hresult [wordHandle] with ⟨y, hy, rfl⟩
    have hy2 := sigSim_lowerWith_snd_eq S p.secParam p.corrupted p.replyBound _ _ hy
    exact le_of_eq (congrArg (fun k : List Bool × List Bool => (sigKeyCodec.enc k).length)
      (hy2.trans (sigKeyCodec.decode_enc s)))

/-- Library infrastructure (no cited result): every reply of `sigSim S` has length bounded by a
polynomial in the encoded parameter alone. The reply to an input of a corrupted party is the
reply of `fsig`, of which at most `p.replyBound` bits are read; the reply to a scheduling query
is `()`. -/
theorem sigSim_isReplyBounded (S : WordSignatureScheme) :
    Machine.IsReplyBounded (sigSim S) (WordInterface.net sigIdealNetPort)
      (WordInterface.net sigRealNetPort) := by
  obtain ⟨bound, hbound, hfit⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net sigIdealNetPort)
  refine ⟨fun p => bound p + 1, hbound.add (PolyBounded.const 1), fun p q s x hx => ?_⟩
  have hmem := lowerWith_sigSim_handle S p.secParam p.corrupted p.replyBound q s ▸ hx
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
  rcases q with i | t
  · supp_cases hr [simWord, simCall, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net] with
      ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
    have := hfit p (Sum.inl i) w
    dsimp only [WordInterface.net] at this ⊢
    rcases hr' : sigIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with o | b <;>
      simp only [hr', simPartyReply, uc_sig_simps] at this ⊢ <;> omega
  · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact Nat.le_add_left 1 _

/-- No activation of `sigSim S` changes its key pair, so the encoded state stays within capacity
`0` for `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`. -/
private theorem sigSim_boundedState (S : WordSignatureScheme) (p : PPTParam 2)
    (q : RoutedNetQ 2 SigInput SigNetQ) (s : (sigSim S p.secParam p.corrupted).State)
    (y : RoutedNetR SigOutput Unit × (sigSim S p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
      p.replyBound (((sigSim S p.secParam p.corrupted).handle q).run s))) :
    (((sigSimCertificate S).codec p.secParam p.corrupted).enc y.2).length ≤
      max 0 (((sigSimCertificate S).codec p.secParam p.corrupted).enc s).length := by
  rw [sigSim_lowerWith_snd_eq S p.secParam p.corrupted p.replyBound q s hy]
  exact le_max_right _ _

/-- Library infrastructure (no cited result): the simulator `sigSim S` composed with a strict
polynomial-time adversary for the signature protocol is a strict polynomial-time adversary for
`fsig`. -/
theorem compSim_sigSim_isPPT (S : WordSignatureScheme) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort control) :
    (compSim (sigSim S) A).IsPPT sigIdealNetPort control := by
  obtain ⟨a⟩ := hA
  exact a.isPPT_comp_of_replyBounded_boundedState (sigSimCertificate S)
    (sigSim_isReplyBounded S) (fun _ => 0) (PolyBounded.const 0) (sigSim_boundedState S)

/-! ### Endpoint profiles -/

/-- Library construction (no cited definition): the execution-capped profile
(`Computational.Profile.execCut`) of the signature protocol of `S` at the control port `ctl`.
Adversaries are encoded at `sigRealNetPort = WordPort.sum sigPartyPort sigTickPort`. A test is
admitted when the replies of the adversary to the environment are capped (`AdversaryCap`) and the
replies of the protocol to the absorbed environment are capped (`ProtocolCap`). -/
@[expose] def sigSource (S : WordSignatureScheme) {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R :=
  Computational.Profile.execCut sigPartyPort sigTickPort ctl (sigProtocol S)

/-- Library construction (no cited definition): the profile of the functionality `fsig`.
Adversaries are encoded at `sigIdealNetPort`, with no further condition on them or on tests. -/
@[expose] def sigTarget (Q R : Type) :
    Computational.Profile 2 SigInput SigOutput SigBackQ SigBackR Q R :=
  Computational.Profile.all sigIdealNetPort

end Cslib.Crypto.Protocols.UC
