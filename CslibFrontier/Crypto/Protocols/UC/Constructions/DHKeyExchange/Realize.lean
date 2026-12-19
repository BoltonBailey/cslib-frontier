/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Computational UC emulation for sampled-setup Diffie–Hellman key exchange

This module lifts the concrete reduction of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Reduction.lean` and the exact
corrupted-case simulation of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Corrupted.lean` to the profile-based
uniform strict-PPT emulation statement `Computational.EmulatesOn` (#8377 / #5293).

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and `PPT.lean`). No claim of
equivalence with ITM UC [Canetti2020] is made; multi-session, adaptive-corruption, and push-based
extensions are tracked in #8377.

## Auxiliary-input sampling

`advantage_dh_le` fixes a single `aux : List Bool`, whereas `Computational.EmulatesOn` quantifies
over every uniform strict-PPT auxiliary-input sampler `draw : ℕ → ProbComp (List Bool)`.
Pointwise negligibility at each fixed `aux` does not yield uniform negligibility over `draw`. We
therefore define `dhSampledDistinguisher F A Z draw`, which draws `aux ← draw κ` and invokes
`dhDistinguisher F A Z aux` inside a single uniform strict-PPT `DDHDistinguisher`. The advantage
bound `advantage_dh_sampled_le` folds `draw` into the environment (`absorbSampler`) and invokes
`advantage_dh_le` directly without repeating the four-hop hybrid proof.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhSampledDistinguisher`: uniform DDH distinguisher sampling
  `aux ← draw κ` before running `dhDistinguisher F A Z aux`.
* `Cslib.Crypto.Protocols.UC.dhSource`, `Cslib.Crypto.Protocols.UC.dhTarget`: real and ideal
  `Computational.Profile`s (`dhSource` requires `DhAdversaryAdmissible` on adversaries and
  `Computational.AdversaryCap` on testers; `dhTarget` imposes no extra profile predicates).

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_dhSampledDistinguisher`: `dhSampledDistinguisher` is uniform
  strict PPT whenever `A`, `Z`, and `draw` are strict PPT and `A` satisfies `AdversaryCap` at
  `C = ∅`.
* `Cslib.Crypto.Protocols.UC.advantage_dh_sampled_le`: sampled all-honest distinguishing advantage
  bounded by the DDH advantage of `dhSampledDistinguisher F A Z draw` plus `4 / 2 ^ κ`.
* `Cslib.Crypto.Protocols.UC.dhSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.dhSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted unconditionally by `dhSource`.
* `Cslib.Crypto.Protocols.UC.dhWitness_of_ddh`, `Cslib.Crypto.Protocols.UC.dhDummyWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dh_emulatesOn_admissible_of_ddh`: computational UC realization of
  `(fkeGroup F gen).toProtocol` by `dhReal F gen` under
  `F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` (unconditional against `dummyAdversary`,
  and over `DhAdversaryAdmissible` adversaries for arbitrary `control`; general adversaries tracked
  in #5293).

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Uniform sampled auxiliary-input DDH distinguisher -/

/-- Uniform DDH distinguisher wrapping `dhDistinguisher`: draws `aux ← draw κ` once and executes
`dhDistinguisher F A Z aux` on the DDH challenge `(d, u, v, w)` (static-corruption pull-based UC
model, #8377 / #5293). -/
def dhSampledDistinguisher (F : DecodablePrimeOrderGroupFamily) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun κ d u v w => do
    let aux ← draw κ
    dhDistinguisher F A Z aux κ d u v w

/-! ### Private word interface and PPT certificate for `dhTupleChallenge` -/

private enc_structure encDhTuple (F : DecodablePrimeOrderGroupFamily) : DhTuple F where
  desc : F.encDesc, share0 : encBits, share1 : encBits, key : encBits

private def dhTupleDecoder (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Decoder (encDhTuple F) :=
  (Decoder.pair descDecoder
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))).map
    (fun (desc, share0, share1, key) => { desc, share0, share1, key })
    (fun t => (t.desc, t.share0, t.share1, t.key))
    (fun _ => rfl) (fun _ => rfl)

private abbrev dhTuplePort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort Unit (DhTuple F) := WordPort.ofDecoder Decoder.unit (dhTupleDecoder F descDecoder)

private def dhTupleWire (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordInterface (netSpec Unit (DhTuple F)) :=
  WordInterface.net (dhTuplePort F descDecoder)

/-- Bit-for-bit right-nested encoding and total decoder for `DhFlags`: `started0`, `started1`,
`released0`, then `released1` (four `encBool` bits). -/
private dec_structure encDhFlags dhFlagsDecoder : DhFlags where
  started0 : Decoder.bool, started1 : Decoder.bool,
  released0 : Decoder.bool, released1 : Decoder.bool

/-- Private input bundle for one `dhTupleChallenge` handler step: PPT parameters, channel,
request word, and encoded flag state. -/
private structure DhCall where
  /-- Uniform strict-PPT execution parameters (`encPPTParam 2`). -/
  param : PPTParam 2
  /-- Protocol wire channel (`Unit ⊕ Unit`, `encFinite (Unit ⊕ Unit)`). -/
  channel : Unit ⊕ Unit
  /-- Incoming request word (`encBits`). -/
  req : List Bool
  /-- Current encoded flag state word (`encBits`). -/
  state : List Bool

noncomputable section

/-- Purely private flat right-nested encoding of `DhCall`: framed `encPPTParam 2` `param`, framed
`encFinite (Unit ⊕ Unit)` `channel`, framed `encBits` `req`, then `encBits` `state`. -/
private enc_structure encDhCall : DhCall where
  param : (encPPTParam 2),
  channel : (encFinite (Unit ⊕ Unit)),
  req : encBits,
  state : encBits

end

attribute [local fun_prop] encDhCall_param_polyTime encDhCall_channel_polyTime
  encDhCall_req_polyTime encDhCall_state_polyTime encDhCall_mk_polyTime

private instance instFiniteDhFlags : Finite DhFlags :=
  Finite.of_injective
    (fun f : DhFlags => (f.started0, f.started1, f.released0, f.released1))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem length_encDhFlags (f : DhFlags) : (encDhFlags f).length = 10 := by
  simp only [encDhFlags_apply, encDhFlagsFields, length_encProd, encBool_apply,
    List.length_singleton]

private theorem computable_dhTupleShare (F : DecodablePrimeOrderGroupFamily) (i : Fin 2) :
    ComputableInPolyTime (fun t : DhTuple F => t.share i) (encDhTuple F) encBits := by
  fin_cases i
  · exact encDhTuple_share0_polyTime F .id'
  · exact encDhTuple_share1_polyTime F .id'

private theorem dhTupleChallenge_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    Machine.IsPPTFamily (dhTupleChallenge F) (dhTupleWire F descDecoder)
      (WordInterface.protocol (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)) := by
  let party := keGroupPartyPort F descDecoder
  let raw := dhRawNetPort F descDecoder
  let iE := WordInterface.protocol party raw
  let lower {R : Type} (reply : R → List Bool)
      (prog : ProbOracleComp (netSpec Unit (DhTuple F)) (R × DhFlags)) (bound : ℕ) :=
    (fun r => (reply r.1, encDhFlags r.2)) <$>
      ProbOracleComp.lowerWith (dhTupleWire F descDecoder) bound prog
  have mapTuple {R : Type} {reply : R → List Bool} {encR : R ↪ List Bool}
      (hreply : ∀ r, reply r = encR r) (result : DhTuple F → R × DhFlags)
      (h : ComputableInPolyTime result (encDhTuple F) (encProd encR encDhFlags)) :
      IsOraclePPTOn encUnary (encProd encBits encBits)
        (lower reply (queryNet (NetR := DhTuple F) () >>= fun t => pure (result t))) := by
    have hget := (dhTuplePort F descDecoder).isOraclePPTOn_netCall (.const ())
      (ComputableInPolyTime.id' (encIn := encUnary))
    refine (hget.map (h.of_enc_eq (encD := encProd encBits encBits)
      (g := fun t => (reply (result t).1, encDhFlags (result t).2))
      fun t => by simp [encProd_apply, hreply])).of_eq fun bound => ?_
    simp only [lower, dhTupleWire, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure]
    rfl
  let onParty (q : Fin 2 × KeGroupInput) (fl : DhFlags) :=
    lower party.reply ((dhTupleChallenge F 0 ∅).handle (.inl q) fl)
  have hparty (q : Fin 2 × KeGroupInput) (fl : DhFlags) :
      IsOraclePPTOn encUnary (encProd encBits encBits) (onParty q fl) := by
    rcases q with ⟨i, inp⟩
    cases inp with
    | params =>
      exact mapTuple (encR := encSilentOption (encSum F.encDesc encBits)) (fun _ => by simp [party])
        _ (by realize_ppt)
    | key =>
      refine mapTuple (encR := encSilentOption (encSum F.encDesc encBits))
        (fun _ => by simp [party]) _ ?_
      by_cases hr : (fl.setStarted i).released (1 - i) <;>
        simp only [hr, ↓reduceIte, Bool.false_eq_true] <;> realize_ppt
  let : Finite KeGroupInput :=
    Finite.of_injective (fun k : KeGroupInput => match k with | .params => false | .key => true)
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
  let : Finite DuplexBackdoor :=
    Finite.of_injective (fun b : DuplexBackdoor => match b with
      | .leak i => (Sum.inl i : Fin 2 ⊕ Fin 2) | .release i => .inr i)
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
  have hpartyCall (fl : DhFlags) : IsOraclePPTOn (encProd encUnary party.query)
      (encProd encBits encBits) (fun p => onParty p.2 fl p.1) :=
    IsOraclePPTOn.finite_cases (branch := fun (q : Fin 2 × KeGroupInput) (p : ℕ × _) =>
      onParty q fl p.1) (by realize_ppt) fun q =>
      (hparty q fl).preprocess (by realize_ppt)
  let onRaw (q : DhNetQ) (fl : DhFlags) :=
    lower raw.reply ((dhTupleChallenge F 0 ∅).handle (.inr q) fl)
  have hrawCall (fl : DhFlags) : IsOraclePPTOn (encProd encUnary raw.query)
      (encProd encBits encBits) (fun p => onRaw p.2 fl p.1) := by
    have hparams : IsOraclePPTOn encUnary (encProd encBits encBits) (onRaw (.inl ()) fl) :=
      mapTuple (encR := encSum (encSilentOption F.encDesc) duplexNetPort.reply)
        (fun _ => by simp [raw]) _ (by realize_ppt)
    have hbd : IsOraclePPTOn (encProd encUnary duplexBackdoorPort.query) (encProd encBits encBits)
        (fun p => onRaw (.inr (.inr p.2)) fl p.1) :=
      IsOraclePPTOn.finite_cases (tagEncoding := duplexBackdoorPort.query) (tag := Prod.snd)
        (branch := fun q p => onRaw (.inr (.inr q)) fl p.1) (by realize_ppt) fun b => by
        cases b with
        | leak i =>
          refine (mapTuple (encR := encSum (encSilentOption F.encDesc)
            (encSum duplexPartyPort.reply (encSilentOption encBits)))
            (fun r => by
              rcases r with _ | (_ | _) <;> simp [raw, WordPort.sum, duplexBackdoorPort_reply])
            _ ?_).preprocess (by realize_ppt)
          have _ := computable_dhTupleShare F i
          by_cases hs : fl.started i <;>
            simp only [hs, ↓reduceIte, Bool.false_eq_true] <;> realize_ppt
        | release i =>
          simp only [onRaw, lower, dhTupleChallenge, ProbOracleComp.lowerWith_pure, map_pure]
          realize_ppt
    rw [show raw.query = encSum encUnit (encSum duplexPartyPort.query duplexBackdoorPort.query) from
      DFunLike.ext _ _ (dhRawNetPort_query F descDecoder)]
    refine (by realize_ppt : IsOraclePPTOn (encProd encUnary
        (encSum encUnit (encSum duplexPartyPort.query duplexBackdoorPort.query)))
        (encProd encBits encBits) fun p => p.2.elim (fun _ => onRaw (.inl ()) fl p.1)
          (fun q => q.elim (fun _ => pure (raw.reply (.inr (.inl none)), encDhFlags fl))
            (fun b => onRaw (.inr (.inr b)) fl p.1))).of_eq fun ⟨_, q⟩ => by
      rcases q with ⟨⟩ | _ | _ <;>
        simp [onRaw, lower, dhTupleChallenge, ProbOracleComp.lowerWith_pure]
  let branches : iE.Channel × DhFlags → DhCall → FunctionOracleComp Unit _
    | (.inl (), fl), x => onParty (party.queryDecoder.decode x.req) fl x.param.replyBound
    | (.inr (), fl), x => onRaw (raw.queryDecoder.decode x.req) fl x.param.replyBound
  have hhandle : IsOraclePPTOn encDhCall (encProd encBits encBits)
      (fun x => branches (x.channel, dhFlagsDecoder.decode x.state) x) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encProd (encFinite iE.Channel) encDhFlags)
      (tag := fun x : DhCall => (x.channel, dhFlagsDecoder.decode x.state))
      (branch := branches) (by realize_ppt) fun ⟨ch, fl⟩ => by
      rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · dsimp only [branches]
        have _ := hpartyCall fl
        realize_ppt
      · dsimp only [branches]
        have _ := hrawCall fl
        realize_ppt
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder dhFlagsDecoder
    init := by realize_ppt [dhTupleChallenge]
    handle := (hhandle.preprocess
      (input := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (prepare := fun ⟨p, ⟨ch, req⟩, sw⟩ => (⟨p, ch, req, sw⟩ : DhCall))
      (by realize_ppt [encHandlerCall])).of_eq fun ⟨p, ⟨ch, req⟩, sw⟩ => by
        rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
    normalize := WordCodec.computable_normalize_ofDecoder dhFlagsDecoder
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ s result hres => by
      obtain ⟨y, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact ((length_encDhFlags y.2).trans (length_encDhFlags s).symm).le }⟩

private theorem mem_support_dhTuple_bind {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {α : Type} (replyBound : ℕ)
    (k : DhTuple F → ProbOracleComp (netSpec Unit (DhTuple F)) α) {y : α}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (dhTupleWire F descDecoder) replyBound
        (queryNet (NetR := DhTuple F) () >>= k))) :
    ∃ w : List Bool,
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (dhTupleWire F descDecoder) replyBound
          (k ((dhTupleDecoder F descDecoder).decode (List.take replyBound w)))) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, dhTupleWire, WordInterface.net] at hy
  obtain ⟨_, ht, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain ⟨_, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
  obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
  exact ⟨w, hy'⟩

private theorem dhTupleChallenge_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    Machine.IsReplyBounded (dhTupleChallenge F) (dhTupleWire F descDecoder)
      (WordInterface.protocol (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)) := by
  obtain ⟨c, k, hc⟩ := (dhTupleDecoder F descDecoder).computableInPolyTime
    |>.polyBounded_length.exists_le
  refine ⟨fun p => c * (p.replyBound + 1) ^ k + 5, by growth_poly, fun p q s x hx => ?_⟩
  have htuple {α : Type} {kfun : DhTuple F → ProbOracleComp (netSpec Unit (DhTuple F)) α} {z : α}
      (hz : z ∈ OracleComp.support (ProbOracleComp.lowerWith (dhTupleWire F descDecoder)
        p.replyBound (queryNet (NetR := DhTuple F) () >>= kfun))) :
      ∃ t : DhTuple F, (encDhTuple F t).length ≤ c * (p.replyBound + 1) ^ k ∧
        z ∈ OracleComp.support
          (ProbOracleComp.lowerWith (dhTupleWire F descDecoder) p.replyBound (kfun t)) := by
    obtain ⟨w, hz'⟩ := mem_support_dhTuple_bind (descDecoder := descDecoder) p.replyBound _ hz
    exact ⟨_, (hc (List.take p.replyBound w)).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) k)), hz'⟩
  rcases q with ⟨i, inp⟩ | ⟨⟨⟩ | _ | i | i⟩
  · obtain ⟨t, hdl, hx'⟩ := htuple hx
    cases inp with
    | params =>
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      have hf := encDhTuple_desc_length_le F t
      change ((keGroupPartyPort F descDecoder).reply (some (.inl t.desc))).length ≤ _
      enc_len [keGroupPartyPort_reply]
    | key =>
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      have hf := encDhTuple_key_length_le F t
      change ((keGroupPartyPort F descDecoder).reply _).length ≤ _
      split_ifs <;> enc_len [keGroupPartyPort_reply] at hf ⊢
  · obtain ⟨t, hdl, hx'⟩ := htuple hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have hf := encDhTuple_desc_length_le F t
    change ((dhRawNetPort F descDecoder).reply (.inl (some t.desc))).length ≤ _
    enc_len [dhRawNetPort_reply]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
      encSilentOption]
  · obtain ⟨t, hdl, hx'⟩ := htuple hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have hf : (t.share i).length ≤ (encDhTuple F t).length := by
      match i with
      | 0 => simpa only [DhTuple.share, ↓reduceIte, encBits_apply] using
          encDhTuple_share0_length_le F t
      | 1 => simpa only [DhTuple.share, one_ne_zero, ↓reduceIte, encBits_apply] using
          encDhTuple_share1_length_le F t
    change ((dhRawNetPort F descDecoder).reply _).length ≤ _
    split_ifs <;> enc_len [dhRawNetPort_reply, WordPort.sum, duplexBackdoorPort_reply]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
      encSilentOption]

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

/-- **`dhSampledDistinguisher` is uniform strict PPT**: given strict-PPT `A`, `Z`, and
auxiliary-input sampler `draw`, together with a reachable reply cap `AdversaryCap` for `A` at
`C = ∅`, `dhSampledDistinguisher F A Z draw` satisfies `DDHDistinguisher.IsPPT` over
`F.toPrimeOrderGroupFamily.encDDHInput` (no extra challenge-service cap is required because
`dhTupleChallenge` is unconditionally `Machine.IsReplyBounded`). -/
theorem isPPT_dhSampledDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) control A ∅ Z)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (dhSampledDistinguisher F A Z draw).IsPPT := by
  let ctx κ aux := (routeCorrupt ∅ (dhTupleChallenge F κ ∅)).link (absorbAdversary ∅ A Z κ aux)
  have hAZ : (absorbAdversary ∅ A Z).IsPPT (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) :=
    hZ.absorbAdversary_of_reachable hA ∅ hcapA
  have hctx : IsOraclePPTOn (Operation := Unit) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith (WordInterface.net (dhTuplePort F descDecoder)) e.replyBound
        (ctx e.secParam e.aux) :=
    hAZ.isOraclePPTOn_lowerWith_link
      ((dhTupleChallenge_isPPT F descDecoder).routeCorrupt
        (WordPort.computable_partyIndex (keGroupInputPort F descDecoder)))
      (dhTupleChallenge_isReplyBounded F descDecoder).routeCorrupt ∅
  let ddhEnc := F.toPrimeOrderGroupFamily.encDDHInput
  let tupleOf (x : F.toPrimeOrderGroupFamily.DDHInput) : DhTuple F :=
    { desc := x.groupParameters, share0 := F.encode x.groupParameters x.leftPublic
      share1 := F.encode x.groupParameters x.rightPublic
      key := F.encode x.groupParameters x.candidateShared }
  have _ : IsPPTOn (encProd ddhEnc encBits) encBool
      (fun a : F.toPrimeOrderGroupFamily.DDHInput × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin fun _ => pure (tupleOf a.1))
          (ctx a.1.secParam a.2)) :=
    ((dhTuplePort F descDecoder).isPPTOn_run_constReply (K := ctx) hctx
      (by realize_ppt [ddhEnc]) (by realize_ppt) (by realize_ppt [tupleOf, ddhEnc])).congr
      fun _ => rfl
  realize_ppt [dhSampledDistinguisher, dhDistinguisher,
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith]

/-! ### Lifting the concrete DDH advantage bound over a sampled auxiliary input -/

private def absorbSampler {n : ℕ} {In Out AdvQ AdvR : Type}
    (draw : Computational.Sampler) (Z : Environment n In Out AdvQ AdvR) :
    Environment n In Out AdvQ AdvR :=
  fun κ _ => do
    let aux ← ProbOracleComp.sample (draw κ)
    Z κ aux

private theorem eval_exec_absorbSampler {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    (exec π A C (absorbSampler draw Z) κ []).eval =
      Computational.sampled (exec π A C Z) draw κ :=
  Machine.eval_run_sample_bind _ _ _

private theorem eval_dhDistinguisher_absorbSampler (F : DecodablePrimeOrderGroupFamily)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    (dhDistinguisher F A (absorbSampler draw Z) [] κ d u v w).eval =
      (dhSampledDistinguisher F A Z draw κ d u v w).eval := by
  let t : DhTuple F :=
    { desc := d, share0 := F.encode d u, share1 := F.encode d v, key := F.encode d w }
  let M := routeCorrupt ∅ (dhTupleChallenge F κ ∅)
  let LA := liftAdversary (n := 2) (In := KeGroupInput) (Out := F.Desc ⊕ List Bool) (A κ ∅)
  change (ProbOracleComp.run (M.link (LA.link (ProbOracleComp.sample (draw κ) >>= Z κ)))
      (fun _ => pure t)).eval =
    (draw κ >>= fun aux => ProbOracleComp.run (M.link (LA.link (Z κ aux))) (fun _ => pure t)).eval
  simp only [Machine.link, Machine.runFrom_sample_bind, map_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  have hswap : ∀ s0,
      (LA.init.eval.bind fun sA => (draw κ).eval.bind fun aux =>
        (ProbOracleComp.run (Prod.fst <$> M.runFrom (Prod.fst <$> LA.runFrom (Z κ aux) sA) s0)
          (fun _ => pure t)).eval) =
      (draw κ).eval.bind fun aux => LA.init.eval.bind fun sA =>
        (ProbOracleComp.run (Prod.fst <$> M.runFrom (Prod.fst <$> LA.runFrom (Z κ aux) sA) s0)
          (fun _ => pure t)).eval :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [hswap]
  exact PMF.bind_comm _ _ _

/-- **Sampled all-honest DDH reduction lemma.** Lifting `advantage_dh_le` over an arbitrary
auxiliary-input sampler `draw` bounds the sampled distinguishing advantage between `dhReal F gen`
with `A` and `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A` at `C = ∅` by the DDH
advantage of the single uniform distinguisher `dhSampledDistinguisher F A Z draw` plus
`4 / 2 ^ κ`. -/
theorem advantage_dh_sampled_le (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (dhReal F gen) A ∅ Z) draw κ)
        (Computational.sampled (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z)
          draw κ) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ) +
        4 / 2 ^ κ := by
  have hrealGame :
      F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhDistinguisher F A (absorbSampler draw Z) []) κ =
        F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ := by
    simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment,
      eval_dhDistinguisher_absorbSampler]
  have hrandGame :
      F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhDistinguisher F A (absorbSampler draw Z) []) κ =
        F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment,
      eval_dhDistinguisher_absorbSampler]
  rw [← eval_exec_absorbSampler, ← eval_exec_absorbSampler, ← hrealGame, ← hrandGame]
  exact advantage_dh_le F gen A (absorbSampler draw Z) κ []

/-! ### Source and target profiles and headline `EmulatesOn` theorems -/

/-- Real-world computational UC profile for `dhReal F gen` with control port `control`
(#8377 / #5293). Uses `dhRealNetPort F descDecoder`, admits adversaries satisfying
`DhAdversaryAdmissible`, and admits testers satisfying `Computational.AdversaryCap`. Neither
premise mentions `dhSim` or `compSim`.

**Excluded adversaries:** because `DhAdversaryAdmissible` requires both reply-bound-independent
additive state growth (`steady`) and a uniform `sendCap κ req` on unlowered `handle` across all
states and untruncated oracle replies (`sends`), `dhSource` excludes stateful adversaries that
store `d` or leaked peer shares across activations, as well as stateless active corrupted-party
adversaries that read `d` and send `shareWord F d b` (when group-element encodings grow with `d`)
or replay a leaked share `m`. Against `dummyAdversary`, `dhSource_eligible_dummy` and
`dhSource_tests_dummy` admit every strict-PPT environment `Z` and sampler `draw` unconditionally
(including active environments that observe `d` and inject corrupted shares); removing the
admissibility restriction for general adversaries is tracked in #5293. -/
@[expose] def dhSource (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR where
  network := dhRealNetPort F descDecoder
  adversary := DhAdversaryAdmissible F descDecoder control
  tester A C Z :=
    Computational.AdversaryCap (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) control A C Z

/-- Ideal-world computational UC profile for `(fkeGroup F gen).toProtocol` with control port types
`AdvQ`, `AdvR` (#8377 / #5293). Uses `dhIdealNetPort F descDecoder` and imposes no extra profile
predicates beyond strict PPT. -/
@[expose] def dhTarget (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (AdvQ AdvR : Type) :
    Computational.Profile 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      AdvQ AdvR :=
  Computational.Profile.all (dhIdealNetPort F descDecoder)

/-- The dummy adversary is unconditionally eligible under `dhSource`. -/
theorem dhSource_eligible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    (dhSource F descDecoder (dhRealNetPort F descDecoder)).Eligible
      (dhRealNetPort F descDecoder) (dummyAdversary 2 DhRealQ (DhRealR F)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (dhRealNetPort F descDecoder),
    dhAdversaryAdmissible_dummy F descDecoder⟩

/-- Every environment `Z` and corruption set `C` satisfy `Computational.AdversaryCap` against the
dummy adversary unconditionally. -/
private theorem dhSource_adversaryCap_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (C : Finset (Fin 2))
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) :
    Computational.AdversaryCap (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhRealNetPort F descDecoder) (dummyAdversary 2 DhRealQ (DhRealR F)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder))

/-- Every strict-PPT environment is unconditionally admitted by `dhSource` when paired with the
dummy adversary. -/
theorem dhSource_tests_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)}
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)) :
    (dhSource F descDecoder (dhRealNetPort F descDecoder)).Tests
      (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dummyAdversary 2 DhRealQ (DhRealR F)) C Z :=
  ⟨hZ, dhSource_adversaryCap_dummy F descDecoder C Z⟩

private theorem negligible_four_div_two_pow : Negligible (fun κ : ℕ => (4 / 2 ^ κ : ℝ≥0)) :=
  negligible_const_div_two_pow 4

/-- Designated computational UC witness showing `compSim (dhSim F) A` simulates any
`dhSource`-eligible adversary `A` over any control port `control` under
`F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` (static-corruption, pull-based, uniform
strict-PPT word model, #8377 / #5293; not ITM UC [Canetti2020]).

`hA` requires `DhAdversaryAdmissible`, which excludes stateful adversaries storing `d` or leaked
peer shares across activations (`steady`) and even stateless active corrupted-party adversaries
that read `d` and send `shareWord F d b` (when group-element encodings grow with `d`) or replay a
leaked share `m` (`sends`). For `dummyAdversary`, `dhDummyWitness_of_ddh` + `dhSource_tests_dummy`
cover every strict-PPT environment `Z` and strict-PPT sampler `draw` unconditionally (including
active environments that observe `d` and inject corrupted shares); general adversaries are tracked
in #5293. -/
theorem dhWitness_of_ddh (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (hA : (dhSource F descDecoder control).Eligible control A) :
    Computational.Witness (keGroupPartyPort F descDecoder) control
      (dhSource F descDecoder control) (dhTarget F descDecoder AdvQ AdvR)
      (dhReal F gen) (fkeGroup F gen).toProtocol A (compSim (dhSim F) A) := by
  refine ⟨⟨isPPT_compSim_dhSim F descDecoder hA.2, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ => ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hC
  · intro draw hdraw
    have hD : (dhSampledDistinguisher F A Z draw).IsPPT :=
      isPPT_dhSampledDistinguisher F descDecoder hA.1 hZ.1 hZ.2 hdraw
    exact negligible_of_le ((hddh _ hD).add negligible_four_div_two_pow)
      (advantage_dh_sampled_le F gen A Z draw)
  · exact Computational.Close.of_eval_eq fun κ aux =>
      eval_exec_dh_eq_of_nonempty F gen A hC Z κ aux

/-- Named dummy-adversary computational UC witness pairing `dummyAdversary 2 DhRealQ (DhRealR F)`
directly with `dhSim F` (without an outer forwarding wrapper) under DDH (#8377 / #5293). Combined
with `dhSource_tests_dummy`, this covers every strict-PPT environment `Z` and strict-PPT sampler
`draw` unconditionally, including active environments that observe `d` and inject corrupted
shares. -/
theorem dhDummyWitness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhSource F descDecoder (dhRealNetPort F descDecoder))
      (dhTarget F descDecoder DhRealQ (DhRealR F))
      (dhReal F gen) (fkeGroup F gen).toProtocol
      (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) := by
  have hw := dhWitness_of_ddh F descDecoder gen (dhRealNetPort F descDecoder) hddh
    (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSource_eligible_dummy F descDecoder)
  refine ⟨⟨isPPT_dhSim F descDecoder, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ draw hdraw => ?_⟩
  refine (hw.close C Z hZ draw hdraw).congr fun κ => ?_
  have heq :
      Computational.sampled
          (exec (fkeGroup F gen).toProtocol
            (compSim (dhSim F) (dummyAdversary 2 DhRealQ (DhRealR F))) C Z) draw κ =
        Computational.sampled (exec (fkeGroup F gen).toProtocol (dhSim F) C Z) draw κ := by
    unfold Computational.sampled
    congr 1; funext aux
    rw [exec_compSim, absorbAdversary_dummy]
  rw [heq]

/-- **Computational UC emulation over admissible adversaries for arbitrary control port
`control`.** Under `F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)`, `dhReal F gen` realizes
`(fkeGroup F gen).toProtocol` on
`dhSource F descDecoder control → dhTarget F descDecoder AdvQ AdvR` in the static-corruption,
pull-based, profile-restricted uniform strict-PPT word model (#8377 / #5293; no equivalence with
ITM UC [Canetti2020] is claimed).

Corrupted sets (`C.Nonempty`) hold with exact zero distinguishing advantage via
`eval_exec_dh_eq_of_nonempty`, lifted over any strict-PPT auxiliary-input sampler `draw`; the
all-honest case (`C = ∅`) follows from `advantage_dh_sampled_le`, `isPPT_dhSampledDistinguisher`,
and negligibility of `4 / 2 ^ κ`.

**Excluded adversaries:** `dhSource` restricts adversaries via `DhAdversaryAdmissible`, whose
`steady` clause excludes stateful adversaries storing `d` or leaked peer shares across activations
and whose `sends` clause (quantified over all states `s` and all untruncated oracle replies of the
unlowered handler) excludes even stateless active corrupted-party adversaries that read `d` and
send `shareWord F d b` (when group-element encodings grow with `d`) or replay a leaked share `m`.
For `dummyAdversary`, `dhDummyWitness_of_ddh` + `dhSource_tests_dummy` already cover every
strict-PPT environment `Z` and strict-PPT sampler `draw` unconditionally (including active
environments that observe `d` and inject corrupted shares). Removing the admissibility restriction
for general adversaries is tracked in #5293. -/
theorem dh_emulatesOn_admissible_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) control
      (dhSource F descDecoder control) (dhTarget F descDecoder AdvQ AdvR)
      (dhReal F gen) (fkeGroup F gen).toProtocol :=
  fun A hA => ⟨compSim (dhSim F) A, dhWitness_of_ddh F descDecoder gen control hddh A hA⟩

end Cslib.Crypto.Protocols.UC
