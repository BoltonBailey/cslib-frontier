/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational UC emulation for the dual-mode DDH commitment in the CRS-hybrid model

This module certifies the DDH distinguisher `fixedCRSRun` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Security.lean` as uniform strict PPT
and proves the profile-based emulation statement `Computational.EmulatesOn` for `crsCommitProtocol`
against `fcom` (#8377, #5293; original to this library). For every strict-PPT adversary, the
simulator `crsCommitSim` composed with it is strict PPT
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Certificates.lean`), and the real
and ideal executions are computationally close for every corruption set: the concrete advantage
bound `advantage_crsCommit_dummy_le` is negligible by DDH, applied both to the certified
distinguisher `fixedCRSRun` (honest committer) and via
`PrimeOrderGroupFamily.DDH.negligible_expected_inv_order` (corrupt committer).

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No claim of equivalence with ITM UC [Canetti2020] is
made. The protocol is the two-party, single-session commitment in the `fcrs`-hybrid model, with an
authenticated channel from the committer to the receiver and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). The emulation theorems (original to this library) assume that
the group descriptions `d κ` are computable in polynomial time from the unary security parameter
and DDH for the deterministic setup `fun n => PMF.pure (d n)`. They assume nothing about the
simulator or the distinguisher, and this module gives no strict-PPT certificate for
`crsCommitProtocol` itself.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsCommitSource`, `Cslib.Crypto.Protocols.UC.crsCommitTarget`: real
  and ideal `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_fixedCRSRun`: the distinguisher `fixedCRSRun` on any strict-PPT
  environment over `fcomPartyPort` and `crsCommitRealNetPort` and any strict-PPT auxiliary-input
  sampler is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.crsCommitSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.crsCommitSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted by `crsCommitSource`.
* `Cslib.Crypto.Protocols.UC.crsCommit_emulatesOn_admissible_of_ddh`: `crsCommitProtocol` realizes
  `fcom` in the sense of `Computational.EmulatesOn`, for all four corruption sets, under DDH
  (original to this library).
* `Cslib.Crypto.Protocols.UC.crsCommitWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.crsCommitDummyWitness_of_ddh`: the designated witnesses, for an
  eligible adversary with the composed simulator and for the dummy adversary with `crsCommitSim`
  (original to this library).

## Implementation notes

The certificate of `fixedCRSRun` runs the strict-PPT environment directly against a stateful
function oracle (`IsOraclePPTOn.isPPTOn_runState`) parameterized by the DDH input `F.DDHInput`,
keeping its state in the flat record `FixedCRSFlat`. On flat records, one activation is an explicit
polynomial-time function of the DDH input, request, record, and one sampled exponent; because the
CRS triple comes from encoded group elements of `F.DDHInput`, every reply fits in
`5 * elemLenBound + |encNat q| + 8` bits and each activation grows the encoded state by at most
`6 * elemLenBound + 2 * |encNat q| + 2 * req.length + 10` bits.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
open ProbOracleComp (runWith_lowerWith_eq_map_closeEval_runFrom)

open CRSCommitmentInternal

/-! ### Flat states and the pure activation on them -/

namespace CRSCommitmentInternal

/-- Flat record presenting a state of the fixed-CRS machines: whether the committer has committed
(`sent`) and opened (`opened`), with its commitment and opening; whether the receiver holds a
commitment (`got`) or has accepted an opening (`done`), with that commitment and the opened bit.
Fields that the state does not determine hold fixed defaults. Shared with
`UCJointStateCRS.Realize`. -/
structure FixedCRSFlat : Type where
  /-- Whether committer `0` has committed (`committed` or `opened`). -/
  sent : Bool
  /-- Whether committer `0` has opened (`opened`). -/
  opened : Bool
  /-- Committer `0`'s recorded commitment message (empty words while `.idle`). -/
  msg : CRSCommitMsg
  /-- Committer `0`'s recorded opening message (default while `.idle`). -/
  opening : CRSOpenMsg
  /-- Whether receiver `1` currently holds a commitment awaiting opening (`.committed`). -/
  got : Bool
  /-- Whether receiver `1` has accepted an opening (`.opened`). -/
  done : Bool
  /-- Receiver `1`'s stored commitment message (empty words unless `.committed`). -/
  recMsg : CRSCommitMsg
  /-- Receiver `1`'s accepted opened bit (`false` unless `.opened`). -/
  bit : Bool

/-- Binary encoding of a `FixedCRSFlat` in declaration field order: the one-bit words `[sent]` and
`[opened]` framed, `encCRSCommitMsg msg` framed, `encCRSOpenMsg opening` framed (its exponent in
binary), the one-bit words `[got]` and `[done]` framed, `encCRSCommitMsg recMsg` framed, and the
one-bit word `[bit]` unframed. -/
enc_structure encFixedCRSFlat : FixedCRSFlat where
  sent : encBool, opened : encBool, msg : encCRSCommitMsg, opening : encCRSOpenMsg,
  got : encBool, done : encBool, recMsg : encCRSCommitMsg, bit : encBool

/-- The encoded length of a flat record in terms of its three messages. -/
@[local grind =] private theorem length_encFixedCRSFlat (g : FixedCRSFlat) :
    (encFixedCRSFlat g).length = 2 * (encCRSCommitMsg g.msg).length +
      2 * (encCRSOpenMsg g.opening).length + 2 * (encCRSCommitMsg g.recMsg).length + 16 := by
  simp only [encFixedCRSFlat_apply, encFixedCRSFlatFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

/-- The flat record of a single-session fixed-CRS state. -/
def FixedCRSFlat.ofState
    (s : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) : FixedCRSFlat :=
  { sent := match s.1 with | .idle => false | _ => true
    opened := match s.1 with | .opened _ _ => true | _ => false
    msg := match s.1 with | .idle => ⟨[], []⟩ | .committed c _ | .opened c _ => c
    opening := match s.1 with | .idle => ⟨false, 0⟩ | .committed _ o | .opened _ o => o
    got := match s.2 with | .committed _ => true | _ => false
    done := match s.2 with | .opened _ => true | _ => false
    recMsg := match s.2 with | .committed c => c | _ => ⟨[], []⟩
    bit := match s.2 with | .opened b => b | _ => false }

/-- Reply word of the party port after one activation. -/
private def partyReplyWord (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput)
    (got done bit : Bool) : List Bool :=
  fcomPartyPort.reply
    (if iq.1 ∈ C ∨ iq.1 = 0 then none
      else match iq.2 with
        | .query => if done then some (.opened bit) else if got then some .receipt else none
        | _ => none)

/-- Whether a party request makes the honest committer commit. -/
private def commitNow (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (sent : Bool) : Bool :=
  decide (iq.1 ∉ C ∧ iq.1 = 0) && !sent && (match iq.2 with | .commit _ => true | _ => false)

/-- Whether a party request makes the honest committer open. -/
private def openNow (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (sent opened : Bool) :
    Bool :=
  decide (iq.1 ∉ C ∧ iq.1 = 0) && sent && !opened &&
    (match iq.2 with | .openCom => true | _ => false)

/-- The bit of a commit request (`false` for other requests). -/
private def commitBit : CommitmentInput → Bool
  | .commit b => b
  | _ => false

/-- One activation on the party port, on flat records, with the drawn exponent `r`: the reply word
and the next record. -/
private noncomputable def partyStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (g : FixedCRSFlat) (r : ℕ) :
    List Bool × FixedCRSFlat :=
  (partyReplyWord C iq g.got g.done g.bit,
    { sent := g.sent || commitNow C iq g.sent
      opened := g.opened || openNow C iq g.sent g.opened
      msg := if commitNow C iq g.sent then
          dualModeCommit F desc (clampCRS (F.elemLenBound desc) crs) (commitBit iq.2) r
        else g.msg
      opening := if commitNow C iq g.sent then { bit := commitBit iq.2, rand := r }
        else g.opening
      got := g.got
      done := g.done
      recMsg := g.recMsg
      bit := g.bit })

attribute [local simp] fixedCRSStepWithPMF partyStep partyReplyWord commitNow openNow commitBit
  FixedCRSFlat.ofState PMF.pure_map PMF.map_comp Function.comp_def in
/-- On flat records, an activation of `fixedCRSStepWithPMF` on the party port is `partyStep` at
the drawn exponent. -/
private theorem map_fixedCRSStep_party (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (iq : Fin 2 × CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR (.inl iq) st).map
        (fun y => (fcomPartyPort.reply y.1, FixedCRSFlat.ofState y.2)) =
      dR.map (fun ρ => partyStep F desc crs C iq (.ofState st) ρ.val) := by
  have hconst : ∀ {β : Type} (b : β), dR.map (fun _ => b) = PMF.pure b := PMF.map_const dR
  obtain ⟨i, x⟩ := iq
  obtain ⟨cs, rs⟩ := st
  by_cases hi : i ∈ C
  · simp [*]
  · by_cases h0 : i = 0
    · subst h0
      rcases x with b | _ | _ <;> rcases cs with _ | _ | _ <;> simp [*]
    · rcases x with b | _ | _ <;> rcases rs with _ | _ | _ <;> simp [*]

/-- Kind of a network request, in the order of the cases of `realNetQElim` (`1` reads the
commitment and `2` the opening). -/
private def netKind : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → Fin 7 :=
  realNetQElim 0 1 2 (fun _ => 3) (fun _ => 4) (fun _ => 5) 6

/-- The commitment that a network request delivers (a fixed default for other requests). -/
private def netCommit : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → CRSCommitMsg :=
  realNetQElim ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ (fun c => c) (fun _ => ⟨[], []⟩) (fun _ => ⟨[], []⟩)
    ⟨[], []⟩

/-- The opening that a network request delivers (a fixed default for other requests). -/
private def netOpen : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → CRSOpenMsg :=
  realNetQElim ⟨false, 0⟩ ⟨false, 0⟩ ⟨false, 0⟩ (fun _ => ⟨false, 0⟩) (fun o => o)
    (fun _ => ⟨false, 0⟩) ⟨false, 0⟩

/-- The party of a CRS request (`0` for other requests). -/
private def netParty : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → Fin 2 :=
  realNetQElim 0 0 0 (fun _ => 0) (fun _ => 0) id 0

/-- Typed reply to a network request of kind `k` (CRS requests come from party `i`). -/
private noncomputable def netReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (g : FixedCRSFlat) (i : Fin 2) :
    Fin 7 → RoutedNetR CommitmentOutput CRSCommitFullNetR
  | 0 => .inl none
  | 1 => .inr (.inl (.commitMsg (if g.sent then
      some ⟨clampWord (F.elemLenBound desc) g.msg.c₁, clampWord (F.elemLenBound desc) g.msg.c₂⟩
      else none)))
  | 2 => .inr (.inl (.openMsg (if g.opened then
      some ⟨g.opening.bit, g.opening.rand % F.order desc⟩ else none)))
  | 3 => .inr (.inl .ack)
  | 4 => .inr (.inl .ack)
  | 5 => .inr (.inr (.inl (if i ∈ C then some (clampCRS (F.elemLenBound desc) crs) else none)))
  | 6 => .inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs)))

/-- Whether a network request of kind `k` makes the honest receiver record the delivered
commitment `c`. -/
private def deliverCommitNow (C : Finset (Fin 2)) (k : Fin 7) (g : FixedCRSFlat)
    (c : CRSCommitMsg) : Bool :=
  decide (k = 3) && decide ((1 : Fin 2) ∉ C) && !g.got && !g.done &&
    (decide ((0 : Fin 2) ∈ C) || (g.sent && c == g.msg))

/-- Whether a network request of kind `k` makes the honest receiver accept the delivered
opening `o`. -/
private noncomputable def deliverOpenNow (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (k : Fin 7) (g : FixedCRSFlat) (o : CRSOpenMsg) :
    Bool :=
  decide (k = 4) && decide ((1 : Fin 2) ∉ C) && g.got &&
    (decide ((0 : Fin 2) ∈ C) || (g.opened && o == g.opening)) &&
    dualModeVerify F desc (clampCRS (F.elemLenBound desc) crs) g.recMsg o

/-- One activation on the network port, on flat records: the reply word and the next record. -/
private noncomputable def netStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (nq : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (g : FixedCRSFlat) : List Bool × FixedCRSFlat :=
  (crsCommitRealNetPort.reply (netReplyOf F desc crs C g (netParty nq) (netKind nq)),
    { sent := g.sent
      opened := g.opened
      msg := g.msg
      opening := g.opening
      got := (g.got || deliverCommitNow C (netKind nq) g (netCommit nq)) &&
        !deliverOpenNow F desc crs C (netKind nq) g (netOpen nq)
      done := g.done || deliverOpenNow F desc crs C (netKind nq) g (netOpen nq)
      recMsg := if deliverCommitNow C (netKind nq) g (netCommit nq) then netCommit nq
        else if deliverOpenNow F desc crs C (netKind nq) g (netOpen nq) then ⟨[], []⟩
        else g.recMsg
      bit := if deliverOpenNow F desc crs C (netKind nq) g (netOpen nq) then (netOpen nq).bit
        else g.bit })

attribute [local simp] fixedCRSStepWithPMF netStep netKind netCommit netOpen netParty realNetQElim
  Sum.elim_inl Sum.elim_inr netReplyOf deliverCommitNow deliverOpenNow FixedCRSFlat.ofState
  PMF.pure_map beq_eq_decide in
/-- On flat records, an activation of `fixedCRSStepWithPMF` on the network port is `netStep`. -/
private theorem map_fixedCRSStep_net (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (nq : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR (.inr nq) st).map
        (fun y => (crsCommitRealNetPort.reply y.1, FixedCRSFlat.ofState y.2)) =
      PMF.pure (netStep F desc crs C nq (.ofState st)) := by
  obtain ⟨cs, rs⟩ := st
  rcases nq with iq | (_ | _ | c | o) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · simp
  · rcases cs with _ | _ | _ <;> simp
  · rcases cs with _ | _ | _ <;> simp
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp [*]
    · rcases rs with _ | _ | _
      · by_cases h0 : (0 : Fin 2) ∈ C
        · simp [*]
        · rcases cs with _ | ⟨c₀, _⟩ | ⟨c₀, _⟩
          · simp [*]
          all_goals by_cases hc : c = c₀ <;> simp [*]
      all_goals simp [*]
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp [*]
    · rcases rs with _ | c' | _
      · simp [*]
      · cases hv : dualModeVerify F desc (clampCRS (F.elemLenBound desc) crs) c' o <;>
          by_cases h0 : (0 : Fin 2) ∈ C <;> rcases cs with _ | ⟨_, o₀⟩ | ⟨_, o₀⟩ <;>
          solve
          | simp [*]
          | rcases eq_or_ne o o₀ with rfl | ho <;> simp [*]
      · simp [*]
  · by_cases hi : i ∈ C <;> simp [*]
  · simp

/-- Word interface of the execution ports of the fixed-CRS machines. -/
private abbrev crsExecWire : WordInterface CRSExecSpec :=
  WordInterface.exec fcomPartyPort crsCommitRealNetPort

/-- One activation of the fixed-CRS machines on flat records, with the drawn exponent `r` (used
only when the honest committer commits): the reply word and the next record. Shared with
`UCJointStateCRS.Realize`. -/
noncomputable def flatStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) : CRSExecQ → FixedCRSFlat → ℕ → List Bool × FixedCRSFlat
  | .inl iq, g, r => partyStep F desc crs C iq g r
  | .inr nq, g, _ => netStep F desc crs C nq g

/-- On flat records, an activation of `fixedCRSStepWithPMF` is `flatStep` at the drawn exponent. -/
theorem map_fixedCRSStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) (q : CRSExecQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR q st).map
        (fun y => ((WordInterface.exec fcomPartyPort crsCommitRealNetPort).reply q y.1,
          FixedCRSFlat.ofState y.2)) =
      dR.map (fun ρ => flatStep F desc crs C q (.ofState st) ρ.val) := by
  rcases q with iq | nq
  · exact map_fixedCRSStep_party F desc crs C dR iq st
  · exact (map_fixedCRSStep_net F desc crs C dR nq st).trans (PMF.map_const dR _).symm

/-! ### Polynomial-time computation of the pure activation -/

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

/-- Party-port `flatStep` is computable in polynomial time from computed arguments. -/
theorem computable_flatStep_inl (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {iq : α → Fin 2 × CommitmentInput} {g : α → FixedCRSFlat} {r : α → ℕ}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hiq : ComputableInPolyTime iq enc fcomPartyPort.query)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => flatStep F (desc a) (crs a) C (.inl (iq a)) (g a) (r a))
      enc (encProd encBits encFixedCRSFlat) := by
  have := finite_commitmentInput
  have hcN : ComputableInPolyTime (fun a => commitNow C (iq a) (g a).sent) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × CommitmentInput) × Bool => commitNow C t.1 t.2)).comp
      (hiq.prod (by polytime))
  have hoN : ComputableInPolyTime (fun a => openNow C (iq a) (g a).sent (g a).opened)
      enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × CommitmentInput) × Bool × Bool => openNow C t.1 t.2.1 t.2.2)).comp
      (by polytime : ComputableInPolyTime (fun a => (iq a, (g a).sent, (g a).opened)) enc
        (encProd fcomPartyPort.query (encProd encBool encBool)))
  have hcb : ComputableInPolyTime (fun a => commitBit (iq a).2) enc encBool :=
    (ComputableInPolyTime.of_finite (fun p : Fin 2 × CommitmentInput => commitBit p.2)).comp hiq
  have hreply : ComputableInPolyTime
      (fun a => partyReplyWord C (iq a) (g a).got (g a).done (g a).bit) enc encBits :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × CommitmentInput) × Bool × Bool × Bool =>
        partyReplyWord C t.1 t.2.1 t.2.2.1 t.2.2.2)).comp
      (by polytime : ComputableInPolyTime (fun a => (iq a, (g a).got, (g a).done, (g a).bit)) enc
        (encProd fcomPartyPort.query (encProd encBool (encProd encBool encBool))))
  polytime [flatStep, partyStep]

/-- The reply word to a network request of a computed kind is computable in polynomial time. -/
private theorem computable_netReply (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {g : α → FixedCRSFlat} {i : α → Fin 2} {k : α → Fin 7}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hk : ComputableInPolyTime k enc (encFinite (Fin 7))) :
    ComputableInPolyTime (fun a => crsCommitRealNetPort.reply
      (netReplyOf F (desc a) (crs a) C (g a) (i a) (k a))) enc encBits := by
  let eCRS := encSum (encSilentOption encCRSTriple) encCRSTriple
  have hraw {r : α → CRSCommitNetR} (hr : ComputableInPolyTime r enc crsCommitRawNetPort.reply) :
      ComputableInPolyTime (fun a => crsCommitRealNetPort.reply (.inr (.inl (r a)))) enc encBits :=
    (by polytime [crsCommitRealNetPort, WordPort.sum] : ComputableInPolyTime
      (fun a => (Sum.inr (.inl (r a)) : _)) enc crsCommitRealNetPort.reply).encoding_comp
  have hcrsR {r : α → Option CRSTriple ⊕ CRSTriple} (hr : ComputableInPolyTime r enc eCRS) :
      ComputableInPolyTime (fun a => crsCommitRealNetPort.reply (.inr (.inr (r a)))) enc encBits :=
    (by polytime [crsCommitRealNetPort, WordPort.sum] : ComputableInPolyTime
      (fun a => (Sum.inr (.inr (r a)) : _)) enc crsCommitRealNetPort.reply).encoding_comp
  have hmem : ComputableInPolyTime (fun a => decide (i a ∈ C)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun j : Fin 2 => decide (j ∈ C))).comp hi
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => crsCommitRealNetPort.reply
      (netReplyOf F (desc a) (crs a) C (g a) (i a) c)) hk fun c => ?_
  fin_cases c
  · exact .const (crsCommitRealNetPort.reply (.inl none))
  · exact hraw (by polytime)
  · exact hraw (by polytime)
  · exact .const (crsCommitRealNetPort.reply (.inr (.inl .ack)))
  · exact .const (crsCommitRealNetPort.reply (.inr (.inl .ack)))
  · exact hcrsR (by polytime)
  · exact hcrsR (by polytime)

/-- Network-port `flatStep` is computable in polynomial time from computed arguments (for any
ignored exponent argument `r`). -/
theorem computable_flatStep_inr (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {nq : α → RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ} {g : α → FixedCRSFlat}
    {r : α → ℕ}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hnq : ComputableInPolyTime nq enc crsCommitRealNetPort.query)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat) :
    ComputableInPolyTime (fun a => flatStep F (desc a) (crs a) C (.inr (nq a)) (g a) (r a))
      enc (encProd encBits encFixedCRSFlat) := by
  have hk : ComputableInPolyTime (fun a => netKind (nq a)) enc (encFinite (Fin 7)) :=
    (computableInPolyTime_realNetQElim (0 : Fin 7) 1 2 _ 6 (.const 3) (.const 4)).comp hnq
  have hc : ComputableInPolyTime (fun a => netCommit (nq a)) enc encCRSCommitMsg :=
    (computableInPolyTime_realNetQElim (⟨[], []⟩ : CRSCommitMsg) _ _ _ _ .id' (.const _)).comp hnq
  have ho : ComputableInPolyTime (fun a => netOpen (nq a)) enc encCRSOpenMsg :=
    (computableInPolyTime_realNetQElim (⟨false, 0⟩ : CRSOpenMsg) _ _ _ _ (.const _) .id').comp hnq
  have hi : ComputableInPolyTime (fun a => netParty (nq a)) enc (encFinite (Fin 2)) :=
    (computableInPolyTime_realNetQElim (0 : Fin 2) 0 0 _ 0 (.const 0) (.const 0)).comp hnq
  have hk3 : ComputableInPolyTime (fun a => decide (netKind (nq a) = 3)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 7 => decide (k = 3))).comp hk
  have hk4 : ComputableInPolyTime (fun a => decide (netKind (nq a) = 4)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 7 => decide (k = 4))).comp hk
  have hdc : ComputableInPolyTime
      (fun a => deliverCommitNow C (netKind (nq a)) (g a) (netCommit (nq a))) enc encBool := by
    polytime [deliverCommitNow]
  have hdo : ComputableInPolyTime
      (fun a => deliverOpenNow F (desc a) (crs a) C (netKind (nq a)) (g a) (netOpen (nq a)))
      enc encBool := by
    polytime [deliverOpenNow]
  have hrep := computable_netReply F C hdesc hcrs hg hi hk
  polytime [flatStep, netStep]

/-! ### Sizes of an activation -/

/-- Every reply to a network request carries only clamped words and reduced exponents. -/
private theorem crsCommitReplyFits_netReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (g : FixedCRSFlat) (i : Fin 2) (k : Fin 7) :
    CRSCommitReplyFits (F.elemLenBound desc) (encNat (F.order desc)).length
      (netReplyOf F desc crs C g i k) := by
  have hcrs := length_clampCRS_le (F.elemLenBound desc) crs
  match k with
  | 0 | 3 | 4 => trivial
  | 1 =>
    simp only [netReplyOf]
    split_ifs
    · exact ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩
    · trivial
  | 2 =>
    simp only [netReplyOf]
    split_ifs
    · exact length_encNat_mono (Nat.mod_lt _ (F.prime_order desc).pos).le
    · trivial
  | 5 =>
    simp only [netReplyOf]
    split_ifs
    · exact hcrs
    · trivial
  | 6 => exact hcrs

/-- The reply word of an activation on flat records has length linear in `elemLenBound` and in
the length of the binary word of the group order. -/
theorem length_flatStep_fst_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q : CRSExecQ) (g : FixedCRSFlat) (r : ℕ) :
    (flatStep F desc crs C q g r).1.length ≤
      5 * F.elemLenBound desc + (encNat (F.order desc)).length + 8 := by
  rcases q with iq | nq
  · exact (length_fcomPartyPort_reply_le _).trans (by omega)
  · exact length_crsCommitRealNetPort_reply_le (crsCommitReplyFits_netReplyOf F desc crs C g _ _)

/-- The commitment that a request to the execution delivers (a fixed default for other
requests). -/
@[expose] def execCommit : CRSExecQ → CRSCommitMsg
  | .inr (.inr (.inl (.deliverCommit c))) => c
  | _ => ⟨[], []⟩

/-- An activation on flat records at a reduced exponent grows the encoded record by at most twice
a bound `K` on commitments, twice the binary word of the group order, twice the delivered
commitment, and a constant. -/
theorem length_enc_flatStep_snd_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q : CRSExecQ) (g : FixedCRSFlat) (r : ℕ) {K : ℕ}
    (hK : ∀ b, (encCRSCommitMsg (dualModeCommit F desc (clampCRS (F.elemLenBound desc) crs) b
      (r % F.order desc))).length ≤ K) :
    (encFixedCRSFlat (flatStep F desc crs C q g (r % F.order desc)).2).length ≤
      (encFixedCRSFlat g).length + 2 * K + 2 * (encNat (F.order desc)).length +
        2 * (encCRSCommitMsg (execCommit q)).length + 6 := by
  rcases q with iq | nq
  · have hr := length_encNat_mono (Nat.mod_lt r (F.prime_order desc).pos).le
    have hk := hK (commitBit iq.2)
    simp only [flatStep, partyStep]
    split_ifs <;> grind
  · rcases nq with _ | (_ | _ | c | o) | _ | _ <;>
      simp only [flatStep, netStep, netCommit, realNetQElim, Sum.elim_inl, Sum.elim_inr,
        execCommit] <;>
      split_ifs <;> grind

/-- The commitment delivered by a decoded request is at most one bit longer than the request
word. -/
private theorem length_execCommit_decodeQuery_le (c : crsExecWire.Channel) (req : List Bool) :
    (encCRSCommitMsg (execCommit (crsExecWire.decodeQuery c req))).length ≤ req.length + 1 := by
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · change (encCRSCommitMsg ⟨[], []⟩).length ≤ _
    grind
  · change (encCRSCommitMsg (execCommit (.inr
      (crsCommitRealNetPort.queryDecoder.decode req)))).length ≤ _
    generalize hq : crsCommitRealNetPort.queryDecoder.decode req = nq
    rcases nq with _ | (_ | _ | c | _) | _ | _
    case inr.inl.deliverCommit =>
      exact (length_deliverCommit_le_of_decode_crsCommitRealNetPort req _ hq).trans (Nat.le_succ _)
    all_goals
      simp only [execCommit]
      grind

/-! ### The strict-PPT certificate of the distinguisher -/

/-- Because every component of `ddhCRS F x` is an encoded group element, `dualModeCommit` under
the clamped triple produces encoded group elements fitting in `3 * elemLenBound + 1` bits. -/
theorem length_encCRSCommitMsg_dualModeCommit_ddhCRS_le (F : PrimeOrderGroupFamily)
    (x : F.DDHInput) (b : Bool) (r : ℕ) :
    (encCRSCommitMsg (dualModeCommit F x.groupParameters
      (clampCRS (F.elemLenBound x.groupParameters) (ddhCRS F x)) b r)).length ≤
      3 * F.elemLenBound x.groupParameters + 1 := by
  have hcl : clampCRS (F.elemLenBound x.groupParameters) (ddhCRS F x) = ddhCRS F x := by
    simp only [clampCRS, ddhCRS, clampWord_of_le (F.length_encode_le_elemLenBound _ _)]
  rw [hcl, length_encCRSCommitMsg]
  have hle (g₁ g₂ : F.Carrier x.groupParameters) :
      2 * (F.encode x.groupParameters g₁).length +
        (F.encode x.groupParameters g₂).length + 1 ≤
        3 * F.elemLenBound x.groupParameters + 1 := by
    have h1 := F.length_encode_le_elemLenBound x.groupParameters g₁
    have h2 := F.length_encode_le_elemLenBound x.groupParameters g₂
    omega
  cases b <;>
    simp only [dualModeCommit, ddhCRS, Bool.false_eq_true, ↓reduceIte,
      F.smul_encode, F.add_encode] <;>
    exact hle _ _

/-- Reply-length bound for the fixed-CRS flat-state oracle at a DDH input `x`. -/
@[expose] noncomputable def ddhReplyBound (F : PrimeOrderGroupFamily) (x : F.DDHInput) : ℕ :=
  5 * F.elemLenBound x.groupParameters + (encNat (F.order x.groupParameters)).length + 8

/-- Base per-query resource allowance for a fixed-CRS flat-state oracle at a DDH input `x` and
request word `req`. -/
@[expose] noncomputable def ddhResources (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    (req : List Bool) : ℕ :=
  6 * F.elemLenBound x.groupParameters +
    2 * (encNat (F.order x.groupParameters)).length + 2 * req.length + 10

/-- Polynomial-time computability of `ddhResources` in the DDH input and request word. -/
theorem computable_ddhResources (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool => ddhResources F p.1.1 p.2)
      (encProd (encProd F.encDDHInput encBits) encBits) encUnary := by
  have hfst : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool => p.1.1)
      (encProd (encProd F.encDDHInput encBits) encBits) F.encDDHInput := by polytime
  have hdesc := F.encDDHInput_groupParameters_polyTime hfst
  have _ := F.computableInPolyTime_elemLenBound hdesc
  have _ : ComputableInPolyTime (fun p : (F.DDHInput × List Bool) × List Bool =>
      (encNat (F.order p.1.1.groupParameters)).length)
      (encProd (encProd F.encDDHInput encBits) encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp
      (PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc)
  unfold ddhResources
  fun_prop

/-- Shared strict-PPT certificate for a DDH distinguisher that draws an auxiliary word from `draw`,
then runs a strict-PPT environment `Z` against a `sampleExp`-driven flat-state machine `M` whose
wire replies fit in `ddhReplyBound F x` and whose per-step state growth fits in `resBound`. Reused
by `isPPT_fixedCRSRun` and `JointStateCRS.isPPT_jucFixedCRSRun`. -/
theorem isPPT_ddhFixedMachineRun (F : PrimeOrderGroupFamily)
    {n : ℕ} {I O NetQ NetR Flat : Type}
    (partyPort : WordPort (Fin n × I) (Option O)) (netPort : WordPort NetQ NetR)
    (encFlat : Flat ↪ List Bool)
    (M : F.DDHInput → Machine OracleSpec.empty (execSpec n I O NetQ NetR))
    (toFlat : ∀ x, (M x).State → Flat) (s0 : ∀ x, (M x).State) (initFlat : Flat)
    (hinit : ∀ x, (M x).init = pure (s0 x)) (hs0 : ∀ x, toFlat x (s0 x) = initFlat)
    (step : F.DDHInput → (Fin n × I ⊕ NetQ) → Flat → ℕ → List Bool × Flat)
    (resBound : F.DDHInput → List Bool → ℕ)
    {Z : Environment n I O NetQ NetR} {draw : Computational.Sampler}
    (hZ : Z.IsPPT partyPort netPort) (hdraw : IsPPTOn encUnary encBits draw)
    (hres : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool => resBound p.1.1 p.2)
      (encProd (encProd F.encDDHInput encBits) encBits) encUnary)
    (hstep_ppt : ComputableInPolyTime
      (fun z : ((F.DDHInput × List Bool) ×
          ((WordInterface.exec partyPort netPort).Channel × List Bool) × Flat) × ℕ =>
        step z.1.1.1 ((WordInterface.exec partyPort netPort).decodeQuery z.1.2.1.1 z.1.2.1.2)
          z.1.2.2 (z.2 % F.order z.1.1.1.groupParameters))
      (encProd (encHandlerCall (encProd F.encDDHInput encBits)
        (encFinite (WordInterface.exec partyPort netPort).Channel) encFlat) encNat)
      (encProd encBits encFlat))
    (hmap : ∀ x q s,
      (Machine.closeEval (((M x).handle q).run s)).map
          (fun y => ((WordInterface.exec partyPort netPort).reply q y.1, toFlat x y.2)) =
        (F.sampleExp x.secParam x.groupParameters).eval.map
          (fun r => step x q (toFlat x s) (r % F.order x.groupParameters)))
    (hlen_reply : ∀ x q g r,
      (step x q g (r % F.order x.groupParameters)).1.length ≤ ddhReplyBound F x)
    (hply : ∀ x req, ddhReplyBound F x ≤ resBound x req)
    (hlen_state : ∀ x c req g r,
      (encFlat (step x ((WordInterface.exec partyPort netPort).decodeQuery c req) g
        (r % F.order x.groupParameters)).2).length ≤ (encFlat g).length + resBound x req) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F) (fun κ desc h u v => do
      let z ← draw κ
      (M { secParam := κ, groupParameters := desc,
           leftPublic := h, rightPublic := u, candidateShared := v }).run (Z κ z)) := by
  let wire := WordInterface.exec partyPort netPort
  let eH := encHandlerCall (encProd F.encDDHInput encBits) (encFinite wire.Channel) encFlat
  let oracle (a : F.DDHInput × List Bool) (req : wire.Channel × List Bool) :
      StateT Flat ProbComp (List Bool) := fun g =>
    (fun r => step a.1 (wire.decodeQuery req.1 req.2) g (r % F.order a.1.groupParameters)) <$>
      F.sampleExp a.1.secParam a.1.groupParameters
  have hfst : ComputableInPolyTime (Prod.fst : F.DDHInput × List Bool → F.DDHInput)
      (encProd F.encDDHInput encBits) F.encDDHInput := by polytime
  have _ := F.encDDHInput_secParam_polyTime hfst
  have hdesc := F.encDDHInput_groupParameters_polyTime hfst
  have _ := F.computableInPolyTime_elemLenBound hdesc
  have _ := (ComputableInPolyTime.encoding_length encNat).comp
    (PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc)
  have hprep : ComputableInPolyTime
      (fun a : F.DDHInput × List Bool =>
        ({ secParam := a.1.secParam, replyBound := ddhReplyBound F a.1, aux := a.2 } : EnvParam))
      (encProd F.encDDHInput encBits) encEnvParam := by
    polytime [ddhReplyBound]
  have hxH : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × (wire.Channel × List Bool) × Flat => p.1.1)
      eH F.encDDHInput := by polytime [eH, encHandlerCall]
  have horacle : IsPPTOn eH (encProd encBits encFlat)
      (fun p : (F.DDHInput × List Bool) × (wire.Channel × List Bool) × Flat =>
        oracle p.1 p.2.1 p.2.2) :=
    (F.isPPTOn_sampleExp (F.encDDHInput_secParam_polyTime hxH)
      (F.encDDHInput_groupParameters_polyTime hxH)).map_with hstep_ppt
  have hrun := hZ.isPPTOn_runState (oracle := oracle) (initial := fun _ => initFlat)
    (resources := fun a req => resBound a.1 req)
    hprep horacle (.const _) (fun _ _ => True) (fun _ => trivial) hres
    (fun a req g _ y hy => by
      simp only [oracle, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨r, -, rfl⟩ := hy
      exact ⟨trivial, (hlen_reply a.1 _ g r).trans (hply a.1 req.2),
        hlen_state a.1 req.1 req.2 g r⟩)
  have hclosed : IsPPTOn (encProd F.encDDHInput encBits) encBool (fun a : F.DDHInput × List Bool =>
      (M a.1).run (Z a.1.secParam a.2)) :=
    (hrun.map (f := Prod.fst) (by polytime)).congr fun a => by
      rw [← hs0 a.1]
      refine wire.eval_map_fst_runState_eq_eval_run (ddhReplyBound F a.1) (oracle a) (M a.1)
        (toFlat a.1) (s0 a.1) (hinit a.1) (fun q s => ?_) (Z a.1.secParam a.2)
      rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query]
      simp only [oracle, ProbComp.eval_map, wire.decodeQuery_request, PMF.map_comp]
      have htake : ((Prod.map (wire.decodeReply q) id ∘ Prod.map (List.take (ddhReplyBound F a.1))
          id) ∘ fun r => step a.1 q (toFlat a.1 s) (r % F.order a.1.groupParameters)) =
        (Prod.map (wire.decodeReply q) id ∘
          fun r => step a.1 q (toFlat a.1 s) (r % F.order a.1.groupParameters)) :=
        funext fun r => by
          simp only [Function.comp_def, Prod.map, id_eq,
            List.take_of_length_le (hlen_reply a.1 q (toFlat a.1 s) r)]
      rw [← Function.comp_assoc, htake, ← PMF.map_comp, ← hmap a.1 q s, PMF.map_comp]
      simp only [Function.comp_def, Prod.map_apply, id_eq, wire, WordInterface.decodeReply_reply]
      rfl
  have _ := F.encDDHInput_secParam_polyTime .id'
  change IsPPTOn F.encDDHInput encBool (fun x => do
    let z ← draw x.secParam
    (M x).run (Z x.secParam z))
  realize_ppt

end CRSCommitmentInternal

/-- The DDH distinguisher `fixedCRSRun F C Z draw` is uniform strict PPT (#8377, #5293) for every
strict-PPT environment `Z` over `fcomPartyPort` and `crsCommitRealNetPort` and every strict-PPT
sampler `draw` of the auxiliary word. -/
theorem isPPT_fixedCRSRun (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)}
    {draw : Computational.Sampler}
    (hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (fixedCRSRun F C Z draw).IsPPT := by
  let eH := encHandlerCall (encProd F.encDDHInput encBits) (encFinite crsExecWire.Channel)
    encFixedCRSFlat
  refine isPPT_ddhFixedMachineRun F fcomPartyPort crsCommitRealNetPort encFixedCRSFlat
    (fun x => fixedCRSMachine F x.groupParameters (ddhCRS F x) x.secParam C)
    (fun _ => FixedCRSFlat.ofState) (fun _ => (.idle, .waiting))
    (FixedCRSFlat.ofState (.idle, .waiting)) (fun _ => rfl) (fun _ => rfl)
    (fun x q g r => flatStep F x.groupParameters (ddhCRS F x) C q g r)
    (ddhResources F) hZ hdraw (computable_ddhResources F) ?_ ?_
    (fun x q g r => length_flatStep_fst_le F x.groupParameters (ddhCRS F x) C q g _)
    (fun x req => by
      unfold ddhReplyBound ddhResources
      omega)
    (fun x c req g r => by
      have h2 := length_enc_flatStep_snd_le F x.groupParameters (ddhCRS F x) C
        (crsExecWire.decodeQuery c req) g r
        (fun b => length_encCRSCommitMsg_dualModeCommit_ddhCRS_le F x b _)
      have h3 := length_execCommit_decodeQuery_le c req
      dsimp only [crsExecWire] at h2 h3
      unfold ddhResources
      omega)
  · let T := ((F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) × FixedCRSFlat) × ℕ
    have hx' : ComputableInPolyTime (fun z : T => z.1.1.1) (encProd eH encNat) F.encDDHInput := by
      polytime [eH, encHandlerCall]
    have hdesc := F.encDDHInput_groupParameters_polyTime hx'
    have hcrs := computableInPolyTime_ddhCRS F hx'
    have _ := fcomPartyPort.queryDecoder.computableInPolyTime
    have _ := crsCommitRealNetPort.queryDecoder.computableInPolyTime
    have _ := PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc
    refine ComputableInPolyTime.finite_cases (tag := fun z : T => z.1.2.1.1)
      (branch := fun c z => flatStep F z.1.1.1.groupParameters (ddhCRS F z.1.1.1) C
        (crsExecWire.decodeQuery c z.1.2.1.2) z.1.2.2 (z.2 % F.order z.1.1.1.groupParameters))
      (by polytime [encHandlerCall]) fun c => ?_
    rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact computable_flatStep_inl F C hdesc hcrs
        (by polytime [WordInterface.net, encHandlerCall])
        (by polytime [encHandlerCall]) (by polytime [encHandlerCall])
    · exact computable_flatStep_inr F C hdesc hcrs
        (by polytime [WordInterface.net, encHandlerCall])
        (by polytime [encHandlerCall])
  · intro x q s
    let st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState := s
    change (Machine.closeEval (((fixedCRSMachine F x.groupParameters (ddhCRS F x) x.secParam
      C).handle q).run st)).map (fun y : CRSExecSpec q ×
        (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) =>
        ((WordInterface.exec fcomPartyPort crsCommitRealNetPort).reply q y.1,
          FixedCRSFlat.ofState y.2)) = _
    rw [closeEval_fixedCRSMachine_eq_stepWithPMF, map_fixedCRSStep, PMF.map_comp]
    simp only [Function.comp_def, ZMod.val_natCast, st]

/-! ### Source and target profiles -/

/-- Real-world computational UC profile for `crsCommitProtocol F d` with control port `control`
(#8377, #5293). It uses `crsCommitRealNetPort`, admits every strict-PPT adversary, and admits the
testers that satisfy `Computational.AdversaryCap` (the reply cap that lets the adversary be
absorbed into the DDH distinguisher `fixedCRSRun`). -/
@[expose] def crsCommitSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR :=
  (Computational.Profile.all crsCommitRealNetPort).withAdversaryCap fcomPartyPort control

/-- Ideal-world computational UC profile for `fcom.toProtocol` over arbitrary control port types
(#8377, #5293). It uses `fcomIdealNetPort` and imposes no condition other than strict PPT. -/
@[expose] def crsCommitTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.all fcomIdealNetPort

/-- The dummy adversary is eligible under `crsCommitSource`. -/
theorem crsCommitSource_eligible_dummy :
    (crsCommitSource crsCommitRealNetPort).Eligible crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 crsCommitRealNetPort, trivial⟩

/-- Every environment and corruption set satisfy `Computational.AdversaryCap` against the dummy
adversary. -/
private theorem crsCommitSource_adversaryCap_dummy (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :
    Computational.AdversaryCap fcomPartyPort crsCommitRealNetPort crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2) (WordInterface.exec fcomPartyPort crsCommitRealNetPort)

/-- Every strict-PPT environment is admitted by `crsCommitSource` when paired with the dummy
adversary, for every corruption set. -/
theorem crsCommitSource_tests_dummy (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)}
    (hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort) :
    (crsCommitSource crsCommitRealNetPort).Tests fcomPartyPort crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) C Z :=
  ⟨hZ, trivial, crsCommitSource_adversaryCap_dummy C Z⟩

/-! ### Closeness for every corruption set and the designated witnesses -/

/-- Closeness against the dummy adversary and `crsCommitSim` for every corruption set, from DDH
(which also yields negligibility of `(F.order (d κ))⁻¹` via
`PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`) and a strict-PPT certificate of the
distinguisher `fixedCRSRun` (used only when the committer is honest). -/
private theorem crsCommit_close_dummy (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (hD : ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      (fixedCRSRun F C Z draw).IsPPT) :
    Computational.Close (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z)
      (exec fcom.toProtocol (crsCommitSim F d) C Z) := by
  intro draw hdraw
  have hle := advantage_crsCommit_dummy_le F d C Z draw
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le negligible_zero hle
    · simp only [h0, h1, ↓reduceIte] at hle
      have := hddh.negligible_inv_order
      negligible using hle
  · simp only [h0, ↓reduceIte] at hle
    exact negligible_of_le ((hddh _ (hD draw hdraw)).add (negligible_const_div_two_pow 7)) hle

/-- **Designated computational UC witness for the dummy adversary** (original to this library,
#8377, #5293): pairs the dummy adversary directly with the simulator `crsCommitSim F d` (no
forwarding wrapper around the simulator), whose strict-PPT certificate is `crsCommitSim_isPPT`.
With `crsCommitSource_tests_dummy` it covers every strict-PPT environment over `fcomPartyPort` and
`crsCommitRealNetPort` and every corruption set. The notion, the model and the role of each
hypothesis are those of `crsCommit_emulatesOn_admissible_of_ddh`. -/
theorem crsCommitDummyWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness fcomPartyPort crsCommitRealNetPort
      (crsCommitSource crsCommitRealNetPort)
      (crsCommitTarget (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR))
      (crsCommitProtocol F d) fcom.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) (crsCommitSim F d) :=
  ⟨⟨crsCommitSim_isPPT F hd, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C _ hZ =>
    crsCommit_close_dummy F d hddh C _ fun _ hdraw => isPPT_fixedCRSRun F C hZ.1 hdraw⟩

/-- **Designated computational UC witness for an arbitrary eligible adversary** (original to this
library, #8377, #5293): pairs a `crsCommitSource`-eligible adversary `A` (any strict-PPT adversary
over `crsCommitRealNetPort` and the control port `control`) with the simulator
`compSim (crsCommitSim F d) A`, whose strict-PPT certificate is `isPPT_compSim_crsCommitSim`. The
notion, the model and the role of each hypothesis are those of
`crsCommit_emulatesOn_admissible_of_ddh`. -/
theorem crsCommitWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    (hA : (crsCommitSource control).Eligible control A) :
    Computational.Witness fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol A
      (compSim (crsCommitSim F d) A) :=
  (crsCommitDummyWitness_of_ddh F hd hddh).of_dummy
    ⟨isPPT_compSim_crsCommitSim F hd control hA.1, trivial⟩
    (fun C _ hZ =>
      crsCommitSource_tests_dummy C (hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2.2))
    (fun _ _ hZ _ => ⟨hZ.1, trivial⟩)

/-- **Computational UC emulation of `fcom` by the dual-mode DDH commitment, for every control port
`control`** (original to this library, #8377, #5293). Under DDH, `crsCommitProtocol F d` realizes
`fcom.toProtocol` in the sense of `Computational.EmulatesOn` from `crsCommitSource control` to
`crsCommitTarget AdvQ AdvR`.

*Notion.* For every strict-PPT adversary `A` over `crsCommitRealNetPort`, the simulator is
`compSim (crsCommitSim F d) A`; it is strict PPT over `fcomIdealNetPort`, and for each of the
four corruption sets `C ⊆ Fin 2` and every admitted tester `Z` the executions
`exec (crsCommitProtocol F d) A C Z` and `exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z`
are `Computational.Close`: negligible distinguishing advantage for every strict-PPT sampler of the
auxiliary input. The admitted testers are the strict-PPT environments over `fcomPartyPort` and
`control` that satisfy the reply cap `Computational.AdversaryCap` for `A` and `C`
(`crsCommitSource_tests_dummy`: every strict-PPT environment, when `A` is the dummy adversary).

*Model.* Static corruption, two parties, one session, in the `fcrs`-hybrid model with an
authenticated channel from the committer `0` to the receiver `1` and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`), in this library's pull-based uniform strict-PPT word model. No
equivalence with ITM UC [Canetti2020] is claimed.

*Hypotheses.* `hd`: the setup `d` is computable in polynomial time from the unary security
parameter, because the simulator hard-wires it. `hddh`: DDH for the deterministic setup
`fun n => PMF.pure (d n)`; it bounds both the honest-committer branch (`0 ∉ C`, via the explicit
DDH distinguisher `fixedCRSRun F C (absorbAdversary C A Z) draw`, certified strict PPT by
`isPPT_fixedCRSRun`) and the corrupt-committer branch (`C = {0}`, where
`advantage_crsCommit_dummy_le` gives `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, and `(F.order (d κ))⁻¹` is
negligible by `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`). No hypothesis concerns
the simulator or the distinguisher. -/
theorem crsCommit_emulatesOn_admissible_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol :=
  fun A hA => ⟨compSim (crsCommitSim F d) A,
    crsCommitWitness_of_ddh F hd control hddh A hA⟩

end Cslib.Crypto.Protocols.UC
