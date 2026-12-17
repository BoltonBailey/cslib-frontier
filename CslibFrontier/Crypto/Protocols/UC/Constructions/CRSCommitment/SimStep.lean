/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level steps of the simulator of the dual-mode DDH commitment

This module presents the state of the dummy-adversary simulator `crsCommitSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean` as binary words, and
certifies its two steps, initialization and one activation, as uniform strict-PPT word programs in
the model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). The certificate of the
simulator is assembled from these facts in
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Certificates.lean`. The
`CRSCommitmentInternal` section also exports the shared shape tags (`QShape`, `RecShape`,
`SimTag`, `encSimTag`), real reply encoding `realReplyEnc`, and per-field sanitizer lemmas reused
by both that module and the joint-state simulator word ports/certificates.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The only hypothesis is that the family
of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in polynomial
time from the unary security parameter.

## Main definitions

* `Cslib.Crypto.Protocols.UC.CRSSimRec.equivSum`: bijective payload representation of `CRSSimRec`
  as `Bool ⊕ Option CRSCommitMsg`.
* `Cslib.Crypto.Protocols.UC.encCRSSimCommit`, `Cslib.Crypto.Protocols.UC.crsSimCommitDecoder`,
  `Cslib.Crypto.Protocols.UC.encCRSSimRec`, `Cslib.Crypto.Protocols.UC.crsSimRecDecoder`,
  `Cslib.Crypto.Protocols.UC.encCRSSimState`, `Cslib.Crypto.Protocols.UC.crsSimStateDecoder`,
  `Cslib.Crypto.Protocols.UC.crsSimWordCodec`: binary encodings, total decoders and `WordCodec` of
  the simulator state `CRSSimState` (exponents in binary).

## Main results

* `Cslib.Crypto.Protocols.UC.length_encCRSSimRec`: constructor-wise encoded length of
  `encCRSSimRec`.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_crsSimRec_committed`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_crsSimRec_equivSum`: polynomial-time constructor
  and sum-representation bridges for `CRSSimRec` on `encCRSSimRec`.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_init_isPPTOn`: initialization, followed by the encoding
  of the initial state, is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_handle_isOraclePPTOn`: one word-level activation over
  `fcomIdealNetPort` and `crsCommitRealNetPort` is uniform strict oracle PPT.

## Implementation notes

An activation branches on the constructor of the request, on the corruption set, and on which
optional parts of the sanitized state are present. These finitely many shapes are computed in
polynomial time from the call. For every value of the shapes, the activation is run on the request
and the state forced into that value; there it unfolds to a straight-line program: calls to `fcom`,
at most one draw of an exponent, conditionals on computed conditions, and a returned reply and
state. A local tactic certifies each such program step by step. Forcing a state into its own shape
does not change its sanitized form, and an activation reads its state only through
`sanitizeSimState`, so the family selected by the computed shapes is the activation itself.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Binary state codec of the simulator -/

/-- Binary encoding of a `CRSSimCommit` in declaration field order `(msg, rand)` via
`encProd encCRSCommitMsg encNat`: the word `encCRSCommitMsg msg` framed, followed by the exponent
`rand` unframed in **binary** (`encNat`). -/
enc_structure encCRSSimCommit : CRSSimCommit where
  msg : encCRSCommitMsg, rand : encNat

/-- Total polynomial-time decoder for `encCRSSimCommit`. -/
@[expose] def crsSimCommitDecoder : Decoder encCRSSimCommit :=
  (Decoder.pair crsCommitMsgDecoder Decoder.nat).map
    (fun (msg, rand) => { msg := msg, rand := rand }) (fun sc => (sc.msg, sc.rand))
    (fun _ => rfl) (fun _ => rfl)

/-- Bijective payload representation of `CRSSimRec` as `Bool ⊕ Option CRSCommitMsg`
(`waiting ↦ inl false`, `opened ↦ inl true`, `committed c? ↦ inr c?`). -/
@[expose] def CRSSimRec.equivSum : CRSSimRec ≃ Bool ⊕ Option CRSCommitMsg where
  toFun
    | .waiting => .inl false
    | .opened => .inl true
    | .committed c? => .inr c?
  invFun
    | .inl false => .waiting
    | .inl true => .opened
    | .inr c? => .committed c?
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- Binary encoding of a `CRSSimRec` via `encSum encBool (encSilentOption encCRSCommitMsg)`:
`waiting ↦ [false, false]`, `opened ↦ [false, true]`, `committed none ↦ [true]` and
`committed (some c) ↦ true :: true :: encCRSCommitMsg c`. -/
@[expose] def encCRSSimRec : CRSSimRec ↪ List Bool :=
  CRSSimRec.equivSum.toEmbedding.trans (encSum encBool (encSilentOption encCRSCommitMsg))

/-- `encCRSSimRec` encodes `CRSSimRec.waiting` as `[false, false]`. -/
@[simp] theorem encCRSSimRec_waiting : encCRSSimRec .waiting = [false, false] := rfl

/-- `encCRSSimRec` encodes `CRSSimRec.opened` as `[false, true]`. -/
@[simp] theorem encCRSSimRec_opened : encCRSSimRec .opened = [false, true] := rfl

/-- `encCRSSimRec` encodes `CRSSimRec.committed c?` as
`true :: encSilentOption encCRSCommitMsg c?`. -/
@[simp] theorem encCRSSimRec_committed (c? : Option CRSCommitMsg) :
    encCRSSimRec (.committed c?) = true :: encSilentOption encCRSCommitMsg c? := rfl

/-- The encoded length of a `CRSSimRec` constructor. -/
theorem length_encCRSSimRec (r : CRSSimRec) :
    (encCRSSimRec r).length = match r with
      | .waiting => 2
      | .opened => 2
      | .committed none => 1
      | .committed (some c) => (encCRSCommitMsg c).length + 2 := by
  rcases r with _ | (_ | c) | _ <;> rfl

/-- Wrapping a computed optional commitment as `CRSSimRec.committed` is computable in polynomial
time into `encCRSSimRec`. -/
@[fun_prop] theorem computableInPolyTime_crsSimRec_committed {α : Type}
    {enc : α ↪ List Bool} {c : α → Option CRSCommitMsg}
    (hc : ComputableInPolyTime c enc (encSilentOption encCRSCommitMsg)) :
    ComputableInPolyTime (fun a => CRSSimRec.committed (c a)) enc encCRSSimRec :=
  ((ComputableInPolyTime.sumInr encBool _).comp hc).of_enc_eq fun _ => rfl

/-- Viewing a computed `CRSSimRec` through `CRSSimRec.equivSum` is computable in polynomial time
from `encCRSSimRec`. -/
@[fun_prop] theorem computableInPolyTime_crsSimRec_equivSum {α : Type} {enc : α ↪ List Bool}
    {r : α → CRSSimRec} (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => CRSSimRec.equivSum (r a)) enc
      (encSum encBool (encSilentOption encCRSCommitMsg)) :=
  hr.of_enc_eq fun _ => rfl

/-- Total polynomial-time decoder for `encCRSSimRec`. -/
@[expose] def crsSimRecDecoder : Decoder encCRSSimRec :=
  (Decoder.sum Decoder.bool (Decoder.option crsCommitMsgDecoder)).mapEquiv CRSSimRec.equivSum

/-- Binary encoding of a `CRSSimState` in declaration field order: the exponents `x` and `s` in
**binary** (`encNat`), the four words `wh`, `wu`, `wv`, `wDelta` raw, `simCommit` by
`encSilentOption encCRSSimCommit`, `recState` by `encCRSSimRec`, and `extracted` by
`encSilentOption encBool`; every field framed except the last. -/
enc_structure encCRSSimState : CRSSimState where
  x : encNat, s : encNat, wh : encBits, wu : encBits, wv : encBits, wDelta : encBits,
  simCommit : (encSilentOption encCRSSimCommit), recState : encCRSSimRec,
  extracted : (encSilentOption encBool)

/-- Total polynomial-time decoder for `encCRSSimState`. -/
@[expose] def crsSimStateDecoder : Decoder encCRSSimState :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair (Decoder.option crsSimCommitDecoder)
        (Decoder.pair crsSimRecDecoder (Decoder.option Decoder.bool))))))))).map
    (fun (x, s, wh, wu, wv, wDelta, simCommit, recState, extracted) =>
      { x := x, s := s, wh := wh, wu := wu, wv := wv, wDelta := wDelta,
        simCommit := simCommit, recState := recState, extracted := extracted })
    (fun st => (st.x, st.s, st.wh, st.wu, st.wv, st.wDelta, st.simCommit, st.recState,
      st.extracted))
    (fun _ => rfl) (fun _ => rfl)

/-- `WordCodec` for `CRSSimState` backed by `encCRSSimState` and `crsSimStateDecoder`, used by the
certificate of `crsCommitSim` at every security parameter and corruption set. -/
abbrev crsSimWordCodec : WordCodec CRSSimState :=
  WordCodec.ofDecoder crsSimStateDecoder

/-! ### Shared simulator shape tags, reply encoding, and sanitizer bounds -/

namespace CRSCommitmentInternal

/-- Receiver record of a sanitized simulator state, dropping any committed message whose bit
lengths exceed `B` (`¬ (c.c₁.length ≤ B ∧ c.c₂.length ≤ B)`) to `.committed none`. -/
@[expose] def sanitizeRec (B : ℕ) : CRSSimRec → CRSSimRec
  | .committed (some c) =>
    if c.c₁.length ≤ B ∧ c.c₂.length ≤ B then .committed (some c) else .committed none
  | other => other

/-- Sanitizing a receiver record `CRSSimRec` is computable in polynomial time on `encCRSSimRec`. -/
@[fun_prop] theorem computableInPolyTime_sanitizeRec {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {r : α → CRSSimRec}
    (hB : ComputableInPolyTime B enc encUnary) (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => sanitizeRec (B a) (r a)) enc encCRSSimRec := by
  have h : ComputableInPolyTime
      (fun a => (CRSSimRec.equivSum (r a)).elim
        (fun b => (Sum.inl b : Bool ⊕ Option CRSCommitMsg))
        fun o => Sum.inr (o.elim none fun c =>
          if c.c₁.length ≤ B a ∧ c.c₂.length ≤ B a then some c else none))
      enc (encSum encBool (encSilentOption encCRSCommitMsg)) := by
    fun_prop
  exact h.of_enc_eq fun a => by
    rcases r a with _ | (_ | c) | _ <;> try rfl
    simp only [sanitizeRec, CRSSimRec.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Option.elim_some]
    split_ifs <;> rfl

/-- Every sanitized simulated commitment satisfies the clamp bound `B` and modulus `q`. -/
theorem simCommit_sanitize_fits {B q : ℕ} (hq : 0 < q) {oc : Option CRSSimCommit}
    {sc : CRSSimCommit}
    (h : (oc.map fun sc =>
      { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
        rand := sc.rand % q }) = some sc) :
    (sc.msg.c₁.length ≤ B ∧ sc.msg.c₂.length ≤ B) ∧ sc.rand < q := by
  cases oc with
  | none => simp at h
  | some sc₀ =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨⟨length_clampWord_le _ _, length_clampWord_le _ _⟩, Nat.mod_lt _ hq⟩

/-- Encoded length bound for a sanitized optional simulated commitment. -/
theorem length_encOption_simCommit_sanitize_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (oc : Option CRSSimCommit) :
    (encSilentOption encCRSSimCommit
      (oc.map fun sc =>
        { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
          rand := sc.rand % q })).length ≤
      6 * B + (encNat q).length + 4 := by
  cases oc with
  | none => simp
  | some sc =>
    have h₁ := length_clampWord_le B sc.msg.c₁
    have h₂ := length_clampWord_le B sc.msg.c₂
    have hr := length_encNat_mono (Nat.mod_lt sc.rand hq).le
    simp only [Option.map_some, encSilentOption_some, List.length_cons,
      encCRSSimCommit_apply, encCRSSimCommitFields, length_encProd, length_encCRSCommitMsg]
    omega

/-- Encoded length bound for a sanitized simulator receiver record `sanitizeRec B r`. -/
theorem length_encCRSSimRec_sanitize_le (B : ℕ) (r : CRSSimRec) :
    (encCRSSimRec (sanitizeRec B r)).length ≤ 3 * B + 3 := by
  rcases r with _ | (_ | c) | _ <;> simp only [sanitizeRec]
  · simp only [length_encCRSSimRec]
    omega
  · simp only [length_encCRSSimRec]
    omega
  · split_ifs with h
    · simp only [length_encCRSSimRec, length_encCRSCommitMsg]
      omega
    · simp only [length_encCRSSimRec]
      omega
  · simp only [length_encCRSSimRec]
    omega

/-- Encoded length bound for opening randomness `if b then (r + q - s) % q else r` when `r < q`.
-/
theorem length_encNat_openRand_le {q : ℕ} (b : Bool) {r : ℕ} (hr : r < q) (s : ℕ) :
    (encNat (if b then (r + q - s) % q else r)).length ≤ (encNat q).length := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact length_encNat_mono hr.le
  · simp only [↓reduceIte]
    exact length_encNat_mono (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)).le

/-- The constructor of a query of the real CRS commitment network port. -/
inductive QShape : Type
  | party | readCommit | readOpen | deliverCommit | deliverOpen | crsParty (i : Fin 2) | crsBack
  deriving DecidableEq, Fintype

/-- The constructor of the receiver record of a sanitized simulator state. -/
inductive RecShape : Type
  | waiting | committedNone | committedSome | opened
  deriving DecidableEq

instance : Fintype RecShape :=
  ⟨{.waiting, .committedNone, .committedSome, .opened}, fun k => by cases k <;> simp⟩

/-- Shape tag of a `CRSSimRec` receiver record. -/
@[expose] def recShape : CRSSimRec → RecShape
  | .waiting => .waiting
  | .committed none => .committedNone
  | .committed (some _) => .committedSome
  | .opened => .opened

/-- The commitment stored in a receiver record, or a default empty pair. -/
@[expose] def recMsg : CRSSimRec → CRSCommitMsg
  | .committed (some c) => c
  | _ => { c₁ := [], c₂ := [] }

/-- Extracting the commitment stored in a `CRSSimRec` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_recMsg {α : Type} {enc : α ↪ List Bool}
    {r : α → CRSSimRec} (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => recMsg (r a)) enc encCRSCommitMsg := by
  have h : ComputableInPolyTime
      (fun a => (CRSSimRec.equivSum (r a)).elim
        (fun _ => ({ c₁ := [], c₂ := [] } : CRSCommitMsg))
        fun o => o.getD { c₁ := [], c₂ := [] }) enc encCRSCommitMsg := by
    fun_prop
  exact h.of_enc_eq fun a => by rcases r a with _ | (_ | c) | _ <;> rfl

/-- Extracting `recShape` from a `CRSSimRec` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_recShape {α : Type} {enc : α ↪ List Bool}
    {r : α → CRSSimRec} (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => recShape (r a)) enc (encFinite RecShape) := by
  have h : ComputableInPolyTime
      (fun a => (CRSSimRec.equivSum (r a)).elim
        (fun b => if b then RecShape.opened else RecShape.waiting)
        fun o => if o.isSome then RecShape.committedSome else RecShape.committedNone)
      enc (encFinite RecShape) := by
    fun_prop
  exact h.of_enc_eq fun a => by rcases r a with _ | (_ | c) | _ <;> rfl

/-- The shapes that select the straight-line program of a simulator activation. -/
structure SimTag where
  /-- Corrupted party set (`Finset (Fin 2)`). -/
  corrupted : Finset (Fin 2)
  /-- Request shape tag (`QShape`). -/
  qShape : QShape
  /-- Whether a simulated commitment has been recorded (`Bool`). -/
  hasCommit : Bool
  /-- Receiver state shape (`RecShape`). -/
  recShape : RecShape

instance : Finite SimTag :=
  Finite.of_injective (fun t => (t.corrupted, t.qShape, t.hasCommit, t.recShape))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl

noncomputable section

/-- Bit-for-bit encoding of `SimTag` matching
`encProd (encFinite (Finset (Fin 2)))` over `(encFinite QShape, encBool, encFinite RecShape)`:
framed `corrupted`, framed `qShape`, framed `hasCommit`, then `recShape`. -/
enc_structure encSimTag : SimTag where
  corrupted : (encFinite (Finset (Fin 2))),
  qShape : (encFinite QShape),
  hasCommit : encBool,
  recShape : (encFinite RecShape)

end

/-- The reply encoding of `crsCommitRealNetPort` written as a nested `encSum` in 4-branch order:
- `false :: _` encodes `fcomPartyPort.reply` (`Option CommitmentOutput`),
- `true :: false :: _` encodes `crsCommitRawNetPort.reply` (`CRSCommitNetR`),
- `true :: true :: false :: _` encodes `crsPartyPort 2 crsTripleDecoder`'s `Option CRSTriple` via
  `encSilentOption encCRSTriple` (`none ↦ []`, `some x ↦ true :: encCRSTriple x`),
- `true :: true :: true :: _` encodes `crsBackPort crsTripleDecoder`'s `CRSTriple`
  (`encCRSTriple`). -/
abbrev realReplyEnc : RoutedNetR CommitmentOutput CRSCommitFullNetR ↪ List Bool :=
  encSum fcomPartyPort.reply
    (encSum crsCommitRawNetPort.reply (encSum (encSilentOption encCRSTriple) encCRSTriple))

end CRSCommitmentInternal

open CRSCommitmentInternal

/-! ### Lowered typed programs of the simulator -/

noncomputable section

private abbrev IdealQ : Type := RoutedNetQ 2 CommitmentInput CommitmentBackdoor
private abbrev IdealR : Type := RoutedNetR CommitmentOutput (Option CommitmentOutput)
private abbrev RealQ : Type := RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ
private abbrev RealR : Type := RoutedNetR CommitmentOutput CRSCommitFullNetR

private abbrev idealI : WordInterface (netSpec IdealQ IdealR) :=
  WordInterface.net fcomIdealNetPort

/-! ### Polynomial-time facts for the pieces of an activation -/

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

private theorem sanitizeSimState_eq (B q : ℕ) (st : CRSSimState) :
    sanitizeSimState B q st =
      { x := st.x % q, s := st.s % q, wh := clampWord B st.wh, wu := clampWord B st.wu,
        wv := clampWord B st.wv, wDelta := clampWord B st.wDelta,
        simCommit := st.simCommit.map fun sc =>
          { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
            rand := sc.rand % q }
        recState := sanitizeRec B st.recState, extracted := st.extracted } := by
  rcases st with ⟨_, _, _, _, _, _, _, _ | (_ | _) | _, _⟩ <;> rfl

@[local fun_prop] private theorem computableInPolyTime_sanitizeSimState {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → CRSSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => sanitizeSimState (B a) (q a) (st a)) enc encCRSSimState := by
  simp only [sanitizeSimState_eq]
  fun_prop

/-! ### Shapes of a query and of a state -/

private def qShape : RealQ → QShape :=
  Sum.elim (fun _ => .party) (Sum.elim (fun q => match q with
    | .readCommit => .readCommit
    | .readOpen => .readOpen
    | .deliverCommit _ => .deliverCommit
    | .deliverOpen _ => .deliverOpen)
    (Sum.elim (fun p => .crsParty p.1) (fun _ => .crsBack)))

private def queryCommit : RealQ → CRSCommitMsg :=
  Sum.elim (fun _ => { c₁ := [], c₂ := [] }) (Sum.elim (fun q => match q with
    | .readCommit => { c₁ := [], c₂ := [] }
    | .readOpen => { c₁ := [], c₂ := [] }
    | .deliverCommit c => c
    | .deliverOpen _ => { c₁ := [], c₂ := [] })
    (Sum.elim (fun _ => { c₁ := [], c₂ := [] }) (fun _ => { c₁ := [], c₂ := [] })))

private def queryOpen : RealQ → CRSOpenMsg :=
  Sum.elim (fun _ => { bit := false, rand := 0 }) (Sum.elim (fun q => match q with
    | .readCommit => { bit := false, rand := 0 }
    | .readOpen => { bit := false, rand := 0 }
    | .deliverCommit _ => { bit := false, rand := 0 }
    | .deliverOpen o => o)
    (Sum.elim (fun _ => { bit := false, rand := 0 }) (fun _ => { bit := false, rand := 0 })))

/-- A query of the shape `kq` with the payloads `c` and `o`. -/
private def mkQ : QShape → CRSCommitMsg → CRSOpenMsg → RealQ
  | .party, _, _ => .inl (0, .query)
  | .readCommit, _, _ => .inr (.inl .readCommit)
  | .readOpen, _, _ => .inr (.inl .readOpen)
  | .deliverCommit, c, _ => .inr (.inl (.deliverCommit c))
  | .deliverOpen, _, o => .inr (.inl (.deliverOpen o))
  | .crsParty i, _, _ => .inr (.inr (.inl (i, ())))
  | .crsBack, _, _ => .inr (.inr (.inr ()))

/-- The simulated commitment stored in a state, or a default. -/
private def simCommitOf (st : CRSSimState) : CRSSimCommit :=
  st.simCommit.getD { msg := { c₁ := [], c₂ := [] }, rand := 0 }

/-- The simulated commitment stored in a state, sanitized. -/
private def sanCommitOf (B q : ℕ) (st : CRSSimState) : CRSSimCommit :=
  { msg := { c₁ := clampWord B (simCommitOf st).msg.c₁
             c₂ := clampWord B (simCommitOf st).msg.c₂ }
    rand := (simCommitOf st).rand % q }

/-- The commitment stored in the receiver record of a state, clamped. -/
private def recMsgOf (B : ℕ) (st : CRSSimState) : CRSCommitMsg :=
  { c₁ := clampWord B (recMsg st.recState).c₁, c₂ := clampWord B (recMsg st.recState).c₂ }

private def fixCommit : Bool → CRSSimState → Option CRSSimCommit
  | true, st => some (simCommitOf st)
  | false, _ => none

private def fixRec (B : ℕ) : RecShape → CRSSimState → CRSSimRec
  | .waiting, _ => .waiting
  | .committedNone, _ => .committed none
  | .committedSome, st => .committed (some (recMsgOf B st))
  | .opened, _ => .opened

private theorem fixRec_waiting (B : ℕ) (st : CRSSimState) :
    fixRec B .waiting st = .waiting := rfl

private theorem fixRec_committedNone (B : ℕ) (st : CRSSimState) :
    fixRec B .committedNone st = .committed none := rfl

private theorem fixRec_committedSome (B : ℕ) (st : CRSSimState) :
    fixRec B .committedSome st = .committed (some (recMsgOf B st)) := rfl

private theorem fixRec_opened (B : ℕ) (st : CRSSimState) : fixRec B .opened st = .opened := rfl

/-- The state `st` with its two optional parts forced into the shapes `b` and `k`. -/
private def fixSt (B : ℕ) (b : Bool) (k : RecShape) (st : CRSSimState) : CRSSimState :=
  { st with simCommit := fixCommit b st, recState := fixRec B k st }

private theorem simCommit_sanitize_fixSt_true (B q : ℕ) (k : RecShape) (st : CRSSimState) :
    (sanitizeSimState B q (fixSt B true k st)).simCommit = some (sanCommitOf B q st) := rfl

private theorem simCommit_sanitize_fixSt_false (B q : ℕ) (k : RecShape) (st : CRSSimState) :
    (sanitizeSimState B q (fixSt B false k st)).simCommit = none := rfl

private theorem recState_sanitize_fixSt (B q : ℕ) (b : Bool) (k : RecShape) (st : CRSSimState) :
    (sanitizeSimState B q (fixSt B b k st)).recState = fixRec B k st := by
  cases k
  · rfl
  · rfl
  · exact ite_eq_left ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩
  · rfl

@[local fun_prop] private theorem computableInPolyTime_sanCommitOf {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → CRSSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => sanCommitOf (B a) (q a) (st a)) enc encCRSSimCommit := by
  unfold sanCommitOf simCommitOf
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_recMsgOf {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {st : α → CRSSimState}
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => recMsgOf (B a) (st a)) enc encCRSCommitMsg := by
  unfold recMsgOf
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixSt {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {st : α → CRSSimState} (b : Bool) (k : RecShape)
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => fixSt (B a) b k (st a)) enc encCRSSimState := by
  cases b <;> cases k <;> simp only [fixSt, fixCommit, fixRec, simCommitOf] <;> fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixRec {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {st : α → CRSSimState} (k : RecShape)
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => fixRec (B a) k (st a)) enc encCRSSimRec := by
  cases k <;> simp only [fixRec] <;> fun_prop

/-! ### The activation as a family of straight-line programs -/

/-- Everything one activation reads, as a record. -/
private structure SimFrame (F : PrimeOrderGroupFamily) : Type where
  secParam : ℕ
  lim : ℕ
  desc : F.Desc
  corrupted : Finset (Fin 2)
  shape : QShape
  c : CRSCommitMsg
  o : CRSOpenMsg
  st : CRSSimState

private enc_structure encSimFrame (F : PrimeOrderGroupFamily) : SimFrame F where
  secParam : encUnary, lim : encUnary, desc : F.encDesc,
  corrupted : (encFinite (Finset (Fin 2))), shape : (encFinite QShape), c : encCRSCommitMsg,
  o : encCRSOpenMsg, st : encCRSSimState

/-- One activation of the simulator on a frame, with the query and the state forced into the
shapes `kq`, `b` and `k`. -/
private def simBranch (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : QShape) (b : Bool) (k : RecShape) (fr : SimFrame F) :
    ProbOracleComp (netSpec IdealQ IdealR) (RealR × CRSSimState) :=
  ((crsCommitSimWith F fr.desc C (F.sampleExp fr.secParam fr.desc)
    (F.sampleExp fr.secParam fr.desc)).handle (mkQ kq fr.c fr.o)).run
      (fixSt (F.elemLenBound fr.desc) b k fr.st)

private theorem computableInPolyTime_commitQuery {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (0, .commit (b a)) : IdealQ)) enc
      fcomIdealNetPort.query :=
  (ComputableInPolyTime.of_finite
    fun b : Bool => (Sum.inl (0, .commit b) : IdealQ)).comp hb

/-- Certify a straight-line program of the simulator step by step. -/
local macro "low_steps" : tactic => `(tactic|
  repeat' first
    | (with_reducible refine fcomIdealNetPort.lowerWith_pure ?_; fun_prop)
    | (with_reducible refine fcomIdealNetPort.lowerWith_cond ?_ ?_ ?_; fun_prop)
    | (with_reducible refine fcomIdealNetPort.lowerWith_ite ?_ ?_ ?_; fun_prop)
    | (with_reducible
         refine fcomIdealNetPort.lowerWith_sampleBind
           (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_) ?_
       fun_prop; fun_prop)
    | (have := finite_commitmentOutput
       with_reducible refine fcomIdealNetPort.lowerWith_queryThen ?_ ?_ ?_
       fun_prop; fun_prop)
    | (have := finite_commitmentOutput
       with_reducible
         refine fcomIdealNetPort.lowerWith_queryThen ?_
           (computableInPolyTime_commitQuery ?_) ?_
       fun_prop; fun_prop)
    | (have := finite_commitmentOutput
       with_reducible refine fcomIdealNetPort.lowerWith_queryBind ?_ ?_ fun r => ?_
       fun_prop; fun_prop
       rcases r with (_ | _ | (_ | _)) | (_ | _ | (_ | _)) <;> dsimp only))

/-- One activation on forced shapes is a certified straight-line program. -/
private abbrev LowBranch (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (kq : QShape)
    (b : Bool) (k : RecShape) : Prop :=
  IsOraclePPTOn (Operation := Unit) (encSimFrame F) (encProd realReplyEnc encCRSSimState)
    (fun fr => ProbOracleComp.lowerWith idealI fr.lim (simBranch F C kq b k fr))

/-- Unfold one activation on forced shapes to its straight-line program. -/
local macro "sim_unfold" : tactic => `(tactic|
  simp only [LowBranch, simBranch, crsCommitSimWith, StateT.run, mkQ, fixRec_waiting,
    fixRec_committedNone, fixRec_committedSome, fixRec_opened, simCommit_sanitize_fixSt_true,
    simCommit_sanitize_fixSt_false, recState_sanitize_fixSt])

private theorem lowBranch_party (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .party b k := by
  sim_unfold
  low_steps

private theorem lowBranch_crsParty (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (i : Fin 2)
    (b : Bool) (k : RecShape) : LowBranch F C (.crsParty i) b k := by
  sim_unfold
  low_steps

private theorem lowBranch_crsBack (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .crsBack b k := by
  sim_unfold
  low_steps

private theorem lowBranch_readCommit (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .readCommit b k := by
  cases b <;> sim_unfold <;> low_steps

private theorem lowBranch_readOpen (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .readOpen b k := by
  cases b <;> sim_unfold <;> low_steps

private theorem lowBranch_deliverCommit (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (b : Bool) (k : RecShape) : LowBranch F C .deliverCommit b k := by
  cases b <;> cases k <;> sim_unfold <;> low_steps

private theorem lowBranch_deliverOpen (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (b : Bool) (k : RecShape) : LowBranch F C .deliverOpen b k := by
  cases b <;> cases k <;> sim_unfold <;> low_steps

private theorem lowBranch (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (kq : QShape)
    (b : Bool) (k : RecShape) : LowBranch F C kq b k := by
  cases kq
  exacts [lowBranch_party F C b k, lowBranch_readCommit F C b k, lowBranch_readOpen F C b k,
    lowBranch_deliverCommit F C b k, lowBranch_deliverOpen F C b k, lowBranch_crsParty F C _ b k,
    lowBranch_crsBack F C b k]

/-! ### Dispatch on the shapes of the request and of the state -/

@[local fun_prop] private theorem computableInPolyTime_qShape {α : Type} {enc : α ↪ List Bool}
    {q : α → RealQ} (hq : ComputableInPolyTime q enc crsCommitRealNetPort.query) :
    ComputableInPolyTime (fun a => qShape (q a)) enc (encFinite QShape) :=
  (computableInPolyTime_crsCommitRealNetPort_query_elim (out := encFinite QShape)
    (.const QShape.party)
    (computableInPolyTime_crsCommitRawNetPort_query_elim QShape.readCommit QShape.readOpen
      (.const QShape.deliverCommit) (.const QShape.deliverOpen))
    (.of_finite fun p : Fin 2 × Unit => QShape.crsParty p.1) (.const QShape.crsBack)).comp hq

@[local fun_prop] private theorem computableInPolyTime_queryCommit {α : Type}
    {enc : α ↪ List Bool} {q : α → RealQ}
    (hq : ComputableInPolyTime q enc crsCommitRealNetPort.query) :
    ComputableInPolyTime (fun a => queryCommit (q a)) enc encCRSCommitMsg :=
  let d : CRSCommitMsg := { c₁ := [], c₂ := [] }
  (computableInPolyTime_crsCommitRealNetPort_query_elim (.const d)
    (computableInPolyTime_crsCommitRawNetPort_query_elim d d .id' (.const d))
    (.const d) (.const d)).comp hq

@[local fun_prop] private theorem computableInPolyTime_queryOpen {α : Type}
    {enc : α ↪ List Bool} {q : α → RealQ}
    (hq : ComputableInPolyTime q enc crsCommitRealNetPort.query) :
    ComputableInPolyTime (fun a => queryOpen (q a)) enc encCRSOpenMsg :=
  let d : CRSOpenMsg := { bit := false, rand := 0 }
  (computableInPolyTime_crsCommitRealNetPort_query_elim (.const d)
    (computableInPolyTime_crsCommitRawNetPort_query_elim d d (.const d) .id')
    (.const d) (.const d)).comp hq

private def simTag (F : PrimeOrderGroupFamily) (fr : SimFrame F) : SimTag :=
  ⟨fr.corrupted, fr.shape, fr.st.simCommit.isSome,
    recShape (sanitizeSimState (F.elemLenBound fr.desc) (F.order fr.desc) fr.st).recState⟩

private theorem isOraclePPTOn_simBranch_simTag (F : PrimeOrderGroupFamily) :
    IsOraclePPTOn (encSimFrame F) (encProd realReplyEnc encCRSSimState)
      (fun fr => ProbOracleComp.lowerWith idealI fr.lim
        (simBranch F (simTag F fr).corrupted (simTag F fr).qShape (simTag F fr).hasCommit
          (simTag F fr).recShape fr)) :=
  IsOraclePPTOn.finite_cases
    (tagEncoding := encSimTag)
    (tag := simTag F)
    (branch := fun t fr => ProbOracleComp.lowerWith idealI fr.lim
      (simBranch F t.corrupted t.qShape t.hasCommit t.recShape fr))
    (by
      unfold simTag
      fun_prop)
    fun t => lowBranch F t.corrupted t.qShape t.hasCommit t.recShape

/-- The frame of an activation with parameter `p`, request `q` and state `st`. -/
private def simFrame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (p : PPTParam 2) (q : RealQ)
    (st : CRSSimState) : SimFrame F :=
  { secParam := p.secParam, lim := p.replyBound, desc := d p.secParam, corrupted := p.corrupted,
    shape := qShape q, c := queryCommit q, o := queryOpen q, st := st }

private theorem sanitizeSimState_fixSt (B q : ℕ) (st : CRSSimState) :
    sanitizeSimState B q
        (fixSt B st.simCommit.isSome (recShape (sanitizeSimState B q st).recState) st) =
      sanitizeSimState B q st := by
  rcases st with ⟨x, s, wh, wu, wv, wD, _ | sc, _ | (_ | c) | _, ext⟩ <;> try rfl
  all_goals
    by_cases h : c.c₁.length ≤ B ∧ c.c₂.length ≤ B
    · simp [sanitizeSimState, fixSt, fixRec, fixCommit, recShape, recMsgOf, recMsg, simCommitOf,
        clampWord, h]
    · simp [sanitizeSimState, fixSt, fixRec, fixCommit, recShape, simCommitOf, h]

private theorem simBranch_simFrame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) (q : RealQ) (st : CRSSimState) :
    simBranch F (simTag F (simFrame F d p q st)).corrupted (simTag F (simFrame F d p q st)).qShape
        (simTag F (simFrame F d p q st)).hasCommit (simTag F (simFrame F d p q st)).recShape
        (simFrame F d p q st) =
      ((crsCommitSim F d p.secParam p.corrupted).handle q).run st := by
  have hq (C : Finset (Fin 2)) (sI sR : ProbComp ℕ) :
      (crsCommitSimWith F (d p.secParam) C sI sR).handle
          (mkQ (qShape q) (queryCommit q) (queryOpen q)) =
        (crsCommitSimWith F (d p.secParam) C sI sR).handle q := by
    rcases q with _ | (_ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl
  simp only [simBranch, simTag, simFrame, crsCommitSim, hq]
  simp only [crsCommitSimWith, StateT.run, sanitizeSimState_fixSt]

/-- One word-level activation of `crsCommitSim F d` over `fcomIdealNetPort` and
`crsCommitRealNetPort`, with its state presented by `crsSimWordCodec`, is uniform strict oracle
PPT in the activation parameter, the request word and the state word, when the group descriptions
`d κ` are computable in polynomial time from the unary security parameter (#8377, #5293;
static-corruption, pull-based word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_handle_isOraclePPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net crsCommitRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (crsCommitSim F d) (WordInterface.net fcomIdealNetPort)
        (WordInterface.net crsCommitRealNetPort) (fun _ _ => crsSimWordCodec) x.1 x.2.1 x.2.2) := by
  have hframe : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        simFrame F d x.1 (crsCommitRealNetPort.queryDecoder.decode x.2.1.2)
          (crsSimStateDecoder.decode x.2.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encSimFrame F) := by
    realize_ppt [simFrame, encHandlerCall]
  refine (((isOraclePPTOn_simBranch_simTag F).map
    (f := fun y : RealR × CRSSimState => (realReplyEnc y.1, encCRSSimState y.2))
    (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits) fun _ => rfl)).preprocess
    hframe).congr fun x _ _ _ => ?_
  simp only [simBranch_simFrame, wordHandle]
  rfl

/-- Initializing `crsCommitSim F d` and encoding the initial state with `crsSimWordCodec` is
uniform strict PPT in the activation parameter, when the group descriptions `d κ` are computable
in polynomial time from the unary security parameter (#8377, #5293; static-corruption, pull-based
word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_init_isPPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => crsSimWordCodec.enc <$> (crsCommitSim F d p.secParam p.corrupted).init) := by
  realize_ppt [crsCommitSim, crsCommitSimWith, crsSimWordCodec]

end

end Cslib.Crypto.Protocols.UC
