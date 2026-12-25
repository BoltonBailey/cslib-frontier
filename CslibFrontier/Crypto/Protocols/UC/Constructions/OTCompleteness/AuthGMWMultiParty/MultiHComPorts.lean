/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHCom
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Binary Word Ports for Multi-Party Homomorphic Commitment `fMultiHCom`

Defines total, polynomial-time-decodable binary `WordPort` presentations for the `n`-party globally
consistent XOR-homomorphic bit-commitment functionality `fMultiHCom n cap`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWMultiParty/MultiHCom.lean`),
consumed by the word-state counterpart and strict-PPT certificate `fMultiHComWord` in
`AuthGMWMultiParty.MultiHComWordState` (#1212).

Slot indices use binary `encNat` (`Decoder.nat`), index lists use framed `encList encNat`
(`Decoder.list Decoder.nat`), and party indices in `Fin n` use unary `encFinEnum (Fin n)`
(`WordPort.finDecoder n`), as in `HomomorphicCommitment.Ports`. No `Decoder.finite` truncation is
used. The sum equivalences of the `n`-indexed wire types are pattern tables (`port_equiv%`).

## Boundary cases (`n = 0`, `n = 1`, `n = 2`)

* `n = 0`: the encodings `encMultiHComInput`, `encMultiHComOutput`, and `encMultiHComBackdoor` are
  defined, but `MultiHComBackdoor 0` is empty, so no `WordPort` with a total query decoder exists
  for it (checked below). The ports therefore assume `[NeZero n]`.
* `n = 1`: both ports exist; every sender index decodes to `0 : Fin 1`.
* `n = 2`: both ports exist, with an explicit sender index in place of the implicit peer of
  `fHCom2`.

## Model boundary

These codecs live in this library's static-corruption, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComInputEquiv`, `encMultiHComInput`, `multiHComInputDecoder`,
  `multiHComOutputEquiv`, `encMultiHComOutput`, `multiHComOutputDecoder`,
  `multiHComBackdoorEquiv`, `encMultiHComBackdoor`, `multiHComBackdoorDecoder`: sum equivalences,
  binary encodings, and total decoders for the `fMultiHCom` wire types.
* `Cslib.Crypto.Protocols.UC.multiHComIn`, `multiHComPartyPort`, `multiHComBackPort`: per-party,
  `n`-party, and backdoor word ports for `fMultiHCom n cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.encMultiHComInput_elim_polyTime`,
  `Cslib.Crypto.Protocols.UC.encMultiHComBackdoor_elim_polyTime`: polynomial-time case analysis on
  requests.
* `Cslib.Crypto.Protocols.UC.computable_multiHComInput_commit`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComInput_openLin`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComInput_queryCommit`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComInput_queryOpen`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComOutput_committed`,
  `Cslib.Crypto.Protocols.UC.computable_multiHComOutput_openedLin`: polynomial-time input and
  output constructors.
* `Cslib.Crypto.Protocols.UC.length_reply_multiHComPartyPort_le`,
  `Cslib.Crypto.Protocols.UC.length_reply_multiHComBackPort_le`: every `fMultiHCom n cap` reply
  encodes in at most twice its request length plus `4` bits, in every state.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs and total decoders for `fMultiHCom` wire types -/

/-- Sum equivalence for `MultiHComInput n`, in constructor order. -/
@[expose] def multiHComInputEquiv (n : ℕ) :
    MultiHComInput n ≃ (ℕ × Bool) ⊕ (List ℕ ⊕ ((Fin n × ℕ) ⊕ (Fin n × List ℕ))) :=
  port_equiv% (MultiHComInput n ≃
      (ℕ × Bool) ⊕ (List ℕ ⊕ ((Fin n × ℕ) ⊕ (Fin n × List ℕ))))
    | .commit id b <=> .inl (id, b)
    | .openLin ids <=> .inr (.inl ids)
    | .queryCommit sender id <=> .inr (.inr (.inl (sender, id)))
    | .queryOpen sender ids <=> .inr (.inr (.inr (sender, ids)))

/-- Encoding of the constructor payloads of `MultiHComInput n`: binary `encNat`, framed
`encList encNat`, and unary `Fin n` fields. -/
abbrev encMultiHComInputPayload (n : ℕ) :=
  encSum (encProd encNat encBool) (encSum (encList encNat)
    (encSum (encProd (encFinEnum (Fin n)) encNat)
      (encProd (encFinEnum (Fin n)) (encList encNat))))

/-- Binary encoding of `MultiHComInput n` through `multiHComInputEquiv n`. -/
@[expose] def encMultiHComInput (n : ℕ) : MultiHComInput n ↪ List Bool :=
  (multiHComInputEquiv n).toEmbedding.trans (encMultiHComInputPayload n)

/-- `encMultiHComInput n` encodes the constructor payload. -/
theorem encMultiHComInput_apply {n : ℕ} (x : MultiHComInput n) :
    encMultiHComInput n x = encMultiHComInputPayload n (multiHComInputEquiv n x) := rfl

/-- Total decoder for `encMultiHComInput n` (`n ≥ 1`). -/
@[expose] def multiHComInputDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComInput n) :=
  ((Decoder.nat.pair Decoder.bool).sum ((Decoder.list Decoder.nat).sum
    (((WordPort.finDecoder n).pair Decoder.nat).sum
      ((WordPort.finDecoder n).pair (Decoder.list Decoder.nat))))).mapEquiv (multiHComInputEquiv n)

/-- Sum equivalence for `MultiHComOutput n`, in constructor order. -/
@[expose] def multiHComOutputEquiv (n : ℕ) :
    MultiHComOutput n ≃ (Fin n × ℕ) ⊕ ((Fin n × List ℕ × Bool) ⊕ Unit) :=
  port_equiv% (MultiHComOutput n ≃ (Fin n × ℕ) ⊕ ((Fin n × List ℕ × Bool) ⊕ Unit))
    | .committed sender id <=> .inl (sender, id)
    | .openedLin sender ids val <=> .inr (.inl (sender, ids, val))
    | .aborted <=> .inr (.inr ())

/-- Encoding of the constructor payloads of `MultiHComOutput n`: binary `encNat`, framed
`encList encNat`, and unary `Fin n` fields. -/
abbrev encMultiHComOutputPayload (n : ℕ) :=
  encSum (encProd (encFinEnum (Fin n)) encNat)
    (encSum (encProd (encFinEnum (Fin n)) (encProd (encList encNat) encBool)) encUnit)

/-- Binary encoding of `MultiHComOutput n` through `multiHComOutputEquiv n`. -/
@[expose] def encMultiHComOutput (n : ℕ) : MultiHComOutput n ↪ List Bool :=
  (multiHComOutputEquiv n).toEmbedding.trans (encMultiHComOutputPayload n)

/-- `encMultiHComOutput n` encodes the constructor payload. -/
theorem encMultiHComOutput_apply {n : ℕ} (x : MultiHComOutput n) :
    encMultiHComOutput n x = encMultiHComOutputPayload n (multiHComOutputEquiv n x) := rfl

/-- Total decoder for `encMultiHComOutput n` (`n ≥ 1`). -/
@[expose] def multiHComOutputDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComOutput n) :=
  (((WordPort.finDecoder n).pair Decoder.nat).sum
    (((WordPort.finDecoder n).pair ((Decoder.list Decoder.nat).pair Decoder.bool)).sum
      Decoder.unit)).mapEquiv (multiHComOutputEquiv n)

/-- Sum equivalence for `MultiHComBackdoor n`, in constructor order. -/
@[expose] def multiHComBackdoorEquiv (n : ℕ) :
    MultiHComBackdoor n ≃ (Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
      ((Fin n × ℕ × Fin n) ⊕ ((Fin n × List ℕ × Fin n) ⊕ Fin n))) :=
  port_equiv% (MultiHComBackdoor n ≃ (Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
      ((Fin n × ℕ × Fin n) ⊕ ((Fin n × List ℕ × Fin n) ⊕ Fin n))))
    | .queryCommit sender id <=> .inl (sender, id)
    | .queryOpen sender ids <=> .inr (.inl (sender, ids))
    | .deliverCommit sender id r <=> .inr (.inr (.inl (sender, id, r)))
    | .deliverOpen sender ids r <=> .inr (.inr (.inr (.inl (sender, ids, r))))
    | .abort sender <=> .inr (.inr (.inr (.inr sender)))

/-- Encoding of the constructor payloads of `MultiHComBackdoor n`: binary `encNat`, framed
`encList encNat`, and unary `Fin n` fields. -/
abbrev encMultiHComBackdoorPayload (n : ℕ) :=
  encSum (encProd (encFinEnum (Fin n)) encNat)
    (encSum (encProd (encFinEnum (Fin n)) (encList encNat))
      (encSum (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n))))
        (encSum (encProd (encFinEnum (Fin n)) (encProd (encList encNat) (encFinEnum (Fin n))))
          (encFinEnum (Fin n)))))

/-- Binary encoding of `MultiHComBackdoor n` through `multiHComBackdoorEquiv n`. -/
@[expose] def encMultiHComBackdoor (n : ℕ) : MultiHComBackdoor n ↪ List Bool :=
  (multiHComBackdoorEquiv n).toEmbedding.trans (encMultiHComBackdoorPayload n)

/-- `encMultiHComBackdoor n` encodes the constructor payload. -/
theorem encMultiHComBackdoor_apply {n : ℕ} (x : MultiHComBackdoor n) :
    encMultiHComBackdoor n x = encMultiHComBackdoorPayload n (multiHComBackdoorEquiv n x) := rfl

/-- Total decoder for `encMultiHComBackdoor n` (`n ≥ 1`). -/
@[expose] def multiHComBackdoorDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComBackdoor n) :=
  (((WordPort.finDecoder n).pair Decoder.nat).sum
    (((WordPort.finDecoder n).pair (Decoder.list Decoder.nat)).sum
      (((WordPort.finDecoder n).pair (Decoder.nat.pair (WordPort.finDecoder n))).sum
        (((WordPort.finDecoder n).pair
          ((Decoder.list Decoder.nat).pair (WordPort.finDecoder n))).sum
          (WordPort.finDecoder n))))).mapEquiv (multiHComBackdoorEquiv n)

/-! ### Certified `WordPort` interfaces -/

/-- Per-party word port for `fMultiHCom n cap` (`MultiHComInput n → MultiHComOutput n`). -/
@[expose] def multiHComIn (n : ℕ) [NeZero n] : WordPort (MultiHComInput n) (MultiHComOutput n) :=
  .ofDecoder (multiHComInputDecoder n) (multiHComOutputDecoder n)

/-- `n`-party word port for `fMultiHCom n cap` party queries and optional outputs. -/
abbrev multiHComPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × MultiHComInput n) (Option (MultiHComOutput n)) :=
  WordPort.party (multiHComIn n)

/-- Backdoor word port for `fMultiHCom n cap`
(`MultiHComBackdoor n → Option (MultiHComOutput n)`). -/
@[expose] def multiHComBackPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComBackdoor n) (Option (MultiHComOutput n)) :=
  .ofDecoder (multiHComBackdoorDecoder n) (.option (multiHComOutputDecoder n))

/-! ### Polynomial-time case analysis and constructors -/

private theorem polyTime_of_sum {α β γ δ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encP : γ ↪ List Bool} {encD : δ ↪ List Bool} {g : γ → α ⊕ β → δ}
    (hl : ComputableInPolyTime (fun p : γ × α => g p.1 (.inl p.2)) (encProd encP encA) encD)
    (hr : ComputableInPolyTime (fun p : γ × β => g p.1 (.inr p.2)) (encProd encP encB) encD) :
    ComputableInPolyTime (fun p : γ × (α ⊕ β) => g p.1 p.2) (encProd encP (encSum encA encB))
      encD :=
  (ComputableInPolyTime.sumElimSnd (left := fun t a => g t (.inl a))
    (right := fun t b => g t (.inr b)) hl hr).of_enc_eq fun ⟨_, y⟩ => by cases y <;> rfl

/-- Transport a consumer of `γ × β` along `e : α ≃ β`, encoding `α` by the pullback of `encB`. -/
private theorem polyTime_of_equiv {α β γ δ : Type} {encB : β ↪ List Bool} {encP : γ ↪ List Bool}
    {encD : δ ↪ List Bool} (e : α ≃ β) {f : γ → α → δ}
    (h : ComputableInPolyTime (fun p : γ × β => f p.1 (e.symm p.2)) (encProd encP encB) encD) :
    ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encP (e.toEmbedding.trans encB)) encD := by
  have hto : ComputableInPolyTime (fun p : γ × α => (p.1, e p.2))
      (encProd encP (e.toEmbedding.trans encB)) (encProd encP encB) :=
    (ComputableInPolyTime.id' (encIn := encProd encP (e.toEmbedding.trans encB))).of_enc_eq
      fun _ => rfl
  exact (h.comp hto).of_enc_eq fun p => by simp only [Function.comp_apply, e.symm_apply_apply]

/-- A function of a captured parameter and a `MultiHComInput n` request is computable in polynomial
time when each constructor branch is. -/
theorem encMultiHComInput_elim_polyTime {n : ℕ} {γ δ : Type} {encP : γ ↪ List Bool}
    {encD : δ ↪ List Bool} {f : γ → MultiHComInput n → δ}
    (h0 : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => f p.1 (.commit p.2.1 p.2.2))
      (encProd encP (encProd encNat encBool)) encD)
    (h1 : ComputableInPolyTime (fun p : γ × List ℕ => f p.1 (.openLin p.2))
      (encProd encP (encList encNat)) encD)
    (h2 : ComputableInPolyTime (fun p : γ × (Fin n × ℕ) => f p.1 (.queryCommit p.2.1 p.2.2))
      (encProd encP (encProd (encFinEnum (Fin n)) encNat)) encD)
    (h3 : ComputableInPolyTime (fun p : γ × (Fin n × List ℕ) => f p.1 (.queryOpen p.2.1 p.2.2))
      (encProd encP (encProd (encFinEnum (Fin n)) (encList encNat))) encD) :
    ComputableInPolyTime (fun p : γ × MultiHComInput n => f p.1 p.2)
      (encProd encP (encMultiHComInput n)) encD := by
  have h23 := polyTime_of_sum (g := fun t y => f t ((multiHComInputEquiv n).symm (.inr (.inr y))))
    h2 h3
  have h123 := polyTime_of_sum (g := fun t y => f t ((multiHComInputEquiv n).symm (.inr y))) h1 h23
  exact polyTime_of_equiv (multiHComInputEquiv n)
    (polyTime_of_sum (g := fun t y => f t ((multiHComInputEquiv n).symm y)) h0 h123)

/-- A function of a captured parameter and a `MultiHComBackdoor n` request is computable in
polynomial time when each constructor branch is. -/
theorem encMultiHComBackdoor_elim_polyTime {n : ℕ} {γ δ : Type} {encP : γ ↪ List Bool}
    {encD : δ ↪ List Bool} {f : γ → MultiHComBackdoor n → δ}
    (h0 : ComputableInPolyTime (fun p : γ × (Fin n × ℕ) => f p.1 (.queryCommit p.2.1 p.2.2))
      (encProd encP (encProd (encFinEnum (Fin n)) encNat)) encD)
    (h1 : ComputableInPolyTime (fun p : γ × (Fin n × List ℕ) => f p.1 (.queryOpen p.2.1 p.2.2))
      (encProd encP (encProd (encFinEnum (Fin n)) (encList encNat))) encD)
    (h2 : ComputableInPolyTime
      (fun p : γ × (Fin n × ℕ × Fin n) => f p.1 (.deliverCommit p.2.1 p.2.2.1 p.2.2.2))
      (encProd encP (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n))))) encD)
    (h3 : ComputableInPolyTime
      (fun p : γ × (Fin n × List ℕ × Fin n) => f p.1 (.deliverOpen p.2.1 p.2.2.1 p.2.2.2))
      (encProd encP (encProd (encFinEnum (Fin n))
        (encProd (encList encNat) (encFinEnum (Fin n))))) encD)
    (h4 : ComputableInPolyTime (fun p : γ × Fin n => f p.1 (.abort p.2))
      (encProd encP (encFinEnum (Fin n))) encD) :
    ComputableInPolyTime (fun p : γ × MultiHComBackdoor n => f p.1 p.2)
      (encProd encP (encMultiHComBackdoor n)) encD := by
  have h34 := polyTime_of_sum
    (g := fun t y => f t ((multiHComBackdoorEquiv n).symm (.inr (.inr (.inr y))))) h3 h4
  have h234 := polyTime_of_sum
    (g := fun t y => f t ((multiHComBackdoorEquiv n).symm (.inr (.inr y)))) h2 h34
  have h1234 := polyTime_of_sum
    (g := fun t y => f t ((multiHComBackdoorEquiv n).symm (.inr y))) h1 h234
  exact polyTime_of_equiv (multiHComBackdoorEquiv n)
    (polyTime_of_sum (g := fun t y => f t ((multiHComBackdoorEquiv n).symm y)) h0 h1234)

/-- `MultiHComInput.commit` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComInput_commit {n : ℕ} {γ : Type} {encP : γ ↪ List Bool}
    {id : γ → ℕ} {b : γ → Bool}
    (hid : ComputableInPolyTime id encP encNat) (hb : ComputableInPolyTime b encP encBool) :
    ComputableInPolyTime (fun x => (MultiHComInput.commit (id x) (b x) : MultiHComInput n))
      encP (encMultiHComInput n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inl (id x, b x) :
      (ℕ × Bool) ⊕ (List ℕ ⊕ ((Fin n × ℕ) ⊕ (Fin n × List ℕ)))))
    encP (encMultiHComInputPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComInput.openLin` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComInput_openLin {n : ℕ} {γ : Type} {encP : γ ↪ List Bool}
    {ids : γ → List ℕ} (hids : ComputableInPolyTime ids encP (encList encNat)) :
    ComputableInPolyTime (fun x => (MultiHComInput.openLin (ids x) : MultiHComInput n))
      encP (encMultiHComInput n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inl (ids x)) :
      (ℕ × Bool) ⊕ (List ℕ ⊕ ((Fin n × ℕ) ⊕ (Fin n × List ℕ)))))
    encP (encMultiHComInputPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComInput.queryCommit` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComInput_queryCommit {n : ℕ} {γ : Type} {encP : γ ↪ List Bool}
    {s : γ → Fin n} {id : γ → ℕ}
    (hs : ComputableInPolyTime s encP (encFinEnum (Fin n)))
    (hid : ComputableInPolyTime id encP encNat) :
    ComputableInPolyTime (fun x => MultiHComInput.queryCommit (s x) (id x))
      encP (encMultiHComInput n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inl (s x, id x))) :
      (ℕ × Bool) ⊕ (List ℕ ⊕ ((Fin n × ℕ) ⊕ (Fin n × List ℕ)))))
    encP (encMultiHComInputPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComInput.queryOpen` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComInput_queryOpen {n : ℕ} {γ : Type} {encP : γ ↪ List Bool}
    {s : γ → Fin n} {ids : γ → List ℕ}
    (hs : ComputableInPolyTime s encP (encFinEnum (Fin n)))
    (hids : ComputableInPolyTime ids encP (encList encNat)) :
    ComputableInPolyTime (fun x => MultiHComInput.queryOpen (s x) (ids x))
      encP (encMultiHComInput n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => (.inr (.inr (.inr (s x, ids x))) :
      (ℕ × Bool) ⊕ (List ℕ ⊕ ((Fin n × ℕ) ⊕ (Fin n × List ℕ)))))
    encP (encMultiHComInputPayload n)).of_enc_eq fun _ => rfl

/-- `MultiHComOutput.committed` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComOutput_committed {n : ℕ} {γ : Type} {encP : γ ↪ List Bool}
    {sender : γ → Fin n} {id : γ → ℕ}
    (hs : ComputableInPolyTime sender encP (encFinEnum (Fin n)))
    (hi : ComputableInPolyTime id encP encNat) :
    ComputableInPolyTime (fun x => MultiHComOutput.committed (sender x) (id x)) encP
      (encMultiHComOutput n) := by
  have h : ComputableInPolyTime
      (fun x => (.inl (sender x, id x) : (Fin n × ℕ) ⊕ ((Fin n × List ℕ × Bool) ⊕ Unit)))
      encP (encMultiHComOutputPayload n) := by
    realize_ppt
  exact h.of_enc_eq fun _ => rfl

/-- `MultiHComOutput.openedLin` is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiHComOutput_openedLin {n : ℕ} {γ : Type} {encP : γ ↪ List Bool}
    {sender : γ → Fin n} {ids : γ → List ℕ} {val : γ → Bool}
    (hs : ComputableInPolyTime sender encP (encFinEnum (Fin n)))
    (hi : ComputableInPolyTime ids encP (encList encNat))
    (hv : ComputableInPolyTime val encP encBool) :
    ComputableInPolyTime (fun x => MultiHComOutput.openedLin (sender x) (ids x) (val x)) encP
      (encMultiHComOutput n) := by
  have h : ComputableInPolyTime
      (fun x => (.inr (.inl (sender x, ids x, val x)) :
        (Fin n × ℕ) ⊕ ((Fin n × List ℕ × Bool) ⊕ Unit)))
      encP (encMultiHComOutputPayload n) := by
    realize_ppt
  exact h.of_enc_eq fun _ => rfl

/-! ### Query-payload and reply length bounds -/

section Lengths

variable {n : ℕ} [NeZero n]

/-- The party index and slot of `commit id b` fit inside the `multiHComPartyPort` query length. -/
theorem length_commit_le_multiHComPartyPort (i : Fin n) (id : ℕ) (b : Bool) :
    2 * i.val + (encNat id).length ≤ ((multiHComPartyPort n).query (i, .commit id b)).length := by
  change _ ≤ (encProd (encFinEnum (Fin n)) (encMultiHComInput n) (i, .commit id b)).length
  enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk, encFinEnum_fin_apply]

/-- The party index and index list of `openLin ids` fit inside the `multiHComPartyPort` query
length. -/
theorem length_openLin_le_multiHComPartyPort (i : Fin n) (ids : List ℕ) :
    2 * i.val + (encList encNat ids).length ≤
      ((multiHComPartyPort n).query (i, .openLin ids)).length := by
  change _ ≤ (encProd (encFinEnum (Fin n)) (encMultiHComInput n) (i, .openLin ids)).length
  enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk, encFinEnum_fin_apply]

/-- The fields of `deliverCommit sender id r` fit inside the `multiHComBackPort` query length. -/
theorem length_deliverCommit_le_multiHComBackPort (sender : Fin n) (id : ℕ) (r : Fin n) :
    sender.val + (encNat id).length + r.val ≤
      ((multiHComBackPort n).query (.deliverCommit sender id r)).length := by
  change _ ≤ (encMultiHComBackdoor n (.deliverCommit sender id r)).length
  enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk,
    encFinEnum_fin_apply]

/-- The fields of `deliverOpen sender ids r` fit inside the `multiHComBackPort` query length. -/
theorem length_deliverOpen_le_multiHComBackPort (sender : Fin n) (ids : List ℕ) (r : Fin n) :
    sender.val + (encList encNat ids).length + r.val ≤
      ((multiHComBackPort n).query (.deliverOpen sender ids r)).length := by
  change _ ≤ (encMultiHComBackdoor n (.deliverOpen sender ids r)).length
  enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk,
    encFinEnum_fin_apply]

/-- The sender index of `abort sender` fits inside the `multiHComBackPort` query length. -/
theorem length_abort_le_multiHComBackPort (sender : Fin n) :
    sender.val ≤ ((multiHComBackPort n).query (.abort sender)).length := by
  change _ ≤ (encMultiHComBackdoor n (.abort sender)).length
  enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk,
    encFinEnum_fin_apply]

/-- Every `fMultiHCom n cap` party reply encodes in at most twice its request length plus `4` bits,
in every state. -/
theorem length_reply_multiHComPartyPort_le (i : Fin n) (x : MultiHComInput n)
    (s : MultiHComState n) :
    ((multiHComPartyPort n).reply (s.stepInput i x).1).length ≤
      2 * ((multiHComPartyPort n).query (i, x)).length + 4 := by
  change (encSilentOption (encMultiHComOutput n) _).length ≤
    2 * (encProd (encFinEnum (Fin n)) (encMultiHComInput n) (i, x)).length + 4
  have hu : (encUnit ()).length = 0 := rfl
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [MultiHComState.stepInput]
    split_ifs <;> simp
  | queryCommit sender id =>
    dsimp only [MultiHComState.stepInput]
    split_ifs <;>
      enc_len [encMultiHComInput_apply, multiHComInputEquiv, encMultiHComOutput_apply,
        multiHComOutputEquiv, Equiv.coe_fn_mk]
  | queryOpen sender ids =>
    dsimp only [MultiHComState.stepInput]
    cases (s.bank sender).opened ids <;> split_ifs <;>
      enc_len [encMultiHComInput_apply, multiHComInputEquiv, encMultiHComOutput_apply,
        multiHComOutputEquiv, Equiv.coe_fn_mk, Option.map_none, Option.map_some]

/-- Every `fMultiHCom n cap` backdoor reply encodes in at most twice its request length plus `4`
bits, in every state. -/
theorem length_reply_multiHComBackPort_le (q : MultiHComBackdoor n) (s : MultiHComState n) :
    ((multiHComBackPort n).reply (s.stepBackdoor q).1).length ≤
      2 * ((multiHComBackPort n).query q).length + 4 := by
  change (encSilentOption (encMultiHComOutput n) _).length ≤
    2 * (encMultiHComBackdoor n q).length + 4
  have hu : (encUnit ()).length = 0 := rfl
  cases q with
  | queryCommit sender id =>
    dsimp only [MultiHComState.stepBackdoor]
    split_ifs <;>
      enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, encMultiHComOutput_apply,
        multiHComOutputEquiv, Equiv.coe_fn_mk]
  | queryOpen sender ids =>
    dsimp only [MultiHComState.stepBackdoor]
    cases (s.bank sender).opened ids <;> dsimp only <;> try split_ifs
    all_goals
      enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, encMultiHComOutput_apply,
        multiHComOutputEquiv, Equiv.coe_fn_mk]
  | deliverCommit _ _ _ | deliverOpen _ _ _ =>
    dsimp only [MultiHComState.stepBackdoor]
    split_ifs <;> simp
  | abort _ => simp [MultiHComState.stepBackdoor]

end Lengths

/- Boundary `n = 0`: `MultiHComBackdoor 0` is empty, so no word port with a total query decoder
exists for it, whatever the reply type. -/
private example (R : Type) : IsEmpty (WordPort (MultiHComBackdoor 0) R) :=
  ⟨fun p => by rcases p.queryDecoder.decode [] with ⟨s, _⟩ | ⟨s, _⟩ | ⟨s, _, _⟩ | ⟨s, _, _⟩ | s <;>
    exact s.elim0⟩

/- Boundaries `n = 1` and `n = 2`: `multiHComPartyPort` and `multiHComBackPort` requests round-trip
through their total decoders. -/
private example :
    (multiHComPartyPort 1).queryDecoder.decode ((multiHComPartyPort 1).query (0, .commit 5 true)) =
        (0, .commit 5 true) ∧
      (multiHComBackPort 2).queryDecoder.decode
        ((multiHComBackPort 2).query (.deliverOpen 1 [3, 0] 0)) = .deliverOpen 1 [3, 0] 0 :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/- Encoded-word pin at `n = 2`: the reply `committed 1 2` is the `some` tag, the constructor tag,
the framed unary sender index, and the binary slot index. -/
private example :
    (multiHComPartyPort 2).reply (some (.committed 1 2)) =
      [true, false, true, true, false, false, true] := by
  decide

end Cslib.Crypto.Protocols.UC

end
