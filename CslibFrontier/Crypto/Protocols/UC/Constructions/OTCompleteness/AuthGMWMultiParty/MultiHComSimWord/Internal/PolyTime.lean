/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Internal.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal State Codec and Strict Oracle-PPT Certificate for `multiHComSimWord`

Internal module backing `multiHComSimWord` (#1212). Defines the `noncomputable` state encoding
`encMultiHComSimWordState` and total decoder `multiHComSimWordStateDecoder` (using `encPi` and
`Decoder.pi` over `Fin (pairCount n) → HCom2WordState`), together with the polynomial-time
initialization theorem `computable_multiHComSimWordState_init` and the uniform strict oracle-PPT
word-level handler theorem `oppt_handleSimWord_word`.

External callers should import `MultiHComSimWord` rather than this module.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC.MultiHComSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability

/-- Fixed-table binary encoding of `SimSubState n` via `encPi` and `encHCom2WordState`. -/
abbrev encSimSub (n : ℕ) : SimSubState n ↪ List Bool :=
  encPi (Index := Fin (pairCount n)) encHCom2WordState

/-- Framed binary encoding of `MultiHComSimWordState n`. -/
enc_structure encMultiHComSimWordState (n : ℕ) : MultiHComSimWordState n where
  pubAckMask : (encList (encVerKey n)),
  challenge : (encList (encProd (encCheckKey n) encBool)),
  response : (encList (encProd (encCheckKey n) encBool)),
  pubVer : (encList (encVerKey n)),
  dataCommitted : (encList (encProd (encFinEnum (Fin n)) encNat)),
  maskCommitted : (encList (encCheckKey n)),
  openSent : (encList (encProd (encFinEnum (Fin n)) (encList encNat))),
  comDelivered : (encList (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) encNat))),
  openDelivered : (encList (encProd (encFinEnum (Fin n))
    (encProd (encFinEnum (Fin n)) (encList encNat)))),
  aborted : (encList (encFinEnum (Fin n))),
  hm : (encSimSub n)

/-- Total decoder for `encMultiHComSimWordState n` (`n ≥ 1`). -/
@[expose] def multiHComSimWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComSimWordState n) :=
  let dF := WordPort.finDecoder n
  let dCK := checkKeyDecoder n
  let dVK := verKeyDecoder n
  let dL := Decoder.list Decoder.nat
  ((Decoder.list dVK).pair
    ((Decoder.list (dCK.pair Decoder.bool)).pair
      ((Decoder.list (dCK.pair Decoder.bool)).pair
        ((Decoder.list dVK).pair
          ((Decoder.list (dF.pair Decoder.nat)).pair
            ((Decoder.list dCK).pair
              ((Decoder.list (dF.pair dL)).pair
                ((Decoder.list (dF.pair (dF.pair Decoder.nat))).pair
                  ((Decoder.list (dF.pair (dF.pair dL))).pair
                    ((Decoder.list dF).pair
                      (Decoder.pi (Index := Fin (pairCount n)) hcom2WordStateDecoder))))))))))).map
    (fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩)
    (fun s => (s.pubAckMask, s.challenge, s.response, s.pubVer, s.dataCommitted, s.maskCommitted,
      s.openSent, s.comDelivered, s.openDelivered, s.aborted, s.hm))
    (fun _ => rfl) (fun _ => rfl)

private structure SimCtx (n : ℕ) : Type where
  param : PPTParam n
  state : MultiHComSimWordState n

private enc_structure encSimCtx (n : ℕ) : SimCtx n where
  param : (encPPTParam n),
  state : (encMultiHComSimWordState n)

/-! ### Small polynomial-time and oracle-PPT combinators -/

private theorem isPPTOn_unifBool {α : Type} (enc : α ↪ List Bool) :
    IsPPTOn enc encBool (fun _ => unifBool) :=
  (isPPTOn_uniform_bool enc).congr fun _ => by
    rw [ProbComp.eval_uniform, eval_unifBool]

@[local fun_prop]
private theorem computable_finMem {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {i : γ → Fin n} {C : γ → Finset (Fin n)}
    (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hC : ComputableInPolyTime C enc (encFinite (Finset (Fin n)))) :
    ComputableInPolyTime (fun x => decide (i x ∈ C x)) enc encBool :=
  (ComputableInPolyTime.of_finite (fun p : Fin n × Finset (Fin n) => decide (p.1 ∈ p.2))).comp
    (hi.prod hC)

@[local fun_prop]
private theorem computable_multiHComInput_commit {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {slot : γ → ℕ} {b : γ → Bool}
    (hi : ComputableInPolyTime slot enc encNat) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => (MultiHComInput.commit (slot x) (b x) : MultiHComInput n))
      enc (encMultiHComInput n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => Sum.inl (slot x, b x))
    enc (encMultiHComInputPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_multiHComInput_openLin {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {ids : γ → List ℕ} (hi : ComputableInPolyTime ids enc (encList encNat)) :
    ComputableInPolyTime (fun x => (MultiHComInput.openLin (ids x) : MultiHComInput n))
      enc (encMultiHComInput n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => Sum.inr (Sum.inl (ids x)))
    enc (encMultiHComInputPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_multiHComBack_queryCommit {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {s : γ → Fin n} {slot : γ → ℕ}
    (hs : ComputableInPolyTime s enc (encFinEnum (Fin n)))
    (hi : ComputableInPolyTime slot enc encNat) :
    ComputableInPolyTime (fun x => MultiHComBackdoor.queryCommit (s x) (slot x))
      enc (encMultiHComBackdoor n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => Sum.inl (s x, slot x))
    enc (encMultiHComBackdoorPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_multiHComBack_queryOpen {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {s : γ → Fin n} {ids : γ → List ℕ}
    (hs : ComputableInPolyTime s enc (encFinEnum (Fin n)))
    (hi : ComputableInPolyTime ids enc (encList encNat)) :
    ComputableInPolyTime (fun x => MultiHComBackdoor.queryOpen (s x) (ids x))
      enc (encMultiHComBackdoor n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => Sum.inr (Sum.inl (s x, ids x)))
    enc (encMultiHComBackdoorPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_multiHComBack_deliverCommit {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {s r : γ → Fin n} {slot : γ → ℕ}
    (hs : ComputableInPolyTime s enc (encFinEnum (Fin n)))
    (hi : ComputableInPolyTime slot enc encNat)
    (hr : ComputableInPolyTime r enc (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun x => MultiHComBackdoor.deliverCommit (s x) (slot x) (r x))
      enc (encMultiHComBackdoor n) :=
  (by realize_ppt : ComputableInPolyTime (fun x => Sum.inr (Sum.inr (Sum.inl (s x, slot x, r x))))
    enc (encMultiHComBackdoorPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_multiHComBack_deliverOpen {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {s r : γ → Fin n} {ids : γ → List ℕ}
    (hs : ComputableInPolyTime s enc (encFinEnum (Fin n)))
    (hi : ComputableInPolyTime ids enc (encList encNat))
    (hr : ComputableInPolyTime r enc (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun x => MultiHComBackdoor.deliverOpen (s x) (ids x) (r x))
      enc (encMultiHComBackdoor n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl (s x, ids x, r x)))))
    enc (encMultiHComBackdoorPayload n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_multiHComBack_abort {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {s : γ → Fin n} (hs : ComputableInPolyTime s enc (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun x => MultiHComBackdoor.abort (s x))
      enc (encMultiHComBackdoor n) :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (s x)))))
    enc (encMultiHComBackdoorPayload n)).of_enc_eq fun _ => rfl

/-! ### Slot-indexing, guard, and pairwise-bank helpers -/

@[local fun_prop]
private theorem computable_dataSlot {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {κ slot : γ → ℕ}
    (hκ : ComputableInPolyTime κ enc encNat) (hi : ComputableInPolyTime slot enc encNat) :
    ComputableInPolyTime (fun x => multiHComDataSlot n (κ x) (slot x)) enc encNat := by
  realize_ppt [multiHComDataSlot]

@[local fun_prop]
private theorem computable_maskSlot {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {κ slot t : γ → ℕ} {k : γ → Fin n}
    (hκ : ComputableInPolyTime κ enc encNat) (hi : ComputableInPolyTime slot enc encNat)
    (hk : ComputableInPolyTime k enc (encFinEnum (Fin n)))
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun x => multiHComMaskSlot (κ x) (slot x) (k x) (t x)) enc encNat := by
  have hkv : ComputableInPolyTime (fun x => (k x).val) enc encNat :=
    (ComputableInPolyTime.of_finite (fun i : Fin n => i.val)).comp hk
  realize_ppt [multiHComMaskSlot]

@[local fun_prop]
private theorem computable_checkIds {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {κ slot t : γ → ℕ} {k : γ → Fin n} {ch : γ → Bool}
    (hκ : ComputableInPolyTime κ enc encNat) (hi : ComputableInPolyTime slot enc encNat)
    (hk : ComputableInPolyTime k enc (encFinEnum (Fin n)))
    (ht : ComputableInPolyTime t enc encNat) (hch : ComputableInPolyTime ch enc encBool) :
    ComputableInPolyTime (fun x => multiHComCheckIds (κ x) (slot x) (k x) (t x) (ch x))
      enc (encList encNat) := by
  realize_ppt [multiHComCheckIds]

@[local fun_prop]
private theorem computable_mapDataSlots {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {κ : γ → ℕ} {ids : γ → List ℕ}
    (hκ : ComputableInPolyTime κ enc encNat)
    (hi : ComputableInPolyTime ids enc (encList encNat)) :
    ComputableInPolyTime (fun x => mapDataSlots n (κ x) (ids x)) enc (encList encNat) :=
  ComputableInPolyTime.mapWithInput hi (by realize_ppt)

@[local fun_prop]
private theorem computable_checkKey_valid {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {κ c : γ → ℕ} {ck : γ → CheckKey n}
    (hκ : ComputableInPolyTime κ enc encNat) (hc : ComputableInPolyTime c enc encNat)
    (hck : ComputableInPolyTime ck enc (encCheckKey n)) :
    ComputableInPolyTime (fun x => (ck x).valid (κ x) (c x)) enc encBool := by
  realize_ppt [CheckKey.valid]

@[local fun_prop]
private theorem computable_allAckMaskWord {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {s : γ → MultiHComSimWordState n} {ck : γ → CheckKey n}
    (hs : ComputableInPolyTime s enc (encMultiHComSimWordState n))
    (hck : ComputableInPolyTime ck enc (encCheckKey n)) :
    ComputableInPolyTime (fun x => allAckMaskWord (s x) (ck x)) enc encBool :=
  ComputableInPolyTime.allConst (List.finRange n) fun j _ => by realize_ppt

@[local fun_prop]
private theorem computable_canDeliverCommitWord {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {κ : γ → ℕ} {s : γ → MultiHComSimWordState n} {sender : γ → Fin n} {slot : γ → ℕ}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hs : ComputableInPolyTime s enc (encMultiHComSimWordState n))
    (hsend : ComputableInPolyTime sender enc (encFinEnum (Fin n)))
    (hslot : ComputableInPolyTime slot enc encNat) :
    ComputableInPolyTime (fun x => canDeliverCommitWord (κ x) (s x) (sender x) (slot x))
      enc encBool := by
  have hrng : ComputableInPolyTime (fun x => List.range (κ x + 1)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary' (by realize_ppt)
  refine ComputableInPolyTime.allConst (List.finRange n) fun j _ => ?_
  have hinner : ComputableInPolyTime (fun x => (List.finRange n).all fun k =>
      if k = sender x then true
      else (List.range (κ x + 1)).all fun t =>
        (s x).pubAckMask.contains ⟨j, ⟨sender x, slot x, k, t⟩⟩ &&
          (s x).pubVer.contains ⟨j, ⟨sender x, slot x, k, t⟩⟩) enc encBool := by
    refine ComputableInPolyTime.allConst (List.finRange n) fun k _ => ?_
    have hround : ComputableInPolyTime (fun x => (List.range (κ x + 1)).all fun t =>
        (s x).pubAckMask.contains ⟨j, ⟨sender x, slot x, k, t⟩⟩ &&
          (s x).pubVer.contains ⟨j, ⟨sender x, slot x, k, t⟩⟩) enc encBool :=
      ComputableInPolyTime.allWithInput hrng (by realize_ppt)
    realize_ppt
  realize_ppt

private theorem computable_findPair_elim {n : ℕ} {γ β : Type} {enc : γ ↪ List Bool}
    {eb : β ↪ List Bool} {hm : γ → SimSubState n} {i j : γ → Fin n}
    (dflt : β) (f : Fin 2 → HCom2WordState → γ → β)
    (hhm : ComputableInPolyTime hm enc (encSimSub n))
    (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin n)))
    (hf : ∀ (role : Fin 2) (e : Fin (pairCount n)),
      ComputableInPolyTime (fun a => hm a e) enc encHCom2WordState →
      ComputableInPolyTime (fun a => f role (hm a e) a) enc eb) :
    ComputableInPolyTime
      (fun a => match findPair? (i a) (j a) with
        | some e => f (pairRoleOf (i a) (j a)) (hm a e) a
        | none => dflt)
      enc eb := by
  refine (hi.prod hj).finite_cases
    (branch := fun (ij : Fin n × Fin n) a => match findPair? ij.1 ij.2 with
      | some e => f (pairRoleOf ij.1 ij.2) (hm a e) a
      | none => dflt)
    fun ⟨i₀, j₀⟩ => ?_
  dsimp only [findPair?]
  by_cases hne : i₀ ≠ j₀
  · simp only [dite_eq_left hne]
    exact hf (pairRoleOf i₀ j₀) (findPair i₀ j₀ hne)
      ((ComputableInPolyTime.pi_apply encHCom2WordState (findPair i₀ j₀ hne)).comp hhm)
  · simp only [dite_eq_right hne]
    exact .const dflt

@[local fun_prop]
private theorem computable_pairSubQueryReplyWord {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {hm : γ → SimSubState n} {i j : γ → Fin n} {x : γ → HComInput}
    (hhm : ComputableInPolyTime hm enc (encSimSub n))
    (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin n)))
    (hx : ComputableInPolyTime x enc encHComInput) :
    ComputableInPolyTime (fun a => pairSubQueryReplyWord (hm a) (i a) (j a) (x a))
      enc (encSilentOption encHComOutput) := by
  refine computable_findPair_elim none (fun role st a => (st.stepInput role (x a)).1)
    hhm hi hj fun role e hst => ?_
  have hstep : ComputableInPolyTime (fun a => (hm a e).stepInput role (x a))
      enc (encProd (encSilentOption encHComOutput) encHCom2WordState) :=
    computable_hcom2Word_stepInput.comp
      (((ComputableInPolyTime.const role).prod hx).prod hst)
  realize_ppt

@[local fun_prop]
private theorem computable_pairSubBitWord {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {hm : γ → SimSubState n} {sender r : γ → Fin n} {slot : γ → ℕ}
    (hhm : ComputableInPolyTime hm enc (encSimSub n))
    (hs : ComputableInPolyTime sender enc (encFinEnum (Fin n)))
    (hr : ComputableInPolyTime r enc (encFinEnum (Fin n)))
    (hslot : ComputableInPolyTime slot enc encNat) :
    ComputableInPolyTime (fun a => pairSubBitWord (hm a) (sender a) (r a) (slot a))
      enc encBool := by
  refine computable_findPair_elim false
    (fun role st a => ((st.bank role).bits.lookup (slot a)).getD false)
    hhm hs hr fun role e hst => ?_
  have hbk : ComputableInPolyTime (fun a => (hm a e).bank role) enc encHComWordState := by
    fin_cases role <;> realize_ppt [HCom2WordState.bank]
  realize_ppt

@[local fun_prop]
private theorem computable_applySenderAllPeersWord {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {sender : γ → Fin n} {x : γ → HComInput} {hm : γ → SimSubState n}
    (hs : ComputableInPolyTime sender enc (encFinEnum (Fin n)))
    (hx : ComputableInPolyTime x enc encHComInput)
    (hhm : ComputableInPolyTime hm enc (encSimSub n)) :
    ComputableInPolyTime (fun a => applySenderAllPeersWord (sender a) (x a) (hm a))
      enc (encSimSub n) := by
  refine ComputableInPolyTime.pi fun e => ?_
  have hst : ComputableInPolyTime (fun a => hm a e) enc encHCom2WordState :=
    (ComputableInPolyTime.pi_apply encHCom2WordState e).comp hhm
  refine hs.finite_cases (branch := fun s₀ a => applySenderAllPeersWord s₀ (x a) (hm a) e)
    fun s₀ => ?_
  dsimp only [applySenderAllPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) s₀ with
  | none => exact hst
  | some role =>
    have hstep : ComputableInPolyTime (fun a => (hm a e).stepInput role (x a))
        enc (encProd (encSilentOption encHComOutput) encHCom2WordState) :=
      computable_hcom2Word_stepInput.comp
        (((ComputableInPolyTime.const role).prod hx).prod hst)
    realize_ppt

@[local fun_prop]
private theorem computable_setOpenedAllPeersWord {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}
    {sender : γ → Fin n} {ids : γ → List ℕ} {v : γ → Bool} {hm : γ → SimSubState n}
    (hs : ComputableInPolyTime sender enc (encFinEnum (Fin n)))
    (hids : ComputableInPolyTime ids enc (encList encNat))
    (hv : ComputableInPolyTime v enc encBool)
    (hhm : ComputableInPolyTime hm enc (encSimSub n)) :
    ComputableInPolyTime (fun a => setOpenedAllPeersWord (sender a) (ids a) (v a) (hm a))
      enc (encSimSub n) := by
  refine ComputableInPolyTime.pi fun e => ?_
  have hst : ComputableInPolyTime (fun a => hm a e) enc encHCom2WordState :=
    (ComputableInPolyTime.pi_apply encHCom2WordState e).comp hhm
  refine hs.finite_cases (branch := fun s₀ a => setOpenedAllPeersWord s₀ (ids a) (v a) (hm a) e)
    fun s₀ => ?_
  dsimp only [setOpenedAllPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) s₀ with
  | none => exact hst
  | some role =>
    fin_cases role <;>
      realize_ppt [hcom2SetOpened, HCom2WordState.bank, HCom2WordState.setBank]

@[local fun_prop]
private theorem computable_extractPairOpened {γ : Type} {enc : γ ↪ List Bool}
    {ids : γ → List ℕ} {o : γ → Option HComOutput}
    (hids : ComputableInPolyTime ids enc (encList encNat))
    (ho : ComputableInPolyTime o enc (encSilentOption encHComOutput)) :
    ComputableInPolyTime (fun a => extractPairOpened (ids a) (o a))
      enc (encSilentOption encBool) := by
  have hg1 : ComputableInPolyTime
      (fun p : γ × (List ℕ × Bool) => if p.2.1 = ids p.1 then some p.2.2 else none)
      (encProd enc (encProd (encList encNat) encBool)) (encSilentOption encBool) := by
    realize_ppt
  have hsome : ComputableInPolyTime
      (fun p : γ × HComOutput => extractPairOpened (ids p.1) (some p.2))
      (encProd enc encHComOutput) (encSilentOption encBool) :=
    (encHComOutput_elim_polyTime
      (g0 := fun _ : γ × ℕ => (none : Option Bool))
      (g1 := fun p : γ × (List ℕ × Bool) => if p.2.1 = ids p.1 then some p.2.2 else none)
      (g2 := fun _ : γ × Unit => (none : Option Bool))
      (.const none) hg1 (.const none)).of_enc_eq fun ⟨_, out⟩ => by
        cases out <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput ho (.const none) hsome).of_enc_eq fun a => by
    cases o a <;> rfl

@[local fun_prop]
private theorem computable_multiHComOutputEquiv {n : ℕ} {γ : Type}
    {enc : γ ↪ List Bool} {f : γ → MultiHComOutput n}
    (hf : ComputableInPolyTime f enc (encMultiHComOutput n)) :
    ComputableInPolyTime (fun x => multiHComOutputEquiv n (f x))
      enc (encMultiHComOutputPayload n) :=
  ((ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (multiHComOutputEquiv n)
      (encMultiHComOutput n) (encMultiHComOutputPayload n))).comp hf

@[local fun_prop]
private theorem computable_extractOpenedReply {n : ℕ} [NeZero n] {γ : Type} {enc : γ ↪ List Bool}
    {sender : γ → Fin n} {ids : γ → List ℕ} {res : γ → IdealR n}
    (hs : ComputableInPolyTime sender enc (encFinEnum (Fin n)))
    (hids : ComputableInPolyTime ids enc (encList encNat))
    (hres : ComputableInPolyTime res enc (multiHComIdealNetPort n).reply) :
    ComputableInPolyTime (fun a => extractOpenedReply (sender a) (ids a) (res a))
      enc (encSilentOption encBool) := by
  change ComputableInPolyTime res enc
    (encSum (encSilentOption (encMultiHComOutput n)) (encSilentOption (encMultiHComOutput n)))
    at hres
  have hfn : ComputableInPolyTime
      (fun a =>
        match res a with
        | .inl _ => (none : Option Bool)
        | .inr o? =>
          match o? with
          | none => none
          | some o =>
            match multiHComOutputEquiv n o with
            | .inl _ => none
            | .inr tail =>
              match tail with
              | .inl t => if t.1 = sender a && t.2.1 = ids a then some t.2.2 else none
              | .inr _ => none)
      enc (encSilentOption encBool) := by
    realize_ppt
  exact hfn.of_enc_eq fun a => by
    rcases res a with _ | (_ | (_ | _ | _)) <;> rfl

private theorem computable_stepPairSub_party (n : ℕ) [NeZero n] (e : Fin (pairCount n)) :
    ComputableInPolyTime
      (fun q : SimCtx n × (Fin n × HComInput) =>
        stepPairSubRoutedWord q.1.param.corrupted e (.inl q.2) (q.1.state.hm e))
      (encProd (encSimCtx n) (encProd (encFinEnum (Fin n)) encHComInput))
      (encProd (multiHComSubNetPort n).reply encHCom2WordState) := by
  let encIn := encProd (encSimCtx n) (encProd (encFinEnum (Fin n)) encHComInput)
  refine (by realize_ppt : ComputableInPolyTime
      (fun q : SimCtx n × (Fin n × HComInput) => q.2.1) encIn (encFinEnum (Fin n))).finite_cases
      (branch := fun i q =>
        stepPairSubRoutedWord q.1.param.corrupted e (.inl (i, q.2.2)) (q.1.state.hm e))
      fun i => ?_
  have hst := (ComputableInPolyTime.pi_apply encHCom2WordState e).comp
    (by realize_ppt : ComputableInPolyTime
      (fun q : SimCtx n × (Fin n × HComInput) => q.1.state.hm) encIn (encSimSub n))
  simp only [stepPairSubRoutedWord, routedPure_inl]
  change ComputableInPolyTime _ _
    (encProd (encSum (encSilentOption encHComOutput) (encSilentOption encHComOutput))
      encHCom2WordState)
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none =>
    simp only [ite_self]
    realize_ppt
  | some role =>
    have _hsi : ComputableInPolyTime
        (fun q : SimCtx n × (Fin n × HComInput) => (q.1.state.hm e).stepInput role q.2.2)
        encIn (encProd (encSilentOption encHComOutput) encHCom2WordState) :=
      computable_hcom2Word_stepInput.comp
        (((ComputableInPolyTime.const role).prod (by realize_ppt)).prod hst)
    realize_ppt

private theorem computable_stepPairSub_back (n : ℕ) [NeZero n] (e : Fin (pairCount n)) :
    ComputableInPolyTime
      (fun q : SimCtx n × HCom2Backdoor =>
        stepPairSubRoutedWord q.1.param.corrupted e (.inr q.2) (q.1.state.hm e))
      (encProd (encSimCtx n) encHCom2Backdoor)
      (encProd (multiHComSubNetPort n).reply encHCom2WordState) := by
  have hst := (ComputableInPolyTime.pi_apply encHCom2WordState e).comp
    (by realize_ppt : ComputableInPolyTime
      (fun q : SimCtx n × HCom2Backdoor => q.1.state.hm)
      (encProd (encSimCtx n) encHCom2Backdoor) (encSimSub n))
  have _hsb := computable_hcom2Word_stepBackdoor.comp ((ComputableInPolyTime.snd _ _).prod hst)
  simp only [stepPairSubRoutedWord, routedPure_inr]
  change ComputableInPolyTime _ _
    (encProd (encSum (encSilentOption encHComOutput) (encSilentOption encHComOutput))
      encHCom2WordState)
  realize_ppt

private abbrev SubCallEnc (n : ℕ) [NeZero n] :=
  encProd (encSimCtx n) (encProd (encFinEnum (Fin (pairCount n))) (multiHComSubNetPort n).query)

private theorem computable_stepPairSubRoutedWord (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : SimCtx n × (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor) =>
        let res := stepPairSubRoutedWord p.1.param.corrupted p.2.1 p.2.2 (p.1.state.hm p.2.1)
        ((Sum.inr (Sum.inr res.1) : MultiHComRealR n),
          { p.1.state with hm := Function.update p.1.state.hm p.2.1 res.2 }))
      (SubCallEnc n)
      (encProd (multiHComRealNetPort n).reply (encMultiHComSimWordState n)) := by
  refine (by realize_ppt : ComputableInPolyTime
      (fun p : SimCtx n × (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor) => p.2.1)
      (SubCallEnc n) (encFinEnum (Fin (pairCount n)))).finite_cases
      (branch := fun e p =>
        let res := stepPairSubRoutedWord p.1.param.corrupted e p.2.2 (p.1.state.hm e)
        ((Sum.inr (Sum.inr res.1) : MultiHComRealR n),
          { p.1.state with hm := Function.update p.1.state.hm e res.2 })) fun e => ?_
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (c : SimCtx n) q =>
      stepPairSubRoutedWord c.param.corrupted e (.inl q) (c.state.hm e))
    (right := fun (c : SimCtx n) bq =>
      stepPairSubRoutedWord c.param.corrupted e (.inr bq) (c.state.hm e))
    (computable_stepPairSub_party n e) (computable_stepPairSub_back n e)
  have hproj : ComputableInPolyTime
      (fun p : SimCtx n × (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor) =>
        (p.1, p.2.2))
      (SubCallEnc n) (encProd (encSimCtx n) (multiHComSubNetPort n).query) := by
    change ComputableInPolyTime _ (SubCallEnc n)
      (encProd (encSimCtx n)
        (encSum (encProd (encFinEnum (Fin n)) encHComInput)
          encHCom2Backdoor))
    realize_ppt
  have hres : ComputableInPolyTime
      (fun p : SimCtx n × (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor) =>
        stepPairSubRoutedWord p.1.param.corrupted e p.2.2 (p.1.state.hm e))
      (SubCallEnc n) (encProd (multiHComSubNetPort n).reply encHCom2WordState) :=
    (hsum.comp hproj).of_enc_eq fun ⟨_, _, sq⟩ => by cases sq <;> rfl
  have _hupd := ComputableInPolyTime.pi_update
    (input := SubCallEnc n) (enc := encHCom2WordState)
    (values := fun p : SimCtx n × (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor) =>
      p.1.state.hm)
    (by realize_ppt) ((ComputableInPolyTime.snd _ _).comp hres) e
  change ComputableInPolyTime _ (SubCallEnc n)
    (encProd (encSum (encSilentOption (encMultiHComOutput n))
      (encSum encMultiHComNetR (multiHComSubNetPort n).reply)) (encMultiHComSimWordState n))
  realize_ppt

/-! ### Uniform strict oracle-PPT certificate for `handleSimWord` -/

private abbrev OuterOutEnc (n : ℕ) :=
  encProd encMultiHComNetR (encMultiHComSimWordState n)

private abbrev OuterOPPT (n : ℕ) [NeZero n] {α : Type} (ea : α ↪ List Bool)
    (f : SimCtx n × α → ProbOracleComp (netSpec (IdealQ n) (IdealR n))
      (MultiHComNetR × MultiHComSimWordState n)) : Prop :=
  IsOraclePPTOn (Operation := Unit) (encProd (encSimCtx n) ea) (OuterOutEnc n) fun x =>
    ProbOracleComp.lowerWith (WordInterface.net (multiHComIdealNetPort n))
      x.1.param.replyBound (f x)

@[local fun_prop]
private theorem computable_ctx_kappaBin {n : ℕ} {β : Type} {enc : β ↪ List Bool}
    {f : β → SimCtx n} (hf : ComputableInPolyTime f enc (encSimCtx n)) :
    ComputableInPolyTime (fun x => (f x).param.secParam) enc encNat :=
  ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)

@[local fun_prop]
private theorem computable_idealQ_inr {n : ℕ} [NeZero n] {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MultiHComBackdoor n}
    (hf : ComputableInPolyTime f enc (encMultiHComBackdoor n)) :
    ComputableInPolyTime (fun x => (Sum.inr (f x) : IdealQ n)) enc
      (multiHComIdealNetPort n).query := by
  change ComputableInPolyTime _ _ (encSum (multiHComPartyPort n).query (encMultiHComBackdoor n))
  realize_ppt

private theorem oppt_commitData (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encProd (encFinEnum (Fin n)) encNat) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.commitData x.2.1 x.2.2) x.1.state := by
  let port := multiHComIdealNetPort n
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_bind (port.isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt))
    (port.lowerWith_pure ?_)
  have _hexp : ComputableInPolyTime
      (fun z : (SimCtx n × (Fin n × ℕ)) × IdealR n =>
        (Sum.inr (some (.committed z.1.2.1 z.1.2.2)) : IdealR n))
      (encProd (encProd (encSimCtx n) (encProd (encFinEnum (Fin n)) encNat)) port.reply)
      port.reply := by
    change ComputableInPolyTime _ _
      (encSum (encSilentOption (encMultiHComOutput n)) (encSilentOption (encMultiHComOutput n)))
    realize_ppt
  realize_ppt

private theorem oppt_commitMask (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encCheckKey n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.commitMask x.2) x.1.state := by
  dsimp only [OuterOPPT, handleOuterWord]
  exact (multiHComIdealNetPort n).lowerWith_pure (by realize_ppt)

private theorem oppt_ackMask (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encVerKey n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.ackMask x.2) x.1.state := by
  dsimp only [OuterOPPT, handleOuterWord]
  exact (multiHComIdealNetPort n).lowerWith_pure (by realize_ppt [ackMaskReady])

private theorem oppt_verifyCheck (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encVerKey n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.verifyCheck x.2) x.1.state := by
  dsimp only [OuterOPPT, handleOuterWord]
  exact (multiHComIdealNetPort n).lowerWith_pure (by realize_ppt [verifyCheckReady])

private theorem oppt_sampleChallenge (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encProd (encCheckKey n) encBool) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.sampleChallenge x.2.1 x.2.2) x.1.state := by
  let port := multiHComIdealNetPort n
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt)) ?_
  exact port.lowerWith_sampleBind (isPPTOn_unifBool _) (port.lowerWith_pure (by realize_ppt))

private theorem oppt_respondCheck (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encProd (encCheckKey n) encBool) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.respondCheck x.2.1 x.2.2) x.1.state := by
  let port := multiHComIdealNetPort n
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_ite (by realize_ppt) (port.lowerWith_pure (by realize_ppt)) ?_
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  exact port.lowerWith_sampleBind (isPPTOn_unifBool _) (port.lowerWith_pure (by realize_ppt))

private theorem oppt_deliverBranch (n : ℕ) [NeZero n] {α : Type} (ea : α ↪ List Bool)
    {guard : SimCtx n × α → Bool} {sender : SimCtx n × α → Fin n}
    {pCorrupt : SimCtx n × α → Fin n × MultiHComInput n}
    {bDel : SimCtx n × α → MultiHComBackdoor n}
    {out : SimCtx n × α → MultiHComNetR × MultiHComSimWordState n}
    (hguard : ComputableInPolyTime guard (encProd (encSimCtx n) ea) encBool)
    (hsender : ComputableInPolyTime sender (encProd (encSimCtx n) ea) (encFinEnum (Fin n)))
    (hpC : ComputableInPolyTime pCorrupt (encProd (encSimCtx n) ea)
      (encProd (encFinEnum (Fin n)) (encMultiHComInput n)))
    (hbD : ComputableInPolyTime bDel (encProd (encSimCtx n) ea) (encMultiHComBackdoor n))
    (hout : ComputableInPolyTime out (encProd (encSimCtx n) ea) (OuterOutEnc n)) :
    OuterOPPT n ea fun x =>
      if guard x then
        if sender x ∈ x.1.param.corrupted then do
          let _ ← queryNet (NetR := IdealR n) (.inl (pCorrupt x))
          let _ ← queryNet (NetR := IdealR n) (.inr (bDel x))
          pure (out x)
        else do
          let _ ← queryNet (NetR := IdealR n) (.inr (bDel x))
          pure (out x)
      else pure (.ack, x.1.state) := by
  let port := multiHComIdealNetPort n
  have hqC : ComputableInPolyTime (fun x => (Sum.inl (pCorrupt x) : IdealQ n))
      (encProd (encSimCtx n) ea) port.query := by
    change ComputableInPolyTime _ _
      (encSum (encProd (encFinEnum (Fin n)) (encMultiHComInput n)) (encMultiHComBackdoor n))
    realize_ppt
  have htail := port.lowerWith_queryPure
    (lim := fun x : SimCtx n × α => x.1.param.replyBound) (q := fun x => .inr (bDel x))
    (by realize_ppt) (by realize_ppt) hout
  have hch : ComputableInPolyTime (fun a : SimCtx n × α => (WordInterface.net port).channel
      (.inl (pCorrupt a))) (encProd (encSimCtx n) ea)
      (encFinite (WordInterface.net port).Channel) := by
    change ComputableInPolyTime (fun _ => ()) (encProd (encSimCtx n) ea) (encFinite Unit)
    exact ComputableInPolyTime.const ()
  refine port.lowerWith_cond hguard ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_ite (by realize_ppt) ?_ htail
  exact (WordInterface.net port).isOraclePPTOn_lowerWith_queryIgnore (fun x => .inl (pCorrupt x))
    hch hqC.encoding_comp (by realize_ppt) htail

private abbrev DelComEnc (n : ℕ) :=
  encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) encNat)

private theorem oppt_deliverCommit (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (DelComEnc n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.deliverCommit x.2.1 x.2.2.1 x.2.2.2) x.1.state := by
  exact oppt_deliverBranch n (DelComEnc n) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

private abbrev ExecOpenEnc (n : ℕ) :=
  encProd (encFinEnum (Fin n)) (encList encNat)

private theorem oppt_execOpen (n : ℕ) [NeZero n] {cap : ℕ → ℕ} :
    OuterOPPT n (ExecOpenEnc n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.execOpen x.2.1 x.2.2) x.1.state := by
  let port := multiHComIdealNetPort n
  have _hall : ComputableInPolyTime
      (fun x : SimCtx n × (Fin n × List ℕ) =>
        x.2.2.all fun slot => x.1.state.dataCommitted.contains (x.2.1, slot))
      (encProd (encSimCtx n) (ExecOpenEnc n)) encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  refine port.lowerWith_cond (by realize_ppt) ?_ (port.lowerWith_pure (by realize_ppt))
  refine port.lowerWith_bind (port.isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt))
    (port.lowerWith_pure (by realize_ppt))

private abbrev DelOpenEnc (n : ℕ) :=
  encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) (encList encNat))

private theorem oppt_deliverOpen (n : ℕ) [NeZero n] {cap : ℕ → ℕ} :
    OuterOPPT n (DelOpenEnc n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.deliverOpen x.2.1 x.2.2.1 x.2.2.2) x.1.state := by
  have _hall : ComputableInPolyTime
      (fun x : SimCtx n × (Fin n × Fin n × List ℕ) =>
        x.2.2.2.all fun slot => x.1.state.comDelivered.contains (x.2.1, x.2.2.1, slot))
      (encProd (encSimCtx n) (DelOpenEnc n)) encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  exact oppt_deliverBranch n (DelOpenEnc n) (by realize_ppt [deliverOpenReady])
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_abort (n : ℕ) [NeZero n] {cap : ℕ → ℕ} :
    OuterOPPT n (encFinEnum (Fin n)) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        (.abort x.2) x.1.state :=
  (multiHComIdealNetPort n).lowerWith_queryPure (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem oppt_handleOuterWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    OuterOPPT n (encMultiHComNetQ n) fun x =>
      handleOuterWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
        x.2 x.1.state := by
  refine IsOraclePPTOn.transport_snd (multiHComNetQEquiv n)
    (eb' := encMultiHComNetQPayload n) (ComputableInPolyTime.of_eq fun _ => rfl) ?_
  exact .of_sum_snd (oppt_commitData n hcap) (.of_sum_snd (oppt_commitMask n hcap)
    (.of_sum_snd (oppt_ackMask n hcap) (.of_sum_snd (oppt_sampleChallenge n hcap)
      (.of_sum_snd (oppt_respondCheck n hcap) (.of_sum_snd (oppt_verifyCheck n hcap)
        (.of_sum_snd (oppt_deliverCommit n hcap) (.of_sum_snd (oppt_execOpen n)
          (.of_sum_snd (oppt_deliverOpen n) (oppt_abort n)))))))))

/-- Constructing the initial `MultiHComSimWordState n` from `PPTParam n` is computable in polynomial
time whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem computable_multiHComSimWordState_init (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime
      (fun p : PPTParam n => MultiHComSimWordState.init n (multiHComPairCap n cap p.secParam))
      (encPPTParam n) (encMultiHComSimWordState n) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hhm : ComputableInPolyTime
      (fun p : PPTParam n => fun (_ : Fin (pairCount n)) =>
        HCom2WordState.init (multiHComPairCap n cap p.secParam))
      (encPPTParam n) (encSimSub n) :=
    ComputableInPolyTime.pi fun _ => by
      realize_ppt [HCom2WordState.init, HComWordState.init, multiHComPairCap]
  realize_ppt [MultiHComSimWordState.init]

/-- One lowered word-level activation of `handleSimWord` is uniform strict oracle PPT over
`(multiHComIdealNetPort n, multiHComRealNetPort n)` and `multiHComSimWordStateDecoder n`. -/
theorem oppt_handleSimWord_word (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n)
        (encFinite (WordInterface.net (multiHComRealNetPort n)).Channel) encBits)
      (encProd encBits encBits)
      (fun x =>
        (fun res : MultiHComRealR n × MultiHComSimWordState n =>
          ((multiHComRealNetPort n).reply res.1, encMultiHComSimWordState n res.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (multiHComIdealNetPort n)) x.1.replyBound
          (handleSimWord x.1.secParam (cap x.1.secParam) x.1.corrupted
            ((multiHComRealNetPort n).queryDecoder.decode x.2.1.2)
            ((multiHComSimWordStateDecoder n).decode x.2.2))) := by
  let port := multiHComIdealNetPort n
  let rPort := multiHComRealNetPort n
  have htyped : IsOraclePPTOn (Operation := Unit) (encProd (encSimCtx n) rPort.query)
      (encProd rPort.reply (encMultiHComSimWordState n)) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net port) x.1.param.replyBound
          (handleSimWord x.1.param.secParam (cap x.1.param.secParam) x.1.param.corrupted
            x.2 x.1.state) := by
    refine IsOraclePPTOn.of_sum_snd ?_ ?_
    · refine port.lowerWith_pure ?_
      change ComputableInPolyTime _ _
        (encProd (encSum (encSilentOption (encMultiHComOutput n))
          (multiHComCompNetPort n).reply) (encMultiHComSimWordState n))
      realize_ppt
    · refine IsOraclePPTOn.transport_snd (multiHComCompNetQEquiv n)
        (eb' := encMultiHComCompNetQPayload n) (ComputableInPolyTime.of_eq fun _ => rfl) ?_
      refine IsOraclePPTOn.of_sum_snd ?_ ?_
      · refine port.lowerWith_bind (oppt_handleOuterWord n hcap) (port.lowerWith_pure ?_)
        change ComputableInPolyTime _ _
          (encProd (encSum (encSilentOption (encMultiHComOutput n))
            (encSum encMultiHComNetR (multiHComSubNetPort n).reply))
            (encMultiHComSimWordState n))
        realize_ppt
      · exact port.lowerWith_pure (computable_stepPairSubRoutedWord n)
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × ((WordInterface.net rPort).Channel × List Bool) × List Bool =>
        (SimCtx.mk x.1 ((multiHComSimWordStateDecoder n).decode x.2.2),
          rPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite (WordInterface.net rPort).Channel) encBits)
      (encProd (encSimCtx n) rPort.query) := by
    realize_ppt [encHandlerCall]
  exact ((htyped.preprocess hprep).map
    (((ComputableInPolyTime.fst rPort.reply _).encoding_comp).prod
      ((ComputableInPolyTime.snd _ (encMultiHComSimWordState n)).encoding_comp))).of_eq
    fun _ => rfl

end Cslib.Crypto.Protocols.UC.MultiHComSimWord.Internal

end

end
