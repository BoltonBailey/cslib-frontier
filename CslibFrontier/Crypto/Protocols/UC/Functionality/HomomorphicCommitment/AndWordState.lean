/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fHComAndWord`

Strict-PPT certificate and word-state counterpart (`fHComAndWord`) of the committed-AND
XOR-homomorphic bit-commitment functionality `fHComAnd` of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean` (#1212, #5293,
#8377, #11047).

`HComAndWordState` pairs `HCom2WordState` with per-sender association lists using binary `encNat`
slot indices, ordering the verified slot constructor before pending so `deliverAnd` updates pending
slots in place with zero additive state growth. It exposes its state codec, transitions, simulation
laws, polytime certificates, and encoded-state growth bounds for downstream extensions such as
`AuthGMWFromHComAnd.HComMulWordState`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.andSlotEquiv`, `encAndSlotState`, `andSlotDecoder`: sum equivalence,
  binary encoding, and total decoder for `AndSlotState`.
* `Cslib.Crypto.Protocols.UC.HComAndWordState`, `encHComAndWordState`, `hcomAndWordStateDecoder`:
  association-list word state and total decoder for `fHComAnd`.
* `Cslib.Crypto.Protocols.UC.HComAndWordState.toHComAndState`, `HComAndWordState.init`,
  `HComAndWordState.stepInput`, `HComAndWordState.stepBackdoor`, `fHComAndWord`: simulation map,
  initial state, word-state transitions, and ideal functionality counterpart of `fHComAnd`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.HComAndWordState.toHComAndState_hcom`,
  `HComAndWordState.toHComAndState_andSlots`, `HComAndWordState.toHComAndState_setHCom`,
  `HComAndWordState.setBankBit`, `HComAndWordState.setBankOpened`,
  `HComAndWordState.toHComAndState_setBankBit`, `HComAndWordState.toHComAndState_setBankOpened`,
  `HComAndWordState.toHComAndState_init`: projection, bank-update, and initial-state laws for
  `HComAndWordState`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComAndWordState.stepInput_toHComAndState`,
  `HComAndWordState.stepBackdoor_toHComAndState`: exact simulation laws.
* `Cslib.Crypto.Protocols.UC.computable_hcomAndWord_stepInput`,
  `computable_hcomAndWord_stepBackdoor`, `computable_hcomAndWord_setBankBit`,
  `computable_hcomAndWord_setBankOpened`, `length_encHComAndWordState_setHCom_le`,
  `length_encHComAndWordState_setBank_le`, `length_encHComAndWordState_setBankBit_le`,
  `length_encHComAndWordState_setBankOpened_le`, `length_encHComAndWordState_stepInput_le`,
  `length_encHComAndWordState_stepBackdoor_le`,
  `length_encHComAndWordState_reply_stepInput_le`,
  `length_encHComAndWordState_reply_stepBackdoor_le`: step polytime, bank-update, encoded-state,
  and reply growth bounds.
* `Cslib.Crypto.Protocols.UC.eval_exec_fHComAndWord_eq`: exact UC execution equivalence with
  `fHComAnd`.
* `Cslib.Crypto.Protocols.UC.fHComAndWord_isPPT`: uniform strict-PPT certificate for
  `fHComAndWord`.
* `Cslib.Crypto.Protocols.UC.fHComAndWord_exists_linear_cert`: uniform strict-PPT certificate for
  `corruptRouter C ((fHComAndWord cap).toProtocol κ C)` with explicit linear-in-request reply and
  encoded-state growth bounds.

## Scope and guarantees

1. **Exact UC execution equivalence:** `eval_exec_fHComAndWord_eq` establishes identical output
   distributions against `fHComAnd` for every adversary `A`, static corruption set `C`,
   environment `Z`, security parameter `κ`, and auxiliary input `z`.
2. **Uniform strict-PPT certificate:** for any `cap : ℕ → ℕ` computable in polynomial time from
   unary `κ` to binary `encNat`, `fHComAndWord_isPPT` certifies `IdealFunctionality.IsPPT` over
   `hcomAndPartyPort` and `hcomAndBackPort`.

These results hold in this library's static-corruption, two-party, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed. Downstream follow-up
Layer 2b consumes `fHComAndWord`, `eval_exec_fHComAndWord_eq`, and `fHComAndWord_isPPT` for UC
realization of `fHComAnd`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Codec for `AndSlotState` and word state for `fHComAnd` -/

/-- Sum presentation of `AndSlotState`, placing `.verified` before `.pending` so verifying a
pending slot decreases encoded length. -/
@[expose] def andSlotEquiv :
    AndSlotState ≃ (Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit))) :=
  port_equiv% (AndSlotState ≃ (Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit))))
    | .idle <=> .inl ()
    | .verified idA idB <=> .inr (.inl (idA, idB))
    | .pending idA idB <=> .inr (.inr (.inl (idA, idB)))
    | .aborted <=> .inr (.inr (.inr ()))

/-- Binary sum encoding of `AndSlotState` (`andSlotEquiv` followed by right-nested `encSum`),
with `.verified` at depth `2` before `.pending` at depth `3`. -/
abbrev encAndSlotState : AndSlotState ↪ List Bool :=
  andSlotEquiv.toEmbedding.trans
    (encSum encUnit (encSum (encProd encNat encNat) (encSum (encProd encNat encNat) encUnit)))

/-- Total decoder for `AndSlotState` over `encAndSlotState`. -/
@[expose] def andSlotDecoder : Decoder encAndSlotState :=
  (Decoder.unit.sum ((Decoder.nat.pair Decoder.nat).sum
    ((Decoder.nat.pair Decoder.nat).sum Decoder.unit))).mapEquiv andSlotEquiv

/-- Association-list word state for `fHComAnd`. -/
structure HComAndWordState : Type where
  /-- Underlying bidirectional XOR-homomorphic commitment banks. -/
  hcom : HCom2WordState
  /-- Association list of sender `0`'s committed-AND slot states. -/
  andSlots0 : List (ℕ × AndSlotState) := []
  /-- Association list of sender `1`'s committed-AND slot states. -/
  andSlots1 : List (ℕ × AndSlotState) := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(hcom, andSlots0, andSlots1)` and total decoder for
`HComAndWordState`. -/
dec_structure encHComAndWordState hcomAndWordStateDecoder : HComAndWordState where
  hcom : hcom2WordStateDecoder,
  andSlots0 : (Decoder.list (Decoder.nat.pair andSlotDecoder)),
  andSlots1 : (Decoder.list (Decoder.nat.pair andSlotDecoder))

/-- Project sender `sender`'s committed-AND association list. -/
private def HComAndWordState.andSlots (s : HComAndWordState) (sender : Fin 2) :
    List (ℕ × AndSlotState) :=
  if sender = 0 then s.andSlots0 else s.andSlots1

/-- Look up target slot `idD` in sender `sender`'s committed-AND table, defaulting to `.idle`. -/
private def HComAndWordState.slot (s : HComAndWordState) (sender : Fin 2) (idD : ℕ) :
    AndSlotState :=
  ((s.andSlots sender).lookup idD).getD .idle

/-- Replace sender `sender`'s committed-AND association list. -/
private def HComAndWordState.setAndSlots (s : HComAndWordState) (sender : Fin 2)
    (l : List (ℕ × AndSlotState)) : HComAndWordState :=
  if sender = 0 then { s with andSlots0 := l } else { s with andSlots1 := l }

/-- Word-state check matching `HComAndState.andHolds`. -/
private def HComAndWordState.andHolds (s : HComAndWordState) (sender : Fin 2)
    (idA idB idD : ℕ) : Bool :=
  let bits := (s.hcom.bank sender).bits
  match bits.lookup idA, bits.lookup idB, bits.lookup idD with
  | some a, some b, some d => decide (d = (a && b))
  | _, _, _ => false

/-- In-place transition helper converting pending entries at target `idD` to `.verified`. -/
private def verifySlotEntry (idD : ℕ) : ℕ × AndSlotState → ℕ × AndSlotState
  | (k, .pending a b) => if k = idD then (k, .verified a b) else (k, .pending a b)
  | e => e

/-- Interpret `HComAndWordState` as `HComAndState`. -/
def HComAndWordState.toHComAndState (s : HComAndWordState) : HComAndState where
  hcom := s.hcom.toHCom2State
  andSlots sender idD := s.slot sender idD

/-- The `hcom` projection of `toHComAndState` matches `HCom2WordState.toHCom2State`. -/
@[simp] theorem HComAndWordState.toHComAndState_hcom (s : HComAndWordState) :
    s.toHComAndState.hcom = s.hcom.toHCom2State := by
  cases s
  rfl

/-- The AND-slot table of `toHComAndState` reads sender `sender`'s association list, defaulting to
`.idle`. -/
theorem HComAndWordState.toHComAndState_andSlots (s : HComAndWordState) (sender : Fin 2)
    (idD : ℕ) :
    s.toHComAndState.andSlots sender idD =
      (((if sender = 0 then s.andSlots0 else s.andSlots1)).lookup idD).getD .idle := by
  simp only [HComAndWordState.toHComAndState, HComAndWordState.slot, HComAndWordState.andSlots]

/-- Replacing the `hcom` field commutes with `toHComAndState`. -/
theorem HComAndWordState.toHComAndState_setHCom (s : HComAndWordState) (h : HCom2WordState) :
    ({ s with hcom := h } : HComAndWordState).toHComAndState =
      { s.toHComAndState with hcom := h.toHCom2State } := by
  cases s
  rfl

/-- Prepend `(id, b)` to directional commitment bank `i` of `HComAndWordState`. -/
@[expose] def HComAndWordState.setBankBit (h : HComAndWordState) (i : Fin 2) (id : ℕ)
    (b : Bool) : HComAndWordState :=
  { h with hcom := h.hcom.setBankBit i id b }

/-- Prepend `(ids, val)` to directional bank `i`'s opened-XOR list in `HComAndWordState`. -/
@[expose] def HComAndWordState.setBankOpened (h : HComAndWordState) (i : Fin 2) (ids : List ℕ)
    (val : Bool) : HComAndWordState :=
  { h with hcom := h.hcom.setBankOpened i ids val }

/-- Prepending `(id, b)` to bank `i` updates `toHComAndState.hcom.bank i` via `Function.update`. -/
theorem HComAndWordState.toHComAndState_setBankBit (h : HComAndWordState) (i : Fin 2)
    (id : ℕ) (b : Bool) :
    (h.setBankBit i id b).toHComAndState =
      { h.toHComAndState with
        hcom := HCom2State.mk (Function.update h.toHComAndState.hcom.bank i
          ({ h.toHComAndState.hcom.bank i with
            bits := Function.update (h.toHComAndState.hcom.bank i).bits id (some b) })) } := by
  rw [HComAndWordState.setBankBit, HComAndWordState.toHComAndState_setHCom,
    toHCom2State_setBankBit]
  rfl

/-- Prepending `(ids, val)` to bank `i`'s `opened` list updates `toHComAndState.hcom.bank i` via
`Function.update`. -/
theorem HComAndWordState.toHComAndState_setBankOpened (h : HComAndWordState) (i : Fin 2)
    (ids : List ℕ) (val : Bool) :
    (h.setBankOpened i ids val).toHComAndState =
      { h.toHComAndState with
        hcom := HCom2State.mk (Function.update h.toHComAndState.hcom.bank i
          ({ h.toHComAndState.hcom.bank i with
            opened := Function.update (h.toHComAndState.hcom.bank i).opened ids
              (some val) })) } := by
  rw [HComAndWordState.setBankOpened, HComAndWordState.toHComAndState_setHCom,
    toHCom2State_setBankOpened]
  rfl

/-- Initial `HComAndWordState` with slot capacity `c`. -/
@[expose] def HComAndWordState.init (c : ℕ) : HComAndWordState :=
  { hcom := HCom2WordState.init c }

/-- `HComAndWordState.init` interprets to `HComAndState.init`. -/
@[simp] theorem HComAndWordState.toHComAndState_init (c : ℕ) :
    (HComAndWordState.init c).toHComAndState = HComAndState.init c := by
  dsimp only [HComAndWordState.toHComAndState, HComAndWordState.init, HComAndState.init]
  congr 1
  · exact HCom2WordState.toHCom2State_init c
  · funext sender idD
    fin_cases sender <;> rfl

/-- Word-state party-port transition matching `HComAndState.stepInput`. -/
def HComAndWordState.stepInput (i : Fin 2) (x : HComAndInput)
    (s : HComAndWordState) : Option HComAndOutput × HComAndWordState :=
  match x with
  | .commit id b =>
    let res := s.hcom.stepInput i (.commit id b)
    (res.1.map HComOutput.toAnd, { s with hcom := res.2 })
  | .openLin ids =>
    let res := s.hcom.stepInput i (.openLin ids)
    (res.1.map HComOutput.toAnd, { s with hcom := res.2 })
  | .queryCommit id => ((s.hcom.stepInput i (.queryCommit id)).1.map HComOutput.toAnd, s)
  | .queryOpen ids => ((s.hcom.stepInput i (.queryOpen ids)).1.map HComOutput.toAnd, s)
  | .proveAnd idA idB idD =>
    if s.slot i idD = .idle && s.andHolds i idA idB idD then
      (none, s.setAndSlots i ((idD, .pending idA idB) :: s.andSlots i))
    else (none, s)
  | .queryAnd idA idB idD =>
    let sender := 1 - i
    match s.slot sender idD with
    | .verified idA' idB' =>
      if idA' = idA && idB' = idB then (some (.andVerified sender idA idB idD), s)
      else if (s.hcom.bank sender).aborted then (some .aborted, s) else (none, s)
    | .aborted => (some .aborted, s)
    | .idle | .pending _ _ =>
      (if (s.hcom.bank sender).aborted then some .aborted else none, s)

/-- Word-state backdoor transition matching `HComAndState.stepBackdoor`. -/
def HComAndWordState.stepBackdoor (q : HComAndBackdoor) (s : HComAndWordState) :
    Option HComAndOutput × HComAndWordState :=
  match q with
  | .hcom bq =>
    let res := s.hcom.stepBackdoor bq
    (res.1.map HComOutput.toAnd, { s with hcom := res.2 })
  | .queryAnd sender idD =>
    match s.slot sender idD with
    | .pending idA idB | .verified idA idB => (some (.andVerified sender idA idB idD), s)
    | .aborted => (some .aborted, s)
    | .idle => (if (s.hcom.bank sender).aborted then some .aborted else none, s)
  | .deliverAnd sender idD =>
    if !(s.hcom.bank sender).aborted then
      match s.slot sender idD with
      | .pending _ _ =>
        (none, s.setAndSlots sender ((s.andSlots sender).map (verifySlotEntry idD)))
      | _ => (none, s)
    else (none, s)
  | .abortAnd sender idD =>
    match s.slot sender idD with
    | .verified _ _ => (none, s)
    | _ => (none, s.setAndSlots sender ((idD, .aborted) :: s.andSlots sender))

/-- Word-state ideal functionality corresponding to `fHComAnd cap`. -/
def fHComAndWord (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) where
  State := HComAndWordState
  init κ _ := pure (HComAndWordState.init (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

private theorem hcom_setAndSlots (s : HComAndWordState) (sender : Fin 2)
    (l : List (ℕ × AndSlotState)) :
    (s.setAndSlots sender l).hcom = s.hcom := by
  dsimp only [HComAndWordState.setAndSlots]
  split_ifs <;> rfl

private theorem andSlots_setAndSlots (s : HComAndWordState) (sender i : Fin 2)
    (l : List (ℕ × AndSlotState)) :
    (s.setAndSlots sender l).andSlots i = if i = sender then l else s.andSlots i := by
  fin_cases sender <;> fin_cases i <;> rfl

private theorem toHComAndState_cons_andSlots (s : HComAndWordState) (sender : Fin 2)
    (idD : ℕ) (st : AndSlotState) :
    (s.setAndSlots sender ((idD, st) :: s.andSlots sender)).toHComAndState =
      s.toHComAndState.setAnd sender idD st := by
  dsimp only [HComAndWordState.toHComAndState, HComAndState.setAnd, HComAndWordState.slot]
  rw [hcom_setAndSlots]
  congr 1
  funext i k
  rw [andSlots_setAndSlots]
  by_cases hi : i = sender
  · subst hi
    by_cases hk : k = idD
    · subst hk
      simp [Function.update]
    · have hki : (k == idD) = false := beq_false_of_ne hk
      simp [List.lookup_cons, hki, Function.update_of_ne hk]
  · simp [hi]

private theorem lookup_map_verifySlotEntry (idD k : ℕ) (l : List (ℕ × AndSlotState)) :
    (l.map (verifySlotEntry idD)).lookup k =
      if k = idD then
        match l.lookup idD with
        | some (.pending a b) => some (.verified a b)
        | r => r
      else l.lookup k := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, st⟩
    by_cases hak : a = k
    · subst hak
      by_cases hkid : a = idD
      · subst hkid
        cases st <;> simp [verifySlotEntry]
      · cases st <;> simp [verifySlotEntry, hkid]
    · have hka : (k == a) = false := beq_false_of_ne (Ne.symm hak)
      by_cases hkid : k = idD
      · subst hkid
        cases st <;> simp [List.lookup_cons, verifySlotEntry, hka, hak, ih]
      · cases st with
        | pending idA idB =>
          simp only [List.map_cons, verifySlotEntry]
          split_ifs <;> simp [List.lookup_cons, hka, hkid, ih]
        | idle | verified _ _ | aborted =>
          simp [List.lookup_cons, verifySlotEntry, hka, hkid, ih]

private theorem toHComAndState_deliverAnd (s : HComAndWordState) (sender : Fin 2)
    (idD idA idB : ℕ) (hpend : s.slot sender idD = .pending idA idB) :
    (s.setAndSlots sender ((s.andSlots sender).map (verifySlotEntry idD))).toHComAndState =
      s.toHComAndState.setAnd sender idD (.verified idA idB) := by
  dsimp only [HComAndWordState.slot] at hpend
  have hlook : (s.andSlots sender).lookup idD = some (.pending idA idB) := by
    cases hl : (s.andSlots sender).lookup idD with
    | none => simp [hl] at hpend
    | some st =>
      simp only [hl, Option.getD_some] at hpend
      subst hpend
      rfl
  dsimp only [HComAndWordState.toHComAndState, HComAndState.setAnd, HComAndWordState.slot]
  rw [hcom_setAndSlots]
  congr 1
  funext i k
  rw [andSlots_setAndSlots]
  by_cases hi : i = sender
  · subst hi
    by_cases hk : k = idD
    · subst hk
      simp [lookup_map_verifySlotEntry, hlook]
    · simp [lookup_map_verifySlotEntry, hk]
  · simp [hi]

private theorem prod_map_hcom_ext (s : HComAndWordState) {o1 o2 : Option HComOutput}
    {h1 : HCom2WordState} {h2 : HCom2State}
    (h : (o1, h1.toHCom2State) = (o2, h2)) :
    (o1.map HComOutput.toAnd, ({ s with hcom := h1 } : HComAndWordState).toHComAndState) =
      (o2.map HComOutput.toAnd,
        ({ hcom := h2, andSlots := s.toHComAndState.andSlots } : HComAndState)) := by
  rcases Prod.ext_iff.mp h with ⟨ho, hh⟩
  refine Prod.ext (congrArg (Option.map HComOutput.toAnd) ho) ?_
  exact congrArg (fun h' => ({ hcom := h', andSlots := s.toHComAndState.andSlots } : HComAndState))
    hh

/-- `HComAndWordState.stepInput` commutes with `toHComAndState`. -/
theorem HComAndWordState.stepInput_toHComAndState (i : Fin 2) (x : HComAndInput)
    (s : HComAndWordState) :
    let res := s.stepInput i x
    (res.1, res.2.toHComAndState) = s.toHComAndState.stepInput i x := by
  cases x with
  | commit id b =>
    dsimp only [HComAndWordState.stepInput, HComAndState.stepInput]
    exact prod_map_hcom_ext s (HCom2WordState.stepInput_toHCom2State i (.commit id b) s.hcom)
  | openLin ids =>
    dsimp only [HComAndWordState.stepInput, HComAndState.stepInput]
    exact prod_map_hcom_ext s (HCom2WordState.stepInput_toHCom2State i (.openLin ids) s.hcom)
  | queryCommit id =>
    dsimp only [HComAndWordState.stepInput, HComAndState.stepInput]
    exact Prod.ext (congrArg (Option.map HComOutput.toAnd)
      (Prod.ext_iff.mp (HCom2WordState.stepInput_toHCom2State i (.queryCommit id) s.hcom)).1) rfl
  | queryOpen ids =>
    dsimp only [HComAndWordState.stepInput, HComAndState.stepInput]
    exact Prod.ext (congrArg (Option.map HComOutput.toAnd)
      (Prod.ext_iff.mp (HCom2WordState.stepInput_toHCom2State i (.queryOpen ids) s.hcom)).1) rfl
  | proveAnd idA idB idD =>
    dsimp only [HComAndWordState.stepInput, HComAndState.stepInput]
    have hslot : s.slot i idD = s.toHComAndState.andSlots i idD := rfl
    have hholds : s.andHolds i idA idB idD = s.toHComAndState.andHolds i idA idB idD := rfl
    rw [← hslot, ← hholds]
    split_ifs
    · exact Prod.ext rfl (toHComAndState_cons_andSlots s i idD (.pending idA idB))
    · rfl
  | queryAnd idA idB idD =>
    dsimp only [HComAndWordState.stepInput, HComAndState.stepInput]
    have hslot : s.slot (1 - i) idD = s.toHComAndState.andSlots (1 - i) idD := rfl
    have hab : (s.hcom.bank (1 - i)).aborted = (s.toHComAndState.hcom.bank (1 - i)).aborted := rfl
    rw [← hslot, ← hab]
    cases s.slot (1 - i) idD with
    | verified _ _ =>
      dsimp only
      split_ifs <;> rfl
    | idle | pending _ _ | aborted => exact rfl

/-- `HComAndWordState.stepBackdoor` commutes with `toHComAndState`. -/
theorem HComAndWordState.stepBackdoor_toHComAndState (q : HComAndBackdoor)
    (s : HComAndWordState) :
    let res := s.stepBackdoor q
    (res.1, res.2.toHComAndState) = s.toHComAndState.stepBackdoor q := by
  cases q with
  | hcom bq =>
    dsimp only [HComAndWordState.stepBackdoor, HComAndState.stepBackdoor]
    rcases Prod.ext_iff.mp (HCom2WordState.stepBackdoor_toHCom2State bq s.hcom) with ⟨h1, h2⟩
    refine Prod.ext (congrArg (Option.map HComOutput.toAnd) h1) ?_
    exact congrArg (fun h => ({ hcom := h, andSlots := s.toHComAndState.andSlots } : HComAndState))
      h2
  | queryAnd sender idD =>
    dsimp only [HComAndWordState.stepBackdoor, HComAndState.stepBackdoor]
    have hslot : s.slot sender idD = s.toHComAndState.andSlots sender idD := rfl
    have hab : (s.hcom.bank sender).aborted = (s.toHComAndState.hcom.bank sender).aborted := rfl
    rw [← hslot, ← hab]
    cases s.slot sender idD <;> rfl
  | deliverAnd sender idD =>
    dsimp only [HComAndWordState.stepBackdoor, HComAndState.stepBackdoor]
    have hslot : s.slot sender idD = s.toHComAndState.andSlots sender idD := rfl
    have hab : (s.hcom.bank sender).aborted = (s.toHComAndState.hcom.bank sender).aborted := rfl
    rw [← hslot, ← hab]
    split_ifs
    · cases hst : s.slot sender idD with
      | pending idA idB => exact Prod.ext rfl (toHComAndState_deliverAnd s sender idD idA idB hst)
      | idle | verified _ _ | aborted => rfl
    · rfl
  | abortAnd sender idD =>
    dsimp only [HComAndWordState.stepBackdoor, HComAndState.stepBackdoor]
    have hslot : s.slot sender idD = s.toHComAndState.andSlots sender idD := rfl
    rw [← hslot]
    cases s.slot sender idD with
    | verified _ _ => rfl
    | idle | pending _ _ | aborted =>
      exact Prod.ext rfl (toHComAndState_cons_andSlots s sender idD .aborted)

/-- Exact UC execution equivalence between `fHComAndWord cap` and `fHComAnd cap`. -/
theorem eval_exec_fHComAndWord_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (fHComAndWord cap).toProtocol A C Z κ z).eval =
      (exec (fHComAnd cap).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (fHComAndWord cap).toProtocol
    (fHComAnd cap).toProtocol A C Z κ z HComAndWordState.toHComAndState ?_ fun q s => ?_
  · simp only [IdealFunctionality.toProtocol, fHComAndWord, fHComAnd,
      HComAndWordState.toHComAndState_init, ProbComp.eval_pure, PMF.pure_map]
  · change HComAndWordState at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fHComAndWord, fHComAnd, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    · exact congrArg PMF.pure (HComAndWordState.stepInput_toHComAndState i x s)
    · exact congrArg PMF.pure (HComAndWordState.stepBackdoor_toHComAndState bq s)

/-! ### Polynomial-time transitions and strict-PPT certificate for `fHComAndWord` -/

@[local fun_prop]
private theorem computable_hcomAndWord_andSlots :
    ComputableInPolyTime (fun p : HComAndWordState × Fin 2 => p.1.andSlots p.2)
      (encProd encHComAndWordState (encFinEnum (Fin 2)))
      (encList (encProd encNat encAndSlotState)) := by
  have hDec0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [HComAndWordState.andSlots]

@[local fun_prop]
private theorem computable_hcomAndWord_setAndSlots :
    ComputableInPolyTime
      (fun p : HComAndWordState × Fin 2 × List (ℕ × AndSlotState) =>
        p.1.setAndSlots p.2.1 p.2.2)
      (encProd encHComAndWordState
        (encProd (encFinEnum (Fin 2)) (encList (encProd encNat encAndSlotState))))
      encHComAndWordState := by
  have hDec0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [HComAndWordState.setAndSlots]

@[local fun_prop]
private theorem computable_hcomAndWord_bank :
    ComputableInPolyTime (fun p : HComAndWordState × Fin 2 => p.1.hcom.bank p.2)
      (encProd encHComAndWordState (encFinEnum (Fin 2))) encHComWordState := by
  have hDec0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [HCom2WordState.bank]

@[local fun_prop]
private theorem computable_hcomAndWord_slot :
    ComputableInPolyTime
      (fun p : HComAndWordState × Fin 2 × ℕ => p.1.slot p.2.1 p.2.2)
      (encProd encHComAndWordState (encProd (encFinEnum (Fin 2)) encNat))
      encAndSlotState := by
  realize_ppt [HComAndWordState.slot]

@[local fun_prop]
private theorem computable_hcomAndWord_andHolds :
    ComputableInPolyTime
      (fun p : HComAndWordState × Fin 2 × ℕ × ℕ × ℕ =>
        p.1.andHolds p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encHComAndWordState
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))))
      encBool := by
  realize_ppt [HComAndWordState.andHolds]

@[local fun_prop]
private theorem computable_hcomAndWord_oppFin :
    ComputableInPolyTime (fun i : Fin 2 => 1 - i) (encFinEnum (Fin 2)) (encFinEnum (Fin 2)) :=
  .of_finite _

@[local fun_prop]
private theorem computable_andSlotEquiv :
    ComputableInPolyTime andSlotEquiv encAndSlotState
      (encSum encUnit (encSum (encProd encNat encNat)
        (encSum (encProd encNat encNat) encUnit))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_andSlotEquiv_symm :
    ComputableInPolyTime andSlotEquiv.symm
      (encSum encUnit (encSum (encProd encNat encNat)
        (encSum (encProd encNat encNat) encUnit)))
      encAndSlotState :=
  ComputableInPolyTime.of_eq fun _ => by simp [encAndSlotState]

@[local fun_prop]
private theorem computable_andSlot_verified {γ : Type} {eg : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a eg encNat)
    (hb : ComputableInPolyTime b eg encNat) :
    ComputableInPolyTime (fun x => AndSlotState.verified (a x) (b x)) eg encAndSlotState :=
  (by realize_ppt : ComputableInPolyTime
    (fun x => andSlotEquiv.symm (.inr (.inl (a x, b x)))) eg encAndSlotState).of_enc_eq fun x => by
    simp [andSlotEquiv]

@[local fun_prop]
private theorem computable_andSlotEquiv_symm_inr_inr :
    ComputableInPolyTime (fun u : (ℕ × ℕ) ⊕ Unit => andSlotEquiv.symm (.inr (.inr u)))
      (encSum (encProd encNat encNat) encUnit) encAndSlotState := by
  realize_ppt

@[local fun_prop]
private theorem computable_andSlot_pending {γ : Type} {eg : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a eg encNat)
    (hb : ComputableInPolyTime b eg encNat) :
    ComputableInPolyTime (fun x => AndSlotState.pending (a x) (b x)) eg encAndSlotState :=
  (computable_andSlotEquiv_symm_inr_inr.comp (by
    realize_ppt : ComputableInPolyTime (fun x => (Sum.inl (a x, b x) : (ℕ × ℕ) ⊕ Unit)) eg
      (encSum (encProd encNat encNat) encUnit))).of_enc_eq fun x => by
    simp [andSlotEquiv]

private def encAndSlotState_elim {α : Type} (st : AndSlotState)
    (g0 : α) (g1 : ℕ × ℕ → α) (g2 : ℕ × ℕ → α) (g3 : α) : α :=
  match st with
  | .idle => g0
  | .verified idA idB => g1 (idA, idB)
  | .pending idA idB => g2 (idA, idB)
  | .aborted => g3

private theorem encAndSlotState_elim_polyTime {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {g0 : γ × Unit → δ} {g1 : γ × (ℕ × ℕ) → δ} {g2 : γ × (ℕ × ℕ) → δ} {g3 : γ × Unit → δ}
    (hg0 : ComputableInPolyTime g0 (encProd eg encUnit) ed)
    (hg1 : ComputableInPolyTime g1 (encProd eg (encProd encNat encNat)) ed)
    (hg2 : ComputableInPolyTime g2 (encProd eg (encProd encNat encNat)) ed)
    (hg3 : ComputableInPolyTime g3 (encProd eg encUnit) ed) :
    ComputableInPolyTime
      (fun p : γ × AndSlotState =>
        encAndSlotState_elim p.2 (g0 (p.1, ())) (fun x => g1 (p.1, x))
          (fun x => g2 (p.1, x)) (g3 (p.1, ())))
      (encProd eg encAndSlotState) ed := by
  have h23 : ComputableInPolyTime
      (fun p : γ × ((ℕ × ℕ) ⊕ Unit) =>
        Sum.elim (fun x => g2 (p.1, x)) (fun u => g3 (p.1, u)) p.2)
      (encProd eg (encSum (encProd encNat encNat) encUnit)) ed :=
    ComputableInPolyTime.sumElimSnd (left := fun g x => g2 (g, x))
      (right := fun g u => g3 (g, u)) hg2 hg3
  have h123 : ComputableInPolyTime
      (fun p : γ × ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit)) =>
        Sum.elim (fun x => g1 (p.1, x))
          (fun r : (ℕ × ℕ) ⊕ Unit =>
            Sum.elim (fun x => g2 (p.1, x)) (fun u => g3 (p.1, u)) r) p.2)
      (encProd eg (encSum (encProd encNat encNat)
        (encSum (encProd encNat encNat) encUnit))) ed :=
    ComputableInPolyTime.sumElimSnd (left := fun g x => g1 (g, x))
      (right := fun g r => Sum.elim (fun x => g2 (g, x)) (fun u => g3 (g, u)) r) hg1 h23
  have helim : ComputableInPolyTime
      (fun p : γ × (Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit))) =>
        Sum.elim (fun u => g0 (p.1, u))
          (fun r : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Unit) =>
            Sum.elim (fun x => g1 (p.1, x))
              (fun r' : (ℕ × ℕ) ⊕ Unit =>
                Sum.elim (fun x => g2 (p.1, x)) (fun u => g3 (p.1, u)) r') r) p.2)
      (encProd eg (encSum encUnit (encSum (encProd encNat encNat)
        (encSum (encProd encNat encNat) encUnit)))) ed :=
    ComputableInPolyTime.sumElimSnd (left := fun g u => g0 (g, u))
      (right := fun g r => Sum.elim (fun x => g1 (g, x))
        (fun r' => Sum.elim (fun x => g2 (g, x)) (fun u => g3 (g, u)) r') r) hg0 h123
  have hmap : ComputableInPolyTime
      (fun p : γ × AndSlotState => (p.1, andSlotEquiv p.2))
      (encProd eg encAndSlotState)
      (encProd eg (encSum encUnit (encSum (encProd encNat encNat)
        (encSum (encProd encNat encNat) encUnit)))) := by
    realize_ppt
  exact (helim.comp hmap).of_enc_eq fun ⟨_, st⟩ => by
    cases st <;> simp [andSlotEquiv, encAndSlotState_elim]

@[local fun_prop]
private theorem computable_hcomAndWord_verifyMap :
    ComputableInPolyTime
      (fun p : (List (ℕ × AndSlotState)) × ℕ => (p.1).map (verifySlotEntry p.2))
      (encProd (encList (encProd encNat encAndSlotState)) encNat)
      (encList (encProd encNat encAndSlotState)) := by
  have helim : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × AndSlotState =>
        encAndSlotState_elim p.2 (p.1.2, AndSlotState.idle)
          (fun ab => (p.1.2, AndSlotState.verified ab.1 ab.2))
          (fun ab => if p.1.2 = p.1.1 then (p.1.2, AndSlotState.verified ab.1 ab.2)
            else (p.1.2, AndSlotState.pending ab.1 ab.2))
          (p.1.2, AndSlotState.aborted))
      (encProd (encProd encNat encNat) encAndSlotState)
      (encProd encNat encAndSlotState) :=
    encAndSlotState_elim_polyTime
      (g0 := fun p : (ℕ × ℕ) × Unit => (p.1.2, AndSlotState.idle))
      (g1 := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.2, AndSlotState.verified p.2.1 p.2.2))
      (g2 := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        if p.1.2 = p.1.1 then (p.1.2, AndSlotState.verified p.2.1 p.2.2)
        else (p.1.2, AndSlotState.pending p.2.1 p.2.2))
      (g3 := fun p : (ℕ × ℕ) × Unit => (p.1.2, AndSlotState.aborted))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hperm : ComputableInPolyTime
      (fun p : ℕ × (ℕ × AndSlotState) => ((p.1, p.2.1), p.2.2))
      (encProd encNat (encProd encNat encAndSlotState))
      (encProd (encProd encNat encNat) encAndSlotState) := by
    realize_ppt
  have hf : ComputableInPolyTime
      (fun p : ℕ × (ℕ × AndSlotState) => verifySlotEntry p.1 p.2)
      (encProd encNat (encProd encNat encAndSlotState))
      (encProd encNat encAndSlotState) :=
    (helim.comp hperm).of_enc_eq fun ⟨idD, k, st⟩ => by
      cases st <;> simp [verifySlotEntry, encAndSlotState_elim]
  exact ComputableInPolyTime.mapWith hf (.snd _ _) (.fst _ _)

private theorem computable_hcomAndWord_slotMatch {α δ : Type}
    {ea : α ↪ List Bool} {ed : δ ↪ List Bool}
    {f : (AndSlotState × HComAndWordState) × α → δ}
    {g0 : (HComAndWordState × α) × Unit → δ}
    {g1 : (HComAndWordState × α) × (ℕ × ℕ) → δ}
    {g2 : (HComAndWordState × α) × (ℕ × ℕ) → δ}
    {g3 : (HComAndWordState × α) × Unit → δ}
    (hg0 : ComputableInPolyTime g0 (encProd (encProd encHComAndWordState ea) encUnit) ed)
    (hg1 : ComputableInPolyTime g1
      (encProd (encProd encHComAndWordState ea) (encProd encNat encNat)) ed)
    (hg2 : ComputableInPolyTime g2
      (encProd (encProd encHComAndWordState ea) (encProd encNat encNat)) ed)
    (hg3 : ComputableInPolyTime g3 (encProd (encProd encHComAndWordState ea) encUnit) ed)
    (hf : ∀ (st : AndSlotState) (s : HComAndWordState) (x : α),
      encAndSlotState_elim st (g0 ((s, x), ())) (fun ab => g1 ((s, x), ab))
        (fun ab => g2 ((s, x), ab)) (g3 ((s, x), ())) = f ((st, s), x)) :
    ComputableInPolyTime f
      (encProd (encProd encAndSlotState encHComAndWordState) ea) ed := by
  have helim := encAndSlotState_elim_polyTime hg0 hg1 hg2 hg3
  have hperm : ComputableInPolyTime
      (fun p : (AndSlotState × HComAndWordState) × α => ((p.1.2, p.2), p.1.1))
      (encProd (encProd encAndSlotState encHComAndWordState) ea)
      (encProd (encProd encHComAndWordState ea) encAndSlotState) := by
    realize_ppt
  exact (helim.comp hperm).of_enc_eq fun ⟨⟨st, s⟩, x⟩ => congrArg ed (hf st s x).symm

@[local fun_prop]
private theorem computable_hcomAndWord_slotMatchInput :
    ComputableInPolyTime
      (fun p : ((AndSlotState × HComAndWordState) × Fin 2 × ℕ × ℕ × ℕ) =>
        match p.1.1 with
        | .verified idA' idB' =>
          if idA' = p.2.2.1 && idB' = p.2.2.2.1 then
            (some (HComAndOutput.andVerified p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2), p.1.2)
          else if (p.1.2.hcom.bank p.2.1).aborted then (some HComAndOutput.aborted, p.1.2)
          else (none, p.1.2)
        | .aborted => (some HComAndOutput.aborted, p.1.2)
        | .idle | .pending _ _ =>
          (if (p.1.2.hcom.bank p.2.1).aborted then some HComAndOutput.aborted else none, p.1.2))
      (encProd (encProd encAndSlotState encHComAndWordState)
        (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))))
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) :=
  computable_hcomAndWord_slotMatch
    (g0 := fun p : (HComAndWordState × Fin 2 × ℕ × ℕ × ℕ) × Unit =>
      (if (p.1.1.hcom.bank p.1.2.1).aborted then some HComAndOutput.aborted else none, p.1.1))
    (g1 := fun p : (HComAndWordState × Fin 2 × ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
      if p.2.1 = p.1.2.2.1 && p.2.2 = p.1.2.2.2.1 then
        (some (HComAndOutput.andVerified p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2), p.1.1)
      else if (p.1.1.hcom.bank p.1.2.1).aborted then (some HComAndOutput.aborted, p.1.1)
      else (none, p.1.1))
    (g2 := fun p : (HComAndWordState × Fin 2 × ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
      (if (p.1.1.hcom.bank p.1.2.1).aborted then some HComAndOutput.aborted else none, p.1.1))
    (g3 := fun p : (HComAndWordState × Fin 2 × ℕ × ℕ × ℕ) × Unit =>
      (some HComAndOutput.aborted, p.1.1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    fun st _ _ => by cases st <;> simp [encAndSlotState_elim]

@[local fun_prop]
private theorem computable_hcomAndWord_slotMatchQueryBack :
    ComputableInPolyTime
      (fun p : (AndSlotState × HComAndWordState) × Fin 2 × ℕ =>
        match p.1.1 with
        | .pending idA idB | .verified idA idB =>
          (some (HComAndOutput.andVerified p.2.1 idA idB p.2.2), p.1.2)
        | .aborted => (some HComAndOutput.aborted, p.1.2)
        | .idle =>
          (if (p.1.2.hcom.bank p.2.1).aborted then some HComAndOutput.aborted else none, p.1.2))
      (encProd (encProd encAndSlotState encHComAndWordState) (encProd (encFinEnum (Fin 2)) encNat))
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) :=
  computable_hcomAndWord_slotMatch
    (g0 := fun p : (HComAndWordState × Fin 2 × ℕ) × Unit =>
      (if (p.1.1.hcom.bank p.1.2.1).aborted then some HComAndOutput.aborted else none, p.1.1))
    (g1 := fun p : (HComAndWordState × Fin 2 × ℕ) × (ℕ × ℕ) =>
      (some (HComAndOutput.andVerified p.1.2.1 p.2.1 p.2.2 p.1.2.2), p.1.1))
    (g2 := fun p : (HComAndWordState × Fin 2 × ℕ) × (ℕ × ℕ) =>
      (some (HComAndOutput.andVerified p.1.2.1 p.2.1 p.2.2 p.1.2.2), p.1.1))
    (g3 := fun p : (HComAndWordState × Fin 2 × ℕ) × Unit =>
      (some HComAndOutput.aborted, p.1.1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    fun st _ _ => by cases st <;> simp [encAndSlotState_elim]

@[local fun_prop]
private theorem computable_hcomAndWord_slotMatchDeliver :
    ComputableInPolyTime
      (fun p : (AndSlotState × HComAndWordState) × Fin 2 × ℕ =>
        match p.1.1 with
        | .pending _ _ =>
          (none, p.1.2.setAndSlots p.2.1 ((p.1.2.andSlots p.2.1).map (verifySlotEntry p.2.2)))
        | _ => (none, p.1.2))
      (encProd (encProd encAndSlotState encHComAndWordState) (encProd (encFinEnum (Fin 2)) encNat))
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) :=
  computable_hcomAndWord_slotMatch
    (g0 := fun p : (HComAndWordState × Fin 2 × ℕ) × Unit => (none, p.1.1))
    (g1 := fun p : (HComAndWordState × Fin 2 × ℕ) × (ℕ × ℕ) => (none, p.1.1))
    (g2 := fun p : (HComAndWordState × Fin 2 × ℕ) × (ℕ × ℕ) =>
      (none, p.1.1.setAndSlots p.1.2.1 ((p.1.1.andSlots p.1.2.1).map (verifySlotEntry p.1.2.2))))
    (g3 := fun p : (HComAndWordState × Fin 2 × ℕ) × Unit => (none, p.1.1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    fun st _ _ => by cases st <;> simp [encAndSlotState_elim]

@[local fun_prop]
private theorem computable_hcomAndWord_slotMatchAbort :
    ComputableInPolyTime
      (fun p : (AndSlotState × HComAndWordState) × Fin 2 × ℕ =>
        match p.1.1 with
        | .verified _ _ => (none, p.1.2)
        | _ => (none, p.1.2.setAndSlots p.2.1
          ((p.2.2, AndSlotState.aborted) :: p.1.2.andSlots p.2.1)))
      (encProd (encProd encAndSlotState encHComAndWordState) (encProd (encFinEnum (Fin 2)) encNat))
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) :=
  computable_hcomAndWord_slotMatch
    (g0 := fun p : (HComAndWordState × Fin 2 × ℕ) × Unit =>
      (none, p.1.1.setAndSlots p.1.2.1
        ((p.1.2.2, AndSlotState.aborted) :: p.1.1.andSlots p.1.2.1)))
    (g1 := fun p : (HComAndWordState × Fin 2 × ℕ) × (ℕ × ℕ) => (none, p.1.1))
    (g2 := fun p : (HComAndWordState × Fin 2 × ℕ) × (ℕ × ℕ) =>
      (none, p.1.1.setAndSlots p.1.2.1
        ((p.1.2.2, AndSlotState.aborted) :: p.1.1.andSlots p.1.2.1)))
    (g3 := fun p : (HComAndWordState × Fin 2 × ℕ) × Unit =>
      (none, p.1.1.setAndSlots p.1.2.1
        ((p.1.2.2, AndSlotState.aborted) :: p.1.1.andSlots p.1.2.1)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    fun st _ _ => by cases st <;> simp [encAndSlotState_elim]

/-- `HComAndWordState.stepInput` is computable in polynomial time over `hcomAndPartyPort`. -/
theorem computable_hcomAndWord_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × HComAndInput) × HComAndWordState => p.2.stepInput p.1.1 p.1.2)
      (encProd hcomAndPartyPort.query encHComAndWordState)
      (encProd hcomAndPartyPort.reply encHComAndWordState) := by
  have hHCom := computable_hcom2Word_stepInput
  change ComputableInPolyTime _
    (encProd (encProd (encFinEnum (Fin 2)) encHComAndInput) encHComAndWordState)
    (encProd (encSilentOption encHComAndOutput) encHComAndWordState)
  have helim : ComputableInPolyTime
      (fun p : (HComAndWordState × Fin 2) × HComAndInput => p.1.1.stepInput p.1.2 p.2)
      (encProd (encProd encHComAndWordState (encFinEnum (Fin 2))) encHComAndInput)
      (encProd (encSilentOption encHComAndOutput) encHComAndWordState) := by
    refine (encHComAndInput_elim_polyTime
      (g0 := fun p : (HComAndWordState × Fin 2) × (ℕ × Bool) =>
        p.1.1.stepInput p.1.2 (.commit p.2.1 p.2.2))
      (g1 := fun p : (HComAndWordState × Fin 2) × List ℕ =>
        p.1.1.stepInput p.1.2 (.openLin p.2))
      (g2 := fun p : (HComAndWordState × Fin 2) × ℕ =>
        p.1.1.stepInput p.1.2 (.queryCommit p.2))
      (g3 := fun p : (HComAndWordState × Fin 2) × List ℕ =>
        p.1.1.stepInput p.1.2 (.queryOpen p.2))
      (g4 := fun p : (HComAndWordState × Fin 2) × (ℕ × ℕ × ℕ) =>
        p.1.1.stepInput p.1.2 (.proveAnd p.2.1 p.2.2.1 p.2.2.2))
      (g5 := fun p : (HComAndWordState × Fin 2) × (ℕ × ℕ × ℕ) =>
        p.1.1.stepInput p.1.2 (.queryAnd p.2.1 p.2.2.1 p.2.2.2))
      ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HComAndWordState.stepInput]
  have hperm : ComputableInPolyTime
      (fun p : (Fin 2 × HComAndInput) × HComAndWordState => ((p.2, p.1.1), p.1.2))
      (encProd (encProd (encFinEnum (Fin 2)) encHComAndInput) encHComAndWordState)
      (encProd (encProd encHComAndWordState (encFinEnum (Fin 2))) encHComAndInput) := by
    realize_ppt
  exact helim.comp hperm

/-- `HComAndWordState.stepBackdoor` is computable in polynomial time over `hcomAndBackPort`. -/
theorem computable_hcomAndWord_stepBackdoor :
    ComputableInPolyTime
      (fun p : HComAndBackdoor × HComAndWordState => p.2.stepBackdoor p.1)
      (encProd hcomAndBackPort.query encHComAndWordState)
      (encProd hcomAndBackPort.reply encHComAndWordState) := by
  have hHCom := computable_hcom2Word_stepBackdoor
  change ComputableInPolyTime _ (encProd encHComAndBackdoor encHComAndWordState)
    (encProd (encSilentOption encHComAndOutput) encHComAndWordState)
  have harg : ComputableInPolyTime
      (fun p : HComAndWordState × (Fin 2 × ℕ) =>
        ((p.1.slot p.2.1 p.2.2, p.1), p.2))
      (encProd encHComAndWordState (encProd (encFinEnum (Fin 2)) encNat))
      (encProd (encProd encAndSlotState encHComAndWordState)
        (encProd (encFinEnum (Fin 2)) encNat)) := by
    realize_ppt
  refine ((encHComAndBackdoor_elim_polyTime
    (g0 := fun p : HComAndWordState × HCom2Backdoor => p.1.stepBackdoor (.hcom p.2))
    (g1 := fun p : HComAndWordState × (Fin 2 × ℕ) => p.1.stepBackdoor (.queryAnd p.2.1 p.2.2))
    (g2 := fun p : HComAndWordState × (Fin 2 × ℕ) => p.1.stepBackdoor (.deliverAnd p.2.1 p.2.2))
    (g3 := fun p : HComAndWordState × (Fin 2 × ℕ) => p.1.stepBackdoor (.abortAnd p.2.1 p.2.2))
    ?_ ?_ ?_ ?_).comp ((ComputableInPolyTime.snd _ _).prod (.fst _ _))).of_enc_eq
      fun ⟨q, _⟩ => by cases q <;> rfl
  · realize_ppt [HComAndWordState.stepBackdoor]
  · realize_ppt [HComAndWordState.stepBackdoor]
  · dsimp only [HComAndWordState.stepBackdoor]
    have hc : ComputableInPolyTime
        (fun p : HComAndWordState × (Fin 2 × ℕ) => !(p.1.hcom.bank p.2.1).aborted)
        (encProd encHComAndWordState (encProd (encFinEnum (Fin 2)) encNat)) encBool := by
      realize_ppt
    exact hc.ite (computable_hcomAndWord_slotMatchDeliver.comp harg) (by realize_ppt)
  · dsimp only [HComAndWordState.stepBackdoor]
    exact computable_hcomAndWord_slotMatchAbort.comp harg

/-- `HComAndWordState.setBankBit` is computable in polynomial time. -/
theorem computable_hcomAndWord_setBankBit {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HComAndWordState} {i : γ → Fin 2} {id : γ → ℕ} {b : γ → Bool}
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hid : ComputableInPolyTime id eg encNat) (hb : ComputableInPolyTime b eg encBool) :
    ComputableInPolyTime (fun x => (h x).setBankBit (i x) (id x) (b x))
      eg encHComAndWordState := by
  have hBank := computable_hcom2Word_setBankBit
    (by realize_ppt : ComputableInPolyTime (fun x => (h x).hcom) eg encHCom2WordState)
    hi hid hb
  realize_ppt [HComAndWordState.setBankBit]

/-- `HComAndWordState.setBankOpened` is computable in polynomial time. -/
theorem computable_hcomAndWord_setBankOpened {γ : Type} {eg : γ ↪ List Bool}
    {h : γ → HComAndWordState} {i : γ → Fin 2} {ids : γ → List ℕ} {val : γ → Bool}
    (hh : ComputableInPolyTime h eg encHComAndWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hids : ComputableInPolyTime ids eg (encList encNat))
    (hval : ComputableInPolyTime val eg encBool) :
    ComputableInPolyTime (fun x => (h x).setBankOpened (i x) (ids x) (val x))
      eg encHComAndWordState := by
  have hBank := computable_hcom2Word_setBankOpened
    (by realize_ppt : ComputableInPolyTime (fun x => (h x).hcom) eg encHCom2WordState)
    hi hids hval
  realize_ppt [HComAndWordState.setBankOpened]

private theorem length_encHComAndWordState (s : HComAndWordState) :
    (encHComAndWordState s).length =
      2 * (encHCom2WordState s.hcom).length +
      2 * (encList (encProd encNat encAndSlotState) s.andSlots0).length +
      (encList (encProd encNat encAndSlotState) s.andSlots1).length + 2 := by
  enc_len [encHComAndWordState_apply, encHComAndWordStateFields]

/-- Encoded-state growth bound when replacing the `hcom` field of `HComAndWordState`. -/
theorem length_encHComAndWordState_setHCom_le (s : HComAndWordState)
    {h' : HCom2WordState} {d : ℕ}
    (hh : (encHCom2WordState h').length ≤ (encHCom2WordState s.hcom).length + d) :
    (encHComAndWordState { s with hcom := h' }).length ≤
      (encHComAndWordState s).length + 2 * d := by
  rw [length_encHComAndWordState, length_encHComAndWordState]
  dsimp only
  omega

/-- Replacing commitment bank `i` of an `HComAndWordState` by a bank whose encoding is at most
`d` bits longer grows the encoded state by at most `4 * d` bits. -/
theorem length_encHComAndWordState_setBank_le (h : HComAndWordState) (i : Fin 2)
    (b' : HComWordState) {d : ℕ}
    (hb : (encHComWordState b').length ≤ (encHComWordState (h.hcom.bank i)).length + d) :
    (encHComAndWordState { h with hcom := h.hcom.setBank i b' }).length ≤
      (encHComAndWordState h).length + 4 * d :=
  (length_encHComAndWordState_setHCom_le h
    (length_encHCom2WordState_setBank_le h.hcom i hb)).trans (by omega)

/-- Encoded-state growth bound for `HComAndWordState.setBankBit`. -/
theorem length_encHComAndWordState_setBankBit_le (h : HComAndWordState) (i : Fin 2)
    (id : ℕ) (b : Bool) :
    (encHComAndWordState (h.setBankBit i id b)).length ≤
      (encHComAndWordState h).length + 32 * (encNat id).length + 40 := by
  have hh := length_encHCom2WordState_setBankBit_le h.hcom i id b
  rw [Nat.add_assoc] at hh
  exact (length_encHComAndWordState_setHCom_le h hh).trans (by omega)

/-- Encoded-state growth bound for `HComAndWordState.setBankOpened`. -/
theorem length_encHComAndWordState_setBankOpened_le (h : HComAndWordState) (i : Fin 2)
    (ids : List ℕ) (val : Bool) :
    (encHComAndWordState (h.setBankOpened i ids val)).length ≤
      (encHComAndWordState h).length + 32 * (encList encNat ids).length + 40 := by
  have hh := length_encHCom2WordState_setBankOpened_le h.hcom i ids val
  rw [Nat.add_assoc] at hh
  exact (length_encHComAndWordState_setHCom_le h hh).trans (by omega)

private theorem length_encHComAndWordState_setAndSlots_le (s : HComAndWordState)
    (sender : Fin 2) {l' : List (ℕ × AndSlotState)} {d : ℕ}
    (hl : (encList (encProd encNat encAndSlotState) l').length ≤
      (encList (encProd encNat encAndSlotState) (s.andSlots sender)).length + d) :
    (encHComAndWordState (s.setAndSlots sender l')).length ≤
      (encHComAndWordState s).length + 2 * d := by
  dsimp only [HComAndWordState.andSlots, HComAndWordState.setAndSlots] at hl ⊢
  split_ifs at hl ⊢
  · rw [length_encHComAndWordState, length_encHComAndWordState]
    dsimp only
    omega
  · rw [length_encHComAndWordState, length_encHComAndWordState]
    dsimp only
    omega

private theorem length_encList_map_verifySlotEntry_le (idD : ℕ)
    (l : List (ℕ × AndSlotState)) :
    (encList (encProd encNat encAndSlotState) (l.map (verifySlotEntry idD))).length ≤
      (encList (encProd encNat encAndSlotState) l).length := by
  have hfst : ∀ e : ℕ × AndSlotState, (verifySlotEntry idD e).1 = e.1 := by
    intro ⟨k, st⟩
    cases st <;> simp [verifySlotEntry]
    split_ifs <;> rfl
  have hsnd : ∀ e : ℕ × AndSlotState,
      (encAndSlotState (verifySlotEntry idD e).2).length ≤ (encAndSlotState e.2).length := by
    intro ⟨k, st⟩
    cases st with
    | idle | verified _ _ | aborted => simp [verifySlotEntry]
    | pending a b =>
      dsimp only [verifySlotEntry]
      split_ifs
      · simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr]
        omega
      · exact le_rfl
  induction l with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, encList_cons]
    have h1 := hfst e
    have h2 := hsnd e
    enc_len [h1, h2, ih]

private theorem length_hcomInput_le_hcomAndInput (x : HComInput) :
    (encHComInput x).length ≤ (encHComAndInput (match x with
      | .commit id b => .commit id b
      | .openLin ids => .openLin ids
      | .queryCommit id => .queryCommit id
      | .queryOpen ids => .queryOpen ids)).length := by
  cases x <;> rw [encHComInput_apply, encHComAndInput_apply] <;>
    enc_len [encHComInput_toSum, encHComAndInput_toSum]

private theorem length_encHComAndWordState_stepInput_hcom_le (i : Fin 2)
    {x : HComInput} {y : HComAndInput}
    (hin : (encHComInput x).length ≤ (encHComAndInput y).length)
    (s : HComAndWordState)
    (hstep : (s.stepInput i y).2 = { s with hcom := (s.hcom.stepInput i x).2 }) :
    (encHComAndWordState (s.stepInput i y).2).length ≤
      (encHComAndWordState s).length + 32 * (hcomAndPartyPort.query (i, y)).length + 192 := by
  have h1 := length_encHCom2WordState_stepInput_le (i, x) s.hcom
  dsimp only at h1
  rw [Nat.add_assoc] at h1
  have h2 : (hcomPartyPort.query (i, x)).length ≤ (hcomAndPartyPort.query (i, y)).length := by
    change (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length ≤
      (encProd (encFinEnum (Fin 2)) encHComAndInput (i, y)).length
    enc_len [hin]
  have hset := length_encHComAndWordState_setHCom_le s h1
  rw [hstep]
  omega

/-- Encoded-state growth bound for `HComAndWordState.stepInput` over `hcomAndPartyPort`. -/
theorem length_encHComAndWordState_stepInput_le (q : Fin 2 × HComAndInput)
    (s : HComAndWordState) :
    (encHComAndWordState (s.stepInput q.1 q.2).2).length ≤
      (encHComAndWordState s).length + 32 * (hcomAndPartyPort.query q).length + 192 := by
  rcases q with ⟨i, x⟩
  cases x with
  | commit id b =>
    exact length_encHComAndWordState_stepInput_hcom_le i
      (length_hcomInput_le_hcomAndInput (.commit id b)) s rfl
  | openLin ids =>
    exact length_encHComAndWordState_stepInput_hcom_le i
      (length_hcomInput_le_hcomAndInput (.openLin ids)) s rfl
  | queryCommit _ | queryOpen _ =>
    dsimp only [HComAndWordState.stepInput]
    omega
  | queryAnd idA idB idD =>
    have hsnd : (s.stepInput i (.queryAnd idA idB idD)).2 = s := by
      dsimp only [HComAndWordState.stepInput]
      cases s.slot (1 - i) idD with
      | verified _ _ =>
        dsimp only
        split_ifs <;> rfl
      | idle | pending _ _ | aborted => rfl
    rw [hsnd]
    omega
  | proveAnd idA idB idD =>
    dsimp only [HComAndWordState.stepInput]
    split_ifs
    · have hids := length_proveAnd_le_hcomAndPartyPort i idA idB idD
      have hslot : (encAndSlotState (.pending idA idB)).length ≤
          2 * (encNat idA).length + (encNat idB).length + 6 := by
        simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr]
        enc_len
      have hl : (encList (encProd encNat encAndSlotState)
          ((idD, AndSlotState.pending idA idB) :: s.andSlots i)).length ≤
          (encList (encProd encNat encAndSlotState) (s.andSlots i)).length +
            (16 * (hcomAndPartyPort.query (i, .proveAnd idA idB idD)).length + 96) := by
        rw [encList_cons]
        enc_len [hslot, hids]
      have hset := length_encHComAndWordState_setAndSlots_le s i hl
      dsimp only
      omega
    · dsimp only
      omega

/-- Encoded-state growth bound for `HComAndWordState.stepBackdoor` over `hcomAndBackPort`. -/
theorem length_encHComAndWordState_stepBackdoor_le (q : HComAndBackdoor)
    (s : HComAndWordState) :
    (encHComAndWordState (s.stepBackdoor q).2).length ≤
      (encHComAndWordState s).length + 32 * (hcomAndBackPort.query q).length + 192 := by
  cases q with
  | hcom bq =>
    have h1 := length_encHCom2WordState_stepBackdoor_le bq s.hcom
    rw [Nat.add_assoc] at h1
    have h2 : (hcom2BackPort.query bq).length ≤ (hcomAndBackPort.query (.hcom bq)).length := by
      change (encHCom2Backdoor bq).length ≤ (encHComAndBackdoor (.hcom bq)).length
      rw [encHComAndBackdoor_apply]
      enc_len [encHComAndBackdoor_toSum]
    have hset := length_encHComAndWordState_setHCom_le s h1
    dsimp only [HComAndWordState.stepBackdoor]
    omega
  | queryAnd sender idD =>
    dsimp only [HComAndWordState.stepBackdoor]
    cases s.slot sender idD <;> dsimp only <;> omega
  | deliverAnd sender idD =>
    dsimp only [HComAndWordState.stepBackdoor]
    split_ifs
    · cases s.slot sender idD
      · dsimp only
        omega
      · have hm := length_encList_map_verifySlotEntry_le idD (s.andSlots sender)
        have hm0 : (encList (encProd encNat encAndSlotState)
            ((s.andSlots sender).map (verifySlotEntry idD))).length ≤
            (encList (encProd encNat encAndSlotState) (s.andSlots sender)).length + 0 := hm
        have hset := length_encHComAndWordState_setAndSlots_le s sender hm0
        dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
    · dsimp only
      omega
  | abortAnd sender idD =>
    have hcons :
        (encHComAndWordState
          (s.setAndSlots sender
            ((idD, AndSlotState.aborted) :: s.andSlots sender))).length ≤
          (encHComAndWordState s).length +
            32 * (hcomAndBackPort.query (.abortAnd sender idD)).length + 192 := by
      have hid := length_encNat_abortAnd_le_hcomAndBackPort sender idD
      have hslot : (encAndSlotState .aborted).length = 3 := by
        simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          andSlotEquiv, length_encSum]
        rfl
      have hl : (encList (encProd encNat encAndSlotState)
          ((idD, AndSlotState.aborted) :: s.andSlots sender)).length ≤
          (encList (encProd encNat encAndSlotState) (s.andSlots sender)).length +
            (16 * (hcomAndBackPort.query (.abortAnd sender idD)).length + 96) := by
        rw [encList_cons]
        enc_len [hslot, hid]
      have hset := length_encHComAndWordState_setAndSlots_le s sender hl
      omega
    dsimp only [HComAndWordState.stepBackdoor]
    cases s.slot sender idD with
    | verified _ _ =>
      dsimp only
      omega
    | idle | pending _ _ | aborted =>
      exact hcons

private theorem length_encNat_queryAnd_in_hcomAnd (s : HComAndWordState) (sender : Fin 2)
    (idD idA idB : ℕ)
    (hst : s.slot sender idD = .pending idA idB ∨ s.slot sender idD = .verified idA idB) :
    4 * (encNat idA).length + 2 * (encNat idB).length ≤ (encHComAndWordState s).length := by
  have hAndLen : (encHComAndWordState s).length =
      2 * (encHCom2WordState s.hcom).length +
      2 * (encList (encProd encNat encAndSlotState) s.andSlots0).length +
      (encList (encProd encNat encAndSlotState) s.andSlots1).length + 2 := by
    enc_len [encHComAndWordState_apply, encHComAndWordStateFields]
  have hss : (encList (encProd encNat encAndSlotState) (s.andSlots sender)).length ≤
      (encHComAndWordState s).length := by
    fin_cases sender
    · change (encList (encProd encNat encAndSlotState) s.andSlots0).length ≤ _
      rw [hAndLen]; omega
    · change (encList (encProd encNat encAndSlotState) s.andSlots1).length ≤ _
      rw [hAndLen]; omega
  dsimp only [HComAndWordState.slot] at hst
  cases hlk : (s.andSlots sender).lookup idD with
  | none => simp [hlk] at hst
  | some st =>
    rw [hlk, Option.getD_some] at hst
    have hin := length_two_encElem_le_encList (encProd encNat encAndSlotState)
      (List.mem_of_lookup_eq_some hlk)
    rw [length_encProd] at hin
    dsimp only at hin
    rcases hst with rfl | rfl
    · have hen : 2 * (encNat idA).length + (encNat idB).length ≤
          (encAndSlotState (.pending idA idB)).length := by
        simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr,
          length_encProd]
        omega
      omega
    · have hen : 2 * (encNat idA).length + (encNat idB).length ≤
          (encAndSlotState (.verified idA idB)).length := by
        simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr,
          length_encProd]
        omega
      omega

private theorem length_encHComOutput_toAnd_le (o : Option HComOutput) :
    (encSilentOption encHComAndOutput (o.map HComOutput.toAnd)).length ≤
      2 * (encSilentOption encHComOutput o).length + 4 := by
  cases o with
  | none => decide
  | some v =>
    rw [Option.map_some, encOption_some, encOption_some, encHComAndOutput_apply,
      encHComOutput_apply]
    cases v <;>
      · dsimp only [HComOutput.toAnd]
        enc_len [encHComOutput_toSum, encHComAndOutput_toSum, encUnit_apply]

private theorem length_encHComAndWordState_reply_queryAnd_input_le (i : Fin 2)
    (idA idB idD : ℕ) (s : HComAndWordState) :
    (encSilentOption encHComAndOutput (s.stepInput i (.queryAnd idA idB idD)).1).length ≤
      16 * (encProd (encFinEnum (Fin 2)) encHComAndInput (i, .queryAnd idA idB idD)).length +
        36 := by
  have hAb : (encSilentOption encHComAndOutput (some HComAndOutput.aborted)).length ≤ 36 := by
    decide
  have hfi : (encFinEnum (Fin 2) (1 - i)).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt (1 - i)
  have hq : 2 * (encNat idA).length + 2 * (encNat idB).length + (encNat idD).length ≤
      (encHComAndInput (.queryAnd idA idB idD)).length := by
    rw [encHComAndInput_apply]; enc_len [encHComAndInput_toSum]
  dsimp only [HComAndWordState.stepInput]
  cases s.slot (1 - i) idD with
  | idle | pending _ _ =>
    split_ifs
    · exact hAb.trans (Nat.le_add_left 36 _)
    · simp only [encOption_none, List.length_nil, Nat.zero_le]
  | aborted => exact hAb.trans (Nat.le_add_left 36 _)
  | verified idA' idB' =>
    simp only [apply_ite Prod.fst]
    split_ifs
    · rw [encOption_some, encHComAndOutput_apply]; enc_len [encHComAndOutput_toSum, encUnit_apply]
    · exact hAb.trans (Nat.le_add_left 36 _)
    · simp only [encOption_none, List.length_nil, Nat.zero_le]

private theorem length_encHComAndWordState_reply_stepInput_hcom_le (i : Fin 2)
    {x : HComInput} {y : HComAndInput}
    (hin : (encHComInput x).length ≤ (encHComAndInput y).length)
    (s : HComAndWordState)
    (hfst : (s.stepInput i y).1 = (s.hcom.stepInput i x).1.map HComOutput.toAnd) :
    (encSilentOption encHComAndOutput (s.stepInput i y).1).length ≤
      16 * (encProd (encFinEnum (Fin 2)) encHComAndInput (i, y)).length + 36 := by
  have h1 := length_encHComOutput_toAnd_le (s.hcom.stepInput i x).1
  have h2 := length_encHCom2WordState_reply_stepInput_le i x s.hcom
  have hq : (encHComInput x).length ≤
      (encProd (encFinEnum (Fin 2)) encHComAndInput (i, y)).length := by
    rw [length_encProd]
    enc_len [hin]
  rw [hfst]
  omega

/-- Encoded-reply bound for `HComAndWordState.stepInput` over `hcomAndPartyPort`. -/
theorem length_encHComAndWordState_reply_stepInput_le (q : Fin 2 × HComAndInput)
    (s : HComAndWordState) :
    (hcomAndPartyPort.reply (s.stepInput q.1 q.2).1).length ≤
      16 * (hcomAndPartyPort.query q).length + 36 := by
  rcases q with ⟨i, x⟩
  change (encSilentOption encHComAndOutput (s.stepInput i x).1).length ≤
    16 * (encProd (encFinEnum (Fin 2)) encHComAndInput (i, x)).length + 36
  cases x with
  | commit id b =>
    exact length_encHComAndWordState_reply_stepInput_hcom_le i
      (length_hcomInput_le_hcomAndInput (.commit id b)) s rfl
  | openLin ids =>
    exact length_encHComAndWordState_reply_stepInput_hcom_le i
      (length_hcomInput_le_hcomAndInput (.openLin ids)) s rfl
  | proveAnd _ _ _ =>
    dsimp only [HComAndWordState.stepInput]
    split_ifs <;> simp only [encOption_none, List.length_nil, Nat.zero_le]
  | queryCommit id =>
    exact length_encHComAndWordState_reply_stepInput_hcom_le i
      (length_hcomInput_le_hcomAndInput (.queryCommit id)) s rfl
  | queryOpen ids =>
    exact length_encHComAndWordState_reply_stepInput_hcom_le i
      (length_hcomInput_le_hcomAndInput (.queryOpen ids)) s rfl
  | queryAnd idA idB idD =>
    exact length_encHComAndWordState_reply_queryAnd_input_le i idA idB idD s

/-- Encoded-reply bound for `HComAndWordState.stepBackdoor` over `hcomAndBackPort`. -/
theorem length_encHComAndWordState_reply_stepBackdoor_le (q : HComAndBackdoor)
    (s : HComAndWordState) :
    (hcomAndBackPort.reply (s.stepBackdoor q).1).length ≤
      (encHComAndWordState s).length + 16 * (hcomAndBackPort.query q).length + 36 := by
  have hAb : (encSilentOption encHComAndOutput (some HComAndOutput.aborted)).length ≤ 36 := by
    decide
  change (encSilentOption encHComAndOutput (s.stepBackdoor q).1).length ≤
    (encHComAndWordState s).length + 16 * (encHComAndBackdoor q).length + 36
  cases q with
  | hcom bq =>
    have h1 := length_encHComOutput_toAnd_le (s.hcom.stepBackdoor bq).1
    have h2 := length_encHCom2WordState_reply_stepBackdoor_le bq s.hcom
    have hq : (encHCom2Backdoor bq).length ≤ (encHComAndBackdoor (.hcom bq)).length := by
      rw [encHComAndBackdoor_apply]; enc_len [encHComAndBackdoor_toSum]
    dsimp only [HComAndWordState.stepBackdoor]; omega
  | queryAnd sender idD =>
    have hfs : (encFinEnum (Fin 2) sender).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt sender
    have hidD : (encNat idD).length ≤ (encHComAndBackdoor (.queryAnd sender idD)).length := by
      rw [encHComAndBackdoor_apply]; enc_len [encHComAndBackdoor_toSum]
    dsimp only [HComAndWordState.stepBackdoor]
    cases hst : s.slot sender idD with
    | idle =>
      split_ifs
      · exact hAb.trans (Nat.le_add_left 36 _)
      · simp only [encOption_none, List.length_nil, Nat.zero_le]
    | aborted => exact hAb.trans (Nat.le_add_left 36 _)
    | pending idA idB =>
      have hm := length_encNat_queryAnd_in_hcomAnd s sender idD idA idB (Or.inl hst)
      rw [encOption_some, encHComAndOutput_apply]; enc_len [encHComAndOutput_toSum, encUnit_apply]
    | verified idA idB =>
      have hm := length_encNat_queryAnd_in_hcomAnd s sender idD idA idB (Or.inr hst)
      rw [encOption_some, encHComAndOutput_apply]; enc_len [encHComAndOutput_toSum, encUnit_apply]
  | deliverAnd _ _ =>
    dsimp only [HComAndWordState.stepBackdoor]
    split_ifs
    · cases s.slot _ _ <;> simp only [encOption_none, List.length_nil, Nat.zero_le]
    simp only [encOption_none, List.length_nil, Nat.zero_le]
  | abortAnd _ _ =>
    dsimp only [HComAndWordState.stepBackdoor]
    cases s.slot _ _ <;> simp only [encOption_none, List.length_nil, Nat.zero_le]

private noncomputable def fHComAndWordCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fHComAndWord cap).PPTCertificate hcomAndPartyPort hcomAndBackPort :=
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => HComAndWordState.init (cap p.1))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encHComAndWordState := by
    realize_ppt [HComAndWordState.init, HCom2WordState.init, HComWordState.init]
  { stateCodec := WordCodec.ofDecoder hcomAndWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fHComAndWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn hcomAndWordStateDecoder
      (fun p : (Fin 2 × HComAndInput) × HComAndWordState => p.2.stepInput p.1.1 p.1.2)
      (fun q => (fHComAndWord cap).onInput q.1 q.2) (fun _ _ => rfl)
      computable_hcomAndWord_stepInput
    onBackdoor := IdealFunctionality.wordStep_isPPTOn hcomAndWordStateDecoder
      (fun p : HComAndBackdoor × HComAndWordState => p.2.stepBackdoor p.1)
      (fHComAndWord cap).onBackdoor (fun _ _ => rfl)
      computable_hcomAndWord_stepBackdoor
    normalize := hcomAndWordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req =>
      32 * ((hcomAndPartyPort.query (hcomAndPartyPort.queryDecoder.decode req)).length +
        (hcomAndBackPort.query (hcomAndBackPort.queryDecoder.decode req)).length) + 192
    growth_poly := ((PolyBounded.const 32).mul
      (hcomAndPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        hcomAndBackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 192)
    preserve_onInput := fun req s result hres => by
      simp only [fHComAndWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encHComAndWordState_stepInput_le _ s).trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fHComAndWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encHComAndWordState_stepBackdoor_le _ s).trans (by
        dsimp only
        omega) }

/-- In the word-port UC model over `(hcomAndPartyPort, hcomAndBackPort)`, `fHComAndWord cap` is
uniform strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat`. -/
theorem fHComAndWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fHComAndWord cap).IsPPT hcomAndPartyPort hcomAndBackPort :=
  ⟨fHComAndWordCert hcap⟩

/-- Uniform strict-PPT certificate for `corruptRouter C ((fHComAndWord cap).toProtocol κ C)` with
explicit linear-in-request reply and encoded-state growth bounds for downstream
`PPTCertificate.isPPT_comp_of_steady` consumers. -/
theorem fHComAndWord_exists_linear_cert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fHComAndWord cap).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol hcomAndPartyPort (WordPort.sum hcomAndPartyPort hcomAndBackPort)),
      ∀ (p : PPTParam 2) q s
        (y : protocolSpec 2 HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput HComAndBackdoor)
          (RoutedNetR HComAndOutput (Option HComAndOutput)) q ×
          ((fHComAndWord cap).toProtocol p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((UC.corruptRouter p.corrupted
            ((fHComAndWord cap).toProtocol p.secParam p.corrupted)).handle q).run s)) →
        ((WordInterface.protocol hcomAndPartyPort
            (WordPort.sum hcomAndPartyPort hcomAndBackPort)).reply q y.1).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            32 * ((WordInterface.protocol hcomAndPartyPort
              (WordPort.sum hcomAndPartyPort hcomAndBackPort)).request q).length + 192 ∧
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            32 * ((WordInterface.protocol hcomAndPartyPort
              (WordPort.sum hcomAndPartyPort hcomAndBackPort)).request q).length + 192 := by
  have hparty := WordPort.computable_partyIndex (n := 2)
    (WordPort.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder)
  refine ⟨(fHComAndWordCert hcap).toProtocol.routeCorrupt hparty, fun p q s y hy => ?_⟩
  have hb := routeCorrupt_step_bounds ((fHComAndWord cap).toProtocol p.secParam p.corrupted)
    p.corrupted WordInterface.empty p.replyBound hcomAndPartyPort hcomAndBackPort
    (fun s => (encHComAndWordState s).length) (fun L => 32 * L + 192)
    (fun _ => by omega) (by decide) hy
    (fun i x _ r s' hr => by
      dsimp only [IdealFunctionality.toProtocol, fHComAndWord, StateT.run] at hr
      rw [ProbOracleComp.sample_pure] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
      exact ⟨le_trans (length_encHComAndWordState_reply_stepInput_le (i, x) s) (by omega),
        le_trans (length_encHComAndWordState_stepInput_le (i, x) s) (by omega)⟩)
    (fun bq _ r s' hr => by
      dsimp only [IdealFunctionality.toProtocol, fHComAndWord, StateT.run,
        Functor.map, StateT.map] at hr
      rw [ProbOracleComp.sample_pure] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
      exact ⟨le_trans (length_encHComAndWordState_reply_stepBackdoor_le bq s) (by omega),
        le_trans (length_encHComAndWordState_stepBackdoor_le bq s) (by omega)⟩)
  exact ⟨hb.1.trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm),
    hb.2.trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)⟩

end Cslib.Crypto.Protocols.UC

end
