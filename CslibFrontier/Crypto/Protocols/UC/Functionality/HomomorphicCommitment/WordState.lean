/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fHComWord`

Strict-PPT certificate and word-state counterpart (`fHComWord`) of `fHCom`: `HComState` in
`HomomorphicCommitment.lean` stores total function fields (`ℕ → Option Bool`, `List ℕ → Option
Bool`), so it is uncountable and cannot directly carry a `WordCodec` for `IdealFunctionality.IsPPT`.

This module defines the association-list word-state counterpart `HComWordState` using binary
`encNat` slot indices and framed `encList encNat` linear-combination keys (no `Decoder.finite`
cutoff), together with `fHComWord` (#1212, #5293, #8377, #11047).

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComWordState`, `encHComWordState`, `hcomWordStateDecoder`: framed
  association-list state and total decoder.
* `Cslib.Crypto.Protocols.UC.HComWordState.toHComState`, `HComWordState.init`, `xorBitsWord`,
  `HComWordState.allCommitted`: interpretation into `HComState`, initial state, and query checks.
* `Cslib.Crypto.Protocols.UC.HComWordState.stepSender`, `HComWordState.stepReceiver`,
  `HComWordState.stepInput`, `HComWordState.stepBackdoor`, `fHComWord`: deterministic
  word-state transitions and ideal functionality counterpart of `fHCom`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComWordState.toHComState_init`,
  `Cslib.Crypto.Protocols.UC.toHComState_cons_bits`,
  `Cslib.Crypto.Protocols.UC.toHComState_cons_opened`,
  `Cslib.Crypto.Protocols.UC.HComWordState.stepSender_toHComState`,
  `Cslib.Crypto.Protocols.UC.HComWordState.stepReceiver_toHComState`,
  `Cslib.Crypto.Protocols.UC.HComWordState.stepInput_toHComState`,
  `Cslib.Crypto.Protocols.UC.HComWordState.stepBackdoor_toHComState`: exact simulation laws.
* `Cslib.Crypto.Protocols.UC.eval_exec_fHComWord_eq`: exact UC execution equivalence with `fHCom`.
* `Cslib.Crypto.Protocols.UC.fHComWord_isPPT`: uniform strict-PPT certificate for `fHComWord`.
* `Cslib.Crypto.Protocols.UC.computable_xorBits_with`: `xorBits` over a polynomial-time table read,
  shared with `AuthGMWMultiParty.MultiHComWordState`.
* `Cslib.Crypto.Protocols.UC.computable_hcomWord_stepSender`,
  `Cslib.Crypto.Protocols.UC.computable_hcomWord_stepReceiver`,
  `Cslib.Crypto.Protocols.UC.computable_hcomWord_stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_cons_bits_le`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_cons_opened_le`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_cons_comDelivered_le`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_cons_openDelivered_le`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_abort`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_stepSender_le`,
  `Cslib.Crypto.Protocols.UC.length_encHComWordState_stepBackdoor_le`: step polytime and length
  bounds shared with `HomomorphicCommitment.WordState2` and downstream UC clients.

## Scope and guarantees

1. **Exact UC execution equivalence:** `eval_exec_fHComWord_eq` establishes identical output
   distributions against `fHCom` for every adversary `A`, static corruption set `C`, environment
   `Z`, security parameter `κ`, and auxiliary input `z`.
2. **Uniform strict-PPT certificate:** for any `cap : ℕ → ℕ` computable in polynomial time from
   unary `κ` to binary `encNat`, `fHComWord_isPPT` certifies `IdealFunctionality.IsPPT` over
   `hcomPartyPort` and `hcomBackPort`.

These results hold in this library's static-corruption, two-party, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Association-list state and equivalence for `fHCom` -/

/-- Association-list word state for one directional XOR-homomorphic commitment bank. -/
structure HComWordState : Type where
  /-- Dynamic slot capacity `cap κ` fixed at initialization. -/
  cap : ℕ
  /-- Association list of committed `(id, b)` pairs (head entry wins on `List.lookup`). -/
  bits : List (ℕ × Bool) := []
  /-- Delivered commitment slot receipts. -/
  comDelivered : List ℕ := []
  /-- Association list of opened linear combinations `(ids, val)`. -/
  opened : List (List ℕ × Bool) := []
  /-- Delivered linear-opening queries. -/
  openDelivered : List (List ℕ) := []
  /-- Sticky abort flag. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(cap, bits, comDelivered, opened, openDelivered, aborted)` (binary
`encNat`, framed `encList encNat`, five framed fields, trailing unframed `aborted : encBool`) and
total decoder for `HComWordState`. -/
dec_structure encHComWordState hcomWordStateDecoder : HComWordState where
  cap : Decoder.nat,
  bits : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  comDelivered : (Decoder.list Decoder.nat),
  opened : (Decoder.list ((Decoder.list Decoder.nat).pair Decoder.bool)),
  openDelivered : (Decoder.list (Decoder.list Decoder.nat)),
  aborted : Decoder.bool

/-- Interpret an association-list `HComWordState` as an `HComState`. -/
@[expose] def HComWordState.toHComState (s : HComWordState) : HComState where
  cap := s.cap
  bits id := s.bits.lookup id
  comDelivered id := s.comDelivered.contains id
  opened ids := s.opened.lookup ids
  openDelivered ids := s.openDelivered.contains ids
  aborted := s.aborted

/-- Initial `HComWordState` at slot capacity `c`. -/
@[expose] def HComWordState.init (c : ℕ) : HComWordState := { cap := c }

@[simp] theorem HComWordState.toHComState_init (c : ℕ) :
    (HComWordState.init c).toHComState = { cap := c } := by
  ext <;> rfl

/-- XOR of committed bits in association list `bits` over indices `ids`. -/
@[expose] def xorBitsWord (bits : List (ℕ × Bool)) (ids : List ℕ) : Bool :=
  ids.foldl (fun acc id => acc ^^ (bits.lookup id).getD false) false

/-- Whether every slot index in `ids` is committed in `s.bits`. -/
@[expose] def HComWordState.allCommitted (s : HComWordState) (ids : List ℕ) : Bool :=
  ids.all fun id => (s.bits.lookup id).isSome

/-- Word-state committer transition matching `HComState.stepSender`. -/
@[expose] def HComWordState.stepSender (x : HComInput) (s : HComWordState) :
    Option HComOutput × HComWordState :=
  match x with
  | .commit id b =>
    if id < s.cap && (s.bits.lookup id).isNone then
      (none, { s with bits := (id, b) :: s.bits })
    else (none, s)
  | .openLin ids =>
    if s.allCommitted ids then
      (none, { s with opened := (ids, xorBitsWord s.bits ids) :: s.opened })
    else (none, s)
  | .queryCommit _ | .queryOpen _ => (none, s)

/-- Word-state receiver poll transition matching `HComState.stepReceiver`. -/
@[expose] def HComWordState.stepReceiver (x : HComInput) (s : HComWordState) :
    Option HComOutput × HComWordState :=
  match x with
  | .queryCommit id =>
    (if s.comDelivered.contains id then some (.committed id)
      else if s.aborted then some .aborted else none, s)
  | .queryOpen ids =>
    (if s.openDelivered.contains ids then
        match s.opened.lookup ids with
        | some v => some (.openedLin ids v)
        | none => none
      else if s.aborted then some .aborted else none, s)
  | .commit _ _ | .openLin _ => (none, s)

/-- Word-state party-port transition matching `HComState.stepInput`. -/
@[expose] def HComWordState.stepInput (sender i : Fin 2) (x : HComInput) (s : HComWordState) :
    Option HComOutput × HComWordState :=
  if i = sender then s.stepSender x else s.stepReceiver x

/-- Word-state backdoor transition matching `HComState.stepBackdoor`. -/
@[expose] def HComWordState.stepBackdoor (q : HComBackdoor) (s : HComWordState) :
    Option HComOutput × HComWordState :=
  match q with
  | .queryCommit id =>
    (if (s.bits.lookup id).isSome then some (.committed id)
      else if s.aborted then some .aborted else none, s)
  | .queryOpen ids =>
    (match s.opened.lookup ids with
      | some v => some (.openedLin ids v)
      | none => if s.aborted then some .aborted else none, s)
  | .deliverCommit id =>
    if !s.aborted && (s.bits.lookup id).isSome then
      (none, { s with comDelivered := id :: s.comDelivered })
    else (none, s)
  | .deliverOpen ids =>
    if !s.aborted && (s.opened.lookup ids).isSome then
      (none, { s with openDelivered := ids :: s.openDelivered })
    else (none, s)
  | .abort => (none, { s with aborted := true })

/-- Word-state ideal functionality corresponding to `fHCom sender cap`. -/
@[expose] def fHComWord (sender : Fin 2) (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComInput HComOutput HComBackdoor (Option HComOutput) where
  State := HComWordState
  init κ _ := pure (HComWordState.init (cap κ))
  onInput i x s := pure (s.stepInput sender i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- Prepending `(id, b)` to `s.bits` updates `s.toHComState.bits` via `Function.update`. -/
theorem toHComState_cons_bits (id : ℕ) (b : Bool) (s : HComWordState) :
    ({ s with bits := (id, b) :: s.bits } : HComWordState).toHComState =
      { s.toHComState with bits := Function.update s.toHComState.bits id (some b) } :=
  HComState.ext rfl (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate id b s.bits)
    rfl rfl rfl rfl

/-- Prepending `(ids, v)` to `s.opened` updates `s.toHComState.opened` via `Function.update`. -/
theorem toHComState_cons_opened (ids : List ℕ) (v : Bool) (s : HComWordState) :
    ({ s with opened := (ids, v) :: s.opened } : HComWordState).toHComState =
      { s.toHComState with opened := Function.update s.toHComState.opened ids (some v) } :=
  HComState.ext rfl rfl rfl
    (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate ids v s.opened) rfl rfl

private theorem toHComState_cons_comDelivered (id : ℕ) (s : HComWordState) :
    ({ s with comDelivered := id :: s.comDelivered } : HComWordState).toHComState =
      { s.toHComState with
        comDelivered := Function.update s.toHComState.comDelivered id true } :=
  HComState.ext rfl rfl (Cslib.ForMathlib.List.contains_cons_eq_functionUpdate id s.comDelivered)
    rfl rfl rfl

private theorem toHComState_cons_openDelivered (ids : List ℕ) (s : HComWordState) :
    ({ s with openDelivered := ids :: s.openDelivered } : HComWordState).toHComState =
      { s.toHComState with
        openDelivered := Function.update s.toHComState.openDelivered ids true } :=
  HComState.ext rfl rfl rfl rfl
    (Cslib.ForMathlib.List.contains_cons_eq_functionUpdate ids s.openDelivered) rfl

/-- `HComWordState.stepSender` commutes with `toHComState`. -/
theorem HComWordState.stepSender_toHComState (x : HComInput) (s : HComWordState) :
    let res := s.stepSender x
    (res.1, res.2.toHComState) = s.toHComState.stepSender x := by
  cases x with
  | commit id b =>
    dsimp only [HComWordState.stepSender, HComState.stepSender]
    by_cases h : id < s.cap ∧ (s.bits.lookup id).isNone = true
    · have hb : (id < s.cap && (s.bits.lookup id).isNone) = true := by simp [h]
      have hb' : (id < s.toHComState.cap && (s.toHComState.bits id).isNone) = true := hb
      simp [hb, hb', toHComState_cons_bits]
    · have hb : (id < s.cap && (s.bits.lookup id).isNone) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases not_and_or.mp h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Bool.eq_false_iff.mpr h2)
      have hb' : (id < s.toHComState.cap && (s.toHComState.bits id).isNone) = false := hb
      simp [hb, hb']
  | openLin ids =>
    dsimp only [HComWordState.stepSender, HComState.stepSender]
    have hall : s.allCommitted ids = s.toHComState.allCommitted ids := rfl
    have hxor : xorBitsWord s.bits ids = xorBits s.toHComState.bits ids := rfl
    rw [hall, hxor]
    split_ifs <;> simp [toHComState_cons_opened]
  | queryCommit _ | queryOpen _ => rfl

/-- `HComWordState.stepReceiver` commutes with `toHComState`. -/
theorem HComWordState.stepReceiver_toHComState (x : HComInput) (s : HComWordState) :
    let res := s.stepReceiver x
    (res.1, res.2.toHComState) = s.toHComState.stepReceiver x := by
  cases x with
  | queryOpen ids =>
    dsimp only [HComWordState.stepReceiver, HComState.stepReceiver, HComWordState.toHComState]
    by_cases hc : s.openDelivered.contains ids = true
    · simp only [hc, ↓reduceIte]
      cases hl : s.opened.lookup ids <;> simp
    · have hm : ids ∉ s.openDelivered := by simpa using hc
      simp [hm]
  | commit _ _ | openLin _ | queryCommit _ => rfl

/-- `HComWordState.stepInput` commutes with `toHComState`. -/
theorem HComWordState.stepInput_toHComState (sender i : Fin 2) (x : HComInput)
    (s : HComWordState) :
    let res := s.stepInput sender i x
    (res.1, res.2.toHComState) = s.toHComState.stepInput sender i x := by
  dsimp only [HComWordState.stepInput, HComState.stepInput]
  split_ifs
  · exact stepSender_toHComState x s
  · exact stepReceiver_toHComState x s

/-- `HComWordState.stepBackdoor` commutes with `toHComState`. -/
theorem HComWordState.stepBackdoor_toHComState (q : HComBackdoor) (s : HComWordState) :
    let res := s.stepBackdoor q
    (res.1, res.2.toHComState) = s.toHComState.stepBackdoor q := by
  cases q with
  | queryCommit _ | queryOpen _ | abort => rfl
  | deliverCommit id =>
    dsimp only [HComWordState.stepBackdoor, HComState.stepBackdoor]
    by_cases h : (!s.aborted && (s.bits.lookup id).isSome) = true
    · have h' : (!s.toHComState.aborted && (s.toHComState.bits id).isSome) = true := h
      simp only [h, h', ite_true, toHComState_cons_comDelivered]
    · have h' : (!s.toHComState.aborted && (s.toHComState.bits id).isSome) = false :=
        Bool.eq_false_iff.mpr h
      simp only [Bool.eq_false_iff.mpr h, h', Bool.false_eq_true, ite_false]
  | deliverOpen ids =>
    dsimp only [HComWordState.stepBackdoor, HComState.stepBackdoor]
    by_cases h : (!s.aborted && (s.opened.lookup ids).isSome) = true
    · have h' : (!s.toHComState.aborted && (s.toHComState.opened ids).isSome) = true := h
      simp only [h, h', ite_true, toHComState_cons_openDelivered]
    · have h' : (!s.toHComState.aborted && (s.toHComState.opened ids).isSome) = false :=
        Bool.eq_false_iff.mpr h
      simp only [Bool.eq_false_iff.mpr h, h', Bool.false_eq_true, ite_false]

/-- Exact UC execution equivalence between `fHComWord sender cap` and `fHCom sender cap`. -/
theorem eval_exec_fHComWord_eq (sender : Fin 2) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (fHComWord sender cap).toProtocol A C Z κ z).eval =
      (exec (fHCom sender cap).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (fHComWord sender cap).toProtocol
    (fHCom sender cap).toProtocol A C Z κ z HComWordState.toHComState ?_ fun q s => ?_
  · simp only [IdealFunctionality.toProtocol, fHComWord, fHCom, HComWordState.toHComState_init,
      ProbComp.eval_pure, PMF.pure_map]
  · change HComWordState at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fHComWord, fHCom, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    · exact congrArg PMF.pure (HComWordState.stepInput_toHComState sender i x s)
    · exact congrArg PMF.pure (HComWordState.stepBackdoor_toHComState bq s)

/-! ### Polynomial-time transitions and strict-PPT certificate for `fHComWord` -/

/-- `xorBits` over a computed index list is computable in polynomial time whenever the table read
`read x id` is. -/
theorem computable_xorBits_with {γ : Type} {encIn : γ ↪ List Bool}
    {read : γ → ℕ → Option Bool} {ids : γ → List ℕ}
    (hr : ComputableInPolyTime (fun p : γ × ℕ => read p.1 p.2) (encProd encIn encNat)
      (encSilentOption encBool))
    (hi : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun x => xorBits (read x) (ids x)) encIn encBool := by
  have harg : ComputableInPolyTime (fun p : (γ × Bool) × ℕ => (p.1.1, p.2))
      (encProd (encProd encIn encBool) encNat) (encProd encIn encNat) := by
    realize_ppt
  have hread : ComputableInPolyTime (fun p : (γ × Bool) × ℕ => read p.1.1 p.2)
      (encProd (encProd encIn encBool) encNat) (encSilentOption encBool) := hr.comp harg
  have hstep : ComputableInPolyTime
      (fun p : (γ × Bool) × ℕ => p.1.2 ^^ (read p.1.1 p.2).getD false)
      (encProd (encProd encIn encBool) encNat) encBool := by
    realize_ppt
  exact ComputableInPolyTime.foldlWith_inv (encA := encNat) (encB := encBool)
    (par := fun x => x) (list := ids) (init := fun _ => false)
    (step := fun x acc id => acc ^^ (read x id).getD false)
    .id' hi (.const false) hstep
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (size := fun _ => 1) (.const 1) (fun _ (b : Bool) _ => by cases b <;> rfl)

@[local fun_prop]
private theorem computable_xorBitsWord_with {γ : Type} {encIn : γ ↪ List Bool}
    {bits : γ → List (ℕ × Bool)} {ids : γ → List ℕ}
    (hb : ComputableInPolyTime bits encIn (encList (encProd encNat encBool)))
    (hi : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun x => xorBitsWord (bits x) (ids x)) encIn encBool :=
  computable_xorBits_with (read := fun x id => (bits x).lookup id) (by realize_ppt) hi

@[local fun_prop]
private theorem computable_hcomWord_allCommitted :
    ComputableInPolyTime (fun p : HComWordState × List ℕ => p.1.allCommitted p.2)
      (encProd encHComWordState (encList encNat)) encBool := by
  realize_ppt [HComWordState.allCommitted]

/-- `HComWordState.stepSender` is computable in polynomial time. -/
@[local fun_prop]
theorem computable_hcomWord_stepSender :
    ComputableInPolyTime (fun p : HComWordState × HComInput => p.1.stepSender p.2)
      (encProd encHComWordState encHComInput)
      (encProd (encSilentOption encHComOutput) encHComWordState) := by
  refine (encHComInput_elim_polyTime
    (g0 := fun p : HComWordState × (ℕ × Bool) => p.1.stepSender (.commit p.2.1 p.2.2))
    (g1 := fun p : HComWordState × List ℕ => p.1.stepSender (.openLin p.2))
    (g2 := fun p : HComWordState × ℕ => p.1.stepSender (.queryCommit p.2))
    (g3 := fun p : HComWordState × List ℕ => p.1.stepSender (.queryOpen p.2))
    ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  all_goals realize_ppt [HComWordState.stepSender]

/-- `HComWordState.stepReceiver` is computable in polynomial time. -/
@[local fun_prop]
theorem computable_hcomWord_stepReceiver :
    ComputableInPolyTime (fun p : HComWordState × HComInput => p.1.stepReceiver p.2)
      (encProd encHComWordState encHComInput)
      (encProd (encSilentOption encHComOutput) encHComWordState) := by
  refine (encHComInput_elim_polyTime
    (g0 := fun p : HComWordState × (ℕ × Bool) => p.1.stepReceiver (.commit p.2.1 p.2.2))
    (g1 := fun p : HComWordState × List ℕ => p.1.stepReceiver (.openLin p.2))
    (g2 := fun p : HComWordState × ℕ => p.1.stepReceiver (.queryCommit p.2))
    (g3 := fun p : HComWordState × List ℕ => p.1.stepReceiver (.queryOpen p.2))
    ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  all_goals realize_ppt [HComWordState.stepReceiver]

private theorem computable_hcomWord_stepInput (sender : Fin 2) :
    ComputableInPolyTime
      (fun p : (Fin 2 × HComInput) × HComWordState => p.2.stepInput sender p.1.1 p.1.2)
      (encProd hcomPartyPort.query encHComWordState)
      (encProd hcomPartyPort.reply encHComWordState) := by
  have hDecSender : ComputableInPolyTime (fun i : Fin 2 => decide (i = sender))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  change ComputableInPolyTime _
    (encProd (encProd (encFinEnum (Fin 2)) encHComInput) encHComWordState)
    (encProd (encSilentOption encHComOutput) encHComWordState)
  realize_ppt [HComWordState.stepInput]

/-- `HComWordState.stepBackdoor` is computable in polynomial time. -/
theorem computable_hcomWord_stepBackdoor :
    ComputableInPolyTime (fun p : HComBackdoor × HComWordState => p.2.stepBackdoor p.1)
      (encProd hcomBackPort.query encHComWordState)
      (encProd hcomBackPort.reply encHComWordState) := by
  change ComputableInPolyTime _ (encProd encHComBackdoor encHComWordState)
    (encProd (encSilentOption encHComOutput) encHComWordState)
  refine ((encHComBackdoor_elim_polyTime
    (g0 := fun p : HComWordState × ℕ => p.1.stepBackdoor (.queryCommit p.2))
    (g1 := fun p : HComWordState × List ℕ => p.1.stepBackdoor (.queryOpen p.2))
    (g2 := fun p : HComWordState × ℕ => p.1.stepBackdoor (.deliverCommit p.2))
    (g3 := fun p : HComWordState × List ℕ => p.1.stepBackdoor (.deliverOpen p.2))
    (g4 := fun p : HComWordState × Unit => p.1.stepBackdoor .abort)
    ?_ ?_ ?_ ?_ ?_).comp ((ComputableInPolyTime.snd _ _).prod (.fst _ _))).of_enc_eq
      fun ⟨q, _⟩ => by cases q <;> rfl
  all_goals realize_ppt [HComWordState.stepBackdoor]

private theorem length_encHComWordState (s : HComWordState) :
    (encHComWordState s).length =
      2 * (encNat s.cap).length + 2 * (encList (encProd encNat encBool) s.bits).length +
      2 * (encList encNat s.comDelivered).length +
      2 * (encList (encProd (encList encNat) encBool) s.opened).length +
      2 * (encList (encList encNat) s.openDelivered).length + 6 := by
  enc_len [encHComWordState_apply, encHComWordStateFields]

/-- Encoded-state growth bound when prepending `(id, b)` to `s.bits`. -/
theorem length_encHComWordState_cons_bits_le (s : HComWordState) (id : ℕ) (b : Bool) :
    (encHComWordState { s with bits := (id, b) :: s.bits }).length ≤
      (encHComWordState s).length + (8 * (encNat id).length + 10) := by
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  rw [length_encHComWordState, length_encHComWordState, encList_cons]
  dsimp only
  enc_len [hb]

/-- Encoded-state growth bound when prepending `(ids, val)` to `s.opened`. -/
theorem length_encHComWordState_cons_opened_le (s : HComWordState) (ids : List ℕ) (val : Bool) :
    (encHComWordState { s with opened := (ids, val) :: s.opened }).length ≤
      (encHComWordState s).length + (8 * (encList encNat ids).length + 10) := by
  have hv : (encBool val).length = 1 := by cases val <;> rfl
  rw [length_encHComWordState, length_encHComWordState, encList_cons]
  dsimp only
  enc_len [hv]

/-- Encoded-state growth bound when prepending `id` to `s.comDelivered`. -/
theorem length_encHComWordState_cons_comDelivered_le (s : HComWordState) (id : ℕ) :
    (encHComWordState { s with comDelivered := id :: s.comDelivered }).length ≤
      (encHComWordState s).length + (4 * (encNat id).length + 2) := by
  rw [length_encHComWordState, length_encHComWordState, encList_cons]
  dsimp only
  enc_len

/-- Encoded-state growth bound when prepending `ids` to `s.openDelivered`. -/
theorem length_encHComWordState_cons_openDelivered_le (s : HComWordState) (ids : List ℕ) :
    (encHComWordState { s with openDelivered := ids :: s.openDelivered }).length ≤
      (encHComWordState s).length + (4 * (encList encNat ids).length + 2) := by
  rw [length_encHComWordState, length_encHComWordState, encList_cons]
  dsimp only
  enc_len

/-- Setting `aborted := true` leaves the encoded length of `HComWordState` unchanged. -/
theorem length_encHComWordState_abort (s : HComWordState) :
    (encHComWordState { s with aborted := true }).length = (encHComWordState s).length := by
  rw [length_encHComWordState, length_encHComWordState]

/-- Encoded-state growth bound for `HComWordState.stepSender`. -/
theorem length_encHComWordState_stepSender_le (x : HComInput) (s : HComWordState) :
    (encHComWordState (s.stepSender x).2).length ≤
      (encHComWordState s).length + 8 * (hcomPartyPort.query (0, x)).length + 16 := by
  cases x with
  | commit id b =>
    dsimp only [HComWordState.stepSender]
    split_ifs
    · have hid := length_encNat_commit_le_hcomPartyPort 0 id b
      have hlen := length_encHComWordState_cons_bits_le s id b
      dsimp only
      omega
    · dsimp only
      omega
  | openLin ids =>
    dsimp only [HComWordState.stepSender]
    split_ifs
    · have hids := length_encList_openLin_le_hcomPartyPort 0 ids
      have hlen := length_encHComWordState_cons_opened_le s ids (xorBitsWord s.bits ids)
      dsimp only
      omega
    · dsimp only
      omega
  | queryCommit _ | queryOpen _ =>
    dsimp only [HComWordState.stepSender]
    omega

private theorem length_encHComWordState_stepInput_le (sender : Fin 2) (q : Fin 2 × HComInput)
    (s : HComWordState) :
    (encHComWordState (s.stepInput sender q.1 q.2).2).length ≤
      (encHComWordState s).length + 8 * (hcomPartyPort.query q).length + 32 := by
  rcases q with ⟨i, x⟩
  dsimp only [HComWordState.stepInput]
  split_ifs
  · have h1 := length_encHComWordState_stepSender_le x s
    have h0 : (encFinEnum (Fin 2) 0).length ≤ 1 := by simp
    have h2 : (hcomPartyPort.query (0, x)).length ≤ (hcomPartyPort.query (i, x)).length + 2 := by
      change (encProd (encFinEnum (Fin 2)) encHComInput (0, x)).length ≤
        (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length + 2
      enc_len
    omega
  · cases x <;> dsimp only [HComWordState.stepReceiver] <;> omega

/-- Encoded-state growth bound for `HComWordState.stepBackdoor`. -/
theorem length_encHComWordState_stepBackdoor_le (q : HComBackdoor) (s : HComWordState) :
    (encHComWordState (s.stepBackdoor q).2).length ≤
      (encHComWordState s).length + 8 * (hcomBackPort.query q).length + 32 := by
  cases q with
  | queryCommit _ | queryOpen _ =>
    dsimp only [HComWordState.stepBackdoor]
    omega
  | abort =>
    dsimp only [HComWordState.stepBackdoor]
    rw [length_encHComWordState_abort]
    omega
  | deliverCommit id =>
    dsimp only [HComWordState.stepBackdoor]
    split_ifs
    · have hid := length_encNat_deliverCommit_le_hcomBackPort id
      have hlen := length_encHComWordState_cons_comDelivered_le s id
      dsimp only
      omega
    · dsimp only
      omega
  | deliverOpen ids =>
    dsimp only [HComWordState.stepBackdoor]
    split_ifs
    · have hids := length_encList_deliverOpen_le_hcomBackPort ids
      have hlen := length_encHComWordState_cons_openDelivered_le s ids
      dsimp only
      omega
    · dsimp only
      omega

/-- In the word-port UC model over `(hcomPartyPort, hcomBackPort)`, `fHComWord sender cap` is
uniform strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat`. -/
theorem fHComWord_isPPT (sender : Fin 2) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fHComWord sender cap).IsPPT hcomPartyPort hcomBackPort := by
  have hinit : ComputableInPolyTime (fun p : ℕ × Finset (Fin 2) => HComWordState.init (cap p.1))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encHComWordState := by
    realize_ppt [HComWordState.init]
  refine ⟨{
    stateCodec := WordCodec.ofDecoder hcomWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fHComWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn hcomWordStateDecoder
      (fun p : (Fin 2 × HComInput) × HComWordState => p.2.stepInput sender p.1.1 p.1.2)
      (fun q => (fHComWord sender cap).onInput q.1 q.2) (fun _ _ => rfl)
      (computable_hcomWord_stepInput sender)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn hcomWordStateDecoder
      (fun p : HComBackdoor × HComWordState => p.2.stepBackdoor p.1)
      (fHComWord sender cap).onBackdoor (fun _ _ => rfl)
      computable_hcomWord_stepBackdoor
    normalize := hcomWordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req => 8 * ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode req)).length +
      (hcomBackPort.query (hcomBackPort.queryDecoder.decode req)).length) + 32
    growth_poly := ((PolyBounded.const 8).mul
      (hcomPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        hcomBackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 32)
    preserve_onInput := fun req s result hres => by
      simp only [fHComWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encHComWordState_stepInput_le sender _ s).trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fHComWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encHComWordState_stepBackdoor_le _ s).trans (by
        dsimp only
        omega) }⟩

end Cslib.Crypto.Protocols.UC

end
