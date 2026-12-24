/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fMultiHComWord`

Strict-PPT certificate and word-state counterpart (`fMultiHComWord`) of the `n`-party globally
consistent XOR-homomorphic bit-commitment functionality `fMultiHCom` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWMultiParty/MultiHCom.lean`
(#1212).

`MultiHComState n` stores one bank of total functions (`ℕ → Option Bool`, `List ℕ → Option Bool`)
per sender, so it cannot directly carry a `WordCodec`. `MultiHComWordState` merges all banks into
five lists whose keys start with the sender index. Party indices are stored as binary
`encNat` naturals, so the state type and its total decoder do not depend on `n`;
`MultiHComWordState.toMultiHComState n` reads back the bank of each `i : Fin n`. All banks share the
single capacity field, which no `fMultiHCom` transition changes.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComWordState`, `encMultiHComWordState`,
  `multiHComWordStateDecoder`: framed association-list state and total decoder.
* `Cslib.Crypto.Protocols.UC.MultiHComWordState.toMultiHComState`, `MultiHComWordState.init`,
  `MultiHComWordState.xorBits`, `MultiHComWordState.allCommitted`: interpretation into
  `MultiHComState n`, initial state, and per-sender table reads.
* `Cslib.Crypto.Protocols.UC.MultiHComWordState.stepInput`, `MultiHComWordState.stepBackdoor`,
  `fMultiHComWord`: deterministic word-state transitions and ideal functionality counterpart of
  `fMultiHCom`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComWordState.toMultiHComState_init`,
  `Cslib.Crypto.Protocols.UC.MultiHComWordState.stepInput_toMultiHComState`,
  `Cslib.Crypto.Protocols.UC.MultiHComWordState.stepBackdoor_toMultiHComState`: exact simulation
  laws.
* `Cslib.Crypto.Protocols.UC.eval_exec_fMultiHComWord_eq`: exact UC execution equivalence with
  `fMultiHCom`.
* `Cslib.Crypto.Protocols.UC.fMultiHComWord_isPPT`: uniform strict-PPT certificate for
  `fMultiHComWord` over `(multiHComPartyPort n, multiHComBackPort n)`.

## Scope and guarantees

1. **Exact UC execution equivalence:** `eval_exec_fMultiHComWord_eq` establishes identical output
   distributions against `fMultiHCom` for every party count `n` (including `n = 0`), adversary `A`,
   static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`.
2. **Uniform strict-PPT certificate:** for every fixed `n ≥ 1` (`[NeZero n]`, as required by the
   ports) and any `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`,
   `fMultiHComWord_isPPT` certifies `IdealFunctionality.IsPPT`.

Only the ideal functionality is certified: this module gives no `Protocol.IsPPT` certificate for
`multiHComProtocol` or its simulator. The party count `n` is a constant, not a function of `κ`.
These results hold in this library's static-corruption, pull-based word-port UC model; no
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Association-list state and transitions -/

/-- Association-list word state for `fMultiHCom n cap`, merging the banks of all senders. Every key
starts with the sender index as a natural number. -/
structure MultiHComWordState : Type where
  /-- Dynamic slot capacity `cap κ` fixed at initialization and shared by all banks. -/
  cap : ℕ
  /-- Committed bits `((sender, id), b)` (head entry wins on `List.lookup`). -/
  bits : List ((ℕ × ℕ) × Bool) := []
  /-- Delivered commitment receipts `(sender, id, receiver)`. -/
  comDelivered : List (ℕ × ℕ × ℕ) := []
  /-- Opened linear combinations `((sender, ids), val)` (head entry wins on `List.lookup`). -/
  opened : List ((ℕ × List ℕ) × Bool) := []
  /-- Delivered linear openings `(sender, ids, receiver)`. -/
  openDelivered : List (ℕ × List ℕ × ℕ) := []
  /-- Senders whose bank is aborted. -/
  aborted : List ℕ := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(cap, bits, comDelivered, opened, openDelivered, aborted)` (binary
`encNat`, framed `encList`, trailing unframed `aborted`) and total decoder for
`MultiHComWordState`. -/
dec_structure encMultiHComWordState multiHComWordStateDecoder : MultiHComWordState where
  cap : Decoder.nat,
  bits : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  comDelivered : (Decoder.list (Decoder.nat.pair (Decoder.nat.pair Decoder.nat))),
  opened : (Decoder.list ((Decoder.nat.pair (Decoder.list Decoder.nat)).pair Decoder.bool)),
  openDelivered : (Decoder.list (Decoder.nat.pair ((Decoder.list Decoder.nat).pair Decoder.nat))),
  aborted : (Decoder.list Decoder.nat)

namespace MultiHComWordState

/-- Interpret an association-list `MultiHComWordState` as a `MultiHComState n`. -/
@[expose] def toMultiHComState (n : ℕ) (s : MultiHComWordState) : MultiHComState n where
  bank i :=
    { cap := s.cap
      bits := fun id => s.bits.lookup (i.val, id)
      comDelivered := fun p => s.comDelivered.contains (i.val, p.1, p.2.val)
      opened := fun ids => s.opened.lookup (i.val, ids)
      openDelivered := fun p => s.openDelivered.contains (i.val, p.1, p.2.val)
      aborted := s.aborted.contains i.val }

/-- Initial `MultiHComWordState` at slot capacity `c`. -/
@[expose] def init (c : ℕ) : MultiHComWordState := { cap := c }

@[simp] theorem toMultiHComState_init (n c : ℕ) :
    (init c).toMultiHComState n = MultiHComState.init n c := rfl

/-- XOR of `sender`'s committed bits over the slots `ids`. -/
@[expose] def xorBits (s : MultiHComWordState) (sender : ℕ) (ids : List ℕ) : Bool :=
  UC.xorBits (fun id => s.bits.lookup (sender, id)) ids

/-- Whether every slot in `ids` is committed in `sender`'s bank. -/
@[expose] def allCommitted (s : MultiHComWordState) (sender : ℕ) (ids : List ℕ) : Bool :=
  ids.all fun id => (s.bits.lookup (sender, id)).isSome

/-- Word-state party-port transition matching `MultiHComState.stepInput`. -/
@[expose] def stepInput {n : ℕ} (i : Fin n) (x : MultiHComInput n) (s : MultiHComWordState) :
    Option (MultiHComOutput n) × MultiHComWordState :=
  match x with
  | .commit id b =>
    if id < s.cap && (s.bits.lookup (i.val, id)).isNone then
      (none, { s with bits := ((i.val, id), b) :: s.bits })
    else (none, s)
  | .openLin ids =>
    if s.allCommitted i.val ids then
      (none, { s with opened := ((i.val, ids), s.xorBits i.val ids) :: s.opened })
    else (none, s)
  | .queryCommit sender id =>
    if i ≠ sender then
      (if s.comDelivered.contains (sender.val, id, i.val) then some (.committed sender id)
        else if s.aborted.contains sender.val then some .aborted else none, s)
    else (none, s)
  | .queryOpen sender ids =>
    if i ≠ sender then
      (if s.openDelivered.contains (sender.val, ids, i.val) then
          (s.opened.lookup (sender.val, ids)).map (.openedLin sender ids)
        else if s.aborted.contains sender.val then some .aborted else none, s)
    else (none, s)

/-- Word-state backdoor transition matching `MultiHComState.stepBackdoor`. -/
@[expose] def stepBackdoor {n : ℕ} (q : MultiHComBackdoor n) (s : MultiHComWordState) :
    Option (MultiHComOutput n) × MultiHComWordState :=
  match q with
  | .queryCommit sender id =>
    (if (s.bits.lookup (sender.val, id)).isSome then some (.committed sender id)
      else if s.aborted.contains sender.val then some .aborted else none, s)
  | .queryOpen sender ids =>
    (match s.opened.lookup (sender.val, ids) with
      | some v => some (.openedLin sender ids v)
      | none => if s.aborted.contains sender.val then some .aborted else none, s)
  | .deliverCommit sender id r =>
    if r ≠ sender && !s.aborted.contains sender.val &&
        (s.bits.lookup (sender.val, id)).isSome then
      (none, { s with comDelivered := (sender.val, id, r.val) :: s.comDelivered })
    else (none, s)
  | .deliverOpen sender ids r =>
    if r ≠ sender && !s.aborted.contains sender.val &&
        (s.opened.lookup (sender.val, ids)).isSome then
      (none, { s with openDelivered := (sender.val, ids, r.val) :: s.openDelivered })
    else (none, s)
  | .abort sender => (none, { s with aborted := sender.val :: s.aborted })

/-! ### Exact simulation of `fMultiHCom` -/

private theorem eq_update_bank {n : ℕ} {s t : MultiHComState n} {i : Fin n} {bk : MultiHComBank n}
    (hi : t.bank i = bk) (hne : ∀ j, j ≠ i → t.bank j = s.bank j) :
    t = { bank := Function.update s.bank i bk } :=
  MultiHComState.ext (Function.eq_update_iff.mpr ⟨hi, hne⟩)

private theorem toMultiHComState_cons_bits {n : ℕ} (i : Fin n) (id : ℕ) (b : Bool)
    (s : MultiHComWordState) :
    ({ s with bits := ((i.val, id), b) :: s.bits } : MultiHComWordState).toMultiHComState n =
      { bank := Function.update (s.toMultiHComState n).bank i
          { (s.toMultiHComState n).bank i with
            bits := Function.update ((s.toMultiHComState n).bank i).bits id (some b) } } := by
  refine eq_update_bank ?_ fun j hj => ?_ <;>
    refine MultiHComBank.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
  · simp [toMultiHComState, List.lookup_cons_eq_ite, Function.update_apply]
  · simp [toMultiHComState, List.lookup_cons_eq_ite, Fin.val_inj, hj]

private theorem toMultiHComState_cons_opened {n : ℕ} (i : Fin n) (ids : List ℕ) (v : Bool)
    (s : MultiHComWordState) :
    ({ s with opened := ((i.val, ids), v) :: s.opened } : MultiHComWordState).toMultiHComState n =
      { bank := Function.update (s.toMultiHComState n).bank i
          { (s.toMultiHComState n).bank i with
            opened := Function.update ((s.toMultiHComState n).bank i).opened ids (some v) } } := by
  refine eq_update_bank ?_ fun j hj => ?_ <;>
    refine MultiHComBank.ext rfl rfl rfl (funext fun ids' => ?_) rfl rfl
  · simp [toMultiHComState, List.lookup_cons_eq_ite, Function.update_apply]
  · simp [toMultiHComState, List.lookup_cons_eq_ite, Fin.val_inj, hj]

private theorem toMultiHComState_cons_comDelivered {n : ℕ} (i : Fin n) (id : ℕ) (r : Fin n)
    (s : MultiHComWordState) :
    ({ s with comDelivered := (i.val, id, r.val) :: s.comDelivered } :
        MultiHComWordState).toMultiHComState n =
      { bank := Function.update (s.toMultiHComState n).bank i
          { (s.toMultiHComState n).bank i with
            comDelivered :=
              Function.update ((s.toMultiHComState n).bank i).comDelivered (id, r) true } } := by
  refine eq_update_bank ?_ fun j hj => ?_ <;>
    refine MultiHComBank.ext rfl rfl (funext fun p => ?_) rfl rfl rfl
  · by_cases hp : p = (id, r) <;>
      simp_all [toMultiHComState, Prod.ext_iff, Fin.val_inj, Function.update_apply]
  · simp [toMultiHComState, Fin.val_inj, hj]

private theorem toMultiHComState_cons_openDelivered {n : ℕ} (i : Fin n) (ids : List ℕ) (r : Fin n)
    (s : MultiHComWordState) :
    ({ s with openDelivered := (i.val, ids, r.val) :: s.openDelivered } :
        MultiHComWordState).toMultiHComState n =
      { bank := Function.update (s.toMultiHComState n).bank i
          { (s.toMultiHComState n).bank i with
            openDelivered :=
              Function.update ((s.toMultiHComState n).bank i).openDelivered (ids, r) true } } := by
  refine eq_update_bank ?_ fun j hj => ?_ <;>
    refine MultiHComBank.ext rfl rfl rfl rfl (funext fun p => ?_) rfl
  · by_cases hp : p = (ids, r) <;>
      simp_all [toMultiHComState, Prod.ext_iff, Fin.val_inj, Function.update_apply]
  · simp [toMultiHComState, Fin.val_inj, hj]

private theorem toMultiHComState_cons_aborted {n : ℕ} (i : Fin n) (s : MultiHComWordState) :
    ({ s with aborted := i.val :: s.aborted } : MultiHComWordState).toMultiHComState n =
      { bank := Function.update (s.toMultiHComState n).bank i
          { (s.toMultiHComState n).bank i with aborted := true } } := by
  refine eq_update_bank ?_ fun j hj => ?_ <;> refine MultiHComBank.ext rfl rfl rfl rfl rfl ?_
  · simp [toMultiHComState]
  · simp [toMultiHComState, Fin.val_inj, hj]

/-- `MultiHComWordState.stepInput` commutes with `toMultiHComState`. -/
theorem stepInput_toMultiHComState {n : ℕ} (i : Fin n) (x : MultiHComInput n)
    (s : MultiHComWordState) :
    Prod.map id (toMultiHComState n) (s.stepInput i x) =
      (s.toMultiHComState n).stepInput i x := by
  cases x with
  | commit id b =>
    change _ = if id < s.cap && (s.bits.lookup (i.val, id)).isNone then _ else _
    dsimp only [stepInput]
    split_ifs
    · exact Prod.ext rfl (toMultiHComState_cons_bits i id b s)
    · rfl
  | openLin ids =>
    change _ = if s.allCommitted i.val ids then _ else _
    dsimp only [stepInput]
    split_ifs
    · exact Prod.ext rfl (toMultiHComState_cons_opened i ids _ s)
    · rfl
  | queryCommit sender _ | queryOpen sender _ =>
    dsimp only [stepInput, MultiHComState.stepInput]
    by_cases h : i ≠ sender
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

/-- `MultiHComWordState.stepBackdoor` commutes with `toMultiHComState`. -/
theorem stepBackdoor_toMultiHComState {n : ℕ} (q : MultiHComBackdoor n)
    (s : MultiHComWordState) :
    Prod.map id (toMultiHComState n) (s.stepBackdoor q) =
      (s.toMultiHComState n).stepBackdoor q := by
  cases q with
  | queryCommit _ _ | queryOpen _ _ => rfl
  | deliverCommit sender id r =>
    change _ = if r ≠ sender && !s.aborted.contains sender.val &&
      (s.bits.lookup (sender.val, id)).isSome then _ else _
    dsimp only [stepBackdoor]
    split_ifs
    · exact Prod.ext rfl (toMultiHComState_cons_comDelivered sender id r s)
    · rfl
  | deliverOpen sender ids r =>
    change _ = if r ≠ sender && !s.aborted.contains sender.val &&
      (s.opened.lookup (sender.val, ids)).isSome then _ else _
    dsimp only [stepBackdoor]
    split_ifs
    · exact Prod.ext rfl (toMultiHComState_cons_openDelivered sender ids r s)
    · rfl
  | abort sender => exact Prod.ext rfl (toMultiHComState_cons_aborted sender s)

end MultiHComWordState

/-- Word-state ideal functionality corresponding to `fMultiHCom n cap`. -/
@[expose] def fMultiHComWord (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) where
  State := MultiHComWordState
  init κ _ := pure (MultiHComWordState.init (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- Exact UC execution equivalence between `fMultiHComWord n cap` and `fMultiHCom n cap`. -/
theorem eval_exec_fMultiHComWord_eq (n : ℕ) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n) (MultiHComBackdoor n)
      (Option (MultiHComOutput n)) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fMultiHComWord n cap).toProtocol A C Z κ z).eval =
      (exec (fMultiHCom n cap).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (fMultiHComWord n cap).toProtocol
    (fMultiHCom n cap).toProtocol A C Z κ z (MultiHComWordState.toMultiHComState n) ?_
    fun q s => ?_
  · simp only [IdealFunctionality.toProtocol, fMultiHComWord, fMultiHCom,
      MultiHComWordState.toMultiHComState_init, ProbComp.eval_pure, PMF.pure_map]
  · change MultiHComWordState at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fMultiHComWord, fMultiHCom, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    · exact congrArg PMF.pure (s.stepInput_toMultiHComState i x)
    · exact congrArg PMF.pure (s.stepBackdoor_toMultiHComState bq)

/-! ### Polynomial-time transitions -/

@[local fun_prop]
private theorem computable_multiHComWord_xorBits :
    ComputableInPolyTime (fun p : (MultiHComWordState × ℕ) × List ℕ => p.1.1.xorBits p.1.2 p.2)
      (encProd (encProd encMultiHComWordState encNat) (encList encNat)) encBool :=
  computable_xorBits_with
    (read := fun (p : (MultiHComWordState × ℕ) × List ℕ) id => p.1.1.bits.lookup (p.1.2, id))
    (by realize_ppt) (.snd _ _)

@[local fun_prop]
private theorem computable_multiHComWord_allCommitted :
    ComputableInPolyTime
      (fun p : (MultiHComWordState × ℕ) × List ℕ => p.1.1.allCommitted p.1.2 p.2)
      (encProd (encProd encMultiHComWordState encNat) (encList encNat)) encBool := by
  realize_ppt [MultiHComWordState.allCommitted]

@[local fun_prop]
private theorem computable_finVal {n : ℕ} :
    ComputableInPolyTime (fun i : Fin n => i.val) (encFinEnum (Fin n)) encNat := .of_finite _

private theorem computable_multiHComWord_stepInput (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (Fin n × MultiHComInput n) × MultiHComWordState => p.2.stepInput p.1.1 p.1.2)
      (encProd (multiHComPartyPort n).query encMultiHComWordState)
      (encProd (multiHComPartyPort n).reply encMultiHComWordState) := by
  have helim : ComputableInPolyTime
      (fun p : (MultiHComWordState × Fin n) × MultiHComInput n => p.1.1.stepInput p.1.2 p.2)
      (encProd (encProd encMultiHComWordState (encFinEnum (Fin n))) (encMultiHComInput n))
      (encProd (encSilentOption (encMultiHComOutput n)) encMultiHComWordState) := by
    refine encMultiHComInput_elim_polyTime
      (f := fun (t : MultiHComWordState × Fin n) x => t.1.stepInput t.2 x) ?_ ?_ ?_ ?_
    all_goals realize_ppt [MultiHComWordState.stepInput]
  have hperm : ComputableInPolyTime
      (fun p : (Fin n × MultiHComInput n) × MultiHComWordState => ((p.2, p.1.1), p.1.2))
      (encProd (encProd (encFinEnum (Fin n)) (encMultiHComInput n)) encMultiHComWordState)
      (encProd (encProd encMultiHComWordState (encFinEnum (Fin n))) (encMultiHComInput n)) := by
    realize_ppt
  exact helim.comp hperm

private theorem computable_multiHComWord_stepBackdoor (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : MultiHComBackdoor n × MultiHComWordState => p.2.stepBackdoor p.1)
      (encProd (multiHComBackPort n).query encMultiHComWordState)
      (encProd (multiHComBackPort n).reply encMultiHComWordState) := by
  have helim : ComputableInPolyTime
      (fun p : MultiHComWordState × MultiHComBackdoor n => p.1.stepBackdoor p.2)
      (encProd encMultiHComWordState (encMultiHComBackdoor n))
      (encProd (encSilentOption (encMultiHComOutput n)) encMultiHComWordState) := by
    refine encMultiHComBackdoor_elim_polyTime
      (f := fun (s : MultiHComWordState) q => s.stepBackdoor q) ?_ ?_ ?_ ?_ ?_
    all_goals realize_ppt [MultiHComWordState.stepBackdoor]
  exact helim.comp ((ComputableInPolyTime.snd _ _).prod (.fst _ _))

/-! ### Encoded-state growth and strict-PPT certificate -/

private theorem length_encMultiHComWordState (s : MultiHComWordState) :
    (encMultiHComWordState s).length =
      2 * (encNat s.cap).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) s.bits).length +
      2 * (encList (encProd encNat (encProd encNat encNat)) s.comDelivered).length +
      2 * (encList (encProd (encProd encNat (encList encNat)) encBool) s.opened).length +
      2 * (encList (encProd encNat (encProd (encList encNat) encNat)) s.openDelivered).length +
      (encList encNat s.aborted).length + 5 := by
  enc_len [encMultiHComWordState_apply, encMultiHComWordStateFields]

private theorem length_encMultiHComWordState_stepInput_le {n : ℕ} [NeZero n]
    (q : Fin n × MultiHComInput n) (s : MultiHComWordState) :
    (encMultiHComWordState (s.stepInput q.1 q.2).2).length ≤
      (encMultiHComWordState s).length + 8 * ((multiHComPartyPort n).query q).length + 32 := by
  rcases q with ⟨i, x⟩
  have hi := length_encNat_le_self i.val
  cases x with
  | commit id b =>
    dsimp only [MultiHComWordState.stepInput]
    split_ifs
    · have hq := length_commit_le_multiHComPartyPort i id b
      rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
      dsimp only
      enc_len
    · dsimp only
      omega
  | openLin ids =>
    dsimp only [MultiHComWordState.stepInput]
    split_ifs
    · have hq := length_openLin_le_multiHComPartyPort i ids
      rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
      dsimp only
      enc_len
    · dsimp only
      omega
  | queryCommit _ _ | queryOpen _ _ =>
    dsimp only [MultiHComWordState.stepInput]
    split_ifs <;> dsimp only <;> omega

private theorem length_encMultiHComWordState_stepBackdoor_le {n : ℕ} [NeZero n]
    (q : MultiHComBackdoor n) (s : MultiHComWordState) :
    (encMultiHComWordState (s.stepBackdoor q).2).length ≤
      (encMultiHComWordState s).length + 8 * ((multiHComBackPort n).query q).length + 32 := by
  cases q with
  | queryCommit _ _ | queryOpen _ _ =>
    dsimp only [MultiHComWordState.stepBackdoor]
    omega
  | deliverCommit sender id r =>
    dsimp only [MultiHComWordState.stepBackdoor]
    split_ifs
    · have hq := length_deliverCommit_le_multiHComBackPort sender id r
      have hs := length_encNat_le_self sender.val
      have hr := length_encNat_le_self r.val
      rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
      dsimp only
      enc_len
    · dsimp only
      omega
  | deliverOpen sender ids r =>
    dsimp only [MultiHComWordState.stepBackdoor]
    split_ifs
    · have hq := length_deliverOpen_le_multiHComBackPort sender ids r
      have hs := length_encNat_le_self sender.val
      have hr := length_encNat_le_self r.val
      rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
      dsimp only
      enc_len
    · dsimp only
      omega
  | abort sender =>
    have hq := length_abort_le_multiHComBackPort sender
    have hs := length_encNat_le_self sender.val
    dsimp only [MultiHComWordState.stepBackdoor]
    rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
    dsimp only
    enc_len

/-- In the word-port UC model over `(multiHComPartyPort n, multiHComBackPort n)`,
`fMultiHComWord n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is computable in
polynomial time from unary `κ` to binary `encNat`. -/
theorem fMultiHComWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fMultiHComWord n cap).IsPPT (multiHComPartyPort n) (multiHComBackPort n) := by
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin n) => MultiHComWordState.init (cap p.1))
      (encProd encUnary (encFinite (Finset (Fin n)))) encMultiHComWordState := by
    realize_ppt [MultiHComWordState.init]
  refine ⟨{
    stateCodec := WordCodec.ofDecoder multiHComWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fMultiHComWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn multiHComWordStateDecoder
      (fun p : (Fin n × MultiHComInput n) × MultiHComWordState => p.2.stepInput p.1.1 p.1.2)
      (fun q => (fMultiHComWord n cap).onInput q.1 q.2) (fun _ _ => rfl)
      (computable_multiHComWord_stepInput n)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn multiHComWordStateDecoder
      (fun p : MultiHComBackdoor n × MultiHComWordState => p.2.stepBackdoor p.1)
      (fMultiHComWord n cap).onBackdoor (fun _ _ => rfl)
      (computable_multiHComWord_stepBackdoor n)
    normalize := multiHComWordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req => 8 *
      (((multiHComPartyPort n).query ((multiHComPartyPort n).queryDecoder.decode req)).length +
        ((multiHComBackPort n).query ((multiHComBackPort n).queryDecoder.decode req)).length) + 32
    growth_poly := ((PolyBounded.const 8).mul
      ((multiHComPartyPort n).queryDecoder.computableInPolyTime.polyBounded_length.add
        (multiHComBackPort n).queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 32)
    preserve_onInput := fun req s result hres => by
      simp only [fMultiHComWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encMultiHComWordState_stepInput_le _ s).trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fMultiHComWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encMultiHComWordState_stepBackdoor_le _ s).trans (by
        dsimp only
        omega) }⟩

/-! ### Checked non-vacuity witnesses -/

/- `fMultiHComWord_isPPT` instantiates at `n = 3` parties and constant slot capacity `2`, and lifts
to a strict-PPT protocol via `IdealFunctionality.IsPPT.toProtocol`. -/
private example :
    (fMultiHComWord 3 fun _ => 2).toProtocol.IsPPT (multiHComPartyPort 3) (multiHComBackPort 3) :=
  (fMultiHComWord_isPPT 3 (.const 2)).toProtocol

/- `eval_exec_fMultiHComWord_eq` also covers the boundary `n = 0`, where no word port exists. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (MultiHComInput 0) (MultiHComOutput 0) (MultiHComBackdoor 0)
      (Option (MultiHComOutput 0)) AdvQ AdvR)
    (Z : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) AdvQ AdvR) :
    (exec (fMultiHComWord 0 fun _ => 0).toProtocol A ∅ Z 0 []).eval =
      (exec (fMultiHCom 0 fun _ => 0).toProtocol A ∅ Z 0 []).eval :=
  eval_exec_fMultiHComWord_eq 0 _ A ∅ Z 0 []

/- Word-state trace at `n = 3`, capacity `2`: party `1` commits `true` and `false`, opens their XOR,
and the opening is delivered to party `2` only. Party `2` reads the value `true`; party `0` reads
nothing until bank `1` is aborted, after which party `2`'s delivered opening persists. -/
private example :
    let s1 := ((MultiHComWordState.init 2).stepInput (1 : Fin 3) (.commit 0 true)).2
    let s2 := (s1.stepInput (1 : Fin 3) (.commit 1 false)).2
    let s3 := (s2.stepInput (1 : Fin 3) (.openLin [0, 1])).2
    let s4 := (s3.stepBackdoor (.deliverOpen (1 : Fin 3) [0, 1] 2)).2
    let s5 := (s4.stepBackdoor (.abort (1 : Fin 3))).2
    (s4.stepInput (2 : Fin 3) (.queryOpen 1 [0, 1])).1 = some (.openedLin 1 [0, 1] true) ∧
      (s4.stepInput (0 : Fin 3) (.queryOpen 1 [0, 1])).1 = none ∧
      (s5.stepInput (0 : Fin 3) (.queryOpen 1 [0, 1])).1 = some .aborted ∧
      (s5.stepInput (2 : Fin 3) (.queryOpen 1 [0, 1])).1 = some (.openedLin 1 [0, 1] true) := by
  decide

end Cslib.Crypto.Protocols.UC

end
