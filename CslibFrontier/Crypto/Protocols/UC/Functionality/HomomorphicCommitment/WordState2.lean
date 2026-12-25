/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fHCom2Word`

Strict-PPT certificate and word-state counterpart (`fHCom2Word`) of the bidirectional
XOR-homomorphic bit-commitment functionality `fHCom2` of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean` (#1212, #5293,
#8377, #11047).

`HCom2WordState` pairs two `HComWordState` banks (`bank0` and `bank1`) with a framed binary
encoding `encHCom2WordState`, reuses the per-bank transition certificates from
`HomomorphicCommitment.WordState`, and exposes step transition, simulation, polytime, and
encoded-state growth lemmas consumed by `HomomorphicCommitment.AndWordState`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom2WordState`, `encHCom2WordState`, `hcom2WordStateDecoder`:
  paired directional word state and total decoder.
* `Cslib.Crypto.Protocols.UC.HCom2WordState.bank`, `HCom2WordState.setBank`,
  `HCom2WordState.setBankBit`, `HCom2WordState.setBankOpened`,
  `HCom2WordState.toHCom2State`, `HCom2WordState.init`, `HCom2WordState.stepInput`,
  `HCom2WordState.stepBackdoor`, `fHCom2Word`: directional bank access/update, simulation map,
  word-state transitions, and ideal functionality counterpart of `fHCom2`.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom2WordState.toHCom2State_init`,
  `Cslib.Crypto.Protocols.UC.toHCom2State_setBank`,
  `Cslib.Crypto.Protocols.UC.toHCom2State_setBankBit`,
  `Cslib.Crypto.Protocols.UC.toHCom2State_setBankOpened`,
  `Cslib.Crypto.Protocols.UC.HCom2WordState.stepInput_toHCom2State`,
  `Cslib.Crypto.Protocols.UC.HCom2WordState.stepBackdoor_toHCom2State`: exact simulation laws.
* `Cslib.Crypto.Protocols.UC.computable_hcom2Word_stepInput`,
  `Cslib.Crypto.Protocols.UC.computable_hcom2Word_stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.computable_hcom2Word_setBankBit`,
  `Cslib.Crypto.Protocols.UC.computable_hcom2Word_setBankOpened`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_setBank_le`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_setBankBit_le`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_setBankOpened_le`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_stepInput_le`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_stepBackdoor_le`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_reply_stepInput_le`,
  `Cslib.Crypto.Protocols.UC.length_encHCom2WordState_reply_stepBackdoor_le`: step polytime,
  encoded-state, and reply growth bounds consumed by `HomomorphicCommitment.AndWordState`, `ComAnd`,
  and downstream simulators.
* `Cslib.Crypto.Protocols.UC.eval_exec_fHCom2Word_eq`: exact UC execution equivalence with
  `fHCom2`.
* `Cslib.Crypto.Protocols.UC.fHCom2Word_isPPT`: uniform strict-PPT certificate for `fHCom2Word`.

## Scope and guarantees

1. **Exact UC execution equivalence:** `eval_exec_fHCom2Word_eq` establishes identical output
   distributions against `fHCom2` for every adversary `A`, static corruption set `C`, environment
   `Z`, security parameter `κ`, and auxiliary input `z`.
2. **Uniform strict-PPT certificate:** for any `cap : ℕ → ℕ` computable in polynomial time from
   unary `κ` to binary `encNat`, `fHCom2Word_isPPT` certifies `IdealFunctionality.IsPPT` over
   `hcomPartyPort` and `hcom2BackPort`.

These results hold in this library's static-corruption, two-party, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed. Downstream follow-up
Layer 2b consumes `fHCom2Word`, `eval_exec_fHCom2Word_eq`, and `fHCom2Word_isPPT` for UC
realization of `fHComAndWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Paired word state and equivalence for `fHCom2` -/

/-- Association-list word state for bidirectional XOR-homomorphic commitment `fHCom2`, pairing
directional banks `bank0` and `bank1`. -/
structure HCom2WordState : Type where
  /-- Directional commitment bank owned by party `0`. -/
  bank0 : HComWordState
  /-- Directional commitment bank owned by party `1`. -/
  bank1 : HComWordState
  deriving DecidableEq, Repr

/-- Framed tuple encoding `(bank0, bank1)` and total decoder for `HCom2WordState`. -/
dec_structure encHCom2WordState hcom2WordStateDecoder : HCom2WordState where
  bank0 : hcomWordStateDecoder,
  bank1 : hcomWordStateDecoder

/-- Project directional commitment bank `i` from `HCom2WordState`. -/
@[expose] def HCom2WordState.bank (s : HCom2WordState) (i : Fin 2) : HComWordState :=
  if i = 0 then s.bank0 else s.bank1

/-- Replace directional commitment bank `i` in `HCom2WordState`. -/
@[expose] def HCom2WordState.setBank (s : HCom2WordState) (i : Fin 2)
    (b : HComWordState) : HCom2WordState :=
  if i = 0 then { s with bank0 := b } else { s with bank1 := b }

/-- Prepend `(id, b)` to directional commitment bank `i` of `HCom2WordState`. -/
@[expose] def HCom2WordState.setBankBit (s : HCom2WordState) (i : Fin 2) (id : ℕ)
    (b : Bool) : HCom2WordState :=
  let bk := s.bank i
  s.setBank i { bk with bits := (id, b) :: bk.bits }

/-- Prepend `(ids, val)` to directional bank `i`'s opened-XOR list in `HCom2WordState`. -/
@[expose] def HCom2WordState.setBankOpened (s : HCom2WordState) (i : Fin 2) (ids : List ℕ)
    (val : Bool) : HCom2WordState :=
  let bk := s.bank i
  s.setBank i { bk with opened := (ids, val) :: bk.opened }

/-- Interpret `HCom2WordState` as `HCom2State`. -/
@[expose] def HCom2WordState.toHCom2State (s : HCom2WordState) : HCom2State where
  bank i := (s.bank i).toHComState

/-- Initial `HCom2WordState` with slot capacity `c` in both banks. -/
@[expose] def HCom2WordState.init (c : ℕ) : HCom2WordState :=
  { bank0 := HComWordState.init c, bank1 := HComWordState.init c }

@[simp] theorem HCom2WordState.toHCom2State_init (c : ℕ) :
    (HCom2WordState.init c).toHCom2State = HCom2State.init c := by
  dsimp only [HCom2WordState.toHCom2State, HCom2WordState.init, HCom2State.init]
  congr 1
  funext i
  fin_cases i <;> exact HComWordState.toHComState_init c

/-- Updating one bank of `HCom2WordState` updates `toHCom2State.bank` at that index. -/
theorem toHCom2State_setBank (s : HCom2WordState) (i : Fin 2) (b : HComWordState) :
    (s.setBank i b).toHCom2State =
      { bank := Function.update s.toHCom2State.bank i b.toHComState } := by
  dsimp only [HCom2WordState.toHCom2State, HCom2WordState.setBank]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Prepending `(id, b)` to bank `i` of `HCom2WordState` updates `toHCom2State.bank i` via
`Function.update`. -/
theorem toHCom2State_setBankBit (s : HCom2WordState) (i : Fin 2) (id : ℕ) (b : Bool) :
    (s.setBankBit i id b).toHCom2State =
      { bank := Function.update s.toHCom2State.bank i
          { s.toHCom2State.bank i with
            bits := Function.update (s.toHCom2State.bank i).bits id (some b) } } := by
  dsimp only [HCom2WordState.setBankBit]
  rw [toHCom2State_setBank, toHComState_cons_bits]
  rfl

/-- Prepending `(ids, val)` to bank `i`'s `opened` list in `HCom2WordState` updates
`toHCom2State.bank i` via `Function.update`. -/
theorem toHCom2State_setBankOpened (s : HCom2WordState) (i : Fin 2) (ids : List ℕ)
    (val : Bool) :
    (s.setBankOpened i ids val).toHCom2State =
      { bank := Function.update s.toHCom2State.bank i
          { s.toHCom2State.bank i with
            opened := Function.update (s.toHCom2State.bank i).opened ids (some val) } } := by
  dsimp only [HCom2WordState.setBankOpened]
  rw [toHCom2State_setBank, toHComState_cons_opened]
  rfl

/-- Word-state party-port transition matching `HCom2State.stepInput`. -/
@[expose] def HCom2WordState.stepInput (i : Fin 2) (x : HComInput) (s : HCom2WordState) :
    Option HComOutput × HCom2WordState :=
  match x with
  | .commit _ _ | .openLin _ =>
    let res := (s.bank i).stepSender x
    (res.1, s.setBank i res.2)
  | .queryCommit _ | .queryOpen _ =>
    (((s.bank (1 - i)).stepReceiver x).1, s)

/-- Word-state backdoor transition matching `HCom2State.stepBackdoor`. -/
@[expose] def HCom2WordState.stepBackdoor (q : HCom2Backdoor) (s : HCom2WordState) :
    Option HComOutput × HCom2WordState :=
  let res := (s.bank q.sender).stepBackdoor q.cmd
  (res.1, s.setBank q.sender res.2)

/-- Word-state ideal functionality corresponding to `fHCom2 cap`. -/
@[expose] def fHCom2Word (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) where
  State := HCom2WordState
  init κ _ := pure (HCom2WordState.init (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- `HCom2WordState.stepInput` commutes with `toHCom2State`. -/
theorem HCom2WordState.stepInput_toHCom2State (i : Fin 2) (x : HComInput)
    (s : HCom2WordState) :
    let res := s.stepInput i x
    (res.1, res.2.toHCom2State) = s.toHCom2State.stepInput i x := by
  cases x with
  | commit id b =>
    dsimp only [HCom2WordState.stepInput, HCom2State.stepInput]
    rcases Prod.ext_iff.mp (HComWordState.stepSender_toHComState (.commit id b) (s.bank i)) with
      ⟨h1, h2⟩
    refine Prod.ext h1 ?_
    rw [toHCom2State_setBank]
    exact congrArg (fun b' => ({ bank := Function.update s.toHCom2State.bank i b' } : HCom2State))
      h2
  | openLin ids =>
    dsimp only [HCom2WordState.stepInput, HCom2State.stepInput]
    rcases Prod.ext_iff.mp (HComWordState.stepSender_toHComState (.openLin ids) (s.bank i)) with
      ⟨h1, h2⟩
    refine Prod.ext h1 ?_
    rw [toHCom2State_setBank]
    exact congrArg (fun b' => ({ bank := Function.update s.toHCom2State.bank i b' } : HCom2State))
      h2
  | queryCommit id =>
    dsimp only [HCom2WordState.stepInput, HCom2State.stepInput]
    rcases Prod.ext_iff.mp
        (HComWordState.stepReceiver_toHComState (.queryCommit id) (s.bank (1 - i))) with
      ⟨h1, _⟩
    exact Prod.ext h1 rfl
  | queryOpen ids =>
    dsimp only [HCom2WordState.stepInput, HCom2State.stepInput]
    rcases Prod.ext_iff.mp
        (HComWordState.stepReceiver_toHComState (.queryOpen ids) (s.bank (1 - i))) with
      ⟨h1, _⟩
    exact Prod.ext h1 rfl

/-- `HCom2WordState.stepBackdoor` commutes with `toHCom2State`. -/
theorem HCom2WordState.stepBackdoor_toHCom2State (q : HCom2Backdoor) (s : HCom2WordState) :
    let res := s.stepBackdoor q
    (res.1, res.2.toHCom2State) = s.toHCom2State.stepBackdoor q := by
  dsimp only [HCom2WordState.stepBackdoor, HCom2State.stepBackdoor]
  rcases Prod.ext_iff.mp (HComWordState.stepBackdoor_toHComState q.cmd (s.bank q.sender)) with
    ⟨h1, h2⟩
  refine Prod.ext h1 ?_
  rw [toHCom2State_setBank]
  exact congrArg
    (fun b' => ({ bank := Function.update s.toHCom2State.bank q.sender b' } : HCom2State)) h2

/-- Exact UC execution equivalence between `fHCom2Word cap` and `fHCom2 cap`. -/
theorem eval_exec_fHCom2Word_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (fHCom2Word cap).toProtocol A C Z κ z).eval =
      (exec (fHCom2 cap).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (fHCom2Word cap).toProtocol
    (fHCom2 cap).toProtocol A C Z κ z HCom2WordState.toHCom2State ?_ fun q s => ?_
  · simp only [IdealFunctionality.toProtocol, fHCom2Word, fHCom2,
      HCom2WordState.toHCom2State_init, ProbComp.eval_pure, PMF.pure_map]
  · change HCom2WordState at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fHCom2Word, fHCom2, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    · exact congrArg PMF.pure (HCom2WordState.stepInput_toHCom2State i x s)
    · exact congrArg PMF.pure (HCom2WordState.stepBackdoor_toHCom2State bq s)

/-! ### Polynomial-time transitions and strict-PPT certificate for `fHCom2Word` -/

@[local fun_prop]
private theorem computable_hcom2Word_bank :
    ComputableInPolyTime (fun p : HCom2WordState × Fin 2 => p.1.bank p.2)
      (encProd encHCom2WordState (encFinEnum (Fin 2))) encHComWordState := by
  have hDec0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [HCom2WordState.bank]

@[local fun_prop]
private theorem computable_hcom2Word_setBank :
    ComputableInPolyTime (fun p : HCom2WordState × Fin 2 × HComWordState => p.1.setBank p.2.1 p.2.2)
      (encProd encHCom2WordState (encProd (encFinEnum (Fin 2)) encHComWordState))
      encHCom2WordState := by
  have hDec0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  realize_ppt [HCom2WordState.setBank]

/-- `HCom2WordState.setBankBit` is computable in polynomial time. -/
theorem computable_hcom2Word_setBankBit {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → HCom2WordState} {i : γ → Fin 2} {id : γ → ℕ} {b : γ → Bool}
    (hs : ComputableInPolyTime s eg encHCom2WordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hid : ComputableInPolyTime id eg encNat) (hb : ComputableInPolyTime b eg encBool) :
    ComputableInPolyTime (fun x => (s x).setBankBit (i x) (id x) (b x))
      eg encHCom2WordState := by
  realize_ppt [HCom2WordState.setBankBit]

/-- `HCom2WordState.setBankOpened` is computable in polynomial time. -/
theorem computable_hcom2Word_setBankOpened {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → HCom2WordState} {i : γ → Fin 2} {ids : γ → List ℕ} {val : γ → Bool}
    (hs : ComputableInPolyTime s eg encHCom2WordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin 2)))
    (hids : ComputableInPolyTime ids eg (encList encNat))
    (hval : ComputableInPolyTime val eg encBool) :
    ComputableInPolyTime (fun x => (s x).setBankOpened (i x) (ids x) (val x))
      eg encHCom2WordState := by
  realize_ppt [HCom2WordState.setBankOpened]

@[local fun_prop]
private theorem computable_hcom2Word_oppFin :
    ComputableInPolyTime (fun i : Fin 2 => 1 - i) (encFinEnum (Fin 2)) (encFinEnum (Fin 2)) :=
  .of_finite _

/-- `HCom2WordState.stepInput` is computable in polynomial time over `hcomPartyPort`. -/
theorem computable_hcom2Word_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × HComInput) × HCom2WordState => p.2.stepInput p.1.1 p.1.2)
      (encProd hcomPartyPort.query encHCom2WordState)
      (encProd hcomPartyPort.reply encHCom2WordState) := by
  have hSender := computable_hcomWord_stepSender
  have hRecv := computable_hcomWord_stepReceiver
  change ComputableInPolyTime _
    (encProd (encProd (encFinEnum (Fin 2)) encHComInput) encHCom2WordState)
    (encProd (encSilentOption encHComOutput) encHCom2WordState)
  have helim : ComputableInPolyTime
      (fun p : (HCom2WordState × Fin 2) × HComInput => p.1.1.stepInput p.1.2 p.2)
      (encProd (encProd encHCom2WordState (encFinEnum (Fin 2))) encHComInput)
      (encProd (encSilentOption encHComOutput) encHCom2WordState) := by
    refine (encHComInput_elim_polyTime
      (g0 := fun p : (HCom2WordState × Fin 2) × (ℕ × Bool) =>
        p.1.1.stepInput p.1.2 (.commit p.2.1 p.2.2))
      (g1 := fun p : (HCom2WordState × Fin 2) × List ℕ =>
        p.1.1.stepInput p.1.2 (.openLin p.2))
      (g2 := fun p : (HCom2WordState × Fin 2) × ℕ =>
        p.1.1.stepInput p.1.2 (.queryCommit p.2))
      (g3 := fun p : (HCom2WordState × Fin 2) × List ℕ =>
        p.1.1.stepInput p.1.2 (.queryOpen p.2))
      ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
    all_goals realize_ppt [HCom2WordState.stepInput]
  have hperm : ComputableInPolyTime
      (fun p : (Fin 2 × HComInput) × HCom2WordState => ((p.2, p.1.1), p.1.2))
      (encProd (encProd (encFinEnum (Fin 2)) encHComInput) encHCom2WordState)
      (encProd (encProd encHCom2WordState (encFinEnum (Fin 2))) encHComInput) := by
    realize_ppt
  exact helim.comp hperm

/-- `HCom2WordState.stepBackdoor` is computable in polynomial time over `hcom2BackPort`. -/
theorem computable_hcom2Word_stepBackdoor :
    ComputableInPolyTime
      (fun p : HCom2Backdoor × HCom2WordState => p.2.stepBackdoor p.1)
      (encProd hcom2BackPort.query encHCom2WordState)
      (encProd hcom2BackPort.reply encHCom2WordState) := by
  have hBack := computable_hcomWord_stepBackdoor
  change ComputableInPolyTime _ (encProd encHCom2Backdoor encHCom2WordState)
    (encProd (encSilentOption encHComOutput) encHCom2WordState)
  realize_ppt [HCom2WordState.stepBackdoor]

private theorem length_encHCom2WordState (s : HCom2WordState) :
    (encHCom2WordState s).length =
      2 * (encHComWordState s.bank0).length + (encHComWordState s.bank1).length + 1 := by
  enc_len [encHCom2WordState_apply, encHCom2WordStateFields]

/-- Replacing bank `i` of `HCom2WordState` by a bank at most `d` bits longer grows the encoded
two-bank state by at most `2 * d` bits. -/
theorem length_encHCom2WordState_setBank_le (s : HCom2WordState) (i : Fin 2)
    {b : HComWordState} {d : ℕ}
    (hb : (encHComWordState b).length ≤ (encHComWordState (s.bank i)).length + d) :
    (encHCom2WordState (s.setBank i b)).length ≤ (encHCom2WordState s).length + 2 * d := by
  dsimp only [HCom2WordState.bank, HCom2WordState.setBank] at hb ⊢
  split_ifs at hb ⊢
  · rw [length_encHCom2WordState, length_encHCom2WordState]
    dsimp only
    omega
  · rw [length_encHCom2WordState, length_encHCom2WordState]
    dsimp only
    omega

/-- Encoded-state growth bound for `HCom2WordState.setBankBit`. -/
theorem length_encHCom2WordState_setBankBit_le (s : HCom2WordState) (i : Fin 2)
    (id : ℕ) (b : Bool) :
    (encHCom2WordState (s.setBankBit i id b)).length ≤
      (encHCom2WordState s).length + 16 * (encNat id).length + 20 :=
  (length_encHCom2WordState_setBank_le s i
    (length_encHComWordState_cons_bits_le _ id b)).trans (by omega)

/-- Encoded-state growth bound for `HCom2WordState.setBankOpened`. -/
theorem length_encHCom2WordState_setBankOpened_le (s : HCom2WordState) (i : Fin 2)
    (ids : List ℕ) (val : Bool) :
    (encHCom2WordState (s.setBankOpened i ids val)).length ≤
      (encHCom2WordState s).length + 16 * (encList encNat ids).length + 20 :=
  (length_encHCom2WordState_setBank_le s i
    (length_encHComWordState_cons_opened_le _ ids val)).trans (by omega)

private theorem length_hcomPartyPort_zero_le (i : Fin 2) (x : HComInput) :
    (hcomPartyPort.query (0, x)).length ≤ (hcomPartyPort.query (i, x)).length + 2 := by
  have h0 : (encFinEnum (Fin 2) 0).length ≤ 1 := by simp
  change (encProd (encFinEnum (Fin 2)) encHComInput (0, x)).length ≤
    (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length + 2
  enc_len

/-- Encoded-state growth bound for `HCom2WordState.stepInput` over `hcomPartyPort`. -/
theorem length_encHCom2WordState_stepInput_le (q : Fin 2 × HComInput) (s : HCom2WordState) :
    (encHCom2WordState (s.stepInput q.1 q.2).2).length ≤
      (encHCom2WordState s).length + 16 * (hcomPartyPort.query q).length + 64 := by
  rcases q with ⟨i, x⟩
  cases x with
  | commit id b =>
    have h1 := length_encHComWordState_stepSender_le (.commit id b) (s.bank i)
    rw [Nat.add_assoc] at h1
    have h2 := length_hcomPartyPort_zero_le i (.commit id b)
    have hset := length_encHCom2WordState_setBank_le s i h1
    dsimp only [HCom2WordState.stepInput]
    omega
  | openLin ids =>
    have h1 := length_encHComWordState_stepSender_le (.openLin ids) (s.bank i)
    rw [Nat.add_assoc] at h1
    have h2 := length_hcomPartyPort_zero_le i (.openLin ids)
    have hset := length_encHCom2WordState_setBank_le s i h1
    dsimp only [HCom2WordState.stepInput]
    omega
  | queryCommit _ | queryOpen _ =>
    dsimp only [HCom2WordState.stepInput]
    omega

/-- Encoded-state growth bound for `HCom2WordState.stepBackdoor` over `hcom2BackPort`. -/
theorem length_encHCom2WordState_stepBackdoor_le (q : HCom2Backdoor) (s : HCom2WordState) :
    (encHCom2WordState (s.stepBackdoor q).2).length ≤
      (encHCom2WordState s).length + 16 * (hcom2BackPort.query q).length + 64 := by
  have h1 := length_encHComWordState_stepBackdoor_le q.cmd (s.bank q.sender)
  rw [Nat.add_assoc] at h1
  have h2 : (hcomBackPort.query q.cmd).length ≤ (hcom2BackPort.query q).length := by
    change (encHComBackdoor q.cmd).length ≤ (encHCom2Backdoor q).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields]
  have hset := length_encHCom2WordState_setBank_le s q.sender h1
  dsimp only [HCom2WordState.stepBackdoor]
  omega

/-- Encoded-reply bound for `HCom2WordState.stepInput` over `encSilentOption encHComOutput`. -/
theorem length_encHCom2WordState_reply_stepInput_le (role : Fin 2) (x : HComInput)
    (st : HCom2WordState) :
    (encSilentOption encHComOutput (st.stepInput role x).1).length ≤
      2 * (encHComInput x).length + 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepSender]
    split_ifs <;> simp
  | queryCommit _ =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepReceiver]
    split_ifs <;> enc_len [encHComInput_apply, encHComInput_toSum, encHComOutput_apply,
      encHComOutput_toSum]
  | queryOpen ids =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepReceiver]
    split_ifs
    · cases (st.bank (1 - role)).opened.lookup ids <;>
        enc_len [encHComInput_apply, encHComInput_toSum, encHComOutput_apply,
          encHComOutput_toSum]
    · enc_len [encHComOutput_apply, encHComOutput_toSum]
    · simp

/-- Encoded-reply bound for `HCom2WordState.stepBackdoor` over `encSilentOption encHComOutput`. -/
theorem length_encHCom2WordState_reply_stepBackdoor_le (bq : HCom2Backdoor)
    (st : HCom2WordState) :
    (encSilentOption encHComOutput (st.stepBackdoor bq).1).length ≤
      2 * (encHCom2Backdoor bq).length + 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  rcases bq with ⟨sender, cmd⟩
  cases cmd with
  | queryCommit _ =>
    dsimp only [HCom2WordState.stepBackdoor, HComWordState.stepBackdoor]
    split_ifs <;> enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields,
      encHComBackdoor_apply, encHComBackdoor_toSum, encHComOutput_apply, encHComOutput_toSum]
  | queryOpen ids =>
    dsimp only [HCom2WordState.stepBackdoor, HComWordState.stepBackdoor]
    cases (st.bank sender).opened.lookup ids <;> dsimp only <;> try split_ifs
    all_goals enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields,
      encHComBackdoor_apply, encHComBackdoor_toSum, encHComOutput_apply, encHComOutput_toSum]
  | deliverCommit _ | deliverOpen _ =>
    dsimp only [HCom2WordState.stepBackdoor, HComWordState.stepBackdoor]
    split_ifs <;> simp
  | abort => simp [HCom2WordState.stepBackdoor, HComWordState.stepBackdoor]

/-- In the word-port UC model over `(hcomPartyPort, hcom2BackPort)`, `fHCom2Word cap` is uniform
strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem fHCom2Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fHCom2Word cap).IsPPT hcomPartyPort hcom2BackPort := by
  have hinit : ComputableInPolyTime (fun p : ℕ × Finset (Fin 2) => HCom2WordState.init (cap p.1))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encHCom2WordState := by
    realize_ppt [HCom2WordState.init, HComWordState.init]
  refine ⟨{
    stateCodec := WordCodec.ofDecoder hcom2WordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fHCom2Word]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn hcom2WordStateDecoder
      (fun p : (Fin 2 × HComInput) × HCom2WordState => p.2.stepInput p.1.1 p.1.2)
      (fun q => (fHCom2Word cap).onInput q.1 q.2) (fun _ _ => rfl)
      computable_hcom2Word_stepInput
    onBackdoor := IdealFunctionality.wordStep_isPPTOn hcom2WordStateDecoder
      (fun p : HCom2Backdoor × HCom2WordState => p.2.stepBackdoor p.1)
      (fHCom2Word cap).onBackdoor (fun _ _ => rfl)
      computable_hcom2Word_stepBackdoor
    normalize := hcom2WordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req =>
      16 * ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode req)).length +
        (hcom2BackPort.query (hcom2BackPort.queryDecoder.decode req)).length) + 64
    growth_poly := ((PolyBounded.const 16).mul
      (hcomPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        hcom2BackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 64)
    preserve_onInput := fun req s result hres => by
      simp only [fHCom2Word, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encHCom2WordState_stepInput_le _ s).trans (by
        dsimp only
        omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fHCom2Word, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encHCom2WordState_stepBackdoor_le _ s).trans (by
        dsimp only
        omega) }⟩

end Cslib.Crypto.Protocols.UC

end
