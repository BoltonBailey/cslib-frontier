/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `n`-Party `fAuthGMWWord`

Defines the association-list word-state counterpart `fAuthGMWWord n cap` of the `n`-party ideal
authenticated committed-wire-share functionality `fAuthGMW n cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`, `#1212`), proving exact UC
execution equivalence (`eval_exec_fAuthGMWWord_eq`) for every `n : ℕ` (including `n = 0`) and a
uniform strict-PPT certificate (`fAuthGMWWord_isPPT`) for every fixed `n ≥ 1` (`[NeZero n]`) over
the existing `(authGMWPartyPort n, authGMWBackPort n)` ports from `AuthGMWConcrete.lean`.

`AuthGMWState n` stores `ℕ`-indexed total functions, so it cannot directly carry a `WordCodec`. The
private state `AuthGMWIdealWordState n` replaces those tables with prepend-only association lists
keyed by binary `encNat` wire indices and unary `encFinEnum (Fin n)` party indices, reusing
`encAuthGMWWireOp n` and `authGMWWireOpDecoder n` without `Decoder.finite` truncation on wire IDs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fAuthGMWWord`: association-list word-state ideal functionality
  counterpart of `fAuthGMW n cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fAuthGMWWord_eq`: exact UC execution equivalence between
  `fAuthGMWWord n cap` and `fAuthGMW n cap` for every `n : ℕ` (including `n = 0`).
* `Cslib.Crypto.Protocols.UC.fAuthGMWWord_isPPT`: uniform strict-PPT certificate for
  `fAuthGMWWord n cap` over `(authGMWPartyPort n, authGMWBackPort n)` for every fixed `n ≥ 1` and
  every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`.

## Scope and guarantees

The party count `n` is a fixed constant, not a function of `κ`. At `n = 0`,
`Fin 0 × AuthGMWInput 0` is empty so no total party `WordPort` exists (checked below), while
`eval_exec_fAuthGMWWord_eq` still holds. All results live in this library's static-corruption,
pull-based word-port UC model (`WordInterface.lean`, `PPT.lean`); no equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Association-list state and transitions -/

private structure AuthGMWIdealWordState (n : ℕ) : Type where
  cap : ℕ
  wires : List (ℕ × Bool) := []
  inputVal : List ((ℕ × Fin n) × Bool) := []
  wireCmd : List ((ℕ × Fin n) × AuthGMWWireOp n) := []
  openVote : List (ℕ × Fin n × Fin n) := []
  opened : List (ℕ × Fin n) := []
  aborted : Bool := false
  deriving DecidableEq, Repr

private dec_structure encAuthGMWIdealWordState authGMWIdealWordStateDecoder (m : ℕ) :
    AuthGMWIdealWordState (m + 1) where
  cap : Decoder.nat,
  wires : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  inputVal : (Decoder.list ((Decoder.nat.pair (WordPort.finDecoder (m + 1))).pair Decoder.bool)),
  wireCmd : (Decoder.list
    ((Decoder.nat.pair (WordPort.finDecoder (m + 1))).pair (authGMWWireOpDecoder (m + 1)))),
  openVote : (Decoder.list
    (Decoder.nat.pair ((WordPort.finDecoder (m + 1)).pair (WordPort.finDecoder (m + 1))))),
  opened : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder (m + 1)))),
  aborted : Decoder.bool

namespace AuthGMWIdealWordState

private def toState {n : ℕ} (s : AuthGMWIdealWordState n) : AuthGMWState n where
  cap := s.cap
  wires w := s.wires.lookup w
  inputVal w j := s.inputVal.lookup (w, j)
  wireCmd w j := s.wireCmd.lookup (w, j)
  openVote w r j := s.openVote.contains (w, r, j)
  opened w r := s.opened.contains (w, r)
  aborted := s.aborted

private def evalWireOp {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ) :
    AuthGMWWireOp n → Option Bool
  | .input owner => s.inputVal.lookup (w, owner)
  | .gate (.const b) => some b
  | .gate (.not w₁) => (s.wires.lookup w₁).map (!·)
  | .gate (.xor w₁ w₂) =>
    match s.wires.lookup w₁, s.wires.lookup w₂ with
    | some a, some b => some (a ^^ b)
    | _, _ => none
  | .gate (.and w₁ w₂) =>
    match s.wires.lookup w₁, s.wires.lookup w₂ with
    | some a, some b => some (a && b)
    | _, _ => none

private def stepInput {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWIdealWordState n) : Option AuthGMWOutput × AuthGMWIdealWordState n :=
  match x with
  | .commitInput w owner b =>
    if decide (w < s.cap) && (s.wireCmd.lookup (w, i)).isNone then
      (none, { s with
        wireCmd := ((w, i), .input owner) :: s.wireCmd
        inputVal := if i = owner then ((w, owner), b) :: s.inputVal else s.inputVal })
    else (none, s)
  | .gate w g =>
    if decide (w < s.cap) && g.inBounds s.cap && (s.wireCmd.lookup (w, i)).isNone then
      (none, { s with wireCmd := ((w, i), .gate g) :: s.wireCmd })
    else (none, s)
  | .openTo w r =>
    if decide (w < s.cap) then (none, { s with openVote := (w, r, i) :: s.openVote })
    else (none, s)
  | .queryWire w =>
    if decide (w < s.cap) && (s.wires.lookup w).isSome then (some .wireReady, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)
  | .queryOpen w =>
    if decide (w < s.cap) && s.opened.contains (w, i) then ((s.wires.lookup w).map .opened, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)

private def allWireVoted {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ)
    (op : AuthGMWWireOp n) : Bool :=
  (List.finRange n).all fun i => s.wireCmd.lookup (w, i) == some op

private def allOpenVoted {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ) (r : Fin n) : Bool :=
  (List.finRange n).all fun i => s.openVote.contains (w, r, i)

private def stepBackdoor {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWIdealWordState n) :
    AuthGMWBackR n × AuthGMWIdealWordState n :=
  match q with
  | .queryWire w op =>
    if decide (w < s.cap) then
      (.wireStatus (fun i => op.inBounds s.cap && decide (s.wireCmd.lookup (w, i) = some op))
        (s.wires.lookup w).isSome s.aborted, s)
    else (.wireStatus (fun _ => false) false s.aborted, s)
  | .queryOpen w r =>
    if decide (w < s.cap) then
      (.openStatus (fun i => s.openVote.contains (w, r, i)) (s.opened.contains (w, r)) s.aborted, s)
    else (.openStatus (fun _ => false) false s.aborted, s)
  | .deliverWire w op =>
    if decide (w < s.cap) && op.inBounds s.cap && !s.aborted && (s.wires.lookup w).isNone &&
        s.allWireVoted w op then
      match s.evalWireOp w op with
      | some v => (.ack, { s with wires := (w, v) :: s.wires })
      | none => (.ack, s)
    else (.ack, s)
  | .deliverOpen w r =>
    if decide (w < s.cap) && !s.aborted && (s.wires.lookup w).isSome && s.allOpenVoted w r then
      (.ack, { s with opened := (w, r) :: s.opened })
    else (.ack, s)
  | .abort => (.ack, { s with aborted := true })

/-! ### Exact simulation of `fAuthGMW` -/

private theorem stepInput_toState {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWIdealWordState n) :
    Prod.map id toState (s.stepInput i x) = s.toState.onInput i x := by
  cases x <;> dsimp only [stepInput, AuthGMWState.onInput, toState] <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] <;>
    split_ifs <;> first | rfl | exact Prod.ext rfl (by
      dsimp only [Prod.map_apply, toState]
      congr 1 <;> first
        | exact Cslib.ForMathlib.List.lookup_pair_cons _ _ _ _
        | (funext w' r' j'; split_ifs with h
           · simp [h]
           · simp only [List.contains_eq_mem, List.mem_cons, Prod.mk.injEq, Bool.decide_or,
               Bool.decide_and, Bool.or_eq_right_iff_imp, Bool.and_eq_true, decide_eq_true_eq,
               and_imp]
             exact fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h))

private theorem evalWireOp_eq {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ)
    (op : AuthGMWWireOp n) : s.evalWireOp w op = s.toState.evalWireOp w op := by
  cases op with
  | input _ => rfl
  | gate g => cases g <;> rfl

private theorem stepBackdoor_toState {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWIdealWordState n) :
    Prod.map id toState (s.stepBackdoor q) = s.toState.onBackdoor q := by
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor, toState]
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl
  | deliverWire w op =>
    have hv : (s.allWireVoted w op = true) ↔
        ∀ i : Fin n, s.wireCmd.lookup (w, i) = some op := by simp [allWireVoted]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor]
    rw [evalWireOp_eq]
    generalize s.toState.evalWireOp w op = ev
    dsimp only [toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_assoc]
    by_cases h : w < s.cap ∧ op.inBounds s.cap = true ∧ (!s.aborted) = true ∧
        (s.wires.lookup w).isNone = true ∧ ∀ i : Fin n, s.wireCmd.lookup (w, i) = some op
    · simp only [h, implies_true, and_self, ↓reduceIte]
      cases ev <;> first | rfl | exact Prod.ext rfl (by
        dsimp only [Prod.map_apply, toState]
        congr 1
        funext w'
        simp [List.lookup_cons_eq_ite])
    · simp only [h, ↓reduceIte]
      rfl
  | deliverOpen w r =>
    have hv : (s.allOpenVoted w r = true) ↔
        ∀ i : Fin n, s.openVote.contains (w, r, i) = true := by simp [allOpenVoted]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor, toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_assoc]
    split_ifs <;> first | rfl | exact Prod.ext rfl (by
      dsimp only [Prod.map_apply, toState]
      congr 1
      funext w' r'
      by_cases h : w' = w ∧ r' = r <;> simp_all)
  | abort => rfl

end AuthGMWIdealWordState

/-- Association-list word-state ideal functionality corresponding to `fAuthGMW n cap`. -/
def fAuthGMWWord (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWIdealWordState n
  init κ _ := pure { cap := cap κ }
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- Exact UC execution equivalence between `fAuthGMWWord n cap` and `fAuthGMW n cap` for every
party count `n : ℕ` (including `n = 0`), adversary, static corruption set, environment, security
parameter, and auxiliary word. -/
theorem eval_exec_fAuthGMWWord_eq (n : ℕ) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord n cap).toProtocol A C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (fAuthGMWWord n cap).toProtocol
    (fAuthGMW n cap).toProtocol A C Z κ z AuthGMWIdealWordState.toState ?_ fun q s => ?_
  · simp only [IdealFunctionality.toProtocol, fAuthGMWWord, fAuthGMW, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  · change AuthGMWIdealWordState n at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fAuthGMWWord, fAuthGMW, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    · exact congrArg PMF.pure (s.stepInput_toState i x)
    · exact congrArg PMF.pure (s.stepBackdoor_toState bq)

/-! ### Polynomial-time transitions -/

@[local fun_prop]
private theorem computable_ideal_evalWireOp {m : ℕ} :
    ComputableInPolyTime
      (fun p : (AuthGMWIdealWordState (m + 1) × ℕ) × AuthGMWWireOp (m + 1) =>
        p.1.1.evalWireOp p.1.2 p.2)
      (encProd (encProd (encAuthGMWIdealWordState m) encNat) (encAuthGMWWireOp (m + 1)))
      (encSilentOption encBool) :=
  (authGMWWireOp_cases_poly (m + 1)
    (eg := encProd (encAuthGMWIdealWordState m) encNat) (ed := encSilentOption encBool)
    (fI := fun p owner => p.1.inputVal.lookup (p.2, owner)) (fC := fun _ b => some b)
    (fN := fun p w₁ => (p.1.wires.lookup w₁).map (!·))
    (fX := fun p q => match p.1.wires.lookup q.1, p.1.wires.lookup q.2 with
      | some a, some b => some (a ^^ b) | _, _ => none)
    (fA := fun p q => match p.1.wires.lookup q.1, p.1.wires.lookup q.2 with
      | some a, some b => some (a && b) | _, _ => none)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq
      fun ⟨_, op⟩ => by cases op with | input _ => rfl | gate g => cases g <;> rfl

@[local fun_prop]
private theorem computable_ideal_allWireVoted {m : ℕ} :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × AuthGMWWireOp (m + 1)) =>
        p.1.allWireVoted p.2.1 p.2.2)
      (encProd (encAuthGMWIdealWordState m) (encProd encNat (encAuthGMWWireOp (m + 1))))
      encBool :=
  ComputableInPolyTime.allWith
    (test := fun z : (AuthGMWIdealWordState (m + 1) × (ℕ × AuthGMWWireOp (m + 1))) × Fin (m + 1) =>
      z.1.1.wireCmd.lookup (z.1.2.1, z.2) == some z.1.2.2)
    (by realize_ppt) .id'
    (.const (encOut := encList (encFinEnum (Fin (m + 1)))) (List.finRange (m + 1)))

@[local fun_prop]
private theorem computable_ideal_allOpenVoted {m : ℕ} :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × Fin (m + 1)) => p.1.allOpenVoted p.2.1 p.2.2)
      (encProd (encAuthGMWIdealWordState m) (encProd encNat (encFinEnum (Fin (m + 1)))))
      encBool :=
  ComputableInPolyTime.allWith
    (test := fun z : (AuthGMWIdealWordState (m + 1) × (ℕ × Fin (m + 1))) × Fin (m + 1) =>
      z.1.1.openVote.contains (z.1.2.1, z.1.2.2, z.2))
    (by realize_ppt) .id'
    (.const (encOut := encList (encFinEnum (Fin (m + 1)))) (List.finRange (m + 1)))

private def idealInStep {n : ℕ} (c : AuthGMWIdealWordState n × Fin n) (x : AuthGMWInput n) :
    AuthGMWOutKey × AuthGMWIdealWordState n :=
  match x with
  | .commitInput w o b =>
    (none, if decide (w < c.1.cap) && (c.1.wireCmd.lookup (w, c.2)).isNone then
      { c.1 with
        wireCmd := ((w, c.2), .input o) :: c.1.wireCmd
        inputVal := if c.2 = o then ((w, o), b) :: c.1.inputVal else c.1.inputVal } else c.1)
  | .gate w g =>
    (none, if decide (w < c.1.cap) && g.inBounds c.1.cap &&
        (c.1.wireCmd.lookup (w, c.2)).isNone then
      { c.1 with wireCmd := ((w, c.2), .gate g) :: c.1.wireCmd } else c.1)
  | .openTo w r =>
    (none, if decide (w < c.1.cap) then
      { c.1 with openVote := (w, r, c.2) :: c.1.openVote } else c.1)
  | .queryWire w =>
    (if decide (w < c.1.cap) && (c.1.wires.lookup w).isSome then some (.inr none)
      else if c.1.aborted then some (.inl ()) else none, c.1)
  | .queryOpen w =>
    (if decide (w < c.1.cap) && c.1.opened.contains (w, c.2) then
        (c.1.wires.lookup w).elim none fun b => some (.inr (some b))
      else if c.1.aborted then some (.inl ()) else none, c.1)

private theorem computable_ideal_stepInput (m : ℕ) :
    ComputableInPolyTime
      (fun p : (Fin (m + 1) × AuthGMWInput (m + 1)) × AuthGMWIdealWordState (m + 1) =>
        p.2.stepInput p.1.1 p.1.2)
      (encProd (authGMWPartyPort (m + 1)).query (encAuthGMWIdealWordState m))
      (encProd (authGMWPartyPort (m + 1)).reply (encAuthGMWIdealWordState m)) := by
  refine ((((computable_authGMWOutKeyToOutput (m + 1)).comp (.fst _ _)).prod (.snd _ _)).comp
    ((authGMWInput_elim_poly (m + 1)
      (eg := encProd (encAuthGMWIdealWordState m) (encFinEnum (Fin (m + 1))))
      (ed := encProd (encSilentOption (encSum encUnit (encSilentOption encBool))) _)
      (fun c x => idealInStep c (.commitInput x.1 x.2.1 x.2.2))
      (fun c x => idealInStep c (.gate x.1 x.2)) (fun c x => idealInStep c (.openTo x.1 x.2))
      (fun c w => idealInStep c (.queryWire w)) (fun c w => idealInStep c (.queryOpen w))
      (by dsimp only [idealInStep]; realize_ppt) (by dsimp only [idealInStep]; realize_ppt)
      (by dsimp only [idealInStep]; realize_ppt) (by dsimp only [idealInStep]; realize_ppt)
      (by dsimp only [idealInStep]; realize_ppt)).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : (Fin (m + 1) × AuthGMWInput (m + 1)) × AuthGMWIdealWordState (m + 1) =>
          ((p.2, p.1.1), p.1.2))
        (encProd (authGMWPartyPort (m + 1)).query (encAuthGMWIdealWordState m))
        (encProd (encProd (encAuthGMWIdealWordState m) (encFinEnum (Fin (m + 1))))
          (authGMWInputPort (m + 1)).query)))).of_enc_eq fun ⟨⟨_, x⟩, s⟩ => congrArg _ ?_
  cases x <;> dsimp only [Function.comp_def, AuthGMWIdealWordState.stepInput,
    idealInStep, authGMWOutKeyToOutput]
  all_goals split_ifs <;> first | rfl | (cases s.wires.lookup _ <;> rfl)

private abbrev IdealBackRKey (n : ℕ) : Type := Unit ⊕ (Bool × (Fin n → Bool) × Bool × Bool)

private abbrev encIdealBackRKey (n : ℕ) : IdealBackRKey n ↪ List Bool :=
  encSum encUnit (encProd encBool (encProd (encFinFn n encBool) (encProd encBool encBool)))

private def idealBackRKeyToReply {n : ℕ} : IdealBackRKey n → AuthGMWBackR n
  | .inl () => .ack
  | .inr (true, votes, d, ab) => .wireStatus votes d ab
  | .inr (false, votes, o, ab) => .openStatus votes o ab

private theorem computable_ideal_wireVotes (m : ℕ) :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × AuthGMWWireOp (m + 1)) =>
        fun i : Fin (m + 1) =>
          p.2.2.inBounds p.1.cap && decide (p.1.wireCmd.lookup (p.2.1, i) = some p.2.2))
      (encProd (encAuthGMWIdealWordState m) (encProd encNat (encAuthGMWWireOp (m + 1))))
      (encFinFn (m + 1) encBool) :=
  ComputableInPolyTime.finFn fun i => by
    have hi : ComputableInPolyTime (fun _ : _ => i)
        (encProd (encAuthGMWIdealWordState m) (encProd encNat (encAuthGMWWireOp (m + 1))))
        (encFinEnum (Fin (m + 1))) := .const i
    realize_ppt

private theorem computable_ideal_openVotes (m : ℕ) :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × Fin (m + 1)) =>
        fun i : Fin (m + 1) => p.1.openVote.contains (p.2.1, p.2.2, i))
      (encProd (encAuthGMWIdealWordState m) (encProd encNat (encFinEnum (Fin (m + 1)))))
      (encFinFn (m + 1) encBool) :=
  ComputableInPolyTime.finFn fun i => by
    have hi : ComputableInPolyTime (fun _ : _ => i)
        (encProd (encAuthGMWIdealWordState m) (encProd encNat (encFinEnum (Fin (m + 1)))))
        (encFinEnum (Fin (m + 1))) := .const i
    realize_ppt

private theorem computable_ideal_statusBranch {m : ℕ} {α : Type} {eA : α ↪ List Bool}
    (isWire : Bool) {votes : AuthGMWIdealWordState (m + 1) × (ℕ × α) → Fin (m + 1) → Bool}
    {flag : AuthGMWIdealWordState (m + 1) × (ℕ × α) → Bool}
    (hv : ComputableInPolyTime votes
      (encProd (encAuthGMWIdealWordState m) (encProd encNat eA)) (encFinFn (m + 1) encBool))
    (hf : ComputableInPolyTime flag
      (encProd (encAuthGMWIdealWordState m) (encProd encNat eA)) encBool) :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × α) =>
        ((if decide (p.2.1 < p.1.cap) then Sum.inr (isWire, votes p, flag p, p.1.aborted)
          else Sum.inr (isWire, fun _ => false, false, p.1.aborted) :
            IdealBackRKey (m + 1)), p.1))
      (encProd (encAuthGMWIdealWordState m) (encProd encNat eA))
      (encProd (encIdealBackRKey (m + 1)) (encAuthGMWIdealWordState m)) := by
  let eIn := encProd (encAuthGMWIdealWordState m) (encProd encNat eA)
  have hcond : ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × α) => decide (p.2.1 < p.1.cap))
      eIn encBool := by realize_ppt
  have hite : ComputableInPolyTime
      (fun p : AuthGMWIdealWordState (m + 1) × (ℕ × α) =>
        (if decide (p.2.1 < p.1.cap) then Sum.inr (isWire, votes p, flag p, p.1.aborted)
          else Sum.inr (isWire, fun _ => false, false, p.1.aborted) :
            IdealBackRKey (m + 1)))
      eIn (encIdealBackRKey (m + 1)) :=
    hcond.finite_cases (branch := fun (b : Bool)
        (p : AuthGMWIdealWordState (m + 1) × (ℕ × α)) =>
        (if b then Sum.inr (isWire, votes p, flag p, p.1.aborted)
          else Sum.inr (isWire, fun _ => false, false, p.1.aborted) :
            IdealBackRKey (m + 1))) fun b => by
      cases b
      · realize_ppt
      · exact (ComputableInPolyTime.sumInr encUnit _).comp
          ((ComputableInPolyTime.const isWire).prod (hv.prod (hf.prod (by realize_ppt))))
  exact hite.prod (.fst _ _)

private def idealBackStep {n : ℕ} (s : AuthGMWIdealWordState n) (q : AuthGMWBackQ n) :
    IdealBackRKey n × AuthGMWIdealWordState n :=
  match q with
  | .queryWire w op =>
    (if decide (w < s.cap) then
      .inr (true, fun i => op.inBounds s.cap && decide (s.wireCmd.lookup (w, i) = some op),
        (s.wires.lookup w).isSome, s.aborted)
    else .inr (true, fun _ => false, false, s.aborted), s)
  | .queryOpen w r =>
    (if decide (w < s.cap) then
      .inr (false, fun i => s.openVote.contains (w, r, i), s.opened.contains (w, r), s.aborted)
    else .inr (false, fun _ => false, false, s.aborted), s)
  | .deliverWire w op =>
    (.inl (), if decide (w < s.cap) && op.inBounds s.cap && !s.aborted &&
        (s.wires.lookup w).isNone && s.allWireVoted w op then
      (s.evalWireOp w op).elim s fun v => { s with wires := (w, v) :: s.wires }
    else s)
  | .deliverOpen w r =>
    (.inl (), if decide (w < s.cap) && !s.aborted && (s.wires.lookup w).isSome &&
        s.allOpenVoted w r then
      { s with opened := (w, r) :: s.opened } else s)
  | .abort => (.inl (), { s with aborted := true })

private theorem computable_ideal_stepBackdoor (m : ℕ) :
    ComputableInPolyTime
      (fun p : AuthGMWBackQ (m + 1) × AuthGMWIdealWordState (m + 1) => p.2.stepBackdoor p.1)
      (encProd (authGMWBackPort (m + 1)).query (encAuthGMWIdealWordState m))
      (encProd (authGMWBackPort (m + 1)).reply (encAuthGMWIdealWordState m)) := by
  refine ((((ComputableInPolyTime.of_finite (idealBackRKeyToReply (n := m + 1))).comp
      (.fst _ _)).prod (.snd _ _)).comp ((authGMWBackQ_elim_poly (m + 1)
      (fun s x => idealBackStep s (.queryWire x.1 x.2))
      (fun s x => idealBackStep s (.queryOpen x.1 x.2))
      (fun s x => idealBackStep s (.deliverWire x.1 x.2))
      (fun s x => idealBackStep s (.deliverOpen x.1 x.2)) (fun s _ => idealBackStep s .abort)
      (computable_ideal_statusBranch true (computable_ideal_wireVotes m) (by realize_ppt))
      (computable_ideal_statusBranch false (computable_ideal_openVotes m) (by realize_ppt))
      (by dsimp only [idealBackStep]; realize_ppt) (by dsimp only [idealBackStep]; realize_ppt)
      (by dsimp only [idealBackStep]; realize_ppt)).comp
      ((ComputableInPolyTime.snd _ _).prod (.fst _ _)))).of_enc_eq fun ⟨q, s⟩ => congrArg _ ?_
  cases q <;> dsimp only [Function.comp_def, AuthGMWIdealWordState.stepBackdoor,
    idealBackStep, idealBackRKeyToReply]
  all_goals split_ifs <;> first | rfl | (cases s.evalWireOp _ _ <;> rfl)

/-! ### Encoded-state growth and strict-PPT certificate -/

private theorem length_encIdeal {m : ℕ} (s : AuthGMWIdealWordState (m + 1)) :
    (encAuthGMWIdealWordState m s).length =
      2 * (encNat s.cap).length +
      2 * (encList (encProd encNat encBool) s.wires).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin (m + 1)))) encBool)
        s.inputVal).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin (m + 1))))
        (encAuthGMWWireOp (m + 1))) s.wireCmd).length +
      2 * (encList (encProd encNat (encProd (encFinEnum (Fin (m + 1)))
        (encFinEnum (Fin (m + 1))))) s.openVote).length +
      2 * (encList (encProd encNat (encFinEnum (Fin (m + 1)))) s.opened).length +
      (encBool s.aborted).length + 6 := by
  enc_len [encAuthGMWIdealWordState_apply, encAuthGMWIdealWordStateFields]

private theorem length_ideal_stepInput_le {m : ℕ} (q : Fin (m + 1) × AuthGMWInput (m + 1))
    (s : AuthGMWIdealWordState (m + 1)) :
    (encAuthGMWIdealWordState m (s.stepInput q.1 q.2).2).length ≤
      (encAuthGMWIdealWordState m s).length +
        64 * ((authGMWPartyPort (m + 1)).query q).length + (64 * (m + 1) + 128) := by
  rcases q with ⟨i, x⟩
  have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin (m + 1))).le
  cases x with
  | commitInput w owner b =>
    have ho := ((length_encFinEnum_lt owner).trans_eq (Nat.card_fin (m + 1))).le
    have hq := length_authGMWPartyPort_query_commitInput_le (m + 1) i w owner b
    have hop : (encAuthGMWWireOp (m + 1) (.input owner)).length ≤ m + 2 := by
      change (encSum (encFinEnum (Fin (m + 1))) encAuthGMWGateOp (.inl owner)).length ≤ m + 2
      enc_len
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs <;> first | (dsimp only; omega) |
      (rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons])
  | gate w g =>
    have ⟨hqw, hqg⟩ := length_authGMWPartyPort_query_gate_le (m + 1) i w g
    have hop : (encAuthGMWWireOp (m + 1) (.gate g)).length = (encAuthGMWGateOp g).length + 1 := by
      change (encSum (encFinEnum (Fin (m + 1))) encAuthGMWGateOp (.inr g)).length = _
      simp [encSum_inr]
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs <;> first | (dsimp only; omega) |
      (rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons])
  | openTo w r =>
    have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin (m + 1))).le
    have hq := length_authGMWPartyPort_query_openTo_le (m + 1) i w r
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs <;> first | (dsimp only; omega) |
      (rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons])
  | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWIdealWordState.stepInput]; split_ifs <;> dsimp only <;> omega

private theorem length_ideal_stepBackdoor_le {m : ℕ} (q : AuthGMWBackQ (m + 1))
    (s : AuthGMWIdealWordState (m + 1)) :
    (encAuthGMWIdealWordState m (s.stepBackdoor q).2).length ≤
      (encAuthGMWIdealWordState m s).length +
        64 * ((authGMWBackPort (m + 1)).query q).length + (64 * (m + 1) + 128) := by
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWIdealWordState.stepBackdoor]; split_ifs <;> dsimp only <;> omega
  | deliverWire w op =>
    have hq := length_authGMWBackPort_query_deliverWire_le (m + 1) w op
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    split_ifs <;> first | (dsimp only; omega) | cases s.evalWireOp w op <;> first
      | (dsimp only; omega)
      | (rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons])
  | deliverOpen w r =>
    have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin (m + 1))).le
    have hq := length_authGMWBackPort_query_deliverOpen_le (m + 1) w r
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    split_ifs <;> first | (dsimp only; omega) |
      (rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons])
  | abort =>
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len

/-- In the word-port UC model over `(authGMWPartyPort n, authGMWBackPort n)`, `fAuthGMWWord n cap`
is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is computable in polynomial time from
unary `κ` to binary `encNat`. -/
theorem fAuthGMWWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fAuthGMWWord n cap).IsPPT (authGMWPartyPort n) (authGMWBackPort n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    let dec := authGMWIdealWordStateDecoder m
    refine ⟨{
      stateCodec := WordCodec.ofDecoder dec
      init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
        (fun p : ℕ × Finset (Fin (m + 1)) => ({ cap := cap p.1 } : AuthGMWIdealWordState (m + 1)))
        (encProd encUnary (encFinite (Finset (Fin (m + 1)))))
        (encAuthGMWIdealWordState m)).isPPTOn).congr fun _ => by
        dsimp only [fAuthGMWWord]; simp only [map_pure]; rfl
      onInput := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
        (computable_ideal_stepInput m)
      onBackdoor := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
        (computable_ideal_stepBackdoor m)
      normalize := dec.computableInPolyTime.encoding_comp
      growth := fun req => 64 *
        (((authGMWPartyPort (m + 1)).query
            ((authGMWPartyPort (m + 1)).queryDecoder.decode req)).length +
          ((authGMWBackPort (m + 1)).query
            ((authGMWBackPort (m + 1)).queryDecoder.decode req)).length) +
        (64 * (m + 1) + 128)
      growth_poly := ((PolyBounded.const 64).mul
        ((authGMWPartyPort (m + 1)).queryDecoder.computableInPolyTime.polyBounded_length.add
          (authGMWBackPort (m + 1)).queryDecoder.computableInPolyTime.polyBounded_length)).add
        (.const (64 * (m + 1) + 128))
      preserve_onInput := fun req s res hres => by
        simp only [fAuthGMWWord, StateT.run, ProbComp.eval_pure] at hres
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
        exact (length_ideal_stepInput_le _ s).trans (by dsimp only; omega)
      preserve_onBackdoor := fun req s res hres => by
        simp only [fAuthGMWWord, StateT.run, ProbComp.eval_pure] at hres
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
        exact (length_ideal_stepBackdoor_le _ s).trans (by dsimp only; omega) }⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- `fAuthGMWWord_isPPT` instantiates at `n = 1` (`cap = 0`), `n = 2` (`cap = 4`), `n = 3`
(`cap = 4`, linear `cap = id`, and super-polynomial `cap κ = 2 ^ κ`), lifting via
`IdealFunctionality.IsPPT.toProtocol`. -/
private example :
    (fAuthGMWWord 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWBackPort 1) ∧
      (fAuthGMWWord 2 fun _ => 4).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) ∧
      (fAuthGMWWord 3 fun _ => 4).toProtocol.IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) ∧
      (fAuthGMWWord 3 id).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) ∧
      (fAuthGMWWord 3 fun κ => 2 ^ κ).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) :=
  ⟨fAuthGMWWord_isPPT 1 (.const 0), fAuthGMWWord_isPPT 2 (.const 4),
    (fAuthGMWWord_isPPT 3 (.const 4)).toProtocol,
    fAuthGMWWord_isPPT 3 ComputableInPolyTime.unary_to_binary,
    fAuthGMWWord_isPPT 3 ComputableInPolyTime.binary_two_pow⟩

/- Boundary `n = 0`: no total party word port exists, while `eval_exec_fAuthGMWWord_eq` holds. -/
private example (R : Type) : IsEmpty (WordPort (Fin 0 × AuthGMWInput 0) R) :=
  ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩

private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWBackQ 0) (AuthGMWBackR 0)
      AdvQ AdvR)
    (Z : Environment 0 (AuthGMWInput 0) AuthGMWOutput AdvQ AdvR) :
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol A ∅ Z 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol A ∅ Z 0 []).eval :=
  eval_exec_fAuthGMWWord_eq 0 _ A ∅ Z 0 []

/- Three-party word-state trace at capacity `2`: all parties vote for party `1`'s input `true` on
wire `0` (while out-of-bounds wire `2` is ignored), deliver wire `0`, unanimously open it to party
`2`, and abort; party `2`'s opening persists while party `0` observes `aborted`. -/
private example :
    let s0 : AuthGMWIdealWordState 3 := { cap := 2 }
    let s1 := (s0.stepInput 0 (.commitInput 0 1 false)).2
    let s2 := (s1.stepInput 1 (.commitInput 0 1 true)).2
    let s3 := (s2.stepInput 2 (.commitInput 0 1 false)).2
    let s4 := (s3.stepInput 0 (.commitInput 2 0 true)).2
    let s5 := (s4.stepBackdoor (.deliverWire 0 (.input 1))).2
    let s6 := (s5.stepInput 0 (.openTo 0 2)).2
    let s7 := (s6.stepInput 1 (.openTo 0 2)).2
    let s8 := (s7.stepInput 2 (.openTo 0 2)).2
    let s9 := (s8.stepBackdoor (.deliverOpen 0 2)).2
    let s10 := (s9.stepBackdoor .abort).2
    s4.wireCmd.lookup (2, 0) = none ∧
      (s9.stepInput 2 (.queryOpen 0)).1 = some (.opened true) ∧
      (s9.stepInput 0 (.queryOpen 0)).1 = none ∧
      (s10.stepInput 2 (.queryOpen 0)).1 = some (.opened true) ∧
      (s10.stepInput 0 (.queryOpen 0)).1 = some .aborted := by
  decide

end Cslib.Crypto.Protocols.UC

end
