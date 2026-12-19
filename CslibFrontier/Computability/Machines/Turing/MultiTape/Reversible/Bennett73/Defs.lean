/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.BoundaryNormalForm
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Bennett (1973) reversible simulator: state space, transition table, and local invertibility

Internal machine definition and local reversibility proof for Bennett's (1973) clean history-tape
simulator [Bennett1973], supporting
`CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73`.

## Main definitions

* `Turing.MultiTapeTM.Bennett73Internal.HistRecord`, `histWidth`, `encodeHist`, `decodeHist?`:
  fixed-width binary history-record encoding for live steps of `normalizeBoundaryTM`.
* `Turing.MultiTapeTM.Bennett73Internal.B73State`: finite control state space of the simulator.
* `Turing.MultiTapeTM.Bennett73Internal.b73Tr`, `b73TM`: transition function and `(k + 1)`-work-tape
  machine.

## Main results

* `Turing.MultiTapeTM.Bennett73Internal.histWidth_pos`, `histWidth_le`.
* `Turing.MultiTapeTM.Bennett73Internal.b73TM_tr_state_props`: zero-in-degree `boot` and unique
  halting/emitting state family `finishHalt`.
* `Turing.MultiTapeTM.Bennett73Internal.b73TM_isReversible_of_noClamp`: local transition-table
  invertibility reduction to `NoInputClamp`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Turing.MultiTapeTM.Bennett73Internal

/-! ### Cyclic marker permutation and history-record encoding -/

/-- Cyclic permutation of `Option Bool` (`none ↦ some true ↦ some false ↦ none`) used for
reversible origin-marker creation on history tape `k`. -/
@[expose] def cycleOptBool : Option Bool → Option Bool
  | none => some true
  | some true => some false
  | some false => none

/-- Inverse cyclic permutation (`some true ↦ none ↦ some false ↦ some true`). -/
@[expose] def cycleOptBoolInv : Option Bool → Option Bool
  | some true => none
  | none => some false
  | some false => some true

@[local simp]
private theorem cycleOptBoolInv_cycleOptBool (x : Option Bool) :
    cycleOptBoolInv (cycleOptBool x) = x := by
  cases x with | none => rfl | some b => cases b <;> rfl

@[local simp]
private theorem cycleOptBool_cycleOptBoolInv (x : Option Bool) :
    cycleOptBool (cycleOptBoolInv x) = x := by
  cases x with | none => rfl | some b => cases b <;> rfl

/-- Live (non-`emitHalt`) control states of `normalizeBoundaryTM`. -/
abbrev LiveBd (State : Type) := { s : BdState State // ∀ ans, s ≠ BdState.emitHalt ans }

/-- Non-initial control states of `normalizeBoundaryTM`. -/
abbrev NonInitBd (State : Type) := { s : BdState State // s ≠ BdState.init }

/-- One history record saved on the binary history tape per forward step of
`normalizeBoundaryTM`. -/
structure HistRecord (k : ℕ) (State : Type) where
  /-- Live pre-state of `normalizeBoundaryTM`. -/
  state : LiveBd State
  /-- Input symbol read at the step. -/
  inp : Option Bool
  /-- Work-tape symbols read at the step. -/
  work : Fin k → Option Bool

noncomputable instance {k : ℕ} {State : Type} : DecidableEq (HistRecord k State) :=
  Classical.decEq _

private def histRecordEquiv (k : ℕ) (State : Type) :
    HistRecord k State ≃ LiveBd State × Option Bool × (Fin k → Option Bool) where
  toFun r := (r.state, r.inp, r.work)
  invFun | (s, i, w) => ⟨s, i, w⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {State : Type} [Fintype State] : Fintype (LiveBd State) :=
  Fintype.ofFinite _

noncomputable instance {State : Type} [Fintype State] : Fintype (NonInitBd State) :=
  Fintype.ofFinite _

instance {k : ℕ} {State : Type} [Finite State] : Finite (HistRecord k State) := by
  have : Fintype State := Fintype.ofFinite State
  exact Finite.of_equiv _ (histRecordEquiv k State).symm

noncomputable instance {k : ℕ} {State : Type} [Fintype State] :
    Fintype (HistRecord k State) :=
  Fintype.ofFinite _

/-- Fixed positive bit-width sufficient to encode one step history record. -/
noncomputable def histWidth (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Nat.size (Fintype.card (HistRecord k State)) + 1

/-- `histWidth k State` is always positive. -/
theorem histWidth_pos (k : ℕ) (State : Type) [Fintype State] : 1 ≤ histWidth k State :=
  Nat.succ_pos _

/-- Explicit upper bound on `histWidth k State` in terms of `k` and `Fintype.card State`. -/
theorem histWidth_le (k : ℕ) (State : Type) [Fintype State] :
    histWidth k State ≤ 2 * k + Nat.log2 (15 * Fintype.card State + 1) + 4 := by
  have hlive : Fintype.card (LiveBd State) ≤ 15 * Fintype.card State + 1 := by
    let f : LiveBd State ⊕ Bool → BdState State
      | .inl s => s.val
      | .inr b => BdState.emitHalt b
    have hf : Function.Injective f := by
      rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (ha b)
      · exact absurd h.symm (hb a)
      · exact congrArg Sum.inr (BdState.emitHalt_injective h)
    have hcard := (Fintype.card_le_of_injective f hf).trans (card_bdState_le (State := State))
    simp only [Fintype.card_sum, Fintype.card_bool] at hcard
    omega
  have hhist : Fintype.card (HistRecord k State) ≤
      (15 * Fintype.card State + 1) * 2 ^ (2 * k + 2) := by
    rw [Fintype.card_congr (histRecordEquiv k State)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    have h3 : 3 * 3 ^ k ≤ 2 ^ (2 * k + 2) := by
      rw [← Nat.pow_succ', show (2 * k + 2 : ℕ) = 2 * (k + 1) by omega, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact Nat.mul_le_mul hlive h3
  have hC : 15 * Fintype.card State + 1 < 2 ^ (Nat.log2 (15 * Fintype.card State + 1) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self one_lt_two _
  have hp : 2 ^ (Nat.log2 (15 * Fintype.card State + 1) + 1) * 2 ^ (2 * k + 2) =
      2 ^ (2 * k + Nat.log2 (15 * Fintype.card State + 1) + 3) := by
    rw [← Nat.pow_add]
    ring_nf
  exact Nat.succ_le_succ (Nat.size_le.2 (hp ▸ lt_of_le_of_lt hhist
    (Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos two_pos))))

/-- Fixed-width binary encoding of a `HistRecord`. -/
noncomputable def encodeHist {k : ℕ} {State : Type} [Fintype State]
    (r : HistRecord k State) : List Bool :=
  Cslib.BitString.binaryWord (histWidth k State) (Fintype.equivFin (HistRecord k State) r).val

/-- Every encoded history record has length `histWidth k State`. -/
theorem length_encodeHist {k : ℕ} {State : Type} [Fintype State]
    (r : HistRecord k State) : (encodeHist r).length = histWidth k State := by
  refine Cslib.BitString.length_binaryWord ?_
  have hlt := (Fintype.equivFin (HistRecord k State) r).isLt
  have h1 := Nat.lt_size_self (Fintype.card (HistRecord k State))
  exact lt_trans hlt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))

private theorem encodeHist_injective {k : ℕ} {State : Type} [Fintype State] :
    Function.Injective (encodeHist (k := k) (State := State)) := by
  intro r₁ r₂ h
  have hv := congrArg Cslib.BitString.binaryValue h
  simp only [encodeHist, Cslib.BitString.binaryValue_binaryWord] at hv
  exact (Fintype.equivFin (HistRecord k State)).injective (Fin.ext hv)

/-- Strict suffix bit lists of length `< W`. -/
abbrev StrictBits (W : ℕ) := { l : List Bool // l.length < W }

/-- Full bit lists of length `= W`. -/
abbrev FullBits (W : ℕ) := { l : List Bool // l.length = W }

/-- Decode a full `W`-bit list back to its unique `HistRecord`, if any. -/
noncomputable def decodeHist? {k : ℕ} {State : Type} [Fintype State]
    (bs : List Bool) : Option (HistRecord k State) :=
  Function.extend encodeHist some (fun _ => none) bs

/-- Decoding an encoded history record recovers it identically. -/
theorem decodeHist?_encodeHist {k : ℕ} {State : Type} [Fintype State]
    (r : HistRecord k State) : decodeHist? (encodeHist r) = some r :=
  Function.Injective.extend_apply encodeHist_injective some (fun _ => none) r

private theorem decodeHist?_eq_some_iff {k : ℕ} {State : Type} [Fintype State] {bs : List Bool}
    {r : HistRecord k State} : decodeHist? bs = some r ↔ encodeHist r = bs := by
  constructor
  · intro h
    by_cases hex : ∃ r' : HistRecord k State, encodeHist r' = bs
    · obtain ⟨r', rfl⟩ := hex
      rw [decodeHist?_encodeHist] at h
      cases h
      rfl
    · rw [show decodeHist? (k := k) (State := State) bs = none from
        Function.extend_apply' some (fun _ => none) bs hex] at h
      cases h
  · rintro rfl
    exact decodeHist?_encodeHist r

/-- Extract the Boolean verdict from a witness that a `BdState` is an `emitHalt` state. -/
noncomputable def emitHaltVal {State : Type} (q : BdState State)
    (h : ∃ ans, q = BdState.emitHalt ans) : Bool :=
  Classical.choose h

/-- `emitHaltVal` recovers `ans` on `BdState.emitHalt ans`. -/
theorem emitHaltVal_emitHalt {State : Type} (ans : Bool) :
    emitHaltVal (BdState.emitHalt ans : BdState State) ⟨ans, rfl⟩ = ans :=
  BdState.emitHalt_injective
    (Classical.choose_spec
      (⟨ans, rfl⟩ : ∃ a, (BdState.emitHalt ans : BdState State) = BdState.emitHalt a)).symm

/-- Unique non-halting, non-initial successor of a live step of `normalizeBoundaryTM`. -/
noncomputable def liveBdNext {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (r : HistRecord k State) : NonInitBd State :=
  let act := (normalizeBoundaryTM M emptyAns).tr r.state.val r.inp r.work
  have hne_none : act.state ≠ none := fun h => by
    obtain ⟨ans, hans⟩ := (normalizeBoundaryTM_tr_halt_and_out_iff M emptyAns _ _ _).1.mp h
    exact r.state.property ans hans
  ⟨act.state.get (Option.isSome_iff_ne_none.mpr hne_none), fun heq => by
    apply normalizeBoundaryTM_tr_state_ne_init M emptyAns r.state.val r.inp r.work
    rw [← heq, Option.some_get]⟩

/-- Specification of `liveBdNext`. -/
theorem liveBdNext_spec {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (r : HistRecord k State) :
    ((normalizeBoundaryTM M emptyAns).tr r.state.val r.inp r.work).state =
      some (liveBdNext M emptyAns r).val := by
  simp only [liveBdNext, Option.some_get]

/-- Head bit of a nonempty `FullBits W` (`1 ≤ W`). -/
@[expose] def fullBitsHead {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) : Bool :=
  bs.val.head (List.ne_nil_of_length_pos (bs.property.symm ▸ hW))

/-- Tail bit list of a nonempty `FullBits W` (`1 ≤ W`), returning a `StrictBits W`. -/
@[expose] def fullBitsTail {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) : StrictBits W :=
  ⟨bs.val.tail, by
    rw [List.length_tail, bs.property]
    omega⟩

/-- Reconstructing `bs.val` from `fullBitsHead` and `fullBitsTail`. -/
theorem cons_fullBitsHead_tail {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) :
    fullBitsHead hW bs :: (fullBitsTail hW bs).val = bs.val :=
  List.cons_head_tail _

/-- The tail of a `FullBits W` has length `W - 1`. -/
theorem fullBitsTail_length_succ {W : ℕ} (hW : 1 ≤ W) (bs : FullBits W) :
    (fullBitsTail hW bs).val.length + 1 = W := by
  have h := congrArg List.length (cons_fullBitsHead_tail hW bs)
  simpa only [List.length_cons, bs.property] using h

attribute [local simp] decodeHist?_encodeHist cons_fullBitsHead_tail fullBitsTail_length_succ

/-! ### Control state space, action helpers, and transition function -/

/-- Internal control state of Bennett's (1973) zero-error-state globally bijective history-tape
simulator. -/
inductive B73State (k : ℕ) (State : Type) [Fintype State] where
  /-- Initial state marking cell `0` of history tape `k`. -/
  | boot
  /-- Advances the history head from `0` to `1` and starts forward simulation. -/
  | bootMove
  /-- Forward simulation control state with verdict accumulator `v`. -/
  | fwd (q : BdState State) (v : Bool)
  /-- Forward head-movement step carrying the recorded pre-step `r`. -/
  | fwdMove (r : HistRecord k State) (v : Bool)
  /-- Reversible cell swap on history tape `k`. -/
  | swapCell (v : Bool) (q : NonInitBd State)
      (rest : StrictBits (histWidth k State)) (mode : Option Bool)
  /-- Dispatch after `swapCell` based on the swapped-out cell `outMode`. -/
  | afterSwap (v : Bool) (q : NonInitBd State)
      (rest : StrictBits (histWidth k State)) (outMode : Option Bool)
  /-- Decodes a popped `W`-bit history record and reverses head moves. -/
  | decodePop (v : Bool) (q : NonInitBd State)
      (bits : FullBits (histWidth k State))
  /-- Reverse simulation control state with verdict `v`. -/
  | rev (q : BdState State) (v : Bool)
  /-- Restores pre-step work-tape symbols from record `r`. -/
  | revWrite (r : HistRecord k State) (v : Bool)
  /-- Erases the origin marker at cell `0` of history tape `k`. -/
  | finishErase (v : Bool)
  /-- Final single-emission halting state emitting `v`. -/
  | finishHalt (v : Bool)

private instance {W : ℕ} : Finite (StrictBits W) := by
  refine Finite.of_injective (fun l : StrictBits W => fun i : Fin W => l.val[i.val]?) fun a b h =>
    Subtype.ext (List.ext_getElem? fun i => ?_)
  by_cases hi : i < W
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (le_of_lt (lt_of_lt_of_le a.property (Nat.le_of_not_lt hi))),
      List.getElem?_eq_none (le_of_lt (lt_of_lt_of_le b.property (Nat.le_of_not_lt hi)))]

private instance {W : ℕ} : Finite (FullBits W) := by
  let f : FullBits W → (Fin W → Bool) := fun l i => l.val[i.val]'(l.property.symm ▸ i.isLt)
  refine Finite.of_injective f fun a b h =>
    Subtype.ext (List.ext_getElem (a.property.trans b.property.symm) fun i hi₁ _ => ?_)
  simpa [f] using congrFun h ⟨i, a.property ▸ hi₁⟩

instance {k : ℕ} {State : Type} [Fintype State] : Finite (B73State k State) := by
  let S := BdState State
  let W := histWidth k State
  let R := HistRecord k State
  let NI := NonInitBd State
  have : Fintype (StrictBits W) := Fintype.ofFinite _
  have : Fintype (FullBits W) := Fintype.ofFinite _
  let toSum : B73State k State →
      Unit ⊕ Unit ⊕ (S × Bool) ⊕ (R × Bool) ⊕ (Bool × NI × StrictBits W × Option Bool) ⊕
      (Bool × NI × StrictBits W × Option Bool) ⊕ (Bool × NI × FullBits W) ⊕
      (S × Bool) ⊕ (R × Bool) ⊕ Bool ⊕ Bool
    | .boot => .inl ()
    | .bootMove => .inr (.inl ())
    | .fwd q v => .inr (.inr (.inl (q, v)))
    | .fwdMove r v => .inr (.inr (.inr (.inl (r, v))))
    | .swapCell v q rs m => .inr (.inr (.inr (.inr (.inl (v, q, rs, m)))))
    | .afterSwap v q rs m => .inr (.inr (.inr (.inr (.inr (.inl (v, q, rs, m))))))
    | .decodePop v q bs => .inr (.inr (.inr (.inr (.inr (.inr (.inl (v, q, bs)))))))
    | .rev q v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, v))))))))
    | .revWrite r v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, v)))))))))
    | .finishErase v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v)))))))))
    | .finishHalt v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))))
  exact Finite.of_injective toSum fun x y h => by cases x <;> cases y <;> simp_all [toSum]

/-- Lift a `Fin k` work-tape action to `Fin (k + 1)` with a specified action on history tape `k`. -/
@[expose] def liftWorkAction {k : ℕ} (w : Fin k → Option (Option Bool) × SignType)
    (h : Option (Option Bool) × SignType) : Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases h w

/-- Projection of `liftWorkAction` onto a simulated work tape `i.castSucc`. -/
theorem liftWorkAction_castSucc {k : ℕ} (w : Fin k → Option (Option Bool) × SignType)
    (h : Option (Option Bool) × SignType) (i : Fin k) :
    liftWorkAction w h i.castSucc = w i := by
  simp [liftWorkAction]

/-- Projection of `liftWorkAction` onto history tape `Fin.last k`. -/
theorem liftWorkAction_last {k : ℕ} (w : Fin k → Option (Option Bool) × SignType)
    (h : Option (Option Bool) × SignType) :
    liftWorkAction w h (Fin.last k) = h := by
  simp [liftWorkAction]

@[local simp]
private theorem liftWorkAction_snd {k : ℕ}
    (f : Fin k → Option (Option Bool) × SignType) (h : Option (Option Bool) × SignType)
    (i : Fin (k + 1)) :
    (liftWorkAction f h i).2 = Fin.lastCases h.2 (fun j => (f j).2) i := by
  induction i using Fin.lastCases <;> simp [liftWorkAction]

@[local simp]
private theorem fin_lastCases_const {k : ℕ} {α : Type*} (a : α) (i : Fin (k + 1)) :
    Fin.lastCases (motive := fun _ => α) a (fun _ => a) i = a := by
  induction i using Fin.lastCases <;> simp

@[local simp]
private theorem liftWorkAction_getD_noop {k : ℕ}
    (dW : Fin k → SignType) (dH : SignType) (x : Fin (k + 1) → Option Bool) (i : Fin (k + 1)) :
    (liftWorkAction (fun j => (none, dW j)) (none, dH) i).1.getD (x i) = x i := by
  induction i using Fin.lastCases <;> simp [liftWorkAction]

@[local simp]
private theorem fin_lastCases_self {k : ℕ} {α : Type*} (x : Fin (k + 1) → α) :
    Fin.lastCases (x (Fin.last k)) (fun j : Fin k => x j.castSucc) = x :=
  funext fun i => by induction i using Fin.lastCases <;> simp

attribute [local simp] liftWorkAction_castSucc liftWorkAction_last

/-- Pure write-only action (zero head moves) on simulated work tapes `0 .. k - 1`. -/
@[expose] def writeOnlyAction {k : ℕ} {St : Type*} (w : Fin k → Option (Option Bool))
    (next : Option St) : Action (k + 1) Bool St where
  inputTape := 0
  workTapes := liftWorkAction (fun i => (w i, 0)) (none, 0)
  output := none
  state := next

/-- Pure head-move action (no tape writes). -/
@[expose] def moveOnlyAction {k : ℕ} {St : Type*} (dIn : SignType) (dW : Fin k → SignType)
    (dHist : SignType) (next : Option St) : Action (k + 1) Bool St where
  inputTape := dIn
  workTapes := liftWorkAction (fun i => (none, dW i)) (none, dHist)
  output := none
  state := next

/-- Action touching only history tape `k`. -/
@[expose] def histOnlyAction {k : ℕ} {St : Type*} (hWrite : Option (Option Bool)) (dHist : SignType)
    (next : Option St) : Action (k + 1) Bool St where
  inputTape := 0
  workTapes := liftWorkAction (fun _ => (none, 0)) (hWrite, dHist)
  output := none
  state := next

/-- Post-write work symbols after applying `normalizeBoundaryTM` to a history record. -/
@[expose] noncomputable def postWork {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) (r : HistRecord k State) (i : Fin k) :
    Option Bool :=
  (((normalizeBoundaryTM M emptyAns).tr r.state.val r.inp r.work).workTapes i).1.getD (r.work i)

open scoped Classical in
/-- Transition function of Bennett's (1973) zero-error-state reversible simulator. -/
@[expose] noncomputable def b73Tr {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    B73State k State → Option Bool → (Fin (k + 1) → Option Bool) →
      Action (k + 1) Bool (B73State k State) :=
  let Mbd := normalizeBoundaryTM M emptyAns
  let W := histWidth k State
  let hW : 1 ≤ W := histWidth_pos k State
  fun st inp work =>
    let wM : Fin k → Option Bool := fun i => work i.castSucc
    let wH : Option Bool := work (Fin.last k)
    match st with
    | .boot =>
      histOnlyAction (some (cycleOptBool wH)) 0 (some .bootMove)
    | .bootMove =>
      histOnlyAction none 1 (some (.fwd BdState.init false))
    | .fwd q v =>
      if h : ∃ ans, q = BdState.emitHalt ans then
        moveOnlyAction 0 (fun _ => 0) 0 (some (.rev q (xor v (emitHaltVal q h))))
      else
        have hlive : ∀ ans, q ≠ BdState.emitHalt ans := fun ans heq => h ⟨ans, heq⟩
        let act := Mbd.tr q inp wM
        writeOnlyAction (fun i => (act.workTapes i).1)
          (some (.fwdMove ⟨⟨q, hlive⟩, inp, wM⟩ v))
    | .fwdMove r v =>
      let act := Mbd.tr r.state.val r.inp r.work
      let q' := liveBdNext M emptyAns r
      let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
      moveOnlyAction act.inputTape (fun i => (act.workTapes i).2) 0
        (some (.swapCell v q' (fullBitsTail hW bs) (some (fullBitsHead hW bs))))
    | .swapCell v q rest mode =>
      histOnlyAction (some mode) 0 (some (.afterSwap v q rest wH))
    | .afterSwap v q rest outMode =>
      match outMode with
      | none =>
        match h : rest.val with
        | [] => histOnlyAction none 1 (some (.fwd q.val v))
        | b :: tl =>
          histOnlyAction none 1
            (some (.swapCell v q ⟨tl, Nat.lt_of_succ_lt (by simpa [h] using rest.property)⟩
              (some b)))
      | some b =>
        if h : rest.val.length + 1 < W then
          histOnlyAction none (-1)
            (some (.swapCell v q ⟨b :: rest.val, by simp only [List.length_cons]; exact h⟩ none))
        else
          histOnlyAction none 0
            (some (.decodePop v q
              ⟨b :: rest.val,
                Nat.le_antisymm (Nat.succ_le_of_lt rest.property) (Nat.not_lt.mp h)⟩))
    | .decodePop v q bits =>
      match decodeHist? bits.val with
      | some r =>
        if liveBdNext M emptyAns r = q then
          let act := Mbd.tr r.state.val r.inp r.work
          moveOnlyAction (-act.inputTape) (fun i => -(act.workTapes i).2) 0 (some (.revWrite r v))
        else
          moveOnlyAction 0 (fun _ => 0) 0
            (some (.swapCell v q (fullBitsTail hW bits) (some (fullBitsHead hW bits))))
      | none =>
        moveOnlyAction 0 (fun _ => 0) 0
          (some (.swapCell v q (fullBitsTail hW bits) (some (fullBitsHead hW bits))))
    | .rev q v =>
      if h : q = BdState.init then
        histOnlyAction none (-1) (some (.finishErase v))
      else
        histOnlyAction none (-1) (some (.swapCell v ⟨q, h⟩ ⟨[], hW⟩ none))
    | .revWrite r v =>
      if inp = r.inp ∧ ∀ i, wM i = postWork M emptyAns r i then
        writeOnlyAction (fun i => some (r.work i)) (some (.rev r.state.val v))
      else
        writeOnlyAction (fun _ => none) (some (.fwdMove r v))
    | .finishErase v =>
      histOnlyAction (some (cycleOptBoolInv wH)) 0 (some (.finishHalt v))
    | .finishHalt v =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some v, state := none }

/-- Internal `(k + 1)`-work-tape `MultiTapeTM` realizing `bennett73TM`. -/
noncomputable def b73TM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    MultiTapeTM (k + 1) Bool (B73State k State) :=
  ofTr .boot (b73Tr M emptyAns)

/-- Unfolding lemma for `(b73TM M emptyAns).tr`. -/
theorem b73TM_tr {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (st : B73State k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    (b73TM M emptyAns).tr st inp w = b73Tr M emptyAns st inp w :=
  tr_ofTr _ _ _ _ _

/-- The initial state of `b73TM M emptyAns` is `.boot`. -/
theorem b73TM_q₀ {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (b73TM M emptyAns).q₀ = .boot := by
  rfl

/-- `b73TM` never returns to `.boot`, and halts / emits output iff its source state is
`.finishHalt v`. -/
theorem b73TM_tr_state_props {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : B73State k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    ((b73TM M emptyAns).tr q inp w).state ≠ some .boot ∧
      (((b73TM M emptyAns).tr q inp w).state = none ↔ ∃ v, q = .finishHalt v) ∧
      (((b73TM M emptyAns).tr q inp w).output.isSome = true ↔ ∃ v, q = .finishHalt v) := by
  rw [b73TM_tr]
  cases q with
  | finishHalt _ => simp [b73Tr]
  | boot | bootMove | fwdMove _ _ | swapCell _ _ _ _ | finishErase _ =>
    simp [b73Tr, histOnlyAction, moveOnlyAction]
  | fwd _ _ =>
    dsimp only [b73Tr]
    split_ifs <;> simp [moveOnlyAction, writeOnlyAction]
  | afterSwap _ _ rest outMode =>
    rcases rest with ⟨restL, _⟩
    dsimp only [b73Tr]
    cases outMode with
    | none => cases restL <;> simp [histOnlyAction]
    | some _ => split_ifs <;> simp [histOnlyAction]
  | decodePop _ _ bits =>
    dsimp only [b73Tr]
    cases decodeHist? (k := k) (State := State) bits.val with
    | none => simp [moveOnlyAction]
    | some _ =>
      dsimp only
      split_ifs <;> simp [moveOnlyAction]
  | rev _ _ =>
    dsimp only [b73Tr]
    split_ifs <;> simp [histOnlyAction]
  | revWrite _ _ =>
    dsimp only [b73Tr]
    split_ifs <;> simp [writeOnlyAction]

/-! ### Local transition invertibility -/

section LocalReversibility

variable {k : ℕ} {State : Type} [Fintype State]

private noncomputable def b73TargetMoves (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    Option (B73State k State) → SignType × (Fin (k + 1) → SignType) :=
  let Mbd := normalizeBoundaryTM M emptyAns
  let W := histWidth k State
  fun st => match st with
  | none | some .boot | some .bootMove | some (.fwdMove _ _) | some (.afterSwap _ _ _ _)
  | some (.decodePop _ _ _) | some (.rev _ _) | some (.finishHalt _) => (0, fun _ => 0)
  | some (.fwd _ _) => (0, Fin.lastCases 1 fun _ => 0)
  | some (.swapCell _ q rest mode) =>
    match mode with
    | none => (0, Fin.lastCases (-1) fun _ => 0)
    | some b =>
      if rest.val.length + 1 < W then (0, Fin.lastCases 1 fun _ => 0)
      else
        open scoped Classical in
        match decodeHist? (b :: rest.val) with
        | some r =>
          if liveBdNext M emptyAns r = q then
            let act := Mbd.tr r.state.val r.inp r.work
            (act.inputTape, Fin.lastCases 0 fun i => (act.workTapes i).2)
          else (0, fun _ => 0)
        | none => (0, fun _ => 0)
  | some (.revWrite r _) =>
    let act := Mbd.tr r.state.val r.inp r.work
    (-act.inputTape, Fin.lastCases 0 fun i => -(act.workTapes i).2)
  | some (.finishErase _) => (0, Fin.lastCases (-1) fun _ => 0)

open scoped Classical in
private noncomputable def b73TargetPre (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    Option (B73State k State) → Option Bool → Option Bool → (Fin (k + 1) → Option Bool) →
      B73State k State × (Fin (k + 1) → Option Bool) :=
  let W := histWidth k State
  let hW : 1 ≤ W := histWidth_pos k State
  fun st out inp postW =>
    let pM : Fin k → Option Bool := fun i => postW i.castSucc
    let pH : Option Bool := postW (Fin.last k)
    match st with
    | none => (.finishHalt (out.getD false), postW)
    | some .boot => (.boot, postW)
    | some .bootMove => (.boot, Fin.lastCases (cycleOptBoolInv pH) pM)
    | some (.fwd q v) =>
      if h : q = BdState.init then (.bootMove, postW)
      else (.afterSwap v ⟨q, h⟩ ⟨[], hW⟩ none, postW)
    | some (.fwdMove r v) =>
      if inp = r.inp ∧ ∀ i, pM i = postWork M emptyAns r i then
        (.fwd r.state.val v, Fin.lastCases pH r.work)
      else (.revWrite r v, postW)
    | some (.swapCell v q rest mode) =>
      match mode with
      | none =>
        match h : rest.val with
        | [] => (.rev q.val v, postW)
        | b :: tl =>
          (.afterSwap v q ⟨tl, Nat.lt_of_succ_lt (by simpa [h] using rest.property)⟩ (some b),
            postW)
      | some b =>
        if h : rest.val.length + 1 < W then
          (.afterSwap v q ⟨b :: rest.val, by simp only [List.length_cons]; exact h⟩ none, postW)
        else
          let full : FullBits W :=
            ⟨b :: rest.val, Nat.le_antisymm (Nat.succ_le_of_lt rest.property) (Nat.not_lt.mp h)⟩
          match decodeHist? (b :: rest.val) with
          | some r =>
            if liveBdNext M emptyAns r = q then (.fwdMove r v, postW)
            else (.decodePop v q full, postW)
          | none => (.decodePop v q full, postW)
    | some (.afterSwap v q rest outMode) =>
      (.swapCell v q rest pH, Fin.lastCases outMode pM)
    | some (.decodePop v q bits) =>
      (.afterSwap v q (fullBitsTail hW bits) (some (fullBitsHead hW bits)), postW)
    | some (.rev q v) =>
      if h : ∃ ans, q = BdState.emitHalt ans then
        (.fwd q (xor v (emitHaltVal q h)), postW)
      else
        let r : HistRecord k State := ⟨⟨q, fun ans heq => h ⟨ans, heq⟩⟩, inp, pM⟩
        (.revWrite r v, Fin.lastCases pH (postWork M emptyAns r))
    | some (.revWrite r v) =>
      (.decodePop v (liveBdNext M emptyAns r) ⟨encodeHist r, length_encodeHist r⟩, postW)
    | some (.finishErase v) => (.rev BdState.init v, postW)
    | some (.finishHalt v) => (.finishErase v, Fin.lastCases (cycleOptBool pH) pM)

private theorem b73TM_moves_eq (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : B73State k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    let a := (b73TM M emptyAns).tr q inp w
    (a.inputTape, fun i => (a.workTapes i).2) = b73TargetMoves M emptyAns a.state := by
  classical
  simp only [b73TM_tr]
  cases q with
  | boot | bootMove | fwdMove _ _ | swapCell _ _ _ _ | finishErase _ | finishHalt _ =>
    simp [b73Tr, histOnlyAction, moveOnlyAction, b73TargetMoves]
  | fwd _ _ | rev _ _ | revWrite _ _ =>
    dsimp only [b73Tr]
    split_ifs <;> simp [histOnlyAction, moveOnlyAction, writeOnlyAction, b73TargetMoves]
  | afterSwap _ _ rest outMode =>
    rcases rest with ⟨restL, hrest⟩
    dsimp only [b73Tr]
    cases outMode with
    | none =>
      cases restL with
      | nil => simp [histOnlyAction, b73TargetMoves]
      | cons _ tl =>
        have hlt : tl.length + 1 < histWidth k State := by simpa only [List.length_cons] using hrest
        simp [histOnlyAction, b73TargetMoves, hlt]
    | some _ => split_ifs <;> simp [histOnlyAction, b73TargetMoves]
  | decodePop _ _ bits =>
    dsimp only [b73Tr]
    rcases hdec : decodeHist? bits.val with _ | r
    · simp [hdec, moveOnlyAction, b73TargetMoves]
    · dsimp only
      split_ifs with hq <;> simp [moveOnlyAction, b73TargetMoves, hdec, hq]

private theorem b73TM_pre_eq (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : B73State k State) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    let a := (b73TM M emptyAns).tr q inp w
    b73TargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (q, w) := by
  classical
  simp only [b73TM_tr]
  cases q with
  | boot | bootMove | fwdMove _ _ | swapCell _ _ _ _ | finishErase _ | finishHalt _ =>
    simp [b73Tr, histOnlyAction, moveOnlyAction, b73TargetPre]
  | fwd q v =>
    dsimp only [b73Tr]
    split_ifs with hemit
    · obtain ⟨ans, rfl⟩ := hemit
      have hex : ∃ a, (BdState.emitHalt ans : BdState State) = BdState.emitHalt a := ⟨ans, rfl⟩
      simp only [moveOnlyAction, b73TargetPre, hex, ↓reduceDIte, emitHaltVal_emitHalt,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false, liftWorkAction_getD_noop]
    · simp [writeOnlyAction, b73TargetPre, postWork]
  | afterSwap v q rest outMode =>
    rcases rest with ⟨restL, hrest⟩
    dsimp only [b73Tr]
    cases outMode with
    | none =>
      cases restL with
      | nil => simp [histOnlyAction, b73TargetPre, q.property]
      | cons b tl =>
        have hlt : tl.length + 1 < histWidth k State := by simpa only [List.length_cons] using hrest
        simp [histOnlyAction, b73TargetPre, hlt]
    | some b =>
      split_ifs <;> simp [histOnlyAction, b73TargetPre, fullBitsTail, fullBitsHead]
  | decodePop v q bits =>
    dsimp only [b73Tr]
    rcases hdec : decodeHist? bits.val with _ | r
    · simp [hdec, moveOnlyAction, b73TargetPre]
    · dsimp only
      split_ifs with hq
      · subst hq
        simp [moveOnlyAction, b73TargetPre, Subtype.ext_iff, decodeHist?_eq_some_iff.mp hdec]
      · simp [moveOnlyAction, b73TargetPre, hdec, hq]
  | rev q v =>
    dsimp only [b73Tr]
    split_ifs with hq
    · subst hq
      simp [histOnlyAction, b73TargetPre]
    · simp [histOnlyAction, b73TargetPre]
  | revWrite r v =>
    dsimp only [b73Tr]
    split_ifs with hm
    · obtain ⟨hinp, hpw⟩ := hm
      have hne : ¬ ∃ ans, r.state.val = BdState.emitHalt ans :=
        fun ⟨ans, h⟩ => r.state.property ans h
      rcases r with ⟨⟨rq, hlive⟩, rinp, rwM⟩
      subst hinp
      simp only [writeOnlyAction, b73TargetPre, hne, ↓reduceDIte, liftWorkAction_castSucc,
        Option.getD_some, Prod.mk.injEq, true_and]
      funext i
      induction i using Fin.lastCases <;> simp [hpw]
    · simp [writeOnlyAction, b73TargetPre, hm]

/-- `b73TM` satisfies global local transition invertibility (needs only `NoInputClamp` along runs
to yield `IsReversible`). -/
theorem b73TM_isReversible_of_noClamp (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (hclamp : ∀ (input : List Bool) (t : ℕ),
      (b73TM M emptyAns).NoInputClamp
        ((b73TM M emptyAns).runFrom ((b73TM M emptyAns).initCfg input) t)) :
    (b73TM M emptyAns).IsReversible :=
  IsReversible.of_local_witness hclamp
    (fun q₁ q₂ inp₁ inp₂ w₁ w₂ hst => by
      have h₁ := (b73TM_tr_state_props M emptyAns q₁ inp₁ w₁).2
      have h₂ := (b73TM_tr_state_props M emptyAns q₂ inp₂ w₂).2
      rw [Bool.eq_iff_iff, h₁.2, h₂.2, ← h₁.1, ← h₂.1, hst])
    (b73TargetMoves M emptyAns) (b73TM_moves_eq M emptyAns)
    (b73TargetPre M emptyAns) (b73TM_pre_eq M emptyAns)

end LocalReversibility

end Turing.MultiTapeTM.Bennett73Internal
