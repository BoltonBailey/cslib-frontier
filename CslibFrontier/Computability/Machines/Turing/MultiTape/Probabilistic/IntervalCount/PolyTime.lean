/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Tape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Window
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Interval counts in polynomial time

The interval count on plain data (`Turing.MultiTapePTM.localIntervalCount`) is computable in
polynomial time, as long as its `2 ^ b` coin strings are polynomially many in the input. This is
the machine-simulation part of the polynomial-time construction of the block-counting networks
of #1833.

**Finite storage** (`Turing.MultiTapePTM.LocalCfg`) is encoded by `Turing.MultiTapePTM.encLocalCfg`:
the control and output track by their ranks, the input position in unary, the work tapes with all
their stored cells (`Turing.MultiTapeTM.encBiTape`), and the head positions in binary
(`Turing.MultiTapeTM.encIntBin`).

* **One coin step** (`Turing.MultiTapePTM.localCoinStep`) branches on the finite key of the
  control, the read symbols and the coin (`Turing.MultiTapeTM.ComputableInPolyTime.finite_cases`);
  every branch applies a fixed action. A step adds at most a constant to the encoded length.
* **A replay** (`Turing.MultiTapePTM.localRun`) is a fold of coin steps with additive growth.
* **The interval condition** compares the state, the output track, the head coordinates and the
  window cells after the replay, all from the encoded storage.
* **The interval count** counts the coin strings of `Cslib.BitString.enumList b` satisfying it.

## Main definitions

* `Turing.MultiTapePTM.encLocalCfg`: the encoding of finite storage.
* `Turing.MultiTapePTM.IntervalData`, `Turing.MultiTapePTM.encControlData`,
  `Turing.MultiTapePTM.encWindowCells`, `Turing.MultiTapePTM.encIntervalData`,
  `Turing.MultiTapePTM.IntervalData.count`: the arguments of an interval count, their encodings,
  and their count.

## Main results

* `Turing.MultiTapePTM.computableInPolyTime_localRun`: replays are polynomial-time.
* `Turing.MultiTapePTM.computableInPolyTime_localIntervalStepData`: deciding the interval
  condition on plain data is polynomial-time.
* `Turing.MultiTapePTM.computableInPolyTime_localIntervalCount`: interval counts are
  polynomial-time when the `2 ^ b` coin strings are polynomially many in the input.
-/

public section

namespace Turing.MultiTapePTM

open Cslib.Turing MultiTapeTM ComputableInPolyTime

variable {k : ℕ} {State : Type}

/-! ### Encoding finite storage -/

variable [Finite State]

noncomputable section

/-- **The encoding of finite storage**: the control and the output track by their ranks, the input
position in unary, the work tapes with all their stored cells, and the head positions in
binary. -/
enc_structure encLocalCfg : LocalCfg k State where
  state : (encFinite (Option State)),
  inputPos : encUnary,
  workTapes : (encPi (Index := Fin k) (encBiTape encBool)),
  workTapePos : (encPi (Index := Fin k) encIntBin),
  track : (encFinite OutputSummary)

end

/-! ### Rules for finite storage -/

/-- Reading the input at a computed position. -/
@[local fun_prop]
private theorem inputAt' {α : Type} {input : α ↪ List Bool} {word : α → List Bool} {pos : α → ℕ}
    (hword : ComputableInPolyTime word input encBits)
    (hpos : ComputableInPolyTime pos input encUnary) :
    ComputableInPolyTime (fun a => inputAt (word a) (pos a)) input (encFinEnum (Option Bool)) := by
  have hsome : ComputableInPolyTime (some (α := Bool)) encBool (encFinEnum (Option Bool)) :=
    of_finite _
  have hlist : ComputableInPolyTime (fun a => none :: (word a).map some) input
      (encList (encFinEnum (Option Bool))) :=
    (const none).cons' ((map hsome).comp (bitsToList.comp hword))
  simpa only [inputAt_eq_getD] using listGetDWithInput hlist hpos none

@[local fun_prop]
private theorem intBin_natCast_unary' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => (f a : ℤ)) input encIntBin :=
  intBin_natCast_unary.comp hf

/-! ### One coin step -/

variable (machine : MultiTapePTM k Bool State)

/-- The finite key of a coin step: the control, the read symbols and the coin. -/
private def stepKey (p : (List Bool × LocalCfg k State) × Bool) :
    Option State × Option Bool × (Fin k → Option Bool) × Bool :=
  (p.1.2.state, inputAt p.1.1 p.1.2.inputPos, fun h => (p.1.2.workTapes h).head, p.2)

/-- A fixed action applied to finite storage. -/
private def applyAction (a : Action k Bool State) (p : (List Bool × LocalCfg k State) × Bool) :
    LocalCfg k State where
  state := a.state
  inputPos := moveInputPosNat p.1.1.length p.1.2.inputPos a.inputTape
  workTapes h := (p.1.2.workTapes h).step (a.workTapes h)
  workTapePos h := p.1.2.workTapePos h + (a.workTapes h).2
  track := p.1.2.track.append a.output

/-- Applying a fixed action is polynomial-time. -/
private theorem computableInPolyTime_applyAction (a : Action k Bool State) :
    ComputableInPolyTime (applyAction (State := State) a)
      (encProd (encProd encBits encLocalCfg) encBool) encLocalCfg :=
  let h1 := fst (encProd encBits (encLocalCfg (k := k) (State := State))) encBool
  let hcfg := h1.snd'
  encLocalCfg_mk_polyTime (const a.state)
    ((MultiTapeTM.ComputableInPolyTime.moveInputPosNat a.inputTape).comp
      ((length_bits.comp h1.fst').prod (encLocalCfg_inputPos_polyTime hcfg)))
    (pi fun h => biTape_step (a.workTapes h)
      ((pi_apply _ h).comp (encLocalCfg_workTapes_polyTime hcfg)))
    (pi fun h => intBin_add'
      ((pi_apply _ h).comp (encLocalCfg_workTapePos_polyTime hcfg)) (const _))
    ((of_finite fun t : OutputSummary => t.append a.output).comp (encLocalCfg_track_polyTime hcfg))

/-- The key of a coin step is polynomial-time. -/
private theorem computableInPolyTime_stepKey :
    ComputableInPolyTime (stepKey (k := k) (State := State))
      (encProd (encProd encBits encLocalCfg) encBool) (encFinite _) := by
  have _ : ComputableInPolyTime
      (fun p : (List Bool × LocalCfg k State) × Bool => fun h => (p.1.2.workTapes h).head)
      (encProd (encProd encBits encLocalCfg) encBool) (encFinite (Fin k → Option Bool)) :=
    (of_finite id).comp (pi fun h => (biTape_head encBool).comp (by polytime))
  exact (of_finite id).comp (by polytime)

/-- **One coin step is polynomial-time.** -/
private theorem computableInPolyTime_localCoinStep :
    ComputableInPolyTime (fun p : (List Bool × LocalCfg k State) × Bool =>
      machine.localCoinStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encLocalCfg) encBool) encLocalCfg := by
  have h := finite_cases (tagEncoding := encFinite _) (computableInPolyTime_stepKey (k := k)
    (State := State))
    (branch := fun key => applyAction (machine.coinAction key.1 key.2.1 key.2.2.1 key.2.2.2))
    fun key => computableInPolyTime_applyAction _
  exact h

/-! ### Growth of a coin step -/

section Growth

private theorem length_encStackTape_eq (t : StackTape Bool) :
    (encStackTape encBool t).length =
      (t.toList.map fun a => 2 * (encSilentOption encBool a).length + 1).sum := by
  rw [encStackTape_apply, length_encList]

private theorem length_encStackTape_tail_le (t : StackTape Bool) :
    (encStackTape encBool t.tail).length ≤ (encStackTape encBool t).length := by
  rw [length_encStackTape_eq, length_encStackTape_eq, StackTape.tail_toList]
  cases t.toList with
  | nil => simp
  | cons a l => simp

private theorem length_encStackTape_cons_le (o : Option Bool) (t : StackTape Bool) :
    (encStackTape encBool (StackTape.cons o t)).length ≤ (encStackTape encBool t).length + 5 := by
  have ho := length_encOption_encBool_le o
  have hcons : (StackTape.cons o t).toList = o :: t.toList ∨
      (StackTape.cons o t).toList = t.toList := by
    rcases o with _ | a
    · rcases t with ⟨_ | ⟨hd, tl⟩, ht⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl (StackTape.cons_some_toList a t)
  rw [length_encStackTape_eq, length_encStackTape_eq]
  rcases hcons with h | h <;> rw [h]
  · simp only [List.map_cons, List.sum_cons]
    omega
  · omega

/-- A tape step adds at most `14` to the encoded tape. -/
private theorem length_encBiTape_step_le (t : BiTape Bool)
    (a : Option (Option Bool) × SignType) :
    (encBiTape encBool (t.step a)).length ≤ (encBiTape encBool t).length + 14 := by
  set w := a.1.elim t t.write with hw
  have hwl : w.left = t.left := by rcases a with ⟨_ | _, _⟩ <;> rfl
  have hwr : w.right = t.right := by rcases a with ⟨_ | _, _⟩ <;> rfl
  have hstep : t.step a = match a.2 with
      | .neg => w.moveLeft
      | .zero => w
      | .pos => w.moveRight := rfl
  have h1 := length_encOption_encBool_le w.head
  have h2 := length_encOption_encBool_le t.head
  have h3 := length_encOption_encBool_le w.left.head
  have h4 := length_encOption_encBool_le w.right.head
  have h5 := length_encStackTape_tail_le w.left
  have h6 := length_encStackTape_tail_le w.right
  have h7 := length_encStackTape_cons_le w.head w.right
  have h8 := length_encStackTape_cons_le w.head w.left
  rw [hwl] at h3 h5 h8
  rw [hwr] at h4 h6 h7
  rw [hstep]
  rcases a with ⟨_, _ | _ | _⟩ <;>
    enc_len [encBiTape_apply, BiTape.moveLeft, BiTape.moveRight, hwl, hwr]

/-- A step of `±1` adds at most two bits to a binary integer. -/
private theorem length_encIntBin_add_sign_le (z : ℤ) (d : SignType) :
    (encIntBin (z + d)).length ≤ (encIntBin z).length + 2 := by
  rw [length_encIntBin, length_encIntBin]
  have hd : ((d : ℤ)).natAbs ≤ 1 := by cases d <;> decide
  have habs : (z + d).natAbs ≤ z.natAbs + 1 := (Int.natAbs_add_le z d).trans (by omega)
  have := (Nat.size_le_size habs).trans (Nat.size_add_le z.natAbs 1)
  have h1 : (1 : ℕ).size = 1 := by decide
  omega

/-- The constant bounding the growth of a coin step. -/
private noncomputable def stepGrowth (k : ℕ) (State : Type) : ℕ :=
  2 * Nat.card (Option State) + 64 * k + 8

/-- **A coin step adds at most a constant to the encoded storage.** -/
private theorem length_encLocalCfg_localCoinStep_le (input : List Bool) (l : LocalCfg k State)
    (bit : Bool) :
    (encLocalCfg (machine.localCoinStep input l bit)).length ≤
      (encLocalCfg l).length + stepGrowth k State := by
  set a := machine.coinAction l.state (inputAt input l.inputPos) (fun h => (l.workTapes h).head)
    bit
  have hstate := length_encFinite_lt (machine.localCoinStep input l bit).state
  have htrack := length_encFinite_lt (machine.localCoinStep input l bit).track
  have hcard : Nat.card OutputSummary = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have hpos : (machine.localCoinStep input l bit).inputPos ≤ l.inputPos + 1 := by
    change moveInputPosNat input.length l.inputPos a.inputTape ≤ l.inputPos + 1
    have hd : ((a.inputTape : ℤ)) ≤ 1 := by cases a.inputTape <;> decide
    simp only [moveInputPosNat]
    omega
  have htapes := length_encPi_le_add (encBiTape encBool) l.workTapes
    (machine.localCoinStep input l bit).workTapes 14
    fun h => length_encBiTape_step_le (l.workTapes h) (a.workTapes h)
  have hcoords := length_encPi_le_add encIntBin l.workTapePos
    (machine.localCoinStep input l bit).workTapePos 2
    fun h => length_encIntBin_add_sign_le (l.workTapePos h) (a.workTapes h).2
  simp only [Fintype.card_fin] at htapes hcoords
  enc_len [encLocalCfg_apply, stepGrowth] at hstate htrack ⊢

end Growth

/-! ### Replays -/

/-- **Replays are polynomial-time**: replaying computed coins from computed finite storage, on a
computed input. -/
theorem computableInPolyTime_localRun {α : Type} {enc : α ↪ List Bool}
    {input coins : α → List Bool} {start : α → LocalCfg k State}
    (hinput : ComputableInPolyTime input enc encBits)
    (hcoins : ComputableInPolyTime coins enc encBits)
    (hstart : ComputableInPolyTime start enc encLocalCfg) :
    ComputableInPolyTime (fun a => machine.localRun (input a) (coins a) (start a)) enc
      encLocalCfg := by
  have _ := computableInPolyTime_localCoinStep machine
  exact foldlWithInput_of_bounded_growth (encA := encBool) (encL := encBits)
    (list := coins) (step := fun a => machine.localCoinStep (input a))
    hstart ⟨hcoins, by polytime, inferInstance, inferInstance⟩
    (growth := fun _ => stepGrowth k State)
    ⟨.const _, fun a l bit _ => length_encLocalCfg_localCoinStep_le machine (input a) l bit⟩

/-! ### Tapes of windows, reads and head coordinates -/

section Window

variable {α : Type} {input : α ↪ List Bool}

private theorem ofList_eq_foldl (l : List (Option Bool)) :
    StackTape.ofList l = l.reverse.foldl (fun t a => StackTape.cons a t) StackTape.nil := by
  rw [StackTape.ofList, List.foldl_reverse]

/-- Loading a computed list of cells onto a stack tape. -/
@[local fun_prop]
private theorem stackTape_ofList {cells : α → List (Option Bool)}
    (hcells : ComputableInPolyTime cells input (encList (encSilentOption encBool))) :
    ComputableInPolyTime (fun a => StackTape.ofList (cells a)) input (encStackTape encBool) := by
  have hstep : ComputableInPolyTime
      (fun p : (α × StackTape Bool) × Option Bool => StackTape.cons p.2 p.1.2)
      (encProd (encProd input (encStackTape encBool)) (encSilentOption encBool))
      (encStackTape encBool) :=
    stackTape_cons (snd _ _) (fst _ _).snd'
  have h := foldlWithInput_of_bounded_growth (encA := encSilentOption encBool)
    (encL := encList (encSilentOption encBool)) (list := fun a => (cells a).reverse)
    (init := fun _ => StackTape.nil) (step := fun _ t a => StackTape.cons a t)
    (const _) ⟨listReverseWithInput hcells, hstep, inferInstance, inferInstance⟩
    (growth := fun _ => 5) ⟨.const _, fun _ t a _ => length_encStackTape_cons_le a t⟩
  simpa only [ofList_eq_foldl] using h

private theorem drop_eq_map_range (cells : List (Option Bool)) (n : ℕ) :
    cells.drop n = (List.range (cells.length - n)).map fun i => cells.getD (n + i) none := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem]

/-- The tape holding computed cells with its head on a computed cell. -/
private theorem biTape_ofCells {cells : α → List (Option Bool)} {pos : α → ℕ}
    (hcells : ComputableInPolyTime cells input (encList (encSilentOption encBool)))
    (hpos : ComputableInPolyTime pos input encUnary) :
    ComputableInPolyTime (fun a => BiTape.ofCells (cells a) (pos a)) input (encBiTape encBool) := by
  simpa only [BiTape.ofCells, drop_eq_map_range] using
    biTape_mk (listGetDWithInput hcells hpos none)
      (stackTape_ofList (by polytime)) (stackTape_ofList (by polytime))

private theorem getD_none_eq_join (l : List (Option Bool)) (n : ℕ) :
    l.getD n none = l[n]?.join := by
  rw [List.getD_eq_getElem?_getD]
  cases l[n]? <;> rfl

/-- A read at an integer displacement, by the sign of the displacement. -/
private theorem read_eq (t : BiTape Bool) (z : ℤ) :
    t.read z = if z = 0 then t.head else if z < 0 then t.left.toList.getD ((-z).toNat - 1) none
      else t.right.toList.getD (z.toNat - 1) none := by
  rcases z with (_ | n) | n
  · rfl
  · have h1 : ¬ (Int.ofNat (n + 1) = 0) := by rw [Int.ofNat_eq_natCast]; omega
    have h2 : ¬ (Int.ofNat (n + 1) < 0) := by rw [Int.ofNat_eq_natCast]; omega
    rw [ite_eq_right h1, ite_eq_right h2, getD_none_eq_join]
    simp [BiTape.read, StackTape.read_eq_getElem?]
  · have h1 : ¬ (Int.negSucc n = 0) := by omega
    have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    rw [ite_eq_right h1, ite_eq_left h2, getD_none_eq_join]
    simp [BiTape.read, StackTape.read_eq_getElem?]

/-- **Reading a computed tape at a computed displacement.** -/
@[local fun_prop]
private theorem biTape_read {tape : α → BiTape Bool} {z : α → ℤ}
    (htape : ComputableInPolyTime tape input (encBiTape encBool))
    (hz : ComputableInPolyTime z input encIntBin) :
    ComputableInPolyTime (fun a => (tape a).read (z a)) input (encSilentOption encBool) := by
  simp only [read_eq]
  exact ite_decide (by polytime) ((biTape_head _).comp htape)
    (ite_decide (by polytime)
      (listGetD_binary none ((stackTape_toList _).comp ((biTape_left _).comp htape)) (by polytime))
      (listGetD_binary none
        ((stackTape_toList _).comp ((biTape_right _).comp htape)) (by polytime)))

/-- The coordinate of a head of computed storage. -/
private theorem localCfg_headCoord {l : α → LocalCfg k State}
    (hl : ComputableInPolyTime l input encLocalCfg) (head : Option (Fin k)) :
    ComputableInPolyTime (fun a => (l a).headCoord head) input encIntBin := by
  cases head with
  | none => polytime [LocalCfg.headCoord]
  | some h => exact (pi_apply _ h).comp (encLocalCfg_workTapePos_polyTime hl)

/-- The window cells of computed storage. -/
private theorem localCfg_windowCellsAt {b : α → ℕ} {j : α → ℤ} {l : α → LocalCfg k State}
    (hb : ComputableInPolyTime b input encUnary) (hj : ComputableInPolyTime j input encIntBin)
    (hl : ComputableInPolyTime l input encLocalCfg) (h : Fin k) :
    ComputableInPolyTime (fun a => (l a).windowCellsAt (b a) (j a) h) input
      (encList (encSilentOption encBool)) := by
  polytime [LocalCfg.windowCellsAt]

/-- The stored input position of a coordinate. -/
private theorem val_inputPosOfCoord (x : List Bool) (p : ℤ) :
    (inputPosOfCoord x p).val = if !decide (p + 1 < 0) && decide (p + 1 - (x.length + 2) < 0)
      then min (x.length + 1) (p + 1).toNat else 0 := by
  unfold inputPosOfCoord
  by_cases h : 0 ≤ p + 1 ∧ p + 1 < x.length + 2
  · rw [dite_eq_left h]
    have : (!decide (p + 1 < 0) && decide (p + 1 - (x.length + 2) < 0)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        decide_eq_true_eq]
      omega
    rw [ite_eq_left this]
    simp only
    omega
  · rw [dite_eq_right h]
    have : ¬ (!decide (p + 1 < 0) && decide (p + 1 - (x.length + 2) < 0)) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        decide_eq_true_eq]
      omega
    rw [ite_eq_right this]
    rfl

/-- The stored input position of a computed coordinate. -/
private theorem inputPosOfCoord' {word : α → List Bool} {p : α → ℤ}
    (hword : ComputableInPolyTime word input encBits)
    (hp : ComputableInPolyTime p input encIntBin) :
    ComputableInPolyTime (fun a => (inputPosOfCoord (word a) (p a)).val) input encUnary := by
  simp only [val_inputPosOfCoord]
  polytime

end Window

/-! ### The interval count -/

section Count

/-- **The arguments of an interval count** on plain data. -/
structure IntervalData (k : ℕ) (State : Type) where
  /-- The input. -/
  input : List Bool
  /-- The block length. -/
  b : ℕ
  /-- The block indices at the start of the interval. -/
  J : Option (Fin k) → ℤ
  /-- The movements of the blocks. -/
  δ : Option (Fin k) → SignType
  /-- The entering control record. -/
  cIn : ControlData k State
  /-- The entering window cells. -/
  wIn : Fin k → List (Option Bool)
  /-- The leaving control record. -/
  cOut : ControlData k State
  /-- The leaving window cells. -/
  wOut : Fin k → List (Option Bool)

noncomputable section

/-- The encoding of a control record on plain data: the state and the track by their ranks, and
the offsets in unary. -/
enc_structure encControlData : ControlData k State where
  state : (encFinite (Option State)),
  offsets : (encPi (Index := Option (Fin k)) encUnary),
  track : (encFinite OutputSummary)

/-- Encoding of the window cell lists across `k` work tapes (`Fin k → List (Option Bool)`). -/
abbrev encWindowCells : (Fin k → List (Option Bool)) ↪ List Bool :=
  encPi (encList (encSilentOption encBool))

/-- **The encoding of the arguments of an interval count**: the input, the block length in unary,
the block indices in binary, the movements by their ranks, and the records and window cells. -/
enc_structure encIntervalData : IntervalData k State where
  input : encBits,
  b : encUnary,
  J : (encPi (Index := Option (Fin k)) encIntBin),
  δ : (encFinite (Option (Fin k) → SignType)),
  cIn : (encControlData (k := k) (State := State)),
  wIn : (encWindowCells (k := k)),
  cOut : (encControlData (k := k) (State := State)),
  wOut : (encWindowCells (k := k))

end

/-- The interval count of its arguments. -/
@[expose] def IntervalData.count [DecidableEq State] (machine : MultiTapePTM k Bool State)
    (d : IntervalData k State) : ℕ :=
  machine.localIntervalCount d.b d.input d.J d.δ d.cIn d.wIn d.cOut d.wOut

variable {α : Type} {input : α ↪ List Bool}

/-- The finite storage of the embedded window of computed arguments. -/
private theorem localStartData' {d : α → IntervalData k State}
    (hd : ComputableInPolyTime d input encIntervalData) :
    ComputableInPolyTime (fun a => localStartData (d a).b (d a).input (d a).J (d a).cIn (d a).wIn)
      input encLocalCfg := by
  have hword := encIntervalData_input_polyTime hd
  have hb := encIntervalData_b_polyTime hd
  have hJ := encIntervalData_J_polyTime hd
  have hc := encIntervalData_cIn_polyTime hd
  have hw := encIntervalData_wIn_polyTime hd
  have hoff (head : Option (Fin k)) := (pi_apply _ head).comp (encControlData_offsets_polyTime hc)
  have hcoord (head : Option (Fin k)) : ComputableInPolyTime
      (fun a => ((d a).b : ℤ) * (d a).J head + ((d a).cIn.offsets head : ℤ)) input encIntBin :=
    intBin_add' (intBin_mul' (intBin_natCast_unary.comp hb) ((pi_apply _ head).comp hJ))
      (intBin_natCast_unary.comp (hoff head))
  exact encLocalCfg_mk_polyTime (encControlData_state_polyTime hc)
    (inputPosOfCoord' hword (hcoord none))
    (pi fun h => biTape_ofCells ((pi_apply _ h).comp hw) (unary_add' hb (hoff (some h))))
    (pi fun h => hcoord (some h)) (encControlData_track_polyTime hc)

/-- The interval condition after the replay, as a Boolean test of the arguments and the
storage. -/
private def stepTest (d : IntervalData k State) (l : LocalCfg k State) [DecidableEq State] :
    Bool :=
  decide (l.state = d.cOut.state) && decide (l.track = d.cOut.track) &&
    (none :: (List.finRange k).map some).all (fun head => decide (d.cOut.offsets head < d.b) &&
      decide (l.headCoord head = d.b * (d.J head + d.δ head) + d.cOut.offsets head)) &&
    (List.finRange k).all fun h => decide (l.windowCellsAt d.b (d.J (some h)) h = d.wOut h)

omit [Finite State] in
private theorem stepTest_eq [DecidableEq State] (machine : MultiTapePTM k Bool State)
    (d : IntervalData k State) (coins : List Bool) :
    decide (machine.LocalIntervalStepData d.b d.input d.J d.δ d.cIn d.wIn d.cOut d.wOut coins) =
      stepTest d (machine.localRun d.input coins
        (localStartData d.b d.input d.J d.cIn d.wIn)) := by
  have hall : ∀ P : Option (Fin k) → Prop, (∀ head, P head) ↔
      ∀ head ∈ none :: (List.finRange k).map some, P head := by
    intro P
    constructor
    · exact fun h head _ => h head
    · intro h head
      cases head with
      | none => exact h none (by simp)
      | some i => exact h (some i) (by simp)
  rw [Bool.eq_iff_iff]
  simp only [stepTest, LocalIntervalStepData, decide_eq_true_eq, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, true_implies, ← hall]
  tauto

/-- **The interval condition after the replay is polynomial-time.** -/
private theorem computableInPolyTime_stepTest [DecidableEq State] :
    ComputableInPolyTime (fun p : IntervalData k State × LocalCfg k State => stepTest p.1 p.2)
      (encProd encIntervalData encLocalCfg) encBool := by
  have hd := fst (encIntervalData (k := k) (State := State)) (encLocalCfg (k := k) (State := State))
  have hl := snd (encIntervalData (k := k) (State := State)) (encLocalCfg (k := k) (State := State))
  have hb := encIntervalData_b_polyTime hd
  have hJ := encIntervalData_J_polyTime hd
  have hδ := encIntervalData_δ_polyTime hd
  have hc := encIntervalData_cOut_polyTime hd
  have hw := encIntervalData_wOut_polyTime hd
  refine bool_and' (bool_and' (bool_and'
    (decide_eq' (encLocalCfg_state_polyTime hl) (encControlData_state_polyTime hc))
    (decide_eq' (encLocalCfg_track_polyTime hl) (encControlData_track_polyTime hc))) ?_) ?_
  · refine allConst _ fun head _ =>
      bool_and' (unary_lt' ((pi_apply _ head).comp (encControlData_offsets_polyTime hc)) hb)
        (decide_eq' (localCfg_headCoord hl head) ?_)
    have hδZ : ComputableInPolyTime
        (fun p : IntervalData k State × LocalCfg k State => ((p.1.δ head : SignType) : ℤ))
        (encProd encIntervalData encLocalCfg) encIntBin :=
      (of_finite fun δ : Option (Fin k) → SignType => ((δ head : SignType) : ℤ)).comp hδ
    exact intBin_add' (intBin_mul' (intBin_natCast_unary.comp hb)
      (intBin_add' ((pi_apply _ head).comp hJ) hδZ))
      (intBin_natCast_unary.comp ((pi_apply _ head).comp (encControlData_offsets_polyTime hc)))
  · exact allConst _ fun h _ => decide_eq'
      (localCfg_windowCellsAt hb ((pi_apply _ (some h)).comp hJ) hl h) ((pi_apply _ h).comp hw)

/-- **Deciding `LocalIntervalStepData` is polynomial-time** in the computed interval arguments and
coin string: it builds the embedded local storage, replays the coins, and checks the endpoint
conditions. -/
theorem computableInPolyTime_localIntervalStepData [DecidableEq State]
    (machine : MultiTapePTM k Bool State) {d : α → IntervalData k State} {coins : α → List Bool}
    (hd : ComputableInPolyTime d input encIntervalData)
    (hcoins : ComputableInPolyTime coins input encBits) :
    ComputableInPolyTime (fun a =>
      decide (machine.LocalIntervalStepData (d a).b (d a).input (d a).J (d a).δ
        (d a).cIn (d a).wIn (d a).cOut (d a).wOut (coins a))) input encBool := by
  have hrun := computableInPolyTime_localRun machine (encIntervalData_input_polyTime hd) hcoins
    (localStartData' hd)
  simp only [stepTest_eq]
  simpa only [Function.comp_def] using computableInPolyTime_stepTest.comp (hd.prod hrun)

/-- **Interval counts are polynomial-time** in their computed arguments, provided that the `2 ^ b`
coin strings, with their encodings, are polynomially many in the input: the count enumerates them
and replays each on the finite storage of the embedded window. -/
theorem computableInPolyTime_localIntervalCount [DecidableEq State]
    (machine : MultiTapePTM k Bool State) {d : α → IntervalData k State}
    (hd : ComputableInPolyTime d input encIntervalData) {size : ℕ → ℕ}
    (hsize : Cslib.PolynomiallyBounded size)
    (hbudget : ∀ a, 2 ^ (d a).b * (2 * (d a).b + 1) ≤ size (input a).length) :
    ComputableInPolyTime (fun a => (d a).count machine) input encUnary :=
  countPWithInput (bitsEnumList (encIntervalData_b_polyTime hd) hsize hbudget)
    (computableInPolyTime_localIntervalStepData machine (hd.comp (fst input encBits)) (snd _ _))

end Count

end Turing.MultiTapePTM
