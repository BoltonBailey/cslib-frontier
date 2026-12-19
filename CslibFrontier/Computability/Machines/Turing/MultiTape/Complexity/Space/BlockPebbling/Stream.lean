/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverCorrect
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.LinearSpace
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebbling.BitProbe
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Virtual-input streaming `QueryMachine` driver

Constructs `streamDriver E k' P`, a streaming `QueryMachine` that first measures `w.length` on the
read-only input tape and then streams each output bit of a deterministic source `MultiTapeTM` by
invoking `BlockComputation.Driver.machine E k' P` over the virtual input `virtWord w mode j`
synthesized on the fly via `virtBit`.

## Main definitions

* `Turing.MultiTapeTM.BlockPebbling.StreamDriverState`: state space of `streamDriver`.
* `Turing.MultiTapeTM.BlockPebbling.encStreamDriver`: binary state encoding for `streamDriver`.
* `Turing.MultiTapeTM.BlockPebbling.streamDriver`: complete two-phase streaming `QueryMachine`.

## Main results

* `Turing.MultiTapeTM.BlockPebbling.streamDriver_linearSpace`: native linear-space certificates for
  all five components of `streamDriver`.
* `Turing.MultiTapeTM.BlockPebbling.streamDriver_run_spec`: halting, exact output-streaming, and
  all-clock encoded-state length specification of `streamDriver`.
-/

public section

namespace Turing.MultiTapeTM.BlockPebbling

open ComputableInSpaceWithOutput
open MultiTapePTM.BlockComputation

/-! ### 1. Virtual-input bit synthesis and virtual callee -/

private def virtBit (N : ℕ) (mode : Bool) (j : ℕ) (pos : ℕ) (physBit : Option Bool) :
    Option Bool :=
  if pos < 2 * N then
    if pos % 2 = 0 then some true else physBit
  else if pos = 2 * N then
    some false
  else if pos = 2 * N + 1 then
    some mode
  else
    let idx := pos - (2 * N + 2)
    if idx < j.size then some ((encNat j).getD idx false) else none

private theorem virtBit_eq_getElem? (w : List Bool) (mode : Bool) (j pos : ℕ) :
    virtBit w.length mode j pos (w[pos / 2]?) = (virtWord w mode j)[pos]? := by
  unfold virtBit virtWord
  by_cases hlt : pos < 2 * w.length
  · rw [ite_eq_left hlt]
    have hdiv : pos / 2 < w.length := by omega
    by_cases hmod : pos % 2 = 0
    · rw [ite_eq_left hmod, show pos = 2 * (pos / 2) by omega,
        (getElem?_delimit_append w (mode :: encNat j) hdiv).1]
    · rw [ite_eq_right hmod, List.getElem?_eq_getElem hdiv]
      conv_rhs => rw [show pos = 2 * (pos / 2) + 1 by omega]
      exact ((getElem?_delimit_append w (mode :: encNat j) hdiv).2).symm
  · rw [ite_eq_right hlt]
    by_cases heq0 : pos = 2 * w.length
    · subst heq0
      rw [ite_eq_left rfl, getElem?_delimit_append_length]
    · rw [ite_eq_right heq0]
      by_cases heq1 : pos = 2 * w.length + 1
      · subst heq1
        rw [ite_eq_left rfl, show 2 * w.length + 1 = 2 * w.length + 1 + 0 by omega,
          getElem?_delimit_append_boundary]
        rfl
      · rw [ite_eq_right heq1]
        set idx := pos - (2 * w.length + 2)
        rw [show pos = 2 * w.length + 1 + (idx + 1) by omega, getElem?_delimit_append_boundary]
        change (if idx < j.size then some ((encNat j).getD idx false) else none) = (encNat j)[idx]?
        rw [← length_encNat_eq_size j]
        by_cases hidx : idx < (encNat j).length
        · rw [ite_eq_left hidx, List.getD_eq_getElem _ _ hidx, List.getElem?_eq_getElem hidx]
        · rw [ite_eq_right hidx, List.getElem?_eq_none (by omega)]

private abbrev VirtArgs := ℕ × Bool × ℕ

private noncomputable abbrev encVirtArgs : VirtArgs ↪ List Bool :=
  encProd encNat (encProd encBool encNat)

private abbrev VirtCalleeState (E : ScheduleSearch.Evaluator) :=
  VirtArgs × Driver.State E

private noncomputable abbrev encVirtCallee (E : ScheduleSearch.Evaluator) :
    VirtCalleeState E ↪ List Bool :=
  encProd encVirtArgs (Driver.encState E)

private noncomputable def virtCallee (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : QueryMachine (VirtCalleeState E) where
  init := ((0, false, 0), (Driver.machine E k' P).init)
  query := fun (_, inner) => (Driver.machine E k' P).query inner / 2
  next := fun (((N, mode, j), inner), physBit) =>
    let pos := (Driver.machine E k' P).query inner
    ((N, mode, j), (Driver.machine E k' P).next (inner, virtBit N mode j pos physBit))
  emit _ := []
  halted := fun (_, inner) => (Driver.machine E k' P).halted inner
  finish := fun (_, inner) => (Driver.machine E k' P).finish inner

private theorem virtCallee_runFrom (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) (w : List Bool) (mode : Bool) (j : ℕ)
    (s : Driver.State E) (t : ℕ) :
    (virtCallee E k' P).runFrom w ((w.length, mode, j), s) t =
      ((w.length, mode, j), (Driver.machine E k' P).runFrom (virtWord w mode j) s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.runFrom_succ]
    unfold QueryMachine.step QueryMachine.read
    dsimp only [virtCallee]
    by_cases hh : (Driver.machine E k' P).halted
        ((Driver.machine E k' P).runFrom (virtWord w mode j) s t) = true
    · simp only [hh, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hh, Bool.false_eq_true, ↓reduceIte, virtBit_eq_getElem?]

private theorem virtCallee_halted_runFrom (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) (w : List Bool) (mode : Bool) (j : ℕ)
    (s : Driver.State E) (t : ℕ) :
    (virtCallee E k' P).halted ((virtCallee E k' P).runFrom w ((w.length, mode, j), s) t) =
      (Driver.machine E k' P).halted
        ((Driver.machine E k' P).runFrom (virtWord w mode j) s t) := by
  rw [virtCallee_runFrom]
  rfl

private theorem virtCallee_linearSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    (virtCallee E k' P).LinearSpace (encVirtCallee E) where
  query := by
    have _ := (Driver.machine_linearSpace E k' P).query
    space [virtCallee]
  next := by
    have _ := (Driver.machine_linearSpace E k' P).query
    have _ := (Driver.machine_linearSpace E k' P).next
    have _ := natSize
    have _ : ComputableInSpaceWithOutput
        (fun (((_, _, j), _), _) => encNat j : VirtCalleeState E × Option Bool → List Bool)
        (QueryMachine.encStateRead (encVirtCallee E)) encBits
        (fun p => (QueryMachine.encStateRead (encVirtCallee E) p).length) :=
      budget_comp_linear
        (of_inO (ComputableInOWithOutput.of_eq (encIn := encNat) (encMid := encBits)
          (f := encNat) fun _ => rfl))
        (by space)
    dsimp only [virtCallee, virtBit]
    space
  emit := budget_const []
  halted := (budget_comp_linear (Driver.machine_linearSpace E k' P).halted
    (snd encVirtArgs (Driver.encState E))).of_enc_eq fun _ => rfl
  finish := (budget_comp_linear (Driver.machine_linearSpace E k' P).finish
    (snd encVirtArgs (Driver.encState E))).of_enc_eq fun _ => rfl

/-! ### 2. Bit-streaming caller, call loop, and complete driver -/

private abbrev StreamCaller := ℕ × ℕ × ℕ × Bool

private noncomputable abbrev encStreamCaller : StreamCaller ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encBool))

private def streamCaller : QueryMachine StreamCaller where
  init := (0, 0, 3, false)
  query _ := 0
  next := fun ((N, j, phase, bit), _) =>
    if phase = 2 then (N, j + 1, 0, false) else (N, j, phase, bit)
  emit := fun ((_, _, phase, bit), _) =>
    if phase = 2 then [bit] else []
  halted := fun (_, _, phase, _) => decide (phase = 3)
  finish _ := []

private noncomputable def streamRequest (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : StreamCaller → Option (VirtCalleeState E) :=
  fun (N, j, phase, _) =>
    if phase = 0 then some ((N, false, j), (Driver.machine E k' P).init)
    else if phase = 1 then some ((N, true, j), (Driver.machine E k' P).init)
    else none

private noncomputable def streamResume (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : StreamCaller → VirtCalleeState E → StreamCaller :=
  fun (N, j, phase, _) (_, inner) =>
    let b := ((Driver.machine E k' P).finish inner).headD false
    if phase = 0 then
      if b then (N, j, 1, false) else (N, j, 3, false)
    else
      (N, j, 2, b)

private noncomputable def streamLoop (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    QueryMachine (StreamCaller ⊕ (StreamCaller × VirtCalleeState E)) :=
  streamCaller.withCalls (virtCallee E k' P) (streamRequest E k' P) (streamResume E k' P)

private noncomputable abbrev encStreamLoop (E : ScheduleSearch.Evaluator) :
    (StreamCaller ⊕ (StreamCaller × VirtCalleeState E)) ↪ List Bool :=
  QueryMachine.encWithCalls encStreamCaller (encVirtCallee E)

private theorem streamLoop_linearSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    (streamLoop E k' P).LinearSpace (encStreamLoop E) := by
  have hv := virtCallee_linearSpace E k' P
  have hcaller : streamCaller.LinearSpace encStreamCaller :=
    { query := budget_const 0
      next := by space [streamCaller]
      emit := by
        have _ := of_finite (encIn := encBool) (encB := encBits) (fun b : Bool => [b])
        dsimp only [streamCaller]
        space
      halted := by space [streamCaller]
      finish := budget_const [] }
  refine hcaller.withCalls hv.query hv.next hv.halted (by space [streamRequest]) ?_
  have hfin := budget_comp_linear hv.finish (snd encStreamCaller (encVirtCallee E))
  have _ : ComputableInSpaceWithOutput
      (fun (_, (_, inner)) => ((Driver.machine E k' P).finish inner).headD false :
        StreamCaller × VirtCalleeState E → Bool)
      (encProd encStreamCaller (encVirtCallee E)) encBool
      (fun p => (encProd encStreamCaller (encVirtCallee E) p).length) :=
    budget_comp_linear (of_inO (.of_linear (ListEncoding.headD false))) hfin
  space [streamResume]

/-- State space of the two-phase streaming query-machine driver `streamDriver`. -/
def StreamDriverState (E : ScheduleSearch.Evaluator) : Type :=
  QueryMachine.InputLength.State ⊕ (StreamCaller ⊕ (StreamCaller × VirtCalleeState E))

/-- Binary encoding of `StreamDriverState E`. -/
noncomputable def encStreamDriver (E : ScheduleSearch.Evaluator) :
    StreamDriverState E ↪ List Bool :=
  encSum QueryMachine.InputLength.encState (encStreamLoop E)

private noncomputable def streamDriverAux (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    QueryMachine
      (QueryMachine.InputLength.State ⊕ (StreamCaller ⊕ (StreamCaller × VirtCalleeState E))) where
  init := .inl QueryMachine.InputLength.machine.init
  query := Sum.elim QueryMachine.InputLength.machine.query (streamLoop E k' P).query
  next := fun (st, sym) => st.elim
    (fun scan => if QueryMachine.InputLength.machine.halted scan then
        .inr (.inl (scan.index, 0, 0, false))
      else .inl (QueryMachine.InputLength.machine.next (scan, sym)))
    (fun active => .inr ((streamLoop E k' P).next (active, sym)))
  emit := fun (st, sym) =>
    st.elim (fun _ => []) (fun active => (streamLoop E k' P).emit (active, sym))
  halted := Sum.elim (fun _ => false) (streamLoop E k' P).halted
  finish _ := []

private theorem streamDriverAux_run_scan (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) (w : List Bool) :
    ∀ i ≤ w.length + 1,
      (streamDriverAux E k' P).runFrom w (streamDriverAux E k' P).init i =
        .inl (QueryMachine.InputLength.machine.run w i) := fun i hi => by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.run_succ]
    simp [QueryMachine.step, QueryMachine.read, streamDriverAux,
      QueryMachine.InputLength.live w (show i < w.length + 1 by omega)]

private theorem streamDriverAux_run_inr (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) (w : List Bool)
    (st : StreamCaller ⊕ (StreamCaller × VirtCalleeState E)) (t : ℕ) :
    (streamDriverAux E k' P).runFrom w (.inr st) t =
      .inr ((streamLoop E k' P).runFrom w st t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.runFrom_succ]
    unfold QueryMachine.step QueryMachine.read
    simp only [streamDriverAux, Sum.elim_inr]
    by_cases hh : (streamLoop E k' P).halted ((streamLoop E k' P).runFrom w st t) = true
    · simp only [hh, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hh, Bool.false_eq_true, ↓reduceIte]

/-- Complete streaming query-machine driver: scans `w.length` via `InputLength.machine`, then runs
`streamLoop` from `(w.length, 0, 0, false)`. -/
noncomputable def streamDriver (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : QueryMachine (StreamDriverState E) :=
  streamDriverAux E k' P

/-- Native linear-space certificates for all five components of `streamDriver E k' P`. -/
theorem streamDriver_linearSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    (streamDriver E k' P).LinearSpace (encStreamDriver E) := by
  have hloop := streamLoop_linearSpace E k' P
  refine
    { query := sumElim QueryMachine.InputLength.query_inSpace hloop.query
      next := ?_
      emit := sumElimFst (budget_const []) hloop.emit
      halted := sumElim (budget_const false) hloop.halted
      finish := budget_const [] }
  have _ := QueryMachine.InputLength.next_inSpace
  have _ := QueryMachine.InputLength.halted_inSpace
  have _ : ComputableInSpaceWithOutput QueryMachine.InputLength.State.index _ _ _ :=
    QueryMachine.InputLength.query_inSpace
  have _ := hloop.next
  dsimp only [streamDriver, streamDriverAux, encStreamDriver]
  refine sumElimFst
    (f := fun p : QueryMachine.InputLength.State × Option Bool =>
      if QueryMachine.InputLength.machine.halted p.1 then
        Sum.inr (Sum.inl (p.1.index, 0, 0, false))
      else Sum.inl (QueryMachine.InputLength.machine.next p))
    (g := fun p => Sum.inr ((streamLoop E k' P).next p)) (by space) (by space)

/-! ### 3. Execution segments (`RunSeg`) and operational specifications -/

private def emitRaw {σ : Type*} (Q : QueryMachine σ) (w : List Bool) (start : σ) (t : ℕ) :
    List Bool :=
  ((List.range t).map fun i => Q.emit (Q.runFrom w start i, Q.read w (Q.runFrom w start i))).flatten

private theorem emitRaw_add {σ : Type*} (Q : QueryMachine σ) (w : List Bool) (start : σ)
    (a b : ℕ) :
    emitRaw Q w start (a + b) =
      emitRaw Q w start a ++ emitRaw Q w (Q.runFrom w start a) b := by
  unfold emitRaw
  rw [List.range_add, List.map_append, List.flatten_append]
  congr 1
  rw [List.map_map]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, Q.runFrom_add w start a i]

private theorem emitRaw_eq_nil {σ : Type*} (Q : QueryMachine σ) (w : List Bool) (start : σ)
    (t : ℕ) (h : ∀ i < t, Q.emit (Q.runFrom w start i, Q.read w (Q.runFrom w start i)) = []) :
    emitRaw Q w start t = [] := by
  unfold emitRaw
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi), List.map_const',
    List.flatten_replicate_nil]

private def RunSeg {σ : Type*} (Q : QueryMachine σ) (enc : σ ↪ List Bool) (w : List Bool)
    (s₁ s₂ : σ) (em : List Bool) (B : ℕ) : Prop :=
  ∃ t, Q.runFrom w s₁ t = s₂ ∧ emitRaw Q w s₁ t = em ∧
    (∀ i < t, Q.halted (Q.runFrom w s₁ i) = false) ∧
    (∀ i ≤ t, (enc (Q.runFrom w s₁ i)).length ≤ B)

private theorem RunSeg.trans {σ : Type} {Q : QueryMachine σ} {enc : σ ↪ List Bool}
    {w : List Bool} {s₁ s₂ s₃ : σ} {em₁ em₂ : List Bool} {B : ℕ}
    (h₁ : RunSeg Q enc w s₁ s₂ em₁ B) (h₂ : RunSeg Q enc w s₂ s₃ em₂ B) :
    RunSeg Q enc w s₁ s₃ (em₁ ++ em₂) B := by
  obtain ⟨t₁, hr₁, he₁, hl₁, hs₁⟩ := h₁
  obtain ⟨t₂, hr₂, he₂, hl₂, hs₂⟩ := h₂
  refine ⟨t₁ + t₂, by rw [Q.runFrom_add, hr₁, hr₂], by rw [emitRaw_add, hr₁, he₁, he₂],
    fun i hi => ?_, QueryMachine.runFrom_add_encoding_le enc _ hs₁ (hr₁.symm ▸ hs₂)⟩
  by_cases h : i < t₁
  · exact hl₁ i h
  · rw [show i = t₁ + (i - t₁) by omega, Q.runFrom_add, hr₁]
    exact hl₂ (i - t₁) (by omega)

private theorem RunSeg.mono {σ : Type*} {Q : QueryMachine σ} {enc : σ ↪ List Bool}
    {w : List Bool} {s₁ s₂ : σ} {em : List Bool} {B₁ B₂ : ℕ}
    (h : RunSeg Q enc w s₁ s₂ em B₁) (hB : B₁ ≤ B₂) : RunSeg Q enc w s₁ s₂ em B₂ := by
  obtain ⟨t, hr, he, hl, hs⟩ := h
  exact ⟨t, hr, he, hl, fun i hi => (hs i hi).trans hB⟩

private theorem RunSeg.step {σ : Type*} {Q : QueryMachine σ} {enc : σ ↪ List Bool}
    {w : List Bool} {s₁ s₂ : σ} {B : ℕ}
    (hstep : Q.step w s₁ = s₂) (hlive : Q.halted s₁ = false)
    (h₁ : (enc s₁).length ≤ B) (h₂ : (enc s₂).length ≤ B) :
    RunSeg Q enc w s₁ s₂ (Q.emit (s₁, Q.read w s₁)) B := by
  refine ⟨1, hstep, by simp [emitRaw], fun i hi => (Nat.lt_one_iff.mp hi).symm ▸ hlive,
    fun i hi => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · exact h₁
  · rwa [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstep]

private theorem runSeg_withCalls_call {σ τ : Type} (M_c : QueryMachine σ) (N_c : QueryMachine τ)
    (req : σ → Option τ) (res : σ → τ → σ) (w : List Bool)
    (encM : σ ↪ List Bool) (encN : τ ↪ List Bool)
    {s : σ} {start : τ} {T B_c B_n : ℕ}
    (hs : M_c.halted s = false) (hreq : req s = some start)
    (hpre : ∀ i < T, N_c.halted (N_c.runFrom w start i) = false)
    (hhalt : N_c.halted (N_c.runFrom w start T) = true)
    (hB₀ : (encM s).length ≤ B_c)
    (hB₁ : (encM (res s (N_c.runFrom w start T))).length ≤ B_c)
    (hBn : ∀ t ≤ T, (encN (N_c.runFrom w start t)).length ≤ B_n) :
    RunSeg (M_c.withCalls N_c req res) (QueryMachine.encWithCalls encM encN) w
      (.inl s) (.inl (res s (N_c.runFrom w start T))) [] (2 * B_c + B_n + 2) := by
  have hsub (i : ℕ) (hi : i < T + 1) :
      (M_c.withCalls N_c req res).runFrom w (.inl s) (i + 1) =
        .inr (s, N_c.runFrom w start i) := by
    rw [show i + 1 = 1 + i by omega, QueryMachine.runFrom_add,
      show (M_c.withCalls N_c req res).runFrom w (.inl s) 1 = .inr (s, start) from
        QueryMachine.withCalls_step_call M_c N_c req res w s start hs hreq]
    exact QueryMachine.withCalls_runFrom_subroutine_prefix M_c N_c req res w s start i
      fun m hm => hpre m (by omega)
  refine ⟨T + 2,
    QueryMachine.withCalls_runFrom_call M_c N_c req res w s start T hs hreq hpre hhalt,
    emitRaw_eq_nil _ _ _ _ fun i hi => ?_, fun i hi => ?_,
    QueryMachine.withCalls_runFrom_call_encoding_le M_c N_c req res w encM encN
      hs hreq hpre hhalt hB₀ hB₁ hBn⟩
  · rcases i with _ | i
    · simp [QueryMachine.withCalls, hreq]
    · rw [hsub i (by omega)]
      rfl
  · rcases i with _ | i
    · exact hs
    · rw [hsub i (by omega)]
      rfl

private theorem encStreamCaller_length_le {N j ph S_u : ℕ} {bit : Bool}
    (hN : (encNat N).length ≤ S_u) (hj : (encNat j).length ≤ S_u) (hph : ph ≤ 3) (hS : 1 ≤ S_u) :
    (encStreamCaller (N, j, ph, bit)).length ≤ 14 * S_u := by
  have hph_sz : (encNat ph).length ≤ 2 := by interval_cases ph <;> decide
  enc_len [encStreamCaller]

private theorem encStreamCaller_streamResume_le {E : ScheduleSearch.Evaluator} {k' : ℕ}
    {P : OuterSearch.Parameters} {N j ph S_u : ℕ} {bit : Bool} {v : VirtCalleeState E}
    (hN : (encNat N).length ≤ S_u) (hj : (encNat j).length ≤ S_u) (hS : 1 ≤ S_u) :
    (encStreamCaller (streamResume E k' P (N, j, ph, bit) v)).length ≤ 14 * S_u := by
  dsimp only [streamResume]
  split_ifs <;> exact encStreamCaller_length_le hN hj (by decide) hS

private theorem encStreamLoop_inl_le {E : ScheduleSearch.Evaluator} {N j ph C_drv S_u : ℕ}
    {bit : Bool} (hN : (encNat N).length ≤ S_u) (hj : (encNat j).length ≤ S_u)
    (hph : ph ≤ 3) (hS : 1 ≤ S_u) :
    (encStreamLoop E (.inl (N, j, ph, bit))).length ≤ (32 * C_drv + 120) * S_u := by
  have hc := encStreamCaller_length_le hN hj hph hS (bit := bit)
  change (encStreamCaller (N, j, ph, bit)).length + 1 ≤ _
  nlinarith only [hc, hS, Nat.zero_le (C_drv * S_u)]

private theorem streamLoop_call_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (E : ScheduleSearch.Evaluator) (A : ℕ → ℕ → ℕ → ℕ) (P : OuterSearch.Parameters)
    (hE_p : E.Correct (bitProbeTM M) A)
    {w out : List Bool} {T C_drv S_u : ℕ}
    (hhalt_M : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (hout_M : (M.runFrom (Cfg.init M.q₀ w) T).output = out)
    (hlogH : Nat.log2 (32 * max w.length T + 32) + 1 ≤ S_u)
    (hDrv : ∀ N_virt T_probe,
      N_virt ≤ 32 * max w.length T + 32 →
      max (N_virt + 1) T_probe ≤ 32 * max w.length T + 32 →
      Driver.space (k + 1) A P N_virt T_probe ≤ C_drv * S_u)
    (mode : Bool) (j : ℕ) (hj : j ≤ out.length) (ph : ℕ) (hph : ph = 0 ∨ ph = 1)
    (hm_ph : mode = decide (ph = 1)) :
    let b := if mode then out.getD j false else decide (j < out.length)
    let nxt := if ph = 0 then (if b then (w.length, j, 1, false) else (w.length, j, 3, false))
      else (w.length, j, 2, b)
    RunSeg (streamLoop E (k + 1) P) (encStreamLoop E) w
      (.inl (w.length, j, ph, false)) (.inl nxt) [] ((32 * C_drv + 120) * S_u) := by
  let D := Driver.machine E (k + 1) P
  let VC := virtCallee E (k + 1) P
  let V := virtWord w mode j
  let clk := bitProbeClock w.length (encNat j).length T
  have hout_len : out.length ≤ T :=
    (hout_M ▸ M.length_output_runFrom_le (Cfg.init M.q₀ w) T).trans_eq (Nat.zero_add T)
  have hwT : w.length ≤ max w.length T := le_max_left _ _
  have hTw : T ≤ max w.length T := le_max_right _ _
  have hS1 : 1 ≤ S_u := le_trans (Nat.succ_pos _) hlogH
  have hNw_sz : (encNat w.length).length ≤ S_u := (length_encNat_le_log2 (by omega)).trans hlogH
  have hj_sz : (encNat j).length ≤ S_u := (length_encNat_le_log2 (by omega)).trans hlogH
  have hj_len : (encNat j).length ≤ max w.length T + 1 :=
    (length_encNat_le_self j).trans (by omega)
  obtain ⟨hhalt_probe, hout_probe⟩ := bitProbeTM_spec M hhalt_M mode j
  obtain ⟨T_c, hpre_D, hhalt_D, hout_D, hspace_D⟩ :=
    Driver.exists_first_decision P hE_p V clk hhalt_probe
  have hV_len : V.length = 2 * w.length + (encNat j).length + 2 := length_virtWord w mode j
  have hclk_le : clk ≤ 32 * max w.length T + 32 := by
    dsimp only [clk, bitProbeClock]
    omega
  have hdrv_le : Driver.space (k + 1) A P V.length clk ≤ C_drv * S_u :=
    hDrv V.length clk (by omega) (max_le (by omega) hclk_le)
  have hfin_ans : ((Driver.machine E (k + 1) P).finish
      ((Driver.machine E (k + 1) P).runFrom (virtWord w mode j) D.init T_c)).headD false =
        (if mode then out.getD j false else decide (j < out.length)) := by
    change (D.finish (D.run V T_c)).headD false = _
    rw [← D.output_eq_finish_of_emit_nil V (fun _ => rfl) T_c, hout_D, hout_probe, hout_M]
    cases (if mode then out.getD j false else decide (j < out.length)) <;> rfl
  have hseg := runSeg_withCalls_call (s := (w.length, j, ph, false))
    (start := ((w.length, mode, j), D.init)) (B_c := 14 * S_u) (B_n := (C_drv + 24) * S_u)
    streamCaller VC (streamRequest E (k + 1) P) (streamResume E (k + 1) P) w
    encStreamCaller (encVirtCallee E)
    (by rcases hph with rfl | rfl <;> rfl)
    (by rcases hph with rfl | rfl <;> simp [streamRequest, hm_ph, D])
    (fun i hi => (virtCallee_halted_runFrom E (k + 1) P w mode j D.init i).trans (hpre_D i hi))
    ((virtCallee_halted_runFrom E (k + 1) P w mode j D.init T_c).trans hhalt_D)
    (encStreamCaller_length_le hNw_sz hj_sz (by rcases hph with rfl | rfl <;> decide) hS1)
    (encStreamCaller_streamResume_le hNw_sz hj_sz hS1)
    (fun t ht => by
      rw [virtCallee_runFrom]
      have hd_t : (Driver.encState E
          ((Driver.machine E (k + 1) P).runFrom (virtWord w mode j) D.init t)).length ≤
            C_drv * S_u := (hspace_D t ht).trans hdrv_le
      have : 4 * (encNat w.length).length + 2 * (encNat j).length + 9 +
          (Driver.encState E
            ((Driver.machine E (k + 1) P).runFrom (virtWord w mode j) D.init t)).length ≤
              (C_drv + 24) * S_u := by
        nlinarith only [hNw_sz, hj_sz, hd_t, hS1]
      enc_len [encVirtCallee, encVirtArgs])
  have hres_eq : streamResume E (k + 1) P (w.length, j, ph, false)
      (VC.runFrom w ((w.length, mode, j), D.init) T_c) =
      (let b := if mode then out.getD j false else decide (j < out.length)
       if ph = 0 then (if b then (w.length, j, 1, false) else (w.length, j, 3, false))
       else (w.length, j, 2, b)) := by
    rw [virtCallee_runFrom]
    simp only [streamResume, hfin_ans]
  rw [hres_eq] at hseg
  exact hseg.mono (by nlinarith only [hS1, Nat.zero_le (C_drv * S_u)])

private theorem streamLoop_run_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (E : ScheduleSearch.Evaluator) (A : ℕ → ℕ → ℕ → ℕ) (P : OuterSearch.Parameters)
    (hE_p : E.Correct (bitProbeTM M) A)
    {w out : List Bool} {T C_drv S_u : ℕ}
    (hhalt_M : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (hout_M : (M.runFrom (Cfg.init M.q₀ w) T).output = out)
    (hlogH : Nat.log2 (32 * max w.length T + 32) + 1 ≤ S_u)
    (hDrv : ∀ N_virt T_probe,
      N_virt ≤ 32 * max w.length T + 32 →
      max (N_virt + 1) T_probe ≤ 32 * max w.length T + 32 →
      Driver.space (k + 1) A P N_virt T_probe ≤ C_drv * S_u) :
    ∀ m ≤ out.length,
      let j := out.length - m
      RunSeg (streamLoop E (k + 1) P) (encStreamLoop E) w
        (.inl (w.length, j, 0, false)) (.inl (w.length, out.length, 3, false))
        (out.drop j) ((32 * C_drv + 120) * S_u) := by
  have hout_len : out.length ≤ T :=
    (hout_M ▸ M.length_output_runFrom_le (Cfg.init M.q₀ w) T).trans_eq (Nat.zero_add T)
  have hS1 : 1 ≤ S_u := le_trans (Nat.succ_pos _) hlogH
  have hNw_sz : (encNat w.length).length ≤ S_u := by
    have := le_max_left w.length T
    exact (length_encNat_le_log2 (by omega)).trans hlogH
  intro m hm
  induction m with
  | zero =>
    dsimp only
    rw [Nat.sub_zero, List.drop_length]
    simpa only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] using
      streamLoop_call_spec M E A P hE_p hhalt_M hout_M hlogH hDrv
        false out.length le_rfl 0 (.inl rfl) rfl
  | succ m ih =>
    dsimp only
    set j := out.length - (m + 1)
    have hj_lt : j < out.length := by omega
    have hT_le : T ≤ max w.length T := le_max_right _ _
    have h0 := streamLoop_call_spec M E A P hE_p hhalt_M hout_M hlogH hDrv
      false j hj_lt.le 0 (.inl rfl) rfl
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true hj_lt] at h0
    have h1 := streamLoop_call_spec M E A P hE_p hhalt_M hout_M hlogH hDrv
      true j hj_lt.le 1 (.inr rfl) rfl
    simp only [↓reduceIte, show (1 : ℕ) = 0 ↔ False by decide] at h1
    have h2 : RunSeg (streamLoop E (k + 1) P) (encStreamLoop E) w
        (.inl (w.length, j, 2, out.getD j false)) (.inl (w.length, j + 1, 0, false))
        [out.getD j false] ((32 * C_drv + 120) * S_u) :=
      RunSeg.step
        (QueryMachine.withCalls_step_normal streamCaller (virtCallee E (k + 1) P)
          (streamRequest E (k + 1) P) (streamResume E (k + 1) P) w
          (w.length, j, 2, out.getD j false) rfl)
        rfl
        (encStreamLoop_inl_le hNw_sz
          ((length_encNat_le_log2 (by omega)).trans hlogH) (by decide) hS1)
        (encStreamLoop_inl_le hNw_sz
          ((length_encNat_le_log2 (by omega)).trans hlogH) (by decide) hS1)
    have hrest := ih (by omega)
    rw [show out.length - m = j + 1 by omega] at hrest
    have hall := ((h0.trans h1).trans h2).trans hrest
    rwa [List.nil_append, List.nil_append, List.singleton_append,
      List.getD_eq_getElem _ _ hj_lt, ← List.drop_eq_getElem_cons hj_lt] at hall

/-- Operational specification of `streamDriver E (k + 1) P`: scans `w.length` then streams `out`. -/
theorem streamDriver_run_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (E : ScheduleSearch.Evaluator) (A : ℕ → ℕ → ℕ → ℕ) (P : OuterSearch.Parameters)
    (hE_p : E.Correct (bitProbeTM M) A)
    {w out : List Bool} {T C_drv S_u : ℕ}
    (hhalt_M : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (hout_M : (M.runFrom (Cfg.init M.q₀ w) T).output = out)
    (hlogH : Nat.log2 (32 * max w.length T + 32) + 1 ≤ S_u)
    (hDrv : ∀ N_virt T_probe,
      N_virt ≤ 32 * max w.length T + 32 →
      max (N_virt + 1) T_probe ≤ 32 * max w.length T + 32 →
      Driver.space (k + 1) A P N_virt T_probe ≤ C_drv * S_u) :
    ∃ T_tot,
      (streamDriver E (k + 1) P).halted ((streamDriver E (k + 1) P).run w T_tot) = true ∧
      (∀ i < T_tot,
        (streamDriver E (k + 1) P).halted ((streamDriver E (k + 1) P).run w i) = false) ∧
      out = (streamDriver E (k + 1) P).output w T_tot ∧
      ∀ i ≤ T_tot,
        (encStreamDriver E ((streamDriver E (k + 1) P).run w i)).length ≤
          (64 * C_drv + 256) * S_u := by
  let SD := streamDriverAux E (k + 1) P
  let SL := streamLoop E (k + 1) P
  let encSD := encSum QueryMachine.InputLength.encState (encStreamLoop E)
  change ∃ T_tot,
    SD.halted (SD.run w T_tot) = true ∧
    (∀ i < T_tot, SD.halted (SD.run w i) = false) ∧
    out = SD.output w T_tot ∧
    ∀ i ≤ T_tot, (encSD (SD.run w i)).length ≤ (64 * C_drv + 256) * S_u
  have hS1 : 1 ≤ S_u := le_trans (Nat.succ_pos _) hlogH
  have hscan := streamDriverAux_run_scan E (k + 1) P w
  have hinr := streamDriverAux_run_inr E (k + 1) P w
  have hentry : SD.runFrom w SD.init (w.length + 2) = .inr (.inl (w.length, 0, 0, false)) := by
    rw [show w.length + 2 = (w.length + 1) + 1 by omega, QueryMachine.runFrom_succ,
      hscan (w.length + 1) le_rfl, QueryMachine.InputLength.run_at_end]
    rfl
  have hscan_seg : RunSeg SD encSD w SD.init (.inr (.inl (w.length, 0, 0, false))) []
      ((64 * C_drv + 256) * S_u) := by
    have hle : w.length ≤ max w.length T := le_max_left _ _
    have hNw_sz : (encNat w.length).length ≤ S_u := (length_encNat_le_log2 (by omega)).trans hlogH
    have hlog_w : Nat.log2 w.length + 1 ≤ S_u :=
      (Nat.succ_le_succ (Nat.log2_mono_le (by omega))).trans hlogH
    refine ⟨w.length + 2, hentry,
      emitRaw_eq_nil _ _ _ _ fun i hi =>
        congrArg (fun s => SD.emit (s, SD.read w s)) (hscan i (by omega)),
      fun i hi => congrArg SD.halted (hscan i (by omega)), fun i hi => ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [hentry]
      have h1 := encStreamLoop_inl_le (E := E) (C_drv := C_drv) (j := 0) (ph := 0) hNw_sz
        (show (encNat 0).length ≤ S_u from Nat.zero_le S_u) (by decide) hS1 (bit := false)
      change (encStreamLoop E (.inl (w.length, 0, 0, false))).length + 1 ≤ _
      nlinarith only [h1, hS1]
    · rw [hscan i (by omega)]
      have h1 := QueryMachine.InputLength.length_run_le w i
      change (QueryMachine.InputLength.encState (QueryMachine.InputLength.machine.run w i)).length +
        1 ≤ _
      nlinarith only [h1, hlog_w, hS1, Nat.zero_le (C_drv * S_u)]
  obtain ⟨U, hrunU, hemU, hliveU, hspU⟩ :=
    streamLoop_run_spec M E A P hE_p hhalt_M hout_M hlogH hDrv out.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hrunU hemU hliveU hspU
  have hloop_seg : RunSeg SD encSD w (.inr (.inl (w.length, 0, 0, false)))
      (.inr (.inl (w.length, out.length, 3, false))) out ((64 * C_drv + 256) * S_u) := by
    refine ⟨U, by rw [hinr, hrunU],
      (congrArg List.flatten (List.map_congr_left fun i _ =>
        congrArg (fun s => SD.emit (s, SD.read w s)) (hinr _ i))).trans hemU,
      fun i hi => (congrArg SD.halted (hinr _ i)).trans (hliveU i hi), fun i hi => ?_⟩
    rw [hinr]
    have hu := hspU i hi
    change (encStreamLoop E _).length + 1 ≤ _
    nlinarith only [hu, hS1]
  obtain ⟨T_tot, hrun, hem, hlive, hsp⟩ := hscan_seg.trans hloop_seg
  refine ⟨T_tot, (congrArg SD.halted hrun).trans rfl, hlive, ?_, hsp⟩
  rw [QueryMachine.output_eq_of_not_halted _ _ hlive]
  change out = emitRaw SD w SD.init T_tot ++ []
  rw [List.append_nil, hem, List.nil_append]

end Turing.MultiTapeTM.BlockPebbling
