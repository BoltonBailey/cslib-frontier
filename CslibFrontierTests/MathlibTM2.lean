/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Space.TM2
import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer
import Mathlib.Logic.Equiv.Bool

/-! # Regression checks for Mathlib TM2 polynomial-time, reverse, and polynomial-space bridges -/

set_option linter.privateModule false

namespace CslibFrontierTests.MathlibTM2

open Turing Turing.MultiTapeTM

private def prependMachine : FinTM2 :=
  { idComputer Bool with m := fun _ => .push () (fun _ => false) .halt }

private noncomputable def prependComputer :
    TM2ComputableInPolyTime id id (fun w : List Bool => false :: w) where
  tm := prependMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun _ := ⟨⟨1, rfl⟩, by simp⟩

-- An infinite input domain and order-sensitive output; this includes the empty word.
example : ComputableInPolyTime (fun w : List Bool => false :: w)
    (encList (encFinEnum Bool)) (encList (encFinEnum Bool)) := by
  exact prependComputer.computableInPolyTime_encList Function.injective_id Function.injective_id

example : TM2.stepTotal prependMachine.m (initList prependMachine [true, true]) =
    haltList prependMachine [false, true, true] := rfl

-- Padded clocks retain the result instead of losing it when the partial source step returns none.
example : (TM2.stepTotal prependMachine.m)^[9] (initList prependMachine [true, true]) =
    haltList prependMachine [false, true, true] := rfl

-- Nonidentity alphabet equivalences: internal false represents external true.
private noncomputable def flippedComputer :
    TM2ComputableInPolyTime id id (fun w : List Bool => true :: w) where
  tm := prependMachine
  inputAlphabet := Equiv.boolNot
  outputAlphabet := Equiv.boolNot
  time := 1
  outputsFun _ := ⟨⟨1, rfl⟩, by simp⟩

example : ComputableInPolyTime (fun w : List Bool => true :: w)
    (encList (encFinEnum Bool)) (encList (encFinEnum Bool)) := by
  exact flippedComputer.computableInPolyTime_encList Function.injective_id Function.injective_id

-- Register changes, peeking without popping, and a jump to a different label.
private def peekMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  m
    | false => .load (fun _ => true) (.peek () (fun v a => v && a.getD false)
        (.branch id (.goto (fun _ => true)) .halt))
    | true => .load not (.push () id .halt)

example : (TM2.stepTotal peekMachine.m)^[2] (initList peekMachine [true, false]) =
    haltList peekMachine [false, true, false] := rfl

example : TM2.stepTotal peekMachine.m (initList peekMachine [false, true]) =
    haltList peekMachine [false, true] := rfl

/-- Clear a four-letter input stack, then return one letter on a different singleton stack. -/
private abbrev constantMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ k := match k with
    | false => Fin 4
    | true => Fin 1
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop false (fun _ a => a.isSome)
    (.branch id (.goto (fun _ => ())) (.push true (fun _ => (0 : Fin 1)) .halt))

/-- Source states while consuming the input. -/
private def constantCfg (xs : List (Fin 4)) (v : Bool) : constantMachine.Cfg where
  l := some ()
  var := v
  stk k := match k with
    | false => xs
    | true => []

private lemma constant_nil (v : Bool) :
    constantMachine.step (constantCfg [] v) = some (haltList constantMachine [(0 : Fin 1)]) := by
  apply congrArg some
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1 with k : 1
  cases k <;> rfl

private lemma constant_cons (a : Fin 4) (xs : List (Fin 4)) (v : Bool) :
    constantMachine.step (constantCfg (a :: xs) v) = some (constantCfg xs true) := by
  apply congrArg some
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1 with k : 1
  cases k <;> rfl

private lemma constant_iterate (xs : List (Fin 4)) (v : Bool) :
    (fun s : Option constantMachine.Cfg => s.bind constantMachine.step)^[xs.length + 1]
      (some (constantCfg xs v)) = some (haltList constantMachine [(0 : Fin 1)]) := by
  induction xs generalizing v with
  | nil => exact constant_nil v
  | cons a xs ih =>
      change (fun s : Option constantMachine.Cfg => s.bind constantMachine.step)^[xs.length + 1 + 1]
        (some (constantCfg (a :: xs) v)) = _
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, constant_cons]
      exact ih true

/-- A polynomial source certificate whose input and output alphabet sizes differ. -/
private noncomputable def constantComputer :
    TM2ComputableInPolyTime id id (fun _ : List (Fin 4) => [(0 : Fin 1)]) where
  tm := constantMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun xs := by
    refine ⟨⟨xs.length + 1, ?_⟩, by simp⟩
    have hi : initList constantMachine xs = constantCfg xs false := by
      change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
      congr 1 with k : 1
      cases k <;> rfl
    simp only [Equiv.refl, id_eq, Option.map_some]
    change (fun s : Option constantMachine.Cfg => s.bind constantMachine.step)^[xs.length + 1]
      (some (initList constantMachine (xs.map (@id (Fin 4))))) =
        some (haltList constantMachine [(0 : Fin 1)])
    rw [List.map_id, hi]
    exact constant_iterate xs false


-- Independent input/output alphabets and a runtime that grows with the input length.
example : ComputableInPolyTime (fun _ : List (Fin 4) => [(0 : Fin 1)])
    (encList (encFinEnum (Fin 4))) (encList (encFinEnum (Fin 1))) := by
  exact constantComputer.computableInPolyTime_encList Function.injective_id Function.injective_id

-- Empty alphabets require no default symbol.
example : ComputableInPolyTime (id : List Empty → List Empty)
    (encList (encFinEnum Empty)) (encList (encFinEnum Empty)) := by
  let computer := idComputableInPolyTime (id : List Empty → List Empty)
  exact computer.computableInPolyTime_encList Function.injective_id Function.injective_id

/-- Push a natural number onto a work stack and pop it again, returning the input unchanged. -/
private abbrev scratchMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ k := match k with
    | false => Bool
    | true => ℕ
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .push true (fun _ => 7) (.pop true (fun v _ => v) .halt)

/-- A polynomial source certificate with an infinite work stack alphabet. -/
private noncomputable def scratchComputer :
    TM2ComputableInPolyTime id id (id : List Bool → List Bool) where
  tm := scratchMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun xs := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    apply congrArg some
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1 with k : 1
    cases k <;> rfl

example : Infinite (scratchComputer.tm.Γ true) := inferInstanceAs (Infinite ℕ)

-- An infinite work stack alphabet: the bridge restricts it to the symbols the machine pushes.
example : ComputableInPolyTime (id : List Bool → List Bool)
    (encList (encFinEnum Bool)) (encList (encFinEnum Bool)) :=
  scratchComputer.computableInPolyTime_encList Function.injective_id Function.injective_id

-- A structured infinite source type is retained, rather than replacing the function by a word map.
private def naturalWord : ℕ ↪ List Bool :=
  ⟨Computability.encodeNat, Computability.encodingNatBool.encode_injective⟩

example : ComputableInPolyTime (id : ℕ → ℕ)
    (naturalWord.trans (encList (encFinEnum Bool)))
    (naturalWord.trans (encList (encFinEnum Bool))) := by
  let computer := idComputableInPolyTime Computability.encodeNat
  exact computer.computableInPolyTime_encList
    Computability.encodingNatBool.encode_injective Computability.encodingNatBool.encode_injective

end CslibFrontierTests.MathlibTM2

namespace CslibFrontierTests.MathlibTM2Reverse

open Turing Turing.MultiTapeTM

private def stopAction : Action 0 Bool Unit := ⟨.pos, Fin.elim0, some true, none⟩

private def stop : MultiTapeTM 0 Bool Unit := .ofTr () (fun _ _ _ => stopAction)

private theorem stop_run (input : List Bool) :
    stop.runFrom (stop.initCfg input) 1 = stopAction.apply (stop.initCfg input) := by
  rw [runFrom_one, step_of_state (by rfl)]
  simp only [stop, tr_ofTr]

private theorem stop_computes (input : List Bool) : stop.Computes input [true] :=
  ⟨1, by rw [stop_run]; rfl, by rw [stop_run]; rfl⟩

private theorem stop_computable :
    ComputableInTimeAndSpace (fun _ : List Bool => true) encBits encBool
      (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, stop, fun input => ⟨stop_computes input, ?_, ?_⟩⟩
  · apply runsInTime_iff_halted.mpr
    rw [stop_run]
    rfl
  · exact MultiTapeNTM.runsInSpace_zero_tapes _ _ _

-- An actual finite-state zero-work-tape machine yields a certificate over its original encodings.
example : ∃ h : TM2ComputableInPolyTime encBits encBool (fun _ : List Bool => true),
    ∀ stack, Finite (h.tm.Γ stack) :=
  stop_computable.exists_tm2ComputableInPolyTime (.const 1)

-- Initialization, cleanup and arbitrarily long padding all count the stored input and answer.
example (input : List Bool) (i : ℕ) :
    ToTM2.totalStackLength ((TM2.stepTotal (ToTM2.machine stop.q₀ stop.tr).m)^[i]
      (initList (ToTM2.machine stop.q₀ stop.tr) input)) ≤ input.length + 1 := by
  simpa using ToTM2.reachable_stack_bound stop (stop_computes input)
    (MultiTapeNTM.runsInSpace_zero_tapes _ _ 0) i

private def workStep₁ : Action 1 Bool Bool :=
  ⟨.zero, fun _ => (some (some true), .zero), none, some true⟩

private def workStep₂ (w : Fin 1 → Option Bool) : Action 1 Bool Bool :=
  ⟨.zero, fun _ => (none, .pos), w 0, none⟩

private def workRoundtrip : MultiTapeTM 1 Bool Bool :=
  .ofTr false fun q _ w => match q with
    | false => workStep₁
    | true => workStep₂ w

private theorem workRoundtrip_run_one (input : List Bool) :
    workRoundtrip.runFrom (workRoundtrip.initCfg input) 1 =
      workStep₁.apply (workRoundtrip.initCfg input) := by
  rw [runFrom_one, step_of_state (by rfl)]
  simp only [workRoundtrip, tr_ofTr, q₀_ofTr]

private theorem workRoundtrip_run_two (input : List Bool) :
    workRoundtrip.runFrom (workRoundtrip.initCfg input) 2 =
      (workStep₂ (workStep₁.apply (workRoundtrip.initCfg input)).workTapeSymbols).apply
        (workStep₁.apply (workRoundtrip.initCfg input)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, runFrom_succ, workRoundtrip_run_one,
    step_of_state (q := true) (by rfl)]
  simp only [workRoundtrip, tr_ofTr]

private theorem workRoundtrip_halted (input : List Bool) :
    (workRoundtrip.runFrom (workRoundtrip.initCfg input) 2).Halted := by
  rw [workRoundtrip_run_two]
  rfl

private theorem workRoundtrip_computes (input : List Bool) :
    workRoundtrip.Computes input [true] := by
  refine ⟨2, workRoundtrip_halted input, ?_⟩
  rw [workRoundtrip_run_two]
  simp [workStep₁, workStep₂, Action.apply, Cfg.workTapeSymbols]

private theorem workRoundtrip_runsInSpace (input : List Bool) :
    workRoundtrip.RunsInSpace input 3 :=
  workRoundtrip.runsInSpace_of_halted (workRoundtrip_halted input)
    (MultiTapeNTM.RunPath.space_le_mul_time_add_one _)

private theorem workRoundtrip_computable :
    ComputableInTimeAndSpace (fun _ : List Bool => true) encBits encBool
      (fun _ => 2) (fun _ => 3) := by
  refine ⟨1, Bool, inferInstance, workRoundtrip, fun input =>
    ⟨workRoundtrip_computes input, ?_, workRoundtrip_runsInSpace input⟩⟩
  exact runsInTime_iff_halted.mpr (workRoundtrip_halted input)

-- A 1-work-tape machine that writes, reads back and moves on its work tape transfers to TM2.
example : ∃ h : TM2ComputableInPolyTime encBits encBool (fun _ : List Bool => true),
    ∀ stack, Finite (h.tm.Γ stack) :=
  workRoundtrip_computable.exists_tm2ComputableInPolyTime (.const 2)

example : ∃ h : TM2Computable encBits encBool (fun _ : List Bool => true),
    (∀ stack, Finite (h.tm.Γ stack)) ∧
      ∃ space : List Bool → ℕ, PolyBounded List.length space ∧ h.StacksBounded space :=
  workRoundtrip_computable.exists_tm2Computable_bool (.const 3)

example (input : List Bool) (i : ℕ) :
    ToTM2.totalStackLength ((TM2.stepTotal (ToTM2.machine workRoundtrip.q₀ workRoundtrip.tr).m)^[i]
      (initList (ToTM2.machine workRoundtrip.q₀ workRoundtrip.tr) input)) ≤ input.length + 4 := by
  simpa [Nat.add_assoc] using ToTM2.reachable_stack_bound workRoundtrip
    (workRoundtrip_computes input) (workRoundtrip_runsInSpace input) i

example {α β : Type} {f : α → List Bool} {g : β → List Bool} {φ : α → β}
    (h : TM2Computable f g φ) (space : α → ℕ) :
    h.StacksBounded space ↔
      ∀ a i k,
        (((TM2.stepTotal h.tm.m)^[i]
          (initList h.tm (List.map h.inputAlphabet.symm (f a)))).stk k).length ≤ space a :=
  Iff.rfl

-- Existing polynomial-space functions and PSPACE languages transfer through the equivalences.
example : ∃ h : TM2Computable encBits encBits List.reverse,
    (∀ stack, Finite (h.tm.Γ stack)) ∧
      ∃ space : List Bool → ℕ, PolyBounded List.length space ∧ h.StacksBounded space :=
  computableInPolySpace_iff_tm2.mp (.of_polyTime .bitsReverse)

example : ∃ (f : List Bool → Bool) (h : TM2Computable (encList (encFinEnum Bool)) encBool f),
    (∀ stack, Finite (h.tm.Γ stack)) ∧
      (∃ space : List Bool → ℕ,
        PolyBounded (fun xs => (encList (encFinEnum Bool) xs).length) space ∧
          h.StacksBounded space) ∧
      (∀ xs, xs ∈ {xs : List Bool | xs.isEmpty = true} ↔ f xs = true) :=
  Cslib.Complexity.mem_PSPACE_iff_tm2.mp
    ⟨_, .of_polyTime (.listIsEmpty' (encFinEnum Bool)), fun _ => Iff.rfl⟩

end CslibFrontierTests.MathlibTM2Reverse

namespace CslibFrontierTests.MathlibTM2Space

open Computability Turing Turing.MultiTapeTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private abbrev prependMachine : FinTM2 :=
  { idComputer Bool with m := fun _ => .push () (fun _ => false) .halt }

private instance : ∀ k, Finite (prependMachine.Γ k) := fun _ => inferInstanceAs (Finite Bool)

private noncomputable abbrev prependComputer :
    TM2Computable id id (fun w : List Bool => false :: w) where
  tm := prependMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  outputsFun _ := ⟨1, rfl⟩

private theorem prepend_bound (w : List Bool) (i : ℕ) (k : Unit) :
    (((TM2.stepTotal prependMachine.m)^[i] (initList prependMachine w)).stk k).length ≤
      w.length + 1 := by
  cases k
  cases i with
  | zero => change w.length ≤ w.length + 1; omega
  | succ i =>
    have hstep :
        (TM2.stepTotal prependMachine.m)^[i + 1] (initList prependMachine w) =
          (TM2.stepTotal prependMachine.m)^[i] (haltList prependMachine (false :: w)) :=
      Function.iterate_succ_apply (TM2.stepTotal prependMachine.m) i (initList prependMachine w)
    have hfixed := Function.iterate_fixed (show TM2.stepTotal prependMachine.m
      (haltList prependMachine (false :: w)) = haltList prependMachine (false :: w) from rfl) i
    exact (congrArg (fun cfg : prependMachine.Cfg => (cfg.stk ()).length)
      (hstep.trans hfixed)).le.trans (by change (false :: w).length ≤ w.length + 1; simp)

-- The endpoint starts from termination and a source-space bound, with no runtime argument; and
-- `TM2.run_polySpace` exercises an explicit exponential binary clock.
example : ComputableInPolySpace (fun w : List Bool => false :: w)
    (encList (encFinEnum Bool)) (encList (encFinEnum Bool)) ∧
    ComputableInPolySpace
      (fun w : List Bool => (TM2.stepTotal prependMachine.m)^[2 ^ (w.length + 1)]
        (initList prependMachine w)) (encList (encFinEnum Bool)) TM2.encCfg := by
  refine ⟨prependComputer.computableInPolySpace_encList Function.injective_id Function.injective_id
    (space := fun w => w.length + 1) (PolyBounded.self.add (.const 1)) ?_, ?_⟩
  · intro w i k
    exact (prepend_bound (List.map prependComputer.inputAlphabet.symm w) i k).trans
      (Nat.add_le_add_right (List.length_map prependComputer.inputAlphabet.symm).le 1)
  · have hlength := ComputableInPolyTime.length_list (encFinEnum Bool)
    have hexponent := ComputableInPolyTime.unary_add.comp
      (hlength.prod (ComputableInPolyTime.const 1))
    have hstart : ComputableInPolyTime (fun w => w) (encList (encFinEnum Bool))
        (encList (encFinite (prependMachine.Γ prependMachine.k₀))) :=
      (ComputableInPolyTime.map
        (.of_finite (encOut := encFinite (prependMachine.Γ prependMachine.k₀)) id)).of_enc_eq
        (fun _ => by simp only [List.map_id]; rfl)
    exact TM2.run_polySpace prependMachine hstart
      (ComputableInPolyTime.binary_two_pow.comp hexponent) hexponent.polyBounded
      (fun w i _ k => prepend_bound w i k)

private theorem identity_bound {Γ : Type} [Fintype Γ] (w : List Γ) (i : ℕ) (k : Unit) :
    (((TM2.stepTotal (idComputer Γ).m)^[i] (initList (idComputer Γ) w)).stk k).length ≤
      w.length := by
  cases k
  cases i with
  | zero => exact le_rfl
  | succ i =>
    have hstep :
        (TM2.stepTotal (idComputer Γ).m)^[i + 1] (initList (idComputer Γ) w) =
          (TM2.stepTotal (idComputer Γ).m)^[i] (haltList (idComputer Γ) w) :=
      Function.iterate_succ_apply (TM2.stepTotal (idComputer Γ).m) i (initList (idComputer Γ) w)
    have hfixed := Function.iterate_fixed (show TM2.stepTotal (idComputer Γ).m
      (haltList (idComputer Γ) w) = haltList (idComputer Γ) w from rfl) i
    exact (congrArg (fun cfg : (idComputer Γ).Cfg => (cfg.stk ()).length)
      (hstep.trans hfixed)).le

private noncomputable abbrev identityComputer (Γ : Type) [Fintype Γ] :
    TM2Computable id id (id : List Γ → List Γ) where
  tm := idComputer Γ
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  outputsFun _ := ⟨1, rfl⟩

-- Input and output alphabets are independent, even when only the output alphabet is empty.
private abbrev clearMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ k := match k with
    | false => Bool
    | true => Empty
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop false (fun _ a => a.isSome) (.branch id (.goto (fun _ => ())) .halt)

private def clearCfg (xs : List Bool) (v : Bool) : clearMachine.Cfg where
  l := some ()
  var := v
  stk k := match k with
    | false => xs
    | true => []

private theorem clear_step (xs : List Bool) (v : Bool) :
    clearMachine.step (clearCfg xs v) = some (match xs with
      | [] => haltList clearMachine []
      | _ :: xs => clearCfg xs true) := by
  cases xs <;> apply congrArg some <;>
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _ <;>
    congr 1 <;> funext k <;> cases k <;> rfl

private noncomputable abbrev clearComputer :
    TM2Computable id id (fun _ : List Bool => ([] : List Empty)) where
  tm := clearMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Empty
  outputsFun xs := by
    have hrun (xs : List Bool) (v : Bool) :
        (fun s : Option clearMachine.Cfg => s.bind clearMachine.step)^[xs.length + 1]
          (some (clearCfg xs v)) = some (haltList clearMachine []) := by
      induction xs generalizing v with
      | nil => exact clear_step [] v
      | cons a xs ih =>
        rw [List.length_cons, Function.iterate_succ_apply]
        simp only [Option.bind_some, clear_step]
        exact ih true
    refine ⟨xs.length + 1, ?_⟩
    have hinit : initList clearMachine xs = clearCfg xs false := by
      change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
      congr 1 with k : 1
      cases k <;> rfl
    change (fun s : Option clearMachine.Cfg => s.bind clearMachine.step)^[xs.length + 1]
      (some (initList clearMachine (List.map id xs))) = some (haltList clearMachine [])
    rw [List.map_id, hinit]
    exact hrun xs false

private theorem clear_bound (xs : List Bool) (i : ℕ) : ∀ k,
    (((TM2.stepTotal clearMachine.m)^[i] (initList clearMachine xs)).stk k).length ≤
      xs.length := by
  have hstep (cfg : clearMachine.Cfg) (h : ∀ k, (cfg.stk k).length ≤ xs.length) :
      ∀ k, ((TM2.stepTotal clearMachine.m cfg).stk k).length ≤ xs.length := by
    cases hl : cfg.l with
    | none =>
      have heq : TM2.stepTotal clearMachine.m cfg = cfg := by
        change cfg.l.elim cfg _ = cfg
        rw [hl]
        rfl
      exact fun k => (congrArg (fun c : clearMachine.Cfg => (c.stk k).length) heq).le.trans (h k)
    | some label =>
      have heq : TM2.stepTotal clearMachine.m cfg =
          TM2.stepAux (clearMachine.m label) cfg.var cfg.stk := by
        change cfg.l.elim cfg _ = _
        rw [hl]
        rfl
      rw [heq]
      exact TM2.stepAux_stack_bound (clearMachine.m label) cfg.var cfg.stk xs.length h
  induction i with
  | zero => intro k; cases k <;> simp [initList]
  | succ i ih =>
    have heq := Function.iterate_succ_apply' (TM2.stepTotal clearMachine.m) i
      (initList clearMachine xs)
    exact fun k =>
      (congrArg (fun c : clearMachine.Cfg => (c.stk k).length) heq).le.trans (hstep _ ih k)

-- A concrete Boolean decider crosses the final framed-word-to-Boolean encoding conversion.
private noncomputable abbrev boolComputer :
    TM2Computable encodeBool encodeBool (id : Bool → Bool) :=
  { tm := idComputer Bool
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    outputsFun _ := ⟨1, rfl⟩ }

-- A decider over all Boolean words, including empty and nonempty inputs. It saves the
-- emptiness answer on a separate stack, clears the input, then halts with that one-bit output.
private abbrev emptyMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  m
    | false => .peek false (fun _ a => a.isNone)
        (.push true id (.load (fun _ => false) (.goto (fun _ => true))))
    | true => .pop false (fun _ a => a.isSome) (.branch id (.goto (fun _ => true)) .halt)

private def emptyCfg (xs : List Bool) (answer v : Bool) : emptyMachine.Cfg where
  l := some true
  var := v
  stk k := if k then [answer] else xs

private theorem empty_init (xs : List Bool) :
    emptyMachine.step (initList emptyMachine xs) =
      some (emptyCfg xs xs.isEmpty false) := by
  cases xs <;> apply congrArg some <;>
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _ <;>
    congr 1 <;> funext k <;> cases k <;> rfl

private theorem empty_step (xs : List Bool) (answer v : Bool) :
    emptyMachine.step (emptyCfg xs answer v) = some (match xs with
      | [] => haltList emptyMachine [answer]
      | _ :: xs => emptyCfg xs answer true) := by
  cases xs <;> apply congrArg some <;>
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _ <;>
    congr 1 <;> funext k <;> cases k <;> rfl

private noncomputable abbrev emptyComputer :
    TM2Computable id encodeBool (List.isEmpty : List Bool → Bool) where
  tm := emptyMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  outputsFun xs := by
    have hrun (xs : List Bool) (answer v : Bool) :
        (fun s : Option emptyMachine.Cfg => s.bind emptyMachine.step)^[xs.length + 1]
          (some (emptyCfg xs answer v)) = some (haltList emptyMachine [answer]) := by
      induction xs generalizing v with
      | nil => exact empty_step [] answer v
      | cons a xs ih =>
        rw [List.length_cons, Function.iterate_succ_apply]
        simp only [Option.bind_some, empty_step]
        exact ih true
    refine ⟨xs.length + 2, ?_⟩
    change (fun s : Option emptyMachine.Cfg => s.bind emptyMachine.step)^[xs.length + 2]
      (some (initList emptyMachine (List.map id xs))) =
        some (haltList emptyMachine (List.map id (encodeBool xs.isEmpty)))
    rw [List.map_id, List.map_id, Function.iterate_succ_apply]
    simp only [Option.bind_some, empty_init]
    exact hrun xs xs.isEmpty false

private theorem empty_bound (xs : List Bool) (i : ℕ) (k : Bool) :
    (((TM2.stepTotal emptyMachine.m)^[i] (initList emptyMachine xs)).stk k).length ≤
      xs.length + 1 := by
  have hrun (i : ℕ) (xs : List Bool) (answer v : Bool) :
      (((TM2.stepTotal emptyMachine.m)^[i] (emptyCfg xs answer v)).stk k).length ≤
        xs.length + 1 := by
    induction i generalizing xs v with
    | zero => cases k <;> simp [emptyCfg]
    | succ i ih =>
      have hstep : TM2.stepTotal emptyMachine.m (emptyCfg xs answer v) =
          (match xs with
          | [] => haltList emptyMachine [answer]
          | _ :: xs => emptyCfg xs answer true) := by
        exact (TM2.stepTotal_of_step emptyMachine.m (emptyCfg xs answer v)).trans
          (congrArg (fun cfg : Option emptyMachine.Cfg => cfg.getD (emptyCfg xs answer v))
            (empty_step xs answer v))
      have heq := (Function.iterate_succ_apply (TM2.stepTotal emptyMachine.m) i
        (emptyCfg xs answer v)).trans (congrArg ((TM2.stepTotal emptyMachine.m)^[i]) hstep)
      have hlength := (congrArg (fun cfg : emptyMachine.Cfg => (cfg.stk k).length) heq).le
      cases xs with
      | nil =>
        have hfixed := Function.iterate_fixed (show TM2.stepTotal emptyMachine.m
          (haltList emptyMachine [answer]) = haltList emptyMachine [answer] from rfl) i
        exact hlength.trans
          ((congrArg (fun cfg : emptyMachine.Cfg => (cfg.stk k).length) hfixed).le.trans
            (by cases k <;> simp [haltList]))
      | cons a xs => exact hlength.trans ((ih xs true).trans (by simp))
  cases i with
  | zero => cases k <;> simp [initList]
  | succ i =>
    have hstep : TM2.stepTotal emptyMachine.m (initList emptyMachine xs) =
        emptyCfg xs xs.isEmpty false := by
      exact (TM2.stepTotal_of_step emptyMachine.m (initList emptyMachine xs)).trans
        (congrArg (fun cfg : Option emptyMachine.Cfg => cfg.getD (initList emptyMachine xs))
          (empty_init xs))
    have heq := (Function.iterate_succ_apply (TM2.stepTotal emptyMachine.m) i
      (initList emptyMachine xs)).trans (congrArg ((TM2.stepTotal emptyMachine.m)^[i]) hstep)
    exact (congrArg (fun cfg : emptyMachine.Cfg => (cfg.stk k).length) heq).le.trans
      (hrun i xs xs.isEmpty false)

-- Empty alphabets, independent input/output alphabets, and Boolean deciders in `PSPACE`.
example :
    ComputableInPolySpace (id : List Empty → List Empty)
      (encList (encFinEnum Empty)) (encList (encFinEnum Empty)) ∧
    ComputableInPolySpace (fun _ : List Bool => ([] : List Empty))
      (encList (encFinEnum Bool)) (encList (encFinEnum Empty)) ∧
    {b : Bool | b = true} ∈ Cslib.Complexity.PSPACE
      ((⟨encodeBool, encodingBoolBool.encode_injective⟩ : Bool ↪ List Bool).trans
        (encList (encFinEnum Bool))) ∧
    {xs : List Bool | xs = []} ∈ Cslib.Complexity.PSPACE (encList (encFinEnum Bool)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let h := identityComputer Empty
    let : ∀ k, Finite (h.tm.Γ k) := fun _ => inferInstanceAs (Finite Empty)
    exact h.computableInPolySpace_encList Function.injective_id Function.injective_id
      (space := List.length) .self
      (fun w i k => (identity_bound (Γ := Empty) (List.map h.inputAlphabet.symm w) i k).trans
        (List.length_map h.inputAlphabet.symm).le)
  · let : ∀ k, Finite (clearComputer.tm.Γ k) := fun k => by
      change Finite (clearMachine.Γ k)
      cases k <;> infer_instance
    exact clearComputer.computableInPolySpace_encList Function.injective_id Function.injective_id
      (space := List.length) .self
      (fun xs i k => by
        simpa only [Equiv.refl_symm, Equiv.coe_refl, id_eq, List.map_id] using clear_bound xs i k)
  · let : ∀ k, Finite (boolComputer.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)
    apply Cslib.Complexity.mem_PSPACE_of_tm2 boolComputer encodingBoolBool.encode_injective
      encodingBoolBool.encode_injective (space := fun _ => 1) (.const 1) ?_ (fun _ => Iff.rfl)
    intro b i k
    have hbound := identity_bound (Γ := Bool)
      (List.map boolComputer.inputAlphabet.symm (encodeBool b)) i k
    exact hbound.trans ((List.length_map boolComputer.inputAlphabet.symm).le.trans
      (show (encodeBool b).length ≤ 1 from le_rfl))
  · let : ∀ k, Finite (emptyComputer.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)
    apply Cslib.Complexity.mem_PSPACE_of_tm2 emptyComputer Function.injective_id
      encodingBoolBool.encode_injective (space := fun xs => xs.length + 1)
      (PolyBounded.self.add (.const 1)) ?_ (by simp)
    intro xs i k
    simpa only [Equiv.refl_symm, Equiv.coe_refl, id_eq, List.map_id] using empty_bound xs i k

end CslibFrontierTests.MathlibTM2Space
