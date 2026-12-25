/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.TM2.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.VariableBase
import CslibFrontier.Computability.Machines.Turing.TM2.FiniteAlphabet
import CslibFrontier.Foundations.Computability.StateTransition
import CslibFrontier.Tactic.PolyTime

/-!
# From Mathlib TM2 computations to CSLib polynomial time

Mathlib counts one fixed stack-machine statement per transition. The simulation certifies each
statement using CSLib's list and finite-table calculus, then iterates it for the source polynomial
clock. Encoded configurations have linear growth in source time. The resulting certificate is for
an actual tidy binary multi-tape Turing machine, with polynomial time and space.

Input and output words use `encList (encFinite _)`. Their alphabets may differ or be empty.
Typed encoders must be injective, as required by CSLib. Mathlib's `FinTM2` alone only guarantees
finiteness of the input alphabet. The machine-level simulation needs every stack alphabet finite;
the certificate-level bridge needs only a finite output alphabet, because
`Turing.TM2ComputableInPolyTime.exists_finite` restricts the other stack alphabets first.

## Main results

* `Turing.TM2ComputableInPolyTime.computableInPolyTime_encList`: transfer a typed Mathlib
  polynomial-time certificate to CSLib.
* `Turing.TM2.computableInTimeAndSpace_of_outputsInTime`: transfer a run within an arbitrary clock
  `T a`, not necessarily polynomial or computable, to CSLib time and space polynomial in
  `T a + |encIn a|`.
* `Turing.TM2.computableInTimeAndSpace_bool_of_outputsInTime`: the same for Boolean answers written
  as one output symbol.

Both general-clock bridges keep Mathlib's strict halting contract (`Turing.TM2OutputsInTime`): the
run must reach exactly `haltList tm out` within the clock, that is, a halted configuration whose
local state is the initial state, whose output stack is `out`, and whose other stacks are empty. A
machine that halts with the right output stack but another local state or nonempty auxiliary stacks
is not covered.

The polynomial-clock bridge counts the source steps with a computed polynomial. The general-clock
bridge instead repeats one step (`Turing.TM2.haltRound`) until the configuration halts, as
`Turing.TM2.isComputable_of_eval` does, and bounds the configurations by the clock.

This is the forward bridge. `TM2.Reverse.Transfer` supplies a direct reverse compiler and
polynomial-time equivalence, including explicit conversions for these word encodings.

## References

The source model and runtime convention are Mathlib's
`Mathlib.Computability.TuringMachine.Computable` and
`Mathlib.Computability.TuringMachine.StackTuringMachine`. This is a direct proof,
independent of the TM2-to-TM0 compiler in
[Complexitylib PR #72](https://github.com/SamuelSchlesinger/complexitylib/pull/72).
-/

@[expose] public section

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

namespace Turing.TM2

open MultiTapeTM ComputableInPolyTime

/-- A configuration with a defined step has a label. -/
theorem label_isSome_of_step {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → Stmt Γ Λ σ} {c : Cfg Γ Λ σ} (h : (step M c).isSome) : c.l.isSome := by
  rcases c with ⟨_ | _, _, _⟩
  · simp [step] at h
  · rfl

/-- Bounded partial execution to a halted configuration agrees with the padded total clock. -/
theorem iterate_stepTotal_of_evals (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (time : ℕ)
    (h : TM2OutputsInTime tm input (some output) time) :
    (stepTotal tm.m)^[time] (initList tm input) = haltList tm output := by
  change StateTransition.EvalsToInTime tm.step (initList tm input)
    (some (haltList tm output)) time at h
  rw [show stepTotal tm.m = _ from funext (stepTotal_of_step tm.m)]
  exact Cslib.ForMathlib.StateTransition.iterate_getD_eq_iff_evalsToInTime.mpr ⟨h, .inr rfl⟩

/-- Initialization copies the source input and supplies empty auxiliary stacks. -/
theorem initList_polyTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)] :
    ComputableInPolyTime (initList tm) (encList (encFinite (tm.Γ tm.k₀))) encCfg := by
  apply cfg_mk (const (some tm.main)) (const tm.initialState)
  apply dpi
  intro k
  by_cases hk : k = tm.k₀
  · subst k
    simpa [initList] using
      (id' : ComputableInPolyTime id
        (encList (encFinite (tm.Γ tm.k₀))) (encList (encFinite (tm.Γ tm.k₀))))
  · simpa [initList, hk] using
      (const (encIn := encList (encFinite (tm.Γ tm.k₀)))
        (encOut := encList (encFinite (tm.Γ k))) [])

/-- The configuration after `p.eval input.length` padded source steps from `initList tm input` is
polynomial-time computable from the input word, when every stack alphabet is finite. -/
theorem run_polyTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)] (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun input => (stepTotal tm.m)^[p.eval input.length] (initList tm input))
      (encList (encFinite (tm.Γ tm.k₀))) encCfg := by
  have hlength := length_list (encFinite (tm.Γ tm.k₀))
  have hcount := (unary_eval p).comp hlength
  obtain ⟨C, hC⟩ := stepTotal_stack_bound tm.m
  obtain ⟨A, hA⟩ := length_encCfg_le (Γ := tm.Γ) (Λ := tm.Λ) (σ := tm.σ)
  apply iterate hcount (initList_polyTime tm) (stepTotal_polyTime tm.m)
    (bound := fun input => A * (input.length + C * p.eval input.length + 1)) (by growth_poly)
  intro input i hi
  exact hA _ _ fun k => (iterate_stepTotal_stack_le tm hC input i k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left C hi) _)

section HaltRound

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {M : Λ → Stmt Γ Λ σ}

/-- One round of the native loop: advance an unhalted configuration, and stop after a halted
one. -/
def haltRound (M : Λ → Stmt Γ Λ σ) (o : Option (Cfg Γ Λ σ)) : Option (Cfg Γ Λ σ) :=
  o.elim none fun c => if c.l.isSome then some (stepTotal M c) else none

/-- One halt-detecting round is computable in polynomial time on optional configurations
encoded by `encSilentOption encCfg`. -/
theorem haltRound_polyTime [Fintype K] [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)] :
    ComputableInPolyTime (haltRound M) (encSilentOption encCfg) (encSilentOption encCfg) := by
  have := stepTotal_polyTime M
  refine optionElimWithInput (body := fun _ c => if c.l.isSome then some (stepTotal M c) else none)
    id' (const none) (((of_finite (encOut := encBool) Option.isSome).comp
      (cfg_label.comp (snd _ _))).ite' (by polytime) (const none))

/-- Along a run through unhalted configurations, the native loop follows the padded run. -/
theorem iterate_haltRound {a : Cfg Γ Λ σ} {T : ℕ}
    (hlt : ∀ n < T, ((stepTotal M)^[n] a).l.isSome) :
    ∀ n ≤ T, (haltRound M)^[n] (some a) = some ((stepTotal M)^[n] a) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    simp [haltRound, hlt n (by omega)]

end HaltRound

/-- **General-clock bridge.** A Mathlib `FinTM2` with finite stack alphabets, started on a word
computed in polynomial time from the instance, whose run reaches exactly `haltList tm out` within
`T a` steps, where a polynomial-time `read` turns `out` into `encOut (f a)`, gives a CSLib binary
multi-tape machine computing `f` within time and space polynomial in `T a + |encIn a|`. The clock
`T` need not be polynomial or computable.

The hypothesis is Mathlib's `TM2OutputsInTime`, unfolded: the run must end halted, with the initial
local state, the output stack `out` and every other stack empty. A run that halts in any other
configuration is not covered. -/
theorem computableInTimeAndSpace_of_outputsInTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    {inp : α → List (tm.Γ tm.k₀)} {read : List (tm.Γ tm.k₁) → List Bool}
    (hinp : ComputableInPolyTime inp encIn (encList (encFinite (tm.Γ tm.k₀))))
    (hread : ComputableInPolyTime read (encList (encFinite (tm.Γ tm.k₁))) encBits)
    (T : α → ℕ)
    (h : ∀ a, ∃ out, read out = encOut (f a) ∧
      Nonempty (StateTransition.EvalsToInTime tm.step (initList tm (inp a))
        (some (haltList tm out)) (T a))) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * (T a + (encIn a).length + 1) ^ d)
      (fun a => c * (T a + (encIn a).length + 1) ^ d) := by
  choose out hout hev using h
  let ev := fun a => (hev a).some
  have hrun (a : α) :
      (stepTotal tm.m)^[(ev a).steps] (initList tm (inp a)) = haltList tm (out a) ∧
        ∀ n < (ev a).steps, ((stepTotal tm.m)^[n] (initList tm (inp a))).l.isSome := by
    obtain ⟨h1, h2⟩ := Cslib.ForMathlib.StateTransition.EvalsTo.iterate_getD (ev a).toEvalsTo
    rw [show stepTotal tm.m = _ from funext (stepTotal_of_step tm.m)]
    exact ⟨h1, fun n hn => label_isSome_of_step (M := tm.m) (h2 n hn)⟩
  have hiter (a : α) := iterate_haltRound (M := tm.m) (hrun a).2
  let start : α → Cfg tm.Γ tm.Λ tm.σ := fun a => initList tm (inp a)
  let fin : Option (Cfg tm.Γ tm.Λ tm.σ) → List Bool :=
    fun o => (o.map fun c => read (c.stk tm.k₁)).getD []
  have hfin : ComputableInPolyTime fin (encSilentOption encCfg) encBits := by polytime [fin]
  obtain ⟨Cs, hCs⟩ := stepTotal_stack_bound tm.m
  obtain ⟨A, hA⟩ := length_encCfg_le (Γ := tm.Γ) (Λ := tm.Λ) (σ := tm.σ)
  let L : α → ℕ := fun a => (encList (encFinite (tm.Γ tm.k₀)) (inp a)).length
  have hlen (a : α) : ∀ n ≤ (ev a).steps,
      (encSilentOption encCfg ((haltRound tm.m)^[n] (some (start a)))).length ≤
        A * (L a + Cs * T a + 1) + 1 := by
    intro n hn
    rw [hiter a n hn, encSilentOption_some, List.length_cons]
    have hstk := fun k => (iterate_stepTotal_stack_le tm hCs (inp a) n k).trans
      (Nat.add_le_add (length_le_length_encList (encFinite (tm.Γ tm.k₀)) (inp a))
        (Nat.mul_le_mul_left Cs (hn.trans (ev a).steps_le_m)))
    exact Nat.succ_le_succ (hA _ _ hstk)
  obtain ⟨c, d, hc⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init := fun a => some (start a)) (step := haltRound tm.m) (fin := fin)
    ((optionSome encCfg).comp ((initList_polyTime tm).comp hinp)) haltRound_polyTime hfin
    (r := fun a => (ev a).steps) hlen (fun a n hn => by rw [hiter a (n + 1) hn]; simp)
    (fun a => by
      rw [Function.iterate_succ_apply', hiter a _ le_rfl, (hrun a).1]
      simp [haltRound, haltList])
  have hf : ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((ev a).steps + 1) * (A * (L a + Cs * T a + 1) + 1 + (encIn a).length + 1) ^ d)
      (fun a => c * (A * (L a + Cs * T a + 1) + 1 + (encIn a).length + 1) ^ d) := by
    have hval (a : α) : fin ((haltRound tm.m)^[(ev a).steps] (some (start a))) = encOut (f a) := by
      rw [hiter a _ le_rfl, (hrun a).1]
      simp [fin, haltList, hout a]
    obtain ⟨k, State, hState, M', hM⟩ := hc
    exact ⟨k, State, hState, M', fun a => by simpa only [hval a, encBits_apply] using hM a⟩
  let size : α → ℕ := fun a => T a + (encIn a).length
  have hT : PolyBounded size T := PolyBounded.self.mono fun a => Nat.le_add_right _ _
  have hn : PolyBounded size fun a => (encIn a).length :=
    PolyBounded.self.mono fun a => Nat.le_add_left _ _
  have hL : PolyBounded size L := (polyBounded_length hinp).grow fun a => Nat.le_add_left _ _
  have hs : PolyBounded size fun a => (ev a).steps := hT.mono fun a => (ev a).steps_le_m
  obtain ⟨c', d', hb⟩ := (show PolyBounded size fun a =>
      max (c * ((ev a).steps + 1) * (A * (L a + Cs * T a + 1) + 1 + (encIn a).length + 1) ^ d)
        (c * (A * (L a + Cs * T a + 1) + 1 + (encIn a).length + 1) ^ d) by
    growth_poly [hT, hn, hL, hs]).exists_le
  exact ⟨c', d', hf.mono (fun a => (le_max_left _ _).trans (hb a))
    (fun a => (le_max_right _ _).trans (hb a))⟩

/-- **General-clock bridge for Boolean answers.** A `FinTM2` that reads the bits of `enc a` through
`ein` and whose run reaches exactly `haltList tm [eout (g a)]` within `T a` steps (Mathlib's
`TM2OutputsInTime`, unfolded: halted, with the initial local state, the single output symbol
`eout (g a)` and every other stack empty) gives a CSLib computation of `g` within time and space
polynomial in `T a + |enc a|`. -/
theorem computableInTimeAndSpace_bool_of_outputsInTime {α : Type} (enc : α ↪ List Bool)
    (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    (ein : Bool → tm.Γ tm.k₀) (eout : Bool → tm.Γ tm.k₁) (heout : Function.Injective eout)
    (g : α → Bool) (T : α → ℕ)
    (h : ∀ a, Nonempty (StateTransition.EvalsToInTime tm.step (initList tm ((enc a).map ein))
      (some (haltList tm [eout (g a)])) (T a))) :
    ∃ c d : ℕ, ComputableInTimeAndSpace g enc encBool
      (fun a => c * (T a + (enc a).length + 1) ^ d)
      (fun a => c * (T a + (enc a).length + 1) ^ d) := by
  classical
  let dec : tm.Γ tm.k₁ → Bool := fun x => decide (x = eout true)
  have : ComputableInPolyTime (fun a => enc a) enc encBits := of_eq fun _ => rfl
  have := of_finite ein (encIn := encBool) (encOut := encFinite (tm.Γ tm.k₀))
  refine computableInTimeAndSpace_of_outputsInTime tm (inp := fun a => (enc a).map ein)
    (by polytime) (read := fun o => o.map dec) (by polytime) T fun a => ⟨[eout (g a)], ?_, h a⟩
  have : dec (eout (g a)) = g a := by
    cases hg : g a
    · simp only [dec, decide_eq_false_iff_not]
      exact fun he => Bool.false_ne_true (heout he)
    · simp [dec]
  simp [this]

end Turing.TM2

namespace Turing.TM2ComputableInPolyTime

open MultiTapeTM MultiTapeTM.ComputableInPolyTime

/-- A Mathlib certificate with finite input and output alphabets gives CSLib polynomial-time
computation under the standard binary encodings of its input and output words. The work stacks
need no finiteness hypothesis. -/
theorem computableInPolyTime_encList {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {encA : αΓ ↪ List Bool} {encB : βΓ ↪ List Bool}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f)
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    ComputableInPolyTime f
      ((⟨ea, ha⟩ : α ↪ List αΓ).trans (encList encA))
      ((⟨eb, hb⟩ : β ↪ List βΓ).trans (encList encB)) := by
  obtain ⟨h, -, _⟩ := h.exists_finite
  have : ComputableInPolyTime ea
      ((⟨ea, ha⟩ : α ↪ List αΓ).trans (encList encA)) (encList encA) := of_eq fun _ => rfl
  have := of_finite h.inputAlphabet.symm (encIn := encA) (encOut := encFinite (h.tm.Γ h.tm.k₀))
  have hrun := (TM2.run_polyTime h.tm h.time).comp
    (g := fun a => (ea a).map h.inputAlphabet.symm) (by polytime)
  refine ((map (of_finite h.outputAlphabet (encOut := encB))).comp
    ((dpi_apply _ h.tm.k₁).comp (TM2.cfg_stacks.comp hrun))).of_enc_eq fun a => ?_
  have heval := TM2.iterate_stepTotal_of_evals h.tm _ _ _ (h.outputsFun a)
  simp only [Equiv.invFun_as_coe] at heval
  dsimp only [Function.comp_def, Function.Embedding.trans_apply]
  simp [List.length_map, heval, haltList]

end Turing.TM2ComputableInPolyTime
