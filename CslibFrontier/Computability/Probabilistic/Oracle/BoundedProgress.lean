/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Stateful oracle substitution with bounded progress

Library infrastructure (no cited result): specializes
`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess_open_of_budget` to stateful handlers
equipped with a bounded integer progress counter `prog : State → ℕ` (`prog s ≤ maxProg`) such that
every supported handler step either leaves the encoded state length non-increasing without
decreasing `prog`, or strictly increases `prog`.

Iterating the handler's own polynomial output-length bound `maxProg` times yields a uniform
polynomial cap on encoded state lengths along every execution without manually bounding primitive
output lengths.

## Main results

* `Cslib.Probability.isOraclePPTOn_run_interpret_open_of_bounded_progress`: open stateful oracle
  substitution under a bounded progress counter.
* `Cslib.Probability.isPPTOn_run_interpret_of_bounded_progress`: closed `ProbComp` stateful oracle
  substitution under a bounded progress counter.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Open stateful oracle substitution when every handler call either leaves the encoded state
length non-increasing (without decreasing `prog`) or strictly increases a bounded progress counter
`prog s ≤ maxProg`. Iterating the handler's own polynomial output-length bound `maxProg` times
gives a uniform polynomial cap on encoded state lengths without manually bounding primitive outputs.
-/
theorem isOraclePPTOn_run_interpret_open_of_bounded_progress
    {Operation External α β Caller State : Type} [DecidableEq Operation] [DecidableEq External]
    {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
    {operationEncoding : Operation ↪ List Bool} {stateEncoding : State ↪ List Bool}
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State →
      FunctionOracleComp External (List Bool × State)}
    {prepare : Caller → α} {initial : Caller → State}
    (prog : State → ℕ) (maxProg : ℕ)
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsOraclePPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hprog_le : ∀ s, prog s ≤ maxProg)
    (hstep : ∀ a req s, ∀ res ∈ OracleComp.support (handler a req s),
      (prog s ≤ prog res.2 ∧ (stateEncoding res.2).length ≤ (stateEncoding s).length) ∨
        prog s < prog res.2) :
    IsOraclePPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (handler a))
        (program (prepare a))).run (initial a)) := by
  have : Finite Operation := hprogram.finite_operations
  let _ : Fintype Operation := Fintype.ofFinite Operation
  let opMax : ℕ := Finset.univ.sup fun op : Operation => (operationEncoding op).length
  have hopMax (op : Operation) : (operationEncoding op).length ≤ opMax :=
    Finset.le_sup (f := fun op : Operation => (operationEncoding op).length) (Finset.mem_univ op)
  obtain ⟨qC, qD, hqb⟩ := hprogram.query_bounds
  let Q (a : Caller) : ℕ := qC * ((source (prepare a)).length + 1) ^ qD
  have hword : ComputableInPolyTime (fun a => source (prepare a)) input encBits :=
    hprepare.of_enc_eq fun _ => rfl
  obtain ⟨iC, iD, hi_bound⟩ := hinitial.isPPTOn.length_le
  obtain ⟨rC, rD, hr_bound⟩ := hhandler.length_le
  let initB (a : Caller) : ℕ := iC * ((input a).length + 1) ^ iD
  let step (a : Caller) (L : ℕ) : ℕ :=
    L + rC * (2 * (input a).length + 4 * opMax + 2 * Q a + L + 9) ^ rD
  have hmono (a : Caller) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (x : ℕ) :
      (step a)^[m₁] x ≤ (step a)^[m₂] x := by
    induction hm with
    | refl => exact le_rfl
    | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.le_add_right _ _)
  have hpoly : ∀ m, PolyBounded (fun a => (input a).length) (fun a => (step a)^[m] (initB a)) := by
    intro m
    induction m with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, initB]
      growth_poly
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      dsimp only [step, Q]
      growth_poly [ih]
  have hQ_poly : ComputableInPolyTime Q input encUnary := by
    dsimp only [Q]
    fun_prop
  refine hprogram.run_interpret_preprocess_open_of_budget hprepare hhandler hinitial
    (budget := Q) (growth := fun a => (step a)^[maxProg] (initB a))
    hQ_poly (fun a => (hqb (prepare a)).1) (fun a => (hqb (prepare a)).2)
    (fun a _ s => (stateEncoding s).length ≤ (step a)^[prog s] (initB a))
    (fun a => (hi_bound a (initial a) (by simp)).trans (hmono a (Nat.zero_le _) (initB a)))
    (hpoly maxProg) fun a _ req s _ hreq hinv res hres => ?_
  have hnext : (stateEncoding res.2).length ≤ (step a)^[prog res.2] (initB a) := by
    rcases hstep a req s res hres with ⟨hp, hl⟩ | hlt
    · exact hl.trans (hinv.trans (hmono a hp (initB a)))
    · obtain ⟨ExtState, oracle, ext, ext', hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
      have hresLen := hr_bound (a, req, s) ExtState oracle ext ext' res hmem
      have hop := hopMax req.1
      have h1 : (stateEncoding res.2).length ≤
          rC * (2 * (input a).length + 4 * opMax + 2 * Q a +
            (stateEncoding s).length + 9) ^ rD := by
        refine (le_trans ?_ hresLen).trans
          (Nat.mul_le_mul_left rC (Nat.pow_le_pow_left ?_ _)) <;> enc_len [encHandlerCall]
      have h2 : rC * (2 * (input a).length + 4 * opMax + 2 * Q a +
            (stateEncoding s).length + 9) ^ rD ≤
          step a ((step a)^[prog s] (initB a)) :=
        (Nat.mul_le_mul_left rC (Nat.pow_le_pow_left (by omega) rD)).trans (Nat.le_add_left _ _)
      rw [← Function.iterate_succ_apply' (step a)] at h2
      exact (h1.trans h2).trans (hmono a hlt (initB a))
  exact ⟨hnext, (hnext.trans (hmono a (hprog_le res.2) (initB a))).trans (Nat.le_add_left _ _)⟩

/-- Closed `ProbComp` stateful oracle substitution under a bounded progress counter. -/
theorem isPPTOn_run_interpret_of_bounded_progress
    {Operation α β Caller State : Type} [DecidableEq Operation]
    {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
    {operationEncoding : Operation ↪ List Bool} {stateEncoding : State ↪ List Bool}
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State → ProbComp (List Bool × State)}
    {prepare : Caller → α} {initial : Caller → State}
    (prog : State → ℕ) (maxProg : ℕ)
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsPPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hprog_le : ∀ s, prog s ≤ maxProg)
    (hstep : ∀ a req s, ∀ res ∈ (ProbComp.eval (handler a req s)).support,
      (prog s ≤ prog res.2 ∧ (stateEncoding res.2).length ≤ (stateEncoding s).length) ∨
        prog s < prog res.2) :
    IsPPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (handler a))
        (program (prepare a))).run (initial a)) :=
  ((isOraclePPTOn_run_interpret_open_of_bounded_progress (External := Empty)
    (handler := fun a req s => ProbOracleComp.sample (handler a req s)) prog maxProg
    hprogram hprepare hhandler.isOraclePPTOn hinitial hprog_le
    fun a req s res hres => hstep a req s res ((ProbOracleComp.support_sample _).subset hres)).congr
    fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn

end Cslib.Probability
