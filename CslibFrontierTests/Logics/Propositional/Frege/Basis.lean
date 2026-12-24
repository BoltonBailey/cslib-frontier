/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.ResolutionReflection
import CslibFrontier.Logics.Propositional.ExtendedFrege.Pigeonhole
import CslibFrontier.Logics.Propositional.Frege.Basis
import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic
import CslibFrontier.Logics.Propositional.Frege.TreeKEval
import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound

/-! # Tests for Frege bases, Extended Frege, Threshold Frege, and Tseitin -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Frege/Basis.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Frege.Basis

open Cslib.Logic.PL Cslib.Logic.PL.Frege

/-! ### 1. Positive and negative boundary witnesses for `IsFunctionallyComplete` -/

/-- `stdBasis` and `nandBotBasis` are functionally complete at all arities `k ≥ 0`, whereas
variable-only `nandBasis` fails `IsFunctionallyComplete` at `k = 0` (no closed formulas exist)
while still expressing every positive-arity Boolean function such as 2-input XOR. -/
example :
    stdBasis.IsFunctionallyComplete ∧
    nandBotBasis.IsFunctionallyComplete ∧
    ¬ nandBasis.IsFunctionallyComplete ∧
    (∃ φ : BasisFormula nandBasis (Fin 2), ∀ σ, φ.eval σ = xor (σ 0) (σ 1)) := by
  have hno0 : ∀ φ : BasisFormula nandBasis (Fin 0), False := fun φ => by
    induction φ with
    | atom v => exact v.elim0
    | app c _ ih =>
      cases c
      exact ih ⟨0, by decide⟩
  have hnot : ¬ nandBasis.IsFunctionallyComplete := fun hcomp => by
    obtain ⟨φ, _⟩ := hcomp 0 (fun _ => false)
    exact hno0 φ
  exact ⟨stdBasis_isFunctionallyComplete, nandBotBasis_isFunctionallyComplete, hnot,
    nandBasis_expresses_pos (by decide : 0 < 2) (fun σ => xor (σ 0) (σ 1))⟩

/-! ### 2. Concrete `stdBasis` ↔ `Proposition` round-trip, size, and `nandFormula` checks -/

/-- Round-trip, size, semantic evaluation, and `nandFormula` checks on concrete formulas. -/
example :
    let φ : Proposition (Fin 3) :=
      .or (.and (.imp (.atom 0) (.atom 1)) (Proposition.neg (.atom 2))) (.atom 0)
    (BasisFormula.ofProposition φ).toProposition = φ ∧
    (BasisFormula.ofProposition φ).size = 9 ∧
    (BasisFormula.ofProposition φ).eval (fun i : Fin 3 => i.val ≠ 1) = true ∧
    (nandFormula (.atom (0 : Fin 2)) (nandFormula (.atom 0) (.atom 0))).eval
      (fun i : Fin 2 => i.val = 0) = true ∧
    (nandFormula (.atom (0 : Fin 2)) (nandFormula (.atom 0) (.atom 0))).eval
      (fun i : Fin 2 => i.val = 1) = true := by
  intro φ
  refine ⟨BasisFormula.toProposition_ofProposition φ, ?_, ?_, ?_, ?_⟩
  · rw [BasisFormula.size_ofProposition]
    rfl
  · rw [BasisFormula.eval_ofProposition]
    rfl
  · simp [eval_nandFormula]
  · simp [eval_nandFormula]

/-! ### 3. Concrete Spira–Reckhow balanced translation (`bal0`, `bal1`) witness -/

/-- Concrete computable `BasisTranslation` from `nandBotBasis` to `stdBasis` evaluating
`bal0` and `bal1` on a Sheffer-stroke formula and 1-hole context. -/
example (σ : Fin 2 → Bool) :
    let T : BasisTranslation nandBotBasis stdBasis :=
      { tr
          | .bot => BasisFormula.ofProposition .falsum
          | .nand =>
            BasisFormula.ofProposition
              (Proposition.neg (.and (.atom ⟨0, by decide⟩) (.atom ⟨1, by decide⟩)))
        eval_tr := fun c v => by
          cases c with
          | bot => rfl
          | nand =>
            rw [BasisFormula.eval_ofProposition]
            simp only [Proposition.neg, nandBotBasis]
            rfl }
    let φ : BasisFormula nandBotBasis (Fin 2) :=
      .app .nand (fun i => if i.val = 0 then .atom 0 else .atom 1)
    let F : CtxFrame nandBotBasis (Fin 2) :=
      ⟨.nand, ⟨0, by decide⟩, fun i => if i.val = 0 then .atom 0 else .atom 1⟩
    (BasisFormula.bal0 T φ).eval σ = !(σ 0 && σ 1) ∧
    (BasisFormula.bal1 T [F] true).eval σ = !(σ 1) ∧
    (BasisFormula.bal1 T [F] false).eval σ = true := by
  intro T φ F
  refine ⟨?_, ?_, ?_⟩
  · rw [BasisFormula.eval_bal0]
    rfl
  · rw [BasisFormula.eval_bal1]
    simp [evalCtx, evalFrame, nandBotBasis, F, Function.update]
  · rw [BasisFormula.eval_bal1]
    simp [evalCtx, evalFrame, nandBotBasis, F, Function.update]

end CslibFrontierTests.Logics.Propositional.Frege.Basis
end

/-! ## Logics/Propositional/ExtendedFrege.lean -/

section
-- Regression tests intentionally export no declarations.

namespace CslibFrontierTests.Logics.Propositional.ExtendedFrege

open Cslib.Circuits Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

/-! ### Concrete Extended Frege extension proof and CNF refutation -/

/-- Unsatisfiable 2-unit CNF `(x₀) ∧ (¬x₀)` over `Fin 2`, leaving atom `1 : Fin 2` fresh for an
`EF` extension step. -/
private def unsatCNF2 : CNF (Fin 2) := [[(0, true)], [(0, false)]]

example : ¬ unsatCNF2.Satisfiable := by
  let Γ : List (Formula (Fin 2)) := unsatCNF2.map Clause.toFormula
  have h1_not_var0 : (1 : Fin 2) ∉ (var (0 : Fin 2)).atoms := by simp [Proposition.atoms]
  have h1_not_Γ : ∀ γ ∈ Γ, (1 : Fin 2) ∉ γ.atoms := by
    simp [Γ, unsatCNF2, Clause.toFormula, Literal.negFormula, Proposition.atoms]
  have h1_not_bot : (1 : Fin 2) ∉ (⊥ : Formula (Fin 2)).atoms := by simp [Proposition.atoms]
  have hExt : EF.IsProof Γ ⊥ [Formula.iff (var 1) (var 0)] :=
    EF.IsProof.nil.ext h1_not_var0 h1_not_Γ h1_not_bot (by simp)
  have hpos_mem : imp (Proposition.neg (var 0)) ⊥ ∈ Γ := by decide
  have hneg_mem : imp (var 0) ⊥ ∈ Γ := List.mem_cons_of_mem _ (by decide)
  have hFrege : Frege.IsProof (Γ ++ [Formula.iff (var 1) (var 0)])
      [⊥, Proposition.neg (var 0), imp (Proposition.neg (var 0)) ⊥] := by
    have p1 : Frege.IsProof (Γ ++ [Formula.iff (var 1) (var 0)])
        [imp (Proposition.neg (var 0)) ⊥] :=
      Frege.IsProof.nil.hyp (List.mem_append_left _ hpos_mem)
    have p2 : Frege.IsProof (Γ ++ [Formula.iff (var 1) (var 0)])
        [Proposition.neg (var 0), imp (Proposition.neg (var 0)) ⊥] :=
      p1.hyp (List.mem_append_left _ hneg_mem)
    exact p2.mp List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨M', hEF, -, hMsize, hmem⟩ :=
    hExt.cut_frege hFrege (fun δ hδ => by simpa using hδ)
  have hRef : EF.RefutableInSize Γ
      (proofSize [⊥, Proposition.neg (var 0), imp (Proposition.neg (var 0)) ⊥] +
        proofSize [Formula.iff (var 1) (var 0)]) :=
    hEF.derivableInSize (hmem ⊥ List.mem_cons_self) (by
      rw [proofSize_append]
      exact Nat.add_le_add_right hMsize _)
  exact CNF.not_satisfiable_of_ef (hRef.mono le_rfl)

example :
    (∃ L, EF.IsProof (unsatCNF2.map Clause.toFormula) ⊥ L ∧ (⊥ : Formula (Fin 2)) ∈ L) ∧
    (∀ φ : Formula (Fin 2), EF.DerivableInSize [φ] φ φ.size) ∧
    (¬ ∃ L, EF.IsProof ([] : List (Formula (Fin 2))) (var 0) L ∧ var 0 ∈ L) := by
  refine ⟨CNF.exists_ef_refutation_iff_not_satisfiable.2 ?_, fun φ => ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    simp only [unsatCNF2, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true] at hσ
    cases σ 0 <;> simp at hσ
  · refine ((Frege.IsProof.nil.hyp List.mem_cons_self).toEF φ).derivableInSize List.mem_cons_self ?_
    simp
  · rw [EF.exists_isProof_iff_forall_eval]
    intro h
    have := h (fun _ => false) (by simp)
    simp at this

/-- Positive and negative extension-pool witnesses on an atom-exhausted `Fin 1` formula:
1. `EF.RefutableInSize` refutes `unsatCNF1 : CNF (Fin 1)` using a fresh `Sum.inr 0` extension line
   actually consumed by `mp` to derive `⊥`;
2. ambient `EF.IsProof` on `Fin 1` with `Γ = [var 0, ¬ var 0]` admits no fresh atom for `ext`;
3. a satisfiable `Fin 1` CNF has no `EF.RefutableInSize` refutation. -/
example :
    let unsat1 : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    let sat1 : CNF (Fin 1) := [[(0, true)]]
    (∃ s, EF.RefutableInSize (unsat1.map Clause.toFormula) s) ∧
    (∀ v : Fin 1, ¬ ∀ γ ∈ ([var 0, Proposition.neg (var 0)] : List (Formula (Fin 1))),
      v ∉ γ.atoms) ∧
    (¬ ∃ s, EF.RefutableInSize (sat1.map Clause.toFormula) s) := by
  intro unsat1 sat1
  refine ⟨?_, ?_, ?_⟩
  · let Γ := (unsat1.map Clause.toFormula).map
      (Proposition.subst (var ∘ (Sum.inl : Fin 1 → Fin 1 ⊕ ℕ)))
    let v0 : Formula (Fin 1 ⊕ ℕ) := var (Sum.inl 0)
    let e0 : Formula (Fin 1 ⊕ ℕ) := var (Sum.inr 0)
    let hpos : Formula (Fin 1 ⊕ ℕ) := imp (Proposition.neg v0) ⊥
    let hneg : Formula (Fin 1 ⊕ ℕ) := imp v0 ⊥
    let extL : Formula (Fin 1 ⊕ ℕ) := Formula.iff e0 v0
    have hΓ : Γ = [hpos, hneg] := rfl
    have h1 : EF.IsProof Γ ⊥ [hpos] := EF.IsProof.nil.hyp (by simp [hΓ])
    have h2 : EF.IsProof Γ ⊥ [hneg, hpos] := h1.hyp (by simp [hΓ])
    have h3 : EF.IsProof Γ ⊥ [extL, hneg, hpos] :=
      h2.ext (v := Sum.inr 0) (ψ := v0) (by simp [v0, Proposition.atoms])
        (by
          intro γ hγ
          rw [hΓ] at hγ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl <;> simp [hpos, hneg, v0, Proposition.atoms])
        (by simp [Proposition.atoms])
        (by
          intro χ hχ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl <;> simp [hneg, hpos, v0, Proposition.atoms])
    have h4 := h3.ax (Frege.IsAxiom.dne v0)
    have h5 := h4.mp (ψ := hpos) (χ := v0) (by simp) (by simp [hpos, Proposition.neg])
    have h6 := h5.ax (Frege.IsAxiom.andElimR (imp e0 v0) (imp v0 e0))
    have h7 := h6.mp (ψ := extL) (χ := imp v0 e0) (by simp) (by simp [extL, Formula.iff])
    have h8 := h7.mp (ψ := v0) (χ := e0) (by simp) (by simp)
    have h9 := h8.ax (Frege.IsAxiom.andElimL (imp e0 v0) (imp v0 e0))
    have h10 := h9.mp (ψ := extL) (χ := imp e0 v0) (by simp) (by simp [extL, Formula.iff])
    have h11 := h10.ax (Frege.IsAxiom.k hneg e0)
    have h12 := h11.mp (ψ := hneg) (χ := imp e0 hneg) (by simp) (by simp)
    have h13 := h12.ax (Frege.IsAxiom.s e0 v0 ⊥)
    have h14 := h13.mp (ψ := imp e0 hneg) (χ := imp (imp e0 v0) (imp e0 ⊥))
      (by simp) (by simp [hneg])
    have h15 := h14.mp (ψ := imp e0 v0) (χ := imp e0 ⊥) (by simp) (by simp)
    have h16 := h15.mp (ψ := e0) (χ := ⊥) (by simp) (by simp)
    exact ⟨_, _, h16, List.mem_cons_self, le_rfl⟩
  · intro v hv
    fin_cases v
    exact hv (var 0) List.mem_cons_self (by simp [Proposition.atoms])
  · rintro ⟨s, hs⟩
    exact CNF.not_satisfiable_of_ef hs ⟨fun _ => true, by decide⟩

/-! ### Concrete Boolean circuit wire-extension compilation in Extended Frege -/

/-- Two-gate De Morgan circuit on 1 input computing `¬x₀ ∧ x₀`. -/
private abbrev contradictionCircuit : Circuit Boolean.signature 1 1 where
  size := 2
  program :=
    (Program.empty.gate (σ := Boolean.signature) ⟨Boolean.Op.not, fun _ => .input 0⟩).gate
      ⟨Boolean.Op.and, fun a => if a = 0 then .gate 0 else .input 0⟩
  outputs := fun _ => .gate 1

example :
    (EF.circuitExtLines id contradictionCircuit.program).length = 2 ∧
    proofSize (EF.circuitExtLines id contradictionCircuit.program) ≤ 22 ∧
    EF.IsProof ([] : List (Formula (Wire 1 2))) ⊥
      (EF.circuitExtLines id contradictionCircuit.program) ∧
    (∀ σ : Wire 1 2 → Bool,
      (∀ χ ∈ EF.circuitExtLines id contradictionCircuit.program, χ.eval σ = true) →
        σ (.gate 1) = false) ∧
    (∀ x : Fin 1 → Bool,
      ∀ χ ∈ EF.circuitExtLines id contradictionCircuit.program,
        χ.eval (contradictionCircuit.program.trace Boolean.interpretation x) = true) := by
  refine ⟨EF.length_circuitExtLines id contradictionCircuit.program,
    EF.proofSize_circuitExtLines_le id contradictionCircuit.program,
    EF.isProof_circuitExtLines (fun _ _ h => h) contradictionCircuit.program
      (fun _ _ h => nomatch h) (by simp [Proposition.atoms]),
    fun σ hσ => ?_,
    fun x => (EF.eval_circuitExtLines_iff_eq_trace id contradictionCircuit.program).2 fun _ => rfl⟩
  have hout :=
    (EF.eval_circuitExtLines_iff_eq_trace id contradictionCircuit.program).1 hσ
      (contradictionCircuit.outputs 0)
  have heval : contradictionCircuit.eval Boolean.interpretation (fun i => σ (.input i)) 0 =
      false := by
    change contradictionCircuit.program.eval Boolean.interpretation
      (fun i => σ (.input i)) (Fin.last 1) = false
    simp only [contradictionCircuit, Program.eval_gate_last, Line.eval, Boolean.interpretation]
    change (!(σ (.input 0)) && σ (.input 0)) = false
    cases σ (.input 0) <;> rfl
  exact hout.trans heval

/-! ### Non-injective input-sharing boundary witness for `isProof_circuitExtLines` -/

/-- Two-input De Morgan program computing `¬x₁ ∧ x₀`. -/
private abbrev twoInputProgram : Program Boolean.signature 2 2 :=
  (Program.empty.gate (σ := Boolean.signature) ⟨Boolean.Op.not, fun _ => .input 1⟩).gate
    ⟨Boolean.Op.and, fun a => if a = 0 then .gate 0 else .input 0⟩

/-- Non-injective wire map binding both inputs `.input 0` and `.input 1` to atom `0 : Fin 3`,
while mapping gates `0, 1` to fresh distinct atoms `1, 2 : Fin 3`. -/
private def sharedInputMap : Wire 2 2 → Fin 3
  | .input _ => 0
  | .gate 0 => 1
  | .gate 1 => 2

example :
    EF.IsProof ([] : List (Formula (Fin 3))) (var 0)
      (EF.circuitExtLines sharedInputMap twoInputProgram) ∧
    ∀ σ : Fin 3 → Bool,
      (∀ χ ∈ EF.circuitExtLines sharedInputMap twoInputProgram, χ.eval σ = true) →
        σ 2 = false := by
  refine ⟨EF.isProof_circuitExtLines ?_ twoInputProgram (fun _ _ h => nomatch h) ?_, fun σ hσ => ?_⟩
  · intro k u hu
    fin_cases k <;> cases u with
    | input i => fin_cases i <;> simp [sharedInputMap] at hu
    | gate j => fin_cases j <;> simp [sharedInputMap] at hu ⊢
  · intro k
    fin_cases k <;> simp [sharedInputMap, Proposition.atoms]
  · have hout :=
      (EF.eval_circuitExtLines_iff_eq_trace sharedInputMap twoInputProgram).1 hσ (.gate 1)
    have htrace : twoInputProgram.trace Boolean.interpretation
        (fun i => σ (sharedInputMap (.input i))) (.gate 1) = false := by
      change twoInputProgram.eval Boolean.interpretation
        (fun i => σ (sharedInputMap (.input i))) (Fin.last 1) = false
      simp only [twoInputProgram, Program.eval_gate_last, Line.eval, Boolean.interpretation,
        sharedInputMap]
      change (!(σ 0) && σ 0) = false
      cases σ 0 <;> rfl
    exact hout.trans htrace

end CslibFrontierTests.Logics.Propositional.ExtendedFrege
end

/-! ## Logics/Propositional/Frege/ExtendedResolutionAndCircuitFrege.lean -/

section
namespace Merged.ExtendedResolutionAndCircuitFrege

open Cslib.Logic.PL

/-- Concrete `ER` refutation witness actively using extension `[d]` (`ER.ValidExtSeq [d]`)
together with `Resolution` refutability and unsatisfiability on
`φ = [[((), true)], [((), false)]]`. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    let d : ER.ExtDef Unit := ⟨0, (.inl (), true), (.inl (), false)⟩
    let ls : List (Clause (Unit ⊕ ℕ)) :=
      [ [],
        [(.inr 0, true)],
        [(.inr 0, true), (.inl (), true)],
        [(.inl (), true)],
        [(.inr 0, true), (.inl (), false), (.inl (), true)],
        [(.inr 0, false)],
        [(.inl (), false)],
        [(.inr 0, false), (.inl (), true)] ]
    ER.ValidExtSeq [d] ∧
    φ.RefutableInSize 3 ∧
    (φ.relabel (Sum.inl : Unit → Unit ⊕ ℕ) ++ [d].flatMap ER.ExtDef.clauses).IsProof ls ∧
    [] ∈ ls ∧
    [d].length + ls.length = 9 ∧
    ER.RefutableInSize φ 9 ∧
    ¬ φ.Satisfiable := by
  intro φ d ls
  have hvalid : ER.ValidExtSeq [d] :=
    ER.ValidExtSeq.cons ER.ValidExtSeq.nil
      (fun h => by cases h) (fun h => by cases h)
      (fun _ h => absurd h List.not_mem_nil)
  have hres : φ.RefutableInSize 3 := by
    refine ⟨[[], [((), false)], [((), true)]], ?_, List.mem_cons_self, le_rfl⟩
    have h1 : φ.IsProof [[((), true)]] :=
      CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[((), false)], [((), true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    exact h2.resolvent () (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self List.mem_cons_self List.mem_cons_self
  let Γ : CNF (Unit ⊕ ℕ) := φ.relabel Sum.inl ++ [d].flatMap ER.ExtDef.clauses
  let c1 : Clause (Unit ⊕ ℕ) := [(.inr 0, false), (.inl (), true)]
  let c2 : Clause (Unit ⊕ ℕ) := [(.inl (), false)]
  let c3 : Clause (Unit ⊕ ℕ) := [(.inr 0, false)]
  let c4 : Clause (Unit ⊕ ℕ) := [(.inr 0, true), (.inl (), false), (.inl (), true)]
  let c5 : Clause (Unit ⊕ ℕ) := [(.inl (), true)]
  let c6 : Clause (Unit ⊕ ℕ) := [(.inr 0, true), (.inl (), true)]
  let c7 : Clause (Unit ⊕ ℕ) := [(.inr 0, true)]
  have hp1 : Γ.IsProof [c1] := CNF.IsProof.nil.mem (by decide)
  have hp2 : Γ.IsProof [c2, c1] := hp1.mem (by decide)
  have hp3 : Γ.IsProof [c3, c2, c1] := by
    have hr := hp2.resolvent (.inl ())
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    simpa only [show c1.resolvent c2 (.inl ()) = c3 by decide] using hr
  have hp4 : Γ.IsProof [c4, c3, c2, c1] := hp3.mem (by decide)
  have hp5 : Γ.IsProof [c5, c4, c3, c2, c1] := hp4.mem (by decide)
  have hp6 : Γ.IsProof [c6, c5, c4, c3, c2, c1] := by
    have hr := hp5.resolvent (.inl ())
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa only [show c5.resolvent c4 (.inl ()) = c6 by decide] using hr
  have hp7 : Γ.IsProof [c7, c6, c5, c4, c3, c2, c1] := by
    have hr := hp6.resolvent (.inl ())
      List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    simpa only [show c6.resolvent c2 (.inl ()) = c7 by decide] using hr
  have hp8 : Γ.IsProof ([] :: [c7, c6, c5, c4, c3, c2, c1]) := by
    have hr := hp7.resolvent (.inr 0)
      List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      List.mem_cons_self List.mem_cons_self
    simpa only [show c7.resolvent c3 (.inr 0) = [] by decide] using hr
  have her : ER.RefutableInSize φ 9 :=
    ⟨[d], [] :: [c7, c6, c5, c4, c3, c2, c1], hvalid, hp8, List.mem_cons_self, by decide⟩
  have hunsat : ¬ φ.Satisfiable := her.not_satisfiable
  exact ⟨hvalid, hres, hp8, List.mem_cons_self, rfl, her, hunsat⟩

/-- Concrete `CF` refutation witness and `Frege → CF` inclusion on
`φ = [[((), true)], [((), false)]]`, together with soundness. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    CF.RefutableInSize (φ.map Clause.toFormula) 9 ∧
    ¬ ∃ σ : Unit → Bool, ∀ γ ∈ φ.map Clause.toFormula, γ.eval σ = true := by
  intro φ
  have hp1 : Frege.IsProof (φ.map Clause.toFormula) [.imp (.atom ()) ⊥] :=
    Frege.IsProof.nil.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp2 : Frege.IsProof (φ.map Clause.toFormula)
      [.imp (.imp (.atom ()) ⊥) ⊥, .imp (.atom ()) ⊥] :=
    hp1.hyp List.mem_cons_self
  have hp3 : Frege.IsProof (φ.map Clause.toFormula)
      [⊥, .imp (.imp (.atom ()) ⊥) ⊥, .imp (.atom ()) ⊥] :=
    hp2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hcf : CF.RefutableInSize (φ.map Clause.toFormula) 9 :=
    CF.RefutableInSize.of_frege hp3 List.mem_cons_self (by decide)
  have hsound : ¬ ∃ σ : Unit → Bool, ∀ γ ∈ φ.map Clause.toFormula, γ.eval σ = true :=
    hcf.not_exists_eval
  exact ⟨hcf, hsound⟩

/-- Full three-way simulation cycle `ER → EF → CF → ER` instantiated on a concrete unsatisfiable
CNF `φ = [[((), true)], [((), false)]]`. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    EF.RefutableInSize ((φ.relabel (Sum.inl : Unit → Unit ⊕ ℕ)).map Clause.toFormula)
      (10 ^ 7 * (3 + 1) ^ 4) ∧
    CF.RefutableInSize (φ.map Clause.toFormula)
      (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2) ∧
    ER.RefutableInSize φ
      (100 * (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2 + 1) ^ 2) := by
  intro φ
  have hres : φ.RefutableInSize 3 := by
    refine ⟨[[], [((), false)], [((), true)]], ?_, List.mem_cons_self, le_rfl⟩
    have h1 : φ.IsProof [[((), true)]] :=
      CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[((), false)], [((), true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    exact h2.resolvent () (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self List.mem_cons_self List.mem_cons_self
  have her0 : ER.RefutableInSize φ 3 := ER.RefutableInSize.of_resolution hres
  have hef : EF.RefutableInSize
      ((φ.relabel (Sum.inl : Unit → Unit ⊕ ℕ)).map Clause.toFormula)
      (10 ^ 7 * (3 + 1) ^ 4) := her0.toEF
  have hcf : CF.RefutableInSize (φ.map Clause.toFormula)
      (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2) := hef.toCF
  have her1 : ER.RefutableInSize φ
      (100 * (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2 + 1) ^ 2) := hcf.toER
  exact ⟨hef, hcf, her1⟩

end Merged.ExtendedResolutionAndCircuitFrege
end

/-! ## Logics/Propositional/Frege/ThresholdFrege/Basic.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Frege.ThresholdFrege.Basic

open Cslib Cslib.Logic.PL

/-- Basic threshold gate evaluation, negation duality, size, and depth. -/
example :
    let f : TCFormula (Fin 3) := .atLeast 2 [.lit 0 true, .lit 1 true, .lit 2 true]
    let σ : Fin 3 → Bool := fun i => i != 2
    let τ : Fin 3 → Bool := fun i => i == 0
    f.eval σ = true ∧ f.neg.eval σ = false ∧
      f.eval τ = false ∧ f.neg.eval τ = true ∧
      f.subSize = 4 ∧ f.neg.subSize = 4 ∧ f.depth = 1 ∧ f.neg.depth = 1 := by
  intro f σ τ
  refine ⟨by simp [f, σ], by simp [f, σ], by simp [f, τ], by simp [f, τ],
    by simp [f], by simp [f], by simp [f], by simp [f]⟩

/-- Threshold syntax boundaries: duplicate inputs (counted with multiplicity), above-arity cutoffs,
and the double-negation truncation boundary `(atLeast 2 []).neg.neg = atLeast 1 []` where Boolean
duality still holds. -/
example :
    let dup : TCFormula (Fin 1) := .atLeast 2 [.lit 0 true, .lit 0 true]
    let over : TCFormula (Fin 2) := .atLeast 3 [.lit 0 true, .lit 1 true]
    let trunc : TCFormula (Fin 1) := .atLeast 2 []
    let σAll : Fin 1 → Bool := fun _ => true
    let σNone : Fin 1 → Bool := fun _ => false
    dup.eval σAll = true ∧ dup.neg.eval σAll = false ∧
      dup.eval σNone = false ∧ dup.neg.eval σNone = true ∧
      over.eval (fun _ => true) = false ∧ over.neg.eval (fun _ => true) = true ∧
      (TCFormula.atLeast 0 ([] : List (TCFormula (Fin 1)))).eval σNone = true ∧
      (TCFormula.atLeast 1 ([] : List (TCFormula (Fin 1)))).eval σAll = false ∧
      trunc.neg = .atLeast 0 [] ∧
      trunc.neg.neg = .atLeast 1 [] ∧
      trunc.neg.eval σAll = !trunc.eval σAll ∧
      trunc.neg.neg.eval σAll = trunc.eval σAll := by
  intro dup over trunc σAll σNone
  refine ⟨by simp [dup, σAll], by simp [dup, σAll], by simp [dup, σNone], by simp [dup, σNone],
    by simp [over], by simp [over], by simp, by simp,
    by simp [trunc], by simp [trunc], by simp [trunc], by simp [trunc]⟩

/-- `DMFormula` embedding preserves evaluation, negation, size, depth, and clause encoding. -/
example :
    let f : PHP.DMFormula (Fin 2) :=
      .or [.lit 0 true, .and [.lit 0 false, .lit 1 true]]
    let σ : Fin 2 → Bool := fun i => i == 1
    (TCFormula.ofDM f).eval σ = true ∧ f.eval σ = true ∧
      TCFormula.ofDM f.neg = (TCFormula.ofDM f).neg ∧
      (TCFormula.ofDM f).subSize = 5 ∧ f.subSize = 5 ∧
      (TCFormula.ofDM f).depth = 2 ∧ f.depth = 2 ∧
      ∀ c : Clause (Fin 2), TCFormula.ofClause c = TCFormula.ofDM (PHP.DMFormula.ofClause c) := by
  intro f σ
  have hEval : (TCFormula.ofDM f).eval σ = true := by simp [f, σ]
  have hSz : (TCFormula.ofDM f).subSize = 5 := by simp [f]
  have hDep : (TCFormula.ofDM f).depth = 2 := by simp [f]
  exact ⟨hEval, (TCFormula.eval_ofDM σ f).symm.trans hEval, TCFormula.ofDM_neg f,
    hSz, (TCFormula.subSize_ofDM f).symm.trans hSz,
    hDep, (TCFormula.depth_ofDM f).symm.trans hDep, fun _ => rfl⟩

/-- `DMFrege.IsProof.toTC0Frege`, `proofSize_map_ofDM`, and direct `LineProof` representation. -/
example :
    let dmp : List (PHP.DMFormula (Fin 1)) :=
      [.or [.lit 0 true, (PHP.DMFormula.lit 0 true).neg]]
    TC0Frege.IsProof ([] : List (TCFormula (Fin 1))) (dmp.map TCFormula.ofDM) ∧
      LineProof (TC0Frege.rules (Fin 1)) ∅ (dmp.map TCFormula.ofDM) ∧
      TC0Frege.proofSize (dmp.map TCFormula.ofDM) = PHP.DMFrege.proofSize dmp := by
  have hdmp : PHP.DMFrege.IsProof ([] : List (PHP.DMFormula (Fin 1)))
      [.or [.lit 0 true, (PHP.DMFormula.lit 0 true).neg]] :=
    PHP.DMFrege.IsProof.excludedMiddle (.lit 0 true) .nil
  have htc := hdmp.toTC0Frege
  exact ⟨htc, by simpa [TC0Frege.IsProof] using htc, TC0Frege.proofSize_map_ofDM _⟩

/-- Depth-`1` `CNF.IsProof.tc0frege` line bound (`L.length ≤ 4 * ls.length`), fixed depth-`1` CNF
completeness, and `CNF.not_satisfiable_of_tc0frege` on `φ = [[(0, true)], [(0, false)]]`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    (∃ L, TC0Frege.IsProof (φ.map TCFormula.ofClause) L ∧
      TCFormula.ofClause [(0, true)] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 4) ∧
    (∃ s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) 1 s) ∧
    ¬ CNF.Satisfiable φ := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hunsat : ¬ CNF.Satisfiable φ := by
    rintro ⟨σ, hσ⟩
    cases h0 : σ 0 <;> simp [φ, CNF.eval, Clause.eval, Literal.eval, h0] at hσ
  have hcomp : ∃ s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) 1 s :=
    CNF.exists_tc0frege_refutation_iff_not_satisfiable.mpr hunsat
  obtain ⟨s, href⟩ := hcomp
  obtain ⟨L, hL, hmem, hdep, hlen⟩ := (CNF.IsProof.nil.mem (φ := φ) List.mem_cons_self).tc0frege
  exact ⟨⟨L, hL, hmem _ List.mem_cons_self, hdep, by simpa using hlen⟩, ⟨s, href⟩,
    CNF.not_satisfiable_of_tc0frege href⟩

/-- Positive-depth (`d = 1`, `n = 64 ^ 8`) non-vacuity and non-triviality of the separation:
1. `PHP^{64^8 + 1}_{64^8}` actually admits a depth-`1` `PHP.DMFrege` refutation `L` (obtained
   directly via `CNF.IsProof.dmFrege`);
2. the stretched-exponential lower bound at `(d = 1, n = 64 ^ 8)` evaluates to `2 > 1`, so
   `stretchedExponential_separation_from_DMFrege 1 (64 ^ 8)` yields `1 < PHP.DMFrege.proofSize L`
   on an admitted witness while also giving a depth-`3` polynomial-size `TC0Frege` refutation. -/
example :
    let n := 64 ^ 8
    TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses n) 3 (TC0Frege.phpSizeBound n) ∧
    (∃ L : List (PHP.DMFormula (Fin (n + 1) × Fin n)),
      PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map PHP.DMFormula.ofClause) L ∧
      .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      1 < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) / 64) ∧
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) / 64) ≤ PHP.DMFrege.proofSize L) := by
  intro n
  have hunsat : ¬ (CNF.pigeonhole (n + 1) n).Satisfiable :=
    mt CNF.satisfiable_pigeonhole_iff.mp (by omega)
  obtain ⟨_, ls, hls, hnil, -⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.mpr hunsat
  obtain ⟨L, hL, hmem, hdep, -⟩ := hls.dmFrege
  have ⟨hup, hlb⟩ := TC0Frege.stretchedExponential_separation_from_DMFrege 1 n
  have hpow : ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) = 64 := by
    have hn : (n : ℝ) = (64 : ℝ) ^ (8 : ℕ) := by norm_num [n]
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : 1 < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ 1 : ℝ))) / 64) := by
    rw [hpow]
    norm_num
  exact ⟨hup, ⟨L, hL, hmem [] hnil, hdep, hlt, hlb L hL (hmem [] hnil) hdep⟩⟩

/-- Polynomial upper-bound witness and asymptotic no-polynomial-simulation corollary on `PHP`. -/
example :
    PolynomiallyBounded TC0Frege.phpSizeBound ∧
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ m s, TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses m) 3 s →
        ∃ L : List (PHP.DMFormula (Fin (m + 1) × Fin m)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (m + 1) m).map PHP.DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ 2) ∧ PHP.DMFrege.proofSize L ≤ f s :=
  ⟨TC0Frege.polynomiallyBounded_phpSizeBound,
    TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole 2⟩

end CslibFrontierTests.Logics.Propositional.Frege.ThresholdFrege.Basic
end

/-! ## Logics/Propositional/Frege/TreeKEval.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Frege.TreeKEval

open Cslib.Logic.PL

/-- Checked two-premise resolvent witness for `CNF.IsProof.dmFrege`: the 3-line Resolution
refutation of `[[(0, true)], [(0, false)]]` translates into a depth-`1` `PHP.DMFrege` proof of
length at most `4 * 3 = 12` preserving all three translated lines (including `.or []`). -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    let ls : List (Clause (Fin 1)) := [[], [(0, false)], [(0, true)]]
    ∃ L, PHP.DMFrege.IsProof (φ.map PHP.DMFormula.ofClause) L ∧
      (∀ c ∈ ls, PHP.DMFormula.ofClause c ∈ L) ∧
      PHP.DMFormula.or [] ∈ L ∧
      (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 12 := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hres : φ.IsProof [[], [(0, false)], [(0, true)]] := by
    have h1 : φ.IsProof [[(0, true)]] := CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[(0, false)], [(0, true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [Clause.resolvent] using h2.resolvent 0
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  obtain ⟨L, hL, hmem, hdep, hlen⟩ := hres.dmFrege
  exact ⟨L, hL, hmem, hmem [] List.mem_cons_self, hdep, by simpa using hlen⟩

/-- Checked witness for `Frege.IsProof.toDMFrege` and `Frege.IsProof.toDMFrege_of_cnf`: a 5-line
alternation-depth-`≤ 1` Hilbert `Frege` refutation of `[[(0, true), (0, true)], [(0, false)]]`
(using a duplicate-literal clause to exercise `Clause.toFormula` deduplication vs `ofClause`, plus
`IsAxiom.dne` and two `mp` steps) translates into a depth-`≤ 2` `PHP.DMFrege` refutation with
explicit quadratic size bounds. -/
example :
    let Γ : CNF (Fin 1) := [[(0, true), (0, true)], [(0, false)]]
    let c₁ : Frege.Formula (Fin 1) := Clause.toFormula [(0, true), (0, true)]
    let c₂ : Frege.Formula (Fin 1) := Clause.toFormula [(0, false)]
    let ax : Frege.Formula (Fin 1) :=
      .imp (Proposition.neg (Proposition.neg (.atom 0))) (.atom 0)
    let L : List (Frege.Formula (Fin 1)) := [⊥, c₂, .atom 0, ax, c₁]
    (∃ L₁, PHP.DMFrege.IsProof
      ((Γ.map Clause.toFormula).map fun γ => .or [Frege.Formula.toDM γ]) L₁ ∧
      (∀ φ ∈ L, .or [Frege.Formula.toDM φ] ∈ L₁) ∧
      (∀ f ∈ L₁, f.depth ≤ 2) ∧ PHP.DMFrege.proofSize L₁ ≤ 8192 * (Frege.proofSize L) ^ 2) ∧
    (∃ L₂, PHP.DMFrege.IsProof (Γ.map PHP.DMFormula.ofClause) L₂ ∧
      PHP.DMFormula.or [] ∈ L₂ ∧
      (∀ f ∈ L₂, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L₂ ≤ 65536 * 3 * (Frege.proofSize L) ^ 2) := by
  let Γ : CNF (Fin 1) := [[(0, true), (0, true)], [(0, false)]]
  let c₁ : Frege.Formula (Fin 1) := Clause.toFormula [(0, true), (0, true)]
  let c₂ : Frege.Formula (Fin 1) := Clause.toFormula [(0, false)]
  let ax : Frege.Formula (Fin 1) :=
    .imp (Proposition.neg (Proposition.neg (.atom 0))) (.atom 0)
  have hc₁_eq : c₁ = Proposition.neg (Proposition.neg (.atom 0)) := rfl
  have hc₂_eq : c₂ = .imp (.atom 0) ⊥ := rfl
  have h1 : Frege.IsProof (Γ.map Clause.toFormula) [c₁] :=
    Frege.IsProof.nil.hyp List.mem_cons_self
  have h2 : Frege.IsProof (Γ.map Clause.toFormula) [ax, c₁] :=
    h1.ax (Frege.IsAxiom.dne (.atom 0))
  have h3 : Frege.IsProof (Γ.map Clause.toFormula) [.atom 0, ax, c₁] :=
    h2.mp (hc₁_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h4 : Frege.IsProof (Γ.map Clause.toFormula) [c₂, .atom 0, ax, c₁] :=
    h3.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have h5 : Frege.IsProof (Γ.map Clause.toFormula) [⊥, c₂, .atom 0, ax, c₁] :=
    h4.mp (List.mem_cons_of_mem _ List.mem_cons_self) (hc₂_eq ▸ List.mem_cons_self)
  have hdep : ∀ φ ∈ [⊥, c₂, .atom 0, ax, c₁], Frege.Formula.altDepth φ ≤ 1 := by
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · simp [Frege.Formula.altDepth]
    · exact Frege.Formula.altDepth_toFormula_clause_le _
    · simp [Frege.Formula.altDepth]
    · have hax : Frege.Formula.toDM ax = .or [.lit 0 false, .lit 0 true] := by
        simp [ax, Frege.Formula.toDM, PHP.DMFormula.mkImp, PHP.DMFormula.mkOr,
          PHP.DMFormula.flattenOr, PHP.DMFormula.disjuncts]
      rw [Frege.Formula.altDepth, hax]
      refine PHP.DMFormula.depth_or_le fun g hg => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp
    · exact Frege.Formula.altDepth_toFormula_clause_le _
  have hw : ∀ c ∈ Γ, c.length ≤ 2 := by
    intro c hc
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  exact ⟨h5.toDMFrege hdep, h5.toDMFrege_of_cnf List.mem_cons_self hdep hw⟩

/-- Boundary checks for uncollapsed syntactic gate depth (`DMFormula.depth`),
`listDepth_cons`/`listDepth_nil`, and flattened `Formula.altDepth` under ordinary `import`. -/
example :
    let f : PHP.DMFormula (Fin 2) := .or [.lit 0 true, .and [.lit 1 false, .lit 0 false]]
    let nested : PHP.DMFormula (Fin 2) := .or [.or [.lit 0 true]]
    let g : Frege.Formula (Fin 2) := .or (.or (.atom 0) (.atom 1)) (.atom 0)
    PHP.DMFormula.listDepth ([] : List (PHP.DMFormula (Fin 2))) = 0 ∧
    PHP.DMFormula.listDepth [.lit (0 : Fin 2) true, f] = 2 ∧
    nested.depth = 2 ∧
    Frege.Formula.altDepth g = 1 := by
  simp [Frege.Formula.altDepth, Frege.Formula.toDM, PHP.DMFormula.mkOr,
    PHP.DMFormula.flattenOr, PHP.DMFormula.disjuncts,
    PHP.DMFormula.depth_or_cons, PHP.DMFormula.depth_and_cons]

end CslibFrontierTests.Logics.Propositional.Frege.TreeKEval
end

/-! ## Logics/Propositional/Frege/TseitinUpperBound.lean -/

section
namespace CslibFrontierTests.FregeTseitinUpperBound

open Finset Cslib Cslib.Logic.PL Cslib.Logic.PL.Frege

/-- Concrete Tseitin `Frege` and `EF` witnesses across the single-vertex (`k = 0, m = 0`),
self-loop plus parallel edges (`k = 2`), and odd-charged triangle `K₃` boundary cases sharing one
uniform `C : ℕ`, with explicit `Multigraph.incidence` loop-exclusion check. -/
example :
    let ends0 : Fin 0 → Sym2 (Fin 1) := Fin.elim0
    let χ0 : Fin 1 → Bool := ![true]
    let endsLoop : Fin 3 → Sym2 (Fin 2) := ![s(0, 0), s(0, 1), s(0, 1)]
    let χLoop : Fin 2 → Bool := ![true, false]
    let endsTri : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(1, 2), s(2, 0)]
    let χTri : Fin 3 → Bool := ![true, false, false]
    (∀ v : Fin 2, #(Multigraph.incidence endsLoop v) = 2) ∧
    ∃ C : ℕ,
      (∃ L, Frege.IsProof ((CNF.tseitinFormula ends0 χ0).map Clause.toFormula) L ∧
        (⊥ : Formula (Fin 0)) ∈ L ∧
        L.length ≤ C * 2 * 2 * 1 ∧ Frege.proofSize L ≤ C * 2 * 2 * 1) ∧
      (∃ L, Frege.IsProof ((CNF.tseitinFormula endsLoop χLoop).map Clause.toFormula) L ∧
        (⊥ : Formula (Fin 3)) ∈ L ∧
        L.length ≤ C * 3 * (2 ^ 2 * 3 + 1) * 4 ∧
        Frege.proofSize L ≤ C * 3 * (2 ^ 2 * 3 + 1) * 4 ^ 4) ∧
      (∃ L, Frege.IsProof ((CNF.tseitinFormula endsTri χTri).map Clause.toFormula) L ∧
        (⊥ : Formula (Fin 3)) ∈ L ∧
        L.length ≤ C * 4 * (2 ^ 2 * 3 + 1) * 4 ∧
        Frege.proofSize L ≤ C * 4 * (2 ^ 2 * 3 + 1) * 4 ^ 4) ∧
      EF.RefutableInSize ((CNF.tseitinFormula endsTri χTri).map Clause.toFormula)
        (C * 4 * (2 ^ 2 * 3 + 1) * 4 ^ 4) := by
  intro ends0 χ0 endsLoop χLoop endsTri χTri
  have hincLoop : ∀ v : Fin 2, #(Multigraph.incidence endsLoop v) = 2 := fun v => by
    fin_cases v <;> decide
  have hdeg0 : ∀ v : Fin 1, #(Multigraph.incidence ends0 v) ≤ 0 := fun v => by
    fin_cases v; decide
  have hdegLoop : ∀ v : Fin 2, #(Multigraph.incidence endsLoop v) ≤ 2 := fun v =>
    (hincLoop v).le
  have hdegTri : ∀ v : Fin 3, #(Multigraph.incidence endsTri v) ≤ 2 := fun v => by
    fin_cases v <;> decide
  have hχ0 : parityOn (univ : Finset (Fin 1)) χ0 = true := by decide
  have hχLoop : parityOn (univ : Finset (Fin 2)) χLoop = true := by decide
  have hχTri : parityOn (univ : Finset (Fin 3)) χTri = true := by decide
  obtain ⟨C, hC⟩ := Frege.exists_isProof_bot_tseitinFormula
  obtain ⟨L0, hL0, hbot0, hlen0, hsym0⟩ := hC ends0 χ0 hdeg0 hχ0
  obtain ⟨LL, hLL, hbotL, hlenL, hsymL⟩ := hC endsLoop χLoop hdegLoop hχLoop
  obtain ⟨LT, hLT, hbotT, hlenT, hsymT⟩ := hC endsTri χTri hdegTri hχTri
  simp only [Fintype.card_fin] at hlen0 hsym0 hlenL hsymL hlenT hsymT
  refine ⟨hincLoop, C, ⟨L0, hL0, hbot0, hlen0, hsym0⟩, ⟨LL, hLL, hbotL, hlenL, hsymL⟩,
    ⟨LT, hLT, hbotT, hlenT, hsymT⟩, (hLT.toEF ⊥).derivableInSize hbotT hsymT⟩

/-- Uniform `Frege`/`EF` vs. `Resolution` expander separation for all `n ≥ 4392000` behind shared
polynomial constants `C_line, C_sym`. -/
theorem expander_separation_at_threshold :
    ∃ C_line C_sym : ℕ, ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∃ L, Frege.IsProof (φ.map Clause.toFormula) L ∧ (⊥ : Formula (Fin m)) ∈ L ∧
        L.length ≤ C_line * n ^ 2 ∧ Frege.proofSize L ≤ C_sym * n ^ 5) ∧
      EF.RefutableInSize (φ.map Clause.toFormula) (C_sym * n ^ 5) ∧
      (∀ s, φ.RefutableInSize s → Real.exp ((n : ℝ) / (960 * 36000 ^ 2)) ≤ s) :=
  CNF.exists_expander_tseitin_frege_poly_and_resolution_exp

end CslibFrontierTests.FregeTseitinUpperBound
end

/-! ## Logics/Propositional/ExtendedFrege/Pigeonhole.lean (quantitative separation) -/

section
namespace CslibFrontierTests.ExtendedFregePigeonhole

open Cslib.Logic.PL

example :
    ¬ ((CNF.pigeonhole 3 2).relabel
        (Sum.inl : Fin 3 × Fin 2 → (Fin 3 × Fin 2) ⊕ ℕ)).Satisfiable :=
  CNF.not_satisfiable_of_ef (EF.refutableInSize_pigeonhole_succ 2)

example {f : ℕ → ℕ}
    (hf : ∀ s, EF.RefutableInSize
        (((CNF.pigeonhole 241 240).relabel
            (Sum.inl : Fin 241 × Fin 240 → (Fin 241 × Fin 240) ⊕ ℕ)).map
          Clause.toFormula) s →
      ((CNF.pigeonhole 241 240).relabel
          (Sum.inl : Fin 241 × Fin 240 → (Fin 241 × Fin 240) ⊕ ℕ)).RefutableInSize (f s)) :
    2 ^ 10 ≤ f (EF.cookSizeBound 240) :=
  EF.two_pow_le_of_forall_refutableInSize_pigeonhole hf

end CslibFrontierTests.ExtendedFregePigeonhole
end

/-! ## Logics/Propositional/ExtendedFrege/Reflection.lean -/

section
namespace CslibFrontierTests.ExtendedFregeReflection

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL

/-- Positive witness: `EF.resVerifierCircuitFamily` is an explicit `EF.VerifierCircuitFamily` for
`Resolution.proofSystem` admitting polynomial-size `EF` reflection proofs. -/
example : EF.HasPolyReflection EF.resVerifierCircuitFamily :=
  EF.hasPolyReflection_resVerifierCircuitFamily

private noncomputable def replaceZeroSliceCircuit {P : ProofSystem encCNF UNSAT}
    (V : EF.VerifierCircuitFamily P) (n m L : ℕ) :
    Circuit Boolean.signature (2 * m * n + L) 1 :=
  match m with
  | 0 => Circuit.oneGate (Boolean.Op.const false) Fin.elim0
  | m' + 1 => V.circuit n (m' + 1) L

private theorem replaceZeroSlice_size_le {P : ProofSystem encCNF UNSAT}
    (V : EF.VerifierCircuitFamily P) (n m L : ℕ) :
    (replaceZeroSliceCircuit V n m L).size ≤ (V.sizePoly + 1).eval (n + m + L) := by
  cases m with
  | zero =>
    simp [replaceZeroSliceCircuit, Circuit.oneGate]
  | succ m' =>
    have h := V.size_le n (m' + 1) L
    simp only [replaceZeroSliceCircuit, Polynomial.eval_add, Polynomial.eval_one]
    omega

private theorem replaceZeroSlice_sound {P : ProofSystem encCNF UNSAT}
    (V : EF.VerifierCircuitFamily P) (n m L : ℕ) :
    EF.IsSoundVerifierCircuit n m L (replaceZeroSliceCircuit V n m L) := by
  cases m with
  | zero =>
    intro _ _ h
    simp [replaceZeroSliceCircuit, Circuit.eval_oneGate, Boolean.interpretation] at h
  | succ m' => exact V.sound n (m' + 1) L

private theorem replaceZeroSlice_complete {P : ProofSystem encCNF UNSAT}
    (V : EF.VerifierCircuitFamily P) (n m : ℕ) (π : List Bool)
    (hlen : (P π).compact.length = m) (hvars : ∀ v ∈ (P π).compact.vars, v < n) :
    ∃ (L : ℕ) (w : Cslib.BitString L), L ≤ V.witnessPoly.eval (n + m + π.length) ∧
      (replaceZeroSliceCircuit V n m L).eval Boolean.interpretation
        (Fin.append (EF.cnfMatrixBits n m (P π).compact) w) 0 = true := by
  cases m with
  | zero =>
    exfalso
    refine (CNF.satisfiable_compact (P π)).not.2 (P.mem π) ⟨fun _ => false, ?_⟩
    rw [List.length_eq_zero_iff.1 hlen]
    rfl
  | succ m' => exact V.complete n (m' + 1) π hlen hvars

/-- Boundary witness for `EF.VerifierCircuitFamily`: replacing the `m = 0` slice of any
`V : EF.VerifierCircuitFamily P` by the constant-`false` single-gate circuit
`Circuit.oneGate (.const false) Fin.elim0` preserves `EF.VerifierCircuitFamily P`, demonstrating
that `VerifierCircuitFamily.complete` leaves `m = 0` unconstrained. -/
private noncomputable def replaceZeroSlice {P : ProofSystem encCNF UNSAT}
    (V : EF.VerifierCircuitFamily P) : EF.VerifierCircuitFamily P where
  circuit := replaceZeroSliceCircuit V
  sizePoly := V.sizePoly + 1
  witnessPoly := V.witnessPoly
  size_le := replaceZeroSlice_size_le V
  sound := replaceZeroSlice_sound V
  complete := replaceZeroSlice_complete V

example (n L : ℕ) :
    (replaceZeroSlice EF.resVerifierCircuitFamily).circuit n 0 L =
      Circuit.oneGate (Boolean.Op.const false) Fin.elim0 :=
  rfl

end CslibFrontierTests.ExtendedFregeReflection
end
