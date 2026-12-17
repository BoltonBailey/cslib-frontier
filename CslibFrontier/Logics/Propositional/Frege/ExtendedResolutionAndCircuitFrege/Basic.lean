/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Fin.Basic

/-!
# Tseitin Extended Resolution and Circuit Frege

Core definitions, soundness, inclusion from Resolution, and completeness for Tseitin's Extended
Resolution (`ER`) [Tseitin1983] and extension-free DAG Circuit Frege (`CF`)
[Krajicek1995, Jerabek2004], strictly free of `Real`, `Complex`, and `noncomputable`
(`assert_not_exists Real`, `assert_not_exists Complex`).

## Main definitions

* `Cslib.Logic.PL.ER.ExtDef`: Tseitin conjunction extension definition over `V ⊕ ℕ`.
* `Cslib.Logic.PL.ER.ExtDef.clauses`: the three CNF defining clauses of a Tseitin extension.
* `Cslib.Logic.PL.ER.ValidExtSeq`: reverse-chronological freshness predicate for `ER` extensions.
* `Cslib.Logic.PL.ER.RefutableInSize`: size-bounded Extended Resolution refutability.
* `Cslib.Logic.PL.CF.PropGate`: gate of an acyclic propositional formula circuit.
* `Cslib.Logic.PL.CF.PropCircuit`: acyclic propositional formula DAG.
* `Cslib.Logic.PL.CF.PropCircuit.gateCount`: total number of gates in a propositional circuit.
* `Cslib.Logic.PL.CF.PropCircuit.wireFormula`: syntactic formula unfolding of a circuit wire.
* `Cslib.Logic.PL.CF.PropCircuit.toFormula`: output formula represented by a propositional circuit.
* `Cslib.Logic.PL.CF.dagSize`: total DAG gate count across a Circuit Frege derivation.
* `Cslib.Logic.PL.CF.IsProof`: extension-free DAG Circuit Frege derivations.
* `Cslib.Logic.PL.CF.RefutableInSize`: DAG-size-bounded Circuit Frege refutability.

## Main results

* `Cslib.Logic.PL.ER.RefutableInSize.not_satisfiable`: soundness of Extended Resolution.
* `Cslib.Logic.PL.ER.RefutableInSize.of_resolution`: factor-`1` inclusion `Resolution ≤ ER`.
* `Cslib.Logic.PL.ER.exists_refutableInSize_iff_not_satisfiable`: refutational completeness of `ER`.
* `Cslib.Logic.PL.CF.RefutableInSize.not_exists_eval`: soundness of Circuit Frege.

## Implementation notes

* `ER` extension atoms live in the `Sum.inr` copy of `ℕ` inside `V ⊕ ℕ` so that original CNF
  variables `V` remain isolated under `Sum.inl`.
* `ValidExtSeq` is reverse-chronological (newest extension at the head) to match list-based
  proof conventions in `Cslib.Logic.PL.CNF.IsProof` and `Cslib.Logic.PL.EF.IsProof`.
* `CF.PropCircuit` stores wires topologically (`k : Fin (lastIdx + 1)`) so acyclicity is
  enforced structurally by the `Fin k.val` child indices of each `PropGate`.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*, Section 4][CookReckhow1979]
* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 4.5][Krajicek1995]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### Tseitin's Extended Resolution (`ER`) -/

namespace ER

/-- Tseitin extension definition introducing fresh atom `Sum.inr idx ↔ (lhs ∧ rhs)` over `V ⊕ ℕ`. -/
structure ExtDef (V : Type*) where
  /-- Fresh extension index in the `ℕ` summand of `V ⊕ ℕ`. -/
  idx : ℕ
  /-- Left input literal of the conjunction. -/
  lhs : Literal (V ⊕ ℕ)
  /-- Right input literal of the conjunction. -/
  rhs : Literal (V ⊕ ℕ)

/-- The three defining clauses of `Sum.inr d.idx ↔ (d.lhs ∧ d.rhs)`. -/
@[expose] def ExtDef.clauses (d : ExtDef V) : CNF (V ⊕ ℕ) :=
  [[(.inr d.idx, false), d.lhs],
   [(.inr d.idx, false), d.rhs],
   [(.inr d.idx, true), d.lhs.negate, d.rhs.negate]]

/-- Reverse-chronological freshness predicate on a list of Tseitin extensions. -/
inductive ValidExtSeq : List (ExtDef V) → Prop where
  /-- Empty extension sequence. -/
  | nil : ValidExtSeq []
  /-- Extend `ds` with fresh `Sum.inr d.idx` absent from `d.lhs`, `d.rhs`, and all of `ds`. -/
  | cons {d : ExtDef V} {ds : List (ExtDef V)} (hds : ValidExtSeq ds)
      (hl : d.lhs.1 ≠ .inr d.idx) (hr : d.rhs.1 ≠ .inr d.idx)
      (hprev : ∀ e ∈ ds, e.idx ≠ d.idx ∧ e.lhs.1 ≠ .inr d.idx ∧ e.rhs.1 ≠ .inr d.idx) :
      ValidExtSeq (d :: ds)

/-- `φ : CNF V` has an Extended Resolution refutation with total extension-definition and
resolution-line count `ds.length + ls.length ≤ s`. -/
@[expose] def RefutableInSize [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ds : List (ExtDef V)) (ls : List (Clause (V ⊕ ℕ))),
    ValidExtSeq ds ∧
      (φ.relabel (Sum.inl : V → V ⊕ ℕ) ++ ds.flatMap ExtDef.clauses).IsProof ls ∧
      [] ∈ ls ∧ ds.length + ls.length ≤ s

private theorem eval_extDef_clauses (d : ExtDef V) (σ : V ⊕ ℕ → Bool) :
    d.clauses.eval σ =
      ((!σ (.inr d.idx) || d.lhs.eval σ) && (!σ (.inr d.idx) || d.rhs.eval σ) &&
        (σ (.inr d.idx) || !d.lhs.eval σ || !d.rhs.eval σ)) := by
  simp [ExtDef.clauses, Bool.and_assoc, Bool.or_assoc]

private theorem eval_extDef_clauses_update [DecidableEq V] (d : ExtDef V) (σ : V ⊕ ℕ → Bool)
    (hl : d.lhs.1 ≠ .inr d.idx) (hr : d.rhs.1 ≠ .inr d.idx) :
    d.clauses.eval (Function.update σ (.inr d.idx) (d.lhs.eval σ && d.rhs.eval σ)) = true := by
  set τ := Function.update σ (.inr d.idx) (d.lhs.eval σ && d.rhs.eval σ)
  have hτl : d.lhs.eval τ = d.lhs.eval σ := by
    simp only [Literal.eval, τ, Function.update_of_ne hl]
  have hτr : d.rhs.eval τ = d.rhs.eval σ := by
    simp only [Literal.eval, τ, Function.update_of_ne hr]
  have hτi : τ (.inr d.idx) = (d.lhs.eval σ && d.rhs.eval σ) := by
    simp only [τ, Function.update_self]
  rw [eval_extDef_clauses, hτl, hτr, hτi]
  cases d.lhs.eval σ <;> cases d.rhs.eval σ <;> rfl

private theorem eval_extDef_clauses_congr (d : ExtDef V) {σ τ : V ⊕ ℕ → Bool}
    (hi : σ (.inr d.idx) = τ (.inr d.idx)) (hl : σ d.lhs.1 = τ d.lhs.1)
    (hr : σ d.rhs.1 = τ d.rhs.1) : d.clauses.eval σ = d.clauses.eval τ := by
  have hle : d.lhs.eval σ = d.lhs.eval τ := by
    simp only [Literal.eval, hl]
  have hre : d.rhs.eval σ = d.rhs.eval τ := by
    simp only [Literal.eval, hr]
  rw [eval_extDef_clauses, eval_extDef_clauses, hi, hle, hre]

private theorem exists_eval_validExtSeq {ds : List (ExtDef V)}
    (hds : ValidExtSeq ds) (σ : V → Bool) :
    ∃ τ : V ⊕ ℕ → Bool, (∀ v : V, τ (.inl v) = σ v) ∧
      CNF.eval τ (ds.flatMap ExtDef.clauses) = true := by
  classical
  induction hds with
  | nil =>
    exact ⟨Sum.elim σ (fun _ => false), fun _ => rfl, rfl⟩
  | @cons d ds _ hl hr hprev ih =>
    obtain ⟨τ, hagree, hsat⟩ := ih
    let τ' := Function.update τ (.inr d.idx) (d.lhs.eval τ && d.rhs.eval τ)
    refine ⟨τ', fun v => ?_, ?_⟩
    · simp only [τ', Function.update_of_ne Sum.inl_ne_inr, hagree v]
    · rw [List.flatMap_cons, CNF.eval_append, Bool.and_eq_true]
      refine ⟨eval_extDef_clauses_update d τ hl hr, ?_⟩
      rw [CNF.eval_flatMap_eq_true_iff] at hsat ⊢
      intro e he
      obtain ⟨hidx, hel, her⟩ := hprev e he
      have hcongr := eval_extDef_clauses_congr e (σ := τ') (τ := τ)
        (Function.update_of_ne (fun h => hidx (Sum.inr.inj h)) _ _)
        (Function.update_of_ne hel _ _)
        (Function.update_of_ne her _ _)
      rw [hcongr]
      exact hsat e he

private theorem isProof_relabel_inl [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    (φ.relabel (Sum.inl : V → V ⊕ ℕ)).IsProof (ls.map (Clause.relabel Sum.inl)) := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih =>
    exact ih.mem (List.mem_map_of_mem hc)
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    rw [List.map_cons, Clause.relabel_resolvent Sum.inl_injective]
    exact ih.resolvent (.inl v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩) (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)

/-- **Soundness of Extended Resolution**: an `ER` refutation rules out satisfying assignments. -/
theorem RefutableInSize.not_satisfiable [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : RefutableInSize φ s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ds, ls, hds, hls, hnil, -⟩ := h
  obtain ⟨τ, hagree, hsat⟩ := exists_eval_validExtSeq hds σ
  have hcomp : τ ∘ Sum.inl = σ := funext hagree
  have hsatφ : (φ.relabel Sum.inl).eval τ = true := by
    rw [CNF.eval_relabel, hcomp]
    exact hσ
  have hsatall : (φ.relabel Sum.inl ++ ds.flatMap ExtDef.clauses).eval τ = true := by
    rw [CNF.eval_append, hsatφ, hsat]
    rfl
  exact (hls.derives hnil).not_satisfiable ⟨τ, hsatall⟩

/-- Factor-`1` inclusion `Resolution ≤ ER`: every resolution refutation is an `ER` refutation of
the same size with no extension definitions. -/
theorem RefutableInSize.of_resolution [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) : RefutableInSize φ s := by
  obtain ⟨ls, hls, hnil, hlen⟩ := h
  refine ⟨[], ls.map (Clause.relabel Sum.inl), .nil, ?_, ?_, ?_⟩
  · simpa only [List.flatMap_nil, List.append_nil] using isProof_relabel_inl hls
  · exact List.mem_map.2 ⟨[], hnil, rfl⟩
  · simpa only [List.length_nil, zero_add, List.length_map] using hlen

/-- **Soundness and refutational completeness of Extended Resolution**: a CNF admits an `ER`
refutation if and only if it is unsatisfiable. -/
theorem exists_refutableInSize_iff_not_satisfiable [DecidableEq V] {φ : CNF V} :
    (∃ s : ℕ, RefutableInSize φ s) ↔ ¬ φ.Satisfiable := by
  refine ⟨fun ⟨_, hs⟩ => hs.not_satisfiable, fun hunsat => ?_⟩
  obtain ⟨s, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
  exact ⟨s, RefutableInSize.of_resolution hs⟩

end ER

/-! ### Extension-Free DAG Circuit Frege (`CF`) -/

namespace CF

/-- Gate of an acyclic propositional formula circuit over `{⊥, ∧, ∨, →}` at wire index `k`. -/
inductive PropGate (V : Type*) (k : ℕ) where
  /-- Constant falsity gate `⊥`. -/
  | falsum : PropGate V k
  /-- Input atom gate `v : V`. -/
  | atom (v : V) : PropGate V k
  /-- Conjunction gate over earlier wires `i, j : Fin k`. -/
  | and (i j : Fin k) : PropGate V k
  /-- Disjunction gate over earlier wires `i, j : Fin k`. -/
  | or (i j : Fin k) : PropGate V k
  /-- Implication gate over earlier wires `i, j : Fin k`. -/
  | imp (i j : Fin k) : PropGate V k

/-- Acyclic propositional formula DAG with `lastIdx + 1` gates evaluated at `Fin.last lastIdx`. -/
structure PropCircuit (V : Type*) where
  /-- Index of the output gate (`gateCount = lastIdx + 1`). -/
  lastIdx : ℕ
  /-- Topological gate assignment at each wire `k : Fin (lastIdx + 1)`. -/
  gate : (k : Fin (lastIdx + 1)) → PropGate V k.val

/-- Total number of gates in `C : PropCircuit V`. -/
@[expose] def PropCircuit.gateCount (C : PropCircuit V) : ℕ := C.lastIdx + 1

/-- Syntactic formula unfolding of wire `k` of `C`. -/
@[expose] def PropCircuit.wireFormula (C : PropCircuit V) (k : Fin (C.lastIdx + 1)) :
    Frege.Formula V :=
  match C.gate k with
  | .falsum => ⊥
  | .atom v => .atom v
  | .and i j => .and
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .or i j => .or
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .imp i j => .imp
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Output formula represented by `C : PropCircuit V`. -/
@[expose] def PropCircuit.toFormula (C : PropCircuit V) : Frege.Formula V :=
  C.wireFormula (Fin.last C.lastIdx)

/-- Total DAG gate count across a `Circuit Frege` derivation. -/
@[expose] def dagSize (cs : List (PropCircuit V)) : ℕ :=
  (cs.map PropCircuit.gateCount).sum

/-- Extension-free `Circuit Frege` derivations from `Γ` over unextended variables `V`. -/
inductive IsProof (Γ : List (Frege.Formula V)) : List (PropCircuit V) → Prop where
  /-- Empty derivation. -/
  | nil : IsProof Γ []
  /-- Introduce a circuit unfolding to a hypothesis in `Γ`. -/
  | hyp {cs : List (PropCircuit V)} {C : PropCircuit V}
      (h : IsProof Γ cs) (hC : C.toFormula ∈ Γ) : IsProof Γ (C :: cs)
  /-- Introduce a circuit unfolding to an instance of `Frege.IsAxiom`. -/
  | ax {cs : List (PropCircuit V)} {C : PropCircuit V}
      (h : IsProof Γ cs) (hC : Frege.IsAxiom C.toFormula) : IsProof Γ (C :: cs)
  /-- Modus ponens from earlier circuits `A` and `B` with `B.toFormula = (A → C)`. -/
  | mp {cs : List (PropCircuit V)} {A B C : PropCircuit V}
      (h : IsProof Γ cs) (hA : A ∈ cs) (hB : B ∈ cs)
      (himp : B.toFormula = Frege.Formula.imp A.toFormula C.toFormula) :
      IsProof Γ (C :: cs)

/-- `Γ` has a `Circuit Frege` refutation of total DAG gate size at most `s`. -/
@[expose] def RefutableInSize (Γ : List (Frege.Formula V)) (s : ℕ) : Prop :=
  ∃ cs : List (PropCircuit V),
    IsProof Γ cs ∧ (∃ C ∈ cs, C.toFormula = ⊥) ∧ dagSize cs ≤ s

private theorem IsProof.toFrege {Γ : List (Frege.Formula V)} {cs : List (PropCircuit V)}
    (h : IsProof Γ cs) : Frege.IsProof Γ (cs.map PropCircuit.toFormula) := by
  induction h with
  | nil => exact .nil
  | hyp _ hC ih => exact ih.hyp hC
  | ax _ hC ih => exact ih.ax hC
  | mp _ hA hB himp ih =>
    exact ih.mp (List.mem_map_of_mem hA) (himp ▸ List.mem_map_of_mem hB)

/-- **Soundness of Circuit Frege**: a `CF` refutation of `Γ` rules out any Boolean assignment
satisfying every formula of `Γ`. -/
theorem RefutableInSize.not_exists_eval {Γ : List (Frege.Formula V)} {s : ℕ}
    (h : RefutableInSize Γ s) : ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  obtain ⟨cs, hcs, ⟨C, hC, hbot⟩, -⟩ := h
  have hmem : (⊥ : Frege.Formula V) ∈ cs.map PropCircuit.toFormula :=
    List.mem_map.2 ⟨C, hC, hbot⟩
  have heval := hcs.toFrege.eval hσ _ hmem
  simp only [Proposition.eval_bot_bool, Bool.false_eq_true] at heval

end CF

end Cslib.Logic.PL
