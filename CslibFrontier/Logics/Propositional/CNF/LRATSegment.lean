/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.LRATKernel

/-! # Checking an LRAT certificate in segments

`Cslib.Logic.PL.CNF.checkLRATKernel` checks a whole certificate in one evaluation, which `decide`
runs in one declaration. The kernel keeps every intermediate result of a declaration, so its memory
grows with the work of the whole certificate. This module checks a RUP certificate (RUP steps,
empty-clause steps and deletions) **in segments**, contiguous ranges of its steps, each in its own
declaration, and composes the results.

The facts passed between segments are entailments: `Cslib.Logic.PL.CNF.Entails φ A` says that every
model of `φ` satisfies each clause of the list `A` of numbered clauses. A segment
(`Cslib.Logic.PL.CNF.checkSegment ins steps outs`) starts from the clauses `ins` that its hints
read, not the whole database, stored in the trie of `checkLRATKernel`; it checks its steps there as
`checkLRATKernel` does, deleting clauses when the certificate deletes them, and then finds the
clauses `outs` in the database it reached. If `φ` entails `ins`, it entails `outs`
(`Cslib.Logic.PL.CNF.Entails.of_checkSegment`). The clauses `outs` are those that later segments
read; a segment reaching the empty clause proves `φ` unsatisfiable
(`Cslib.Logic.PL.CNF.Entails.not_satisfiable`).

A segment's `ins` are chosen from the facts proved before it, concatenated
(`Cslib.Logic.PL.CNF.Entails.append`), by their numbers (`Cslib.Logic.PL.CNF.selectIds`,
`Cslib.Logic.PL.CNF.Entails.selectIds`), so the clauses of a declaration are those it reads. The
concatenation is best nested to the right, `A₁ ++ (A₂ ++ (A₃ ++ …))`: walking it then passes each
entry through one append, where a left-nested one passes it through all the later ones. Facts
about the formula itself come from any formula `ψ` whose clauses are clauses of `φ`, with the
clauses listed in order (`Cslib.Logic.PL.CNF.Entails.of_isSublist`): a caller can build `ψ` in
pieces, one declaration each, rather than build `φ` at all.

Numbers are labels only: a fact holds of the clauses it lists whatever their numbers, so an
untrusted generator chooses the segments, the clauses passed between them and their numbers, and a
wrong choice only makes a check fail.

## Main definitions

* `Cslib.Logic.PL.CNF.Entails`: entailment of numbered clauses.
* `Cslib.Logic.PL.CNF.runSegment`, `Cslib.Logic.PL.CNF.checkSegment`: a segment of RUP steps.
* `Cslib.Logic.PL.CNF.selectIds`: the clauses of a list with chosen numbers.

## Main results

* `Cslib.Logic.PL.CNF.Entails.of_checkSegment`: an accepted segment passes entailment on.
* `Cslib.Logic.PL.CNF.Entails.not_satisfiable`: a formula entailing the empty clause is
  unsatisfiable.
* `Cslib.Logic.PL.CNF.Entails.of_isSublist`: listed clauses of a formula are entailed.
-/

@[expose] public section

namespace Cslib.Logic.PL

open Std.Tactic.BVDecide (LRAT.IntAction)

namespace CNF

/-- **`φ` entails the numbered clauses `A`**: every model of `φ` satisfies every clause of `A`. -/
def Entails (φ : CNF ℕ) (A : List (ℕ × Clause ℕ)) : Prop :=
  ∀ σ, φ.eval σ = true → ∀ e ∈ A, e.2.eval σ = true

/-- The entries of `A` with the numbers `ids`, for `ids` in the order of `A`: the list is walked
once, skipping entries until the next number is found. -/
def selectIds : List (ℕ × Clause ℕ) → List ℕ → List (ℕ × Clause ℕ)
  | [], _ => []
  | _, [] => []
  | e :: A, i :: is => if e.1 = i then e :: selectIds A is else selectIds A (i :: is)

/-- The steps of a segment on a clause database: RUP steps and empty-clause steps add their
clause after checking it as `CNF.checkLRATKernel` does, deletions delete, and a RAT step, or a
failed check, gives `none`. -/
def runSegment : ClauseTrie → List LRAT.IntAction → Option ClauseTrie
  | db, [] => some db
  | db, .addEmpty id hints :: rest =>
    if propagateKernel db 0 hints.toList then runSegment (db.insert id (some [])) rest else none
  | db, .addRup id c hints :: rest =>
    if propagateKernel db (litMask ((Clause.ofDIMACS c.toList).map Std.Internal.Sat.Literal.negate))
        hints.toList then
      runSegment (db.insert id (some (Clause.ofDIMACS c.toList))) rest
    else none
  | db, .del ids :: rest => runSegment (db.eraseAll ids.toList) rest
  | _, .addRat .. :: _ => none

/-- **A segment of a certificate**: the steps `steps`, run on the trie of the clauses `ins`, are
accepted, and the database they reach holds the clauses `outs` under their numbers. -/
def checkSegment (ins : List (ℕ × Clause ℕ)) (steps : List LRAT.IntAction)
    (outs : List (ℕ × Clause ℕ)) : Bool :=
  match runSegment (ClauseTrie.ofList ins) steps with
  | some db => outs.all fun e => db.get e.1 == some e.2
  | none => false

/-! ### Soundness -/

/-- The steps of a segment keep the database true: every clause of the database they reach
holds under an assignment satisfying the database they start from. -/
private theorem eval_of_runSegment {σ : ℕ → Bool} {db db' : ClauseTrie}
    {steps : List LRAT.IntAction}
    (h : runSegment db steps = some db') (hdb : ∀ n c, db.get n = some c → c.eval σ = true) :
    ∀ n c, db'.get n = some c → c.eval σ = true := by
  have hins {db : ClauseTrie} (hdb : ∀ n c, db.get n = some c → c.eval σ = true) {id : ℕ}
      {c : Clause ℕ} (hc : c.eval σ = true) :
      ∀ n d, (db.insert id (some c)).get n = some d → d.eval σ = true := fun n d hd => by
    rw [ClauseTrie.get_insert] at hd
    split_ifs at hd
    exacts [Option.some.inj hd ▸ hc, hdb n d hd]
  fun_induction runSegment db steps with
  | case1 => exact Option.some.inj h ▸ hdb
  | case2 db id hints rest hp ih =>
    rw [propagateKernel_eq db _ (t := []) (fun l => by simp)] at hp
    exact (false_of_propagateWith hdb (trail := []) (by simp) hp).elim
  | case4 db id c hints rest hp ih =>
    rw [propagateKernel_eq db _ (testBit_litMask _)] at hp
    exact ih h (hins hdb (eval_of_propagateWith hdb hp))
  | case6 db ids rest ih =>
    refine ih h fun n c hc => hdb n c ?_
    rw [ClauseTrie.get_eraseAll] at hc
    split_ifs at hc
    exact hc
  | case3 | case5 | case7 => simp at h

namespace Entails

variable {φ : CNF ℕ} {A B : List (ℕ × Clause ℕ)}

/-- Facts about two lists give the fact about their concatenation. -/
theorem append (hA : Entails φ A) (hB : Entails φ B) : Entails φ (A ++ B) := fun σ hσ e he =>
  (List.mem_append.1 he).elim (hA σ hσ e) (hB σ hσ e)

/-- **The clauses chosen by number** from entailed clauses are entailed. -/
theorem selectIds (h : Entails φ A) (ids : List ℕ) : Entails φ (CNF.selectIds A ids) := by
  induction A generalizing ids with
  | nil => cases ids <;> exact fun _ _ _ he => nomatch he
  | cons a A ih =>
    have hA : Entails φ A := fun σ hσ e he => h σ hσ e (.tail _ he)
    rcases ids with _ | ⟨i, is⟩
    · exact fun _ _ _ he => nomatch he
    · simp only [CNF.selectIds]
      split_ifs
      · exact fun σ hσ e he => (List.mem_cons.1 he).elim (· ▸ h σ hσ a (.head _))
          (ih hA is σ hσ e)
      · exact ih hA _

/-- **An accepted segment passes entailment on**: if `φ` entails the clauses a segment starts
from, it entails the clauses it ends with. -/
theorem of_checkSegment {steps : List LRAT.IntAction} (h : checkSegment A steps B = true)
    (hA : Entails φ A) : Entails φ B := by
  intro σ hσ e he
  unfold checkSegment at h
  split at h
  · rename_i db hdb
    have hget := (List.all_eq_true.1 h) e he
    rw [beq_iff_eq] at hget
    refine eval_of_runSegment hdb (fun n c hc => ?_) e.1 e.2 hget
    rw [ClauseTrie.get_ofList] at hc
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 hc
    exact hA σ hσ (n, c) (by simp [hl])
  · simp at h

/-- **Listed clauses of the formula are entailed**: if every clause of `ψ` is a clause of `φ`,
the clauses of `A`, listed in the order of `ψ`, are entailed. -/
theorem of_isSublist {ψ : CNF ℕ} (hψ : ∀ c ∈ ψ, c ∈ φ)
    (h : (A.map Prod.snd).isSublist ψ = true) : Entails φ A := fun σ hσ _ he =>
  (CNF.eval_eq_true_iff σ φ).1 hσ _
    (hψ _ ((List.isSublist_iff_sublist.1 h).subset (List.mem_map_of_mem he)))

/-- **A formula entailing the empty clause is unsatisfiable.** -/
theorem not_satisfiable (h : Entails φ A) (he : (A.any fun e => e.2.isEmpty) = true) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨e, he, hnil⟩ := List.any_eq_true.1 he
  have := h σ hσ e he
  rw [List.isEmpty_iff.1 hnil] at this
  simp [Clause.eval] at this

end Entails

end CNF

end Cslib.Logic.PL
