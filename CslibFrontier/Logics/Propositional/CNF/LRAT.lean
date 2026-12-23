/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import Std.Tactic.BVDecide.LRAT.Actions
import CslibFrontier.Foundations.Data.List.Lookup

/-! # A kernel-reducible LRUP (RUP-only LRAT) checker

An LRAT certificate [Cruz-Filipe et al.][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017] refutes a
formula in conjunctive normal form by a sequence of steps, each adding a clause (by RUP or RAT),
adding the empty clause, or deleting clauses. Every clause has a number: the clauses of the formula
are numbered `1, 2, …` in order, and every added clause carries its own number. An added RUP clause
comes with *hints*, a list of numbers of clauses. Starting from the negation of the added clause,
the hinted clauses are visited in order. Each must have all but one of its literals false, and then
the remaining literal becomes true, except the last, which must have all its literals false. So the
added clause follows from the hinted clauses by unit propagation: it is a *RUP* clause.

`Cslib.Logic.PL.CNF.checkLRUP φ cert` checks the **RUP-only (LRUP) fragment** of LRAT in the format
of Lean core's `Std.Tactic.BVDecide.LRAT.IntAction`: literals are nonzero integers in DIMACS style,
so the variable `v` of `φ : CNF ℕ` is written `v + 1`, and is negated by negating the integer. It
accepts RUP steps, empty-clause steps and deletions, and **rejects every RAT step**. Full LRAT with
RAT steps is checked separately by `Cslib.Logic.PL.CNF.checkLRATRat` (alongside the kernel trie
checker `Cslib.Logic.PL.CNF.checkLRATKernel` and the array checker
`Cslib.Logic.PL.CNF.checkLRATFast`). Because RAT steps simulate Extended Resolution while RUP-only
certificates are polynomially equivalent to Resolution, the two checkers belong to exponentially
separated proof systems.

`checkLRUP` is written with structural recursion on lists, so the kernel can evaluate it and
`decide` proves that it accepts a given certificate. Lean core's `Std.Tactic.BVDecide.LRAT.check`
checks full LRAT in the same format, but the kernel cannot evaluate it, and it is only proved
sound, not complete.

A clause added by a RUP step holds under every assignment satisfying the clauses so far, so an
accepted LRUP certificate shows that the formula has no model
(`Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRUP`).

## Main definitions

* `Cslib.Logic.PL.Clause.ofDIMACS`: a clause from DIMACS integers.
* `Cslib.Logic.PL.Literal.toDIMACS`, `Cslib.Logic.PL.Clause.toDIMACS`: a literal and a clause as
  DIMACS integers, inverted by `Cslib.Logic.PL.Literal.ofDIMACS_toDIMACS` and
  `Cslib.Logic.PL.Clause.ofDIMACS_toDIMACS`.
* `Cslib.Logic.PL.Clause.residual`: what is left of a clause once its false literals are removed:
  nothing, one literal possibly repeated, or more.
* `Cslib.Logic.PL.CNF.propagateHints`: unit propagation along hints.
* `Cslib.Logic.PL.CNF.lrupHintCount`: the number of RUP and empty-clause hints of a certificate.
* `Cslib.Logic.PL.CNF.checkLRUP`: the RUP-only (LRUP) checker.

## Main results

* `Cslib.Logic.PL.CNF.propagateHints_cons_of_forall_ne`: a hinted clause whose literals other than
  `l` are false ends propagation successfully or propagates `l`.
* `Cslib.Logic.PL.CNF.eval_of_propagateWith`: a RUP clause holds, for any lookup of the hinted
  clauses.
* `Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRUP`: a formula with an accepted LRUP certificate is
  unsatisfiable.

## References

* [L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt, Jr., M. Kaufmann and P. Schneider-Kamp,
  *Efficient Certified RAT Verification*][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Std.Tactic.BVDecide (LRAT.IntAction)

/-- The literal named by a DIMACS integer: `v + 1` is the variable `v` and `-(v + 1)` its
negation; `0` names nothing. -/
def Literal.ofDIMACS (i : Int) : Option (Literal ℕ) :=
  if 0 < i then some (i.natAbs - 1, true)
  else if i < 0 then some (i.natAbs - 1, false)
  else none

/-- The clause named by a list of DIMACS integers. -/
def Clause.ofDIMACS (c : List Int) : Clause ℕ :=
  c.filterMap Literal.ofDIMACS

/-- The DIMACS integer of a literal: `v + 1` for the variable `v`, `-(v + 1)` for its negation. -/
def Literal.toDIMACS (l : Literal ℕ) : Int :=
  if l.2 then (l.1 : Int) + 1 else -((l.1 : Int) + 1)

/-- A clause as DIMACS integers. -/
def Clause.toDIMACS (c : Clause ℕ) : Array Int :=
  (c.map Literal.toDIMACS).toArray

/-- The DIMACS integer of the variable `v` has absolute value `v + 1`. -/
@[simp] theorem Literal.natAbs_toDIMACS (l : Literal ℕ) : l.toDIMACS.natAbs = l.1 + 1 := by
  rcases l with ⟨v, _ | _⟩ <;> grind [Literal.toDIMACS]

/-- **Reading the DIMACS integer of a literal gives it back.** -/
@[simp] theorem Literal.ofDIMACS_toDIMACS (l : Literal ℕ) :
    Literal.ofDIMACS l.toDIMACS = some l := by
  rcases l with ⟨v, _ | _⟩ <;> simp only [Literal.ofDIMACS, Literal.toDIMACS]
  all_goals split_ifs <;> grind

/-- Reading the DIMACS integers of a clause gives it back. -/
@[simp] theorem Clause.ofDIMACS_toDIMACS (c : Clause ℕ) :
    Clause.ofDIMACS c.toDIMACS.toList = c := by
  simp [Clause.ofDIMACS, Clause.toDIMACS, List.filterMap_map]

/-- What is left of a clause under the literals assumed true, once its false literals are
removed (`Cslib.Logic.PL.Clause.residual`). -/
inductive Clause.Residual where
  /-- Every literal of the clause is false. -/
  | empty
  /-- The literal `l`, possibly repeated: every literal of the clause but `l` is false, and `l` is
  not. -/
  | unit (l : Literal ℕ)
  /-- Two different literals of the clause are not false. -/
  | other

/-- **The residual of a clause** under the literals `t` assumed true: the literals of `c` whose
negation is not in `t`, classified as none (`empty`), one literal possibly repeated (`unit`), or
more (`other`). A literal repeated in the clause counts once. Unit propagation along hints
(`Cslib.Logic.PL.CNF.propagateWith`) reads every hinted clause through this classification. -/
def Clause.residual (c : Clause ℕ) (t : List (Literal ℕ)) : Clause.Residual :=
  match c.filter (fun l => !t.contains (Std.Internal.Sat.Literal.negate l)) with
  | [] => .empty
  | l :: ls => if ls.all (· == l) then .unit l else .other

/-- The residual of a clause is empty exactly when every literal of the clause is false. -/
theorem Clause.residual_eq_empty_iff {c : Clause ℕ} {t : List (Literal ℕ)} :
    c.residual t = .empty ↔ ∀ m ∈ c, Std.Internal.Sat.Literal.negate m ∈ t := by
  unfold residual
  split <;> try split_ifs
  all_goals grind [List.filter_eq_nil_iff]

/-- The residual of a clause is the unit `l` exactly when `l` is a literal of the clause that is
not false, and every other literal of the clause is false. -/
theorem Clause.residual_eq_unit_iff {c : Clause ℕ} {t : List (Literal ℕ)} {l : Literal ℕ} :
    c.residual t = .unit l ↔
      l ∈ c ∧ Std.Internal.Sat.Literal.negate l ∉ t ∧
        ∀ m ∈ c, m ≠ l → Std.Internal.Sat.Literal.negate m ∈ t := by
  unfold residual
  split
  · grind [List.filter_eq_nil_iff]
  · rename_i a as h
    have hmem (m) : m = a ∨ m ∈ as ↔ m ∈ c ∧ Std.Internal.Sat.Literal.negate m ∉ t := by
      simpa [← h] using (List.mem_cons (a := m) (b := a) (l := as)).symm
    split_ifs with hall
    · simp only [List.all_eq_true, beq_iff_eq] at hall
      grind
    · simp only [List.all_eq_true, beq_iff_eq, not_forall, exists_prop] at hall
      have := hmem a
      grind

/-- **A clause whose literals other than `l` are false** has an empty residual or the residual
`l`. -/
theorem Clause.residual_of_forall_ne {c : Clause ℕ} {t : List (Literal ℕ)} {l : Literal ℕ}
    (h : ∀ m ∈ c, m ≠ l → Std.Internal.Sat.Literal.negate m ∈ t) :
    c.residual t = .empty ∨ c.residual t = .unit l := by
  grind [residual_eq_empty_iff, residual_eq_unit_iff]

/-- The residual of a clause reads the assumed literals only through membership. -/
theorem Clause.residual_congr (c : Clause ℕ) {t t' : List (Literal ℕ)} (h : ∀ l, l ∈ t ↔ l ∈ t') :
    c.residual t = c.residual t' := by
  unfold residual
  rw [List.filter_congr (q := fun l => !t'.contains (Std.Internal.Sat.Literal.negate l))
    fun _ _ => by simp [h]]

/-- Unit propagation along hints, from the literals `trail` assumed true, reading the hinted
clauses with `lookup`. Each hinted clause must have every literal but one false under `trail`, and
that literal is added to `trail`; the run succeeds when a hinted clause has every literal false
(`Cslib.Logic.PL.Clause.residual`). The checker reads clauses from a list of numbered clauses
(`Cslib.Logic.PL.CNF.propagateHints`); a solver can read them from an index. -/
def CNF.propagateWith (lookup : ℕ → Option (Clause ℕ)) : List (Literal ℕ) → List ℕ → Bool
  | _, [] => false
  | trail, h :: hs =>
    match lookup h with
    | none => false
    | some c =>
      match c.residual trail with
      | .empty => true
      | .unit l => propagateWith lookup (l :: trail) hs
      | .other => false

/-- **One step of unit propagation along hints**: if every literal of the hinted clause other
than `l` is false, propagation succeeds, at once when `l` is also false or absent, and otherwise
when it succeeds from the trail extended by `l`. -/
theorem CNF.propagateWith_cons_of_forall_ne {lookup : ℕ → Option (Clause ℕ)}
    {t : List (Literal ℕ)} {h : ℕ} {hs : List ℕ} {c : Clause ℕ} {l : Literal ℕ}
    (hc : lookup h = some c) (hfalse : ∀ m ∈ c, m ≠ l → Std.Internal.Sat.Literal.negate m ∈ t)
    (hnext : l ∈ c → Std.Internal.Sat.Literal.negate l ∉ t →
      propagateWith lookup (l :: t) hs = true) :
    propagateWith lookup t (h :: hs) = true := by
  simp only [propagateWith, hc]
  rcases Clause.residual_of_forall_ne hfalse with hr | hr <;> rw [hr]
  exact hnext (Clause.residual_eq_unit_iff.1 hr).1 (Clause.residual_eq_unit_iff.1 hr).2.1

/-- **Unit propagation along hints** in a database of numbered clauses
(`Cslib.Logic.PL.CNF.propagateWith`), looking up the first clause of each number (`List.lookup`). -/
def CNF.propagateHints (db : List (ℕ × Clause ℕ)) : List (Literal ℕ) → List ℕ → Bool :=
  propagateWith (fun h => db.lookup h)

theorem CNF.propagateHints_nil (db : List (ℕ × Clause ℕ)) (t : List (Literal ℕ)) :
    propagateHints db t [] = false := rfl

/-- One step of unit propagation along hints in a database, by the residual of the hinted
clause. -/
theorem CNF.propagateHints_cons (db : List (ℕ × Clause ℕ)) (t : List (Literal ℕ)) (h : ℕ)
    (hs : List ℕ) :
    propagateHints db t (h :: hs) =
      match db.find? (·.1 == h) with
      | none => false
      | some e =>
        match e.2.residual t with
        | .empty => true
        | .unit l => propagateHints db (l :: t) hs
        | .other => false := by
  simp only [propagateHints, propagateWith, List.lookup_eq_map_find?, BEq.comm]
  cases db.find? (fun e => h == e.1) <;> rfl

/-- **One step of unit propagation along hints in a database**: if every literal of the hinted
clause other than `l` is false, propagation succeeds, at once when `l` is also false or absent,
and otherwise when it succeeds from the trail extended by `l`. -/
theorem CNF.propagateHints_cons_of_forall_ne {db : List (ℕ × Clause ℕ)} {t : List (Literal ℕ)}
    {h : ℕ} {hs : List ℕ} {e : ℕ × Clause ℕ} {l : Literal ℕ} (he : db.find? (·.1 == h) = some e)
    (hfalse : ∀ m ∈ e.2, m ≠ l → Std.Internal.Sat.Literal.negate m ∈ t)
    (hnext : l ∈ e.2 → Std.Internal.Sat.Literal.negate l ∉ t →
      propagateHints db (l :: t) hs = true) :
    propagateHints db t (h :: hs) = true :=
  propagateWith_cons_of_forall_ne (c := e.2)
    (by simpa [List.lookup_eq_map_find?, BEq.comm] using congrArg (Option.map Prod.snd) he)
    hfalse hnext

/-- The **number of RUP and empty-clause hints** of a certificate: the total length of the hint
lists of its RUP and empty-clause steps. `CNF.checkLRUP` reads no other hints and rejects RAT
steps. -/
def CNF.lrupHintCount : List LRAT.IntAction → ℕ
  | [] => 0
  | .addRup _ _ hints :: rest => hints.size + lrupHintCount rest
  | .addEmpty _ hints :: rest => hints.size + lrupHintCount rest
  | _ :: rest => lrupHintCount rest

/-- The RUP-only (LRUP) checker on a database of numbered clauses; RAT steps are rejected. -/
def CNF.checkLRUPAux : List (ℕ × Clause ℕ) → List LRAT.IntAction → Bool
  | _, [] => false
  | db, .addEmpty _ hints :: _ => propagateHints db [] hints.toList
  | db, .addRup id c hints :: rest =>
    propagateHints db ((Clause.ofDIMACS c.toList).map Std.Internal.Sat.Literal.negate)
      hints.toList &&
      checkLRUPAux ((id, Clause.ofDIMACS c.toList) :: db) rest
  | _, .addRat .. :: _ => false
  | db, .del ids :: rest => checkLRUPAux (db.filter fun e => !ids.toList.contains e.1) rest

/-- The numbered clauses the checker starts from: clause `i` of `φ` has the number `i + 1`. -/
def CNF.lratDB (φ : CNF ℕ) : List (ℕ × Clause ℕ) :=
  φ.zipIdx.map fun e => (e.2 + 1, e.1)

/-- **The LRUP (RUP-only LRAT) checker**: the clauses of `φ` are numbered from `1`, and the
certificate must reach an empty-clause step through RUP steps and deletions; RAT steps are
rejected (for full LRAT with RAT steps, see `Cslib.Logic.PL.CNF.checkLRATRat`). -/
def CNF.checkLRUP (φ : CNF ℕ) (cert : Array LRAT.IntAction) : Bool :=
  checkLRUPAux φ.lratDB cert.toList

/-- Unit propagation along hints reads the starting literals only through membership. -/
theorem CNF.propagateWith_congr (lookup : ℕ → Option (Clause ℕ)) :
    ∀ {t t' : List (Literal ℕ)}, (∀ l, l ∈ t ↔ l ∈ t') → ∀ hs : List ℕ,
      propagateWith lookup t hs = propagateWith lookup t' hs
  | _, _, _, [] => rfl
  | t, t', h, x :: hs => by
    simp only [propagateWith]
    cases lookup x <;> simp only [Clause.residual_congr _ h]
    cases Clause.residual _ t' <;>
      first | rfl | exact CNF.propagateWith_congr lookup (fun _ => by simp [h]) hs

/-- Unit propagation along hints reads the starting literals only through membership. -/
theorem CNF.propagateHints_congr (db : List (ℕ × Clause ℕ)) {t t' : List (Literal ℕ)}
    (h : ∀ l, l ∈ t ↔ l ∈ t') (hs : List ℕ) : propagateHints db t hs = propagateHints db t' hs :=
  CNF.propagateWith_congr _ h hs

/-! ### Soundness -/

/-- If unit propagation along hints succeeds, no assignment satisfying every clause the lookup
returns makes the starting literals true. -/
theorem CNF.false_of_propagateWith {lookup : ℕ → Option (Clause ℕ)} {σ : ℕ → Bool}
    (hlookup : ∀ h c, lookup h = some c → c.eval σ = true) {trail : List (Literal ℕ)}
    (htrail : ∀ l ∈ trail, Literal.eval σ l = true) {hs : List ℕ}
    (h : propagateWith lookup trail hs = true) : False := by
  fun_induction propagateWith lookup trail hs with
  | case1 | case2 | case5 => simp at h
  | case3 =>
    grind [Clause.eval_eq_true_iff, Clause.residual_eq_empty_iff, Literal.eval,
      Std.Internal.Sat.Literal.negate]
  | case4 _ _ _ _ _ _ _ ih =>
    exact ih (by grind [Clause.eval_eq_true_iff, Clause.residual_eq_unit_iff, Literal.eval,
      Std.Internal.Sat.Literal.negate]) h

/-- **A RUP clause holds**: if unit propagation along hints from its negation succeeds, every
assignment satisfying every clause the lookup returns satisfies it. -/
theorem CNF.eval_of_propagateWith {lookup : ℕ → Option (Clause ℕ)} {σ : ℕ → Bool}
    (hlookup : ∀ h c, lookup h = some c → c.eval σ = true) {c : Clause ℕ} {hs : List ℕ}
    (h : propagateWith lookup (c.map Std.Internal.Sat.Literal.negate) hs = true) :
    c.eval σ = true := by
  by_contra hne
  exact false_of_propagateWith hlookup
    (by grind [Clause.eval, List.any_eq_true, Literal.eval_negate]) h

/-- An assignment satisfying a database satisfies the clause it looks up for each number. -/
private theorem eval_of_lookup {db : List (ℕ × Clause ℕ)} {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) (k : ℕ) (c : Clause ℕ) (hc : db.lookup k = some c) :
    c.eval σ = true :=
  match List.lookup_eq_some_iff.1 hc with | ⟨_, _, hl, _⟩ => hdb (k, c) (by simp [hl])

/-- If unit propagation along hints succeeds, no assignment satisfies the database and makes the
starting literals true. -/
theorem CNF.false_of_propagateHints {db : List (ℕ × Clause ℕ)} {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) {trail : List (Literal ℕ)}
    (htrail : ∀ l ∈ trail, Literal.eval σ l = true) {hs : List ℕ}
    (h : propagateHints db trail hs = true) : False :=
  CNF.false_of_propagateWith (eval_of_lookup hdb) htrail h

/-- **A RUP clause holds**: if unit propagation along hints from its negation succeeds, every
assignment satisfying the database satisfies it. -/
theorem CNF.eval_of_propagateHints {db : List (ℕ × Clause ℕ)} {σ : ℕ → Bool}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) {c : Clause ℕ} {hs : List ℕ}
    (h : propagateHints db (c.map Std.Internal.Sat.Literal.negate) hs = true) : c.eval σ = true :=
  CNF.eval_of_propagateWith (eval_of_lookup hdb) h

/-- If the LRUP checker accepts on a database, no assignment satisfies the database. -/
theorem CNF.false_of_checkLRUPAux {σ : ℕ → Bool} {db : List (ℕ × Clause ℕ)}
    (hdb : ∀ e ∈ db, e.2.eval σ = true) {cert : List LRAT.IntAction}
    (h : checkLRUPAux db cert = true) : False := by
  fun_induction checkLRUPAux db cert with
  | case1 | case4 => simp at h
  | case2 => exact false_of_propagateHints hdb (trail := []) (by simp) h
  | case3 _ _ _ _ _ ih =>
    have ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h
    exact ih (List.forall_mem_cons.2 ⟨eval_of_propagateHints hdb h1, hdb⟩) h2
  | case5 _ _ _ ih => exact ih (by grind) h

/-- **A formula with an accepted LRUP (RUP-only LRAT) certificate is unsatisfiable.** -/
theorem CNF.not_satisfiable_of_checkLRUP {φ : CNF ℕ} {cert : Array LRAT.IntAction}
    (h : φ.checkLRUP cert = true) : ¬ φ.Satisfiable :=
  fun ⟨_, hσ⟩ => false_of_checkLRUPAux (fun _ he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact (CNF.eval_eq_true_iff _ _).1 hσ _
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hp))) h

end Cslib.Logic.PL
