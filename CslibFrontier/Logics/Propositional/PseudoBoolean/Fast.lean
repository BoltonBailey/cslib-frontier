/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Output
import CslibFrontier.Foundations.Data.Array.SetGrow
import Std.Data.HashSet

/-!
# A compiled VeriPB kernel checker

The reference checker `Cslib.Logic.PL.VeriPB.checkRed` is written for the kernel: its database
and core set are lists, so looking up a constraint scans the database and every deletion filters
it, and unit propagation keeps its trail as a list. `Cslib.Logic.PL.VeriPB.checkRedFast` checks
the same proofs with compiled data structures, and agrees with it on every input
(`Cslib.Logic.PL.VeriPB.checkRedFast_eq_checkRed`), so every soundness theorem of `checkRed`
applies to it unchanged.

* **The database and the core set** are each a private `DB`: an array indexed by constraint
  number holding the live constraint of each number, and a history list of the constraints in
  database order, deleted ones included. The represented list is the history filtered to the
  live numbers. A lookup reads the array, a
  deletion writes `none` into it, and an addition at a number above all others conses onto the
  history and writes the array. The history is filtered again once the deletions since the last
  filtering outnumber half the array.
* **The steps** `pol`, `rup`, `del`, `deld` and `delc`, which make up the proofs that solvers
  log, run on this representation (the private `stepTopFast`). Every other step
  materializes the represented state, runs the reference step `Cslib.Logic.PL.VeriPB.stepTop`
  and converts back, so its semantics is that of the reference by construction. That costs time
  linear in the database, as the reference step does anyway.
* **The cutting-planes rules** normalize in linear time: the private `toLinearFast` merges the
  terms on a variable through a hash map of positions instead of
  `Cslib.Logic.PL.PBConstr.insertCoeff`'s scan, and produces the same list. Saturation, division
  and weakening renormalize a constraint already in normal form, whose variables are distinct
  (`Cslib.Logic.PL.PBConstr.nodup_termVar_normalize`): there no terms merge, and the hash map
  is skipped.
* **Unit propagation** keeps its trail in a hash set and computes the slack once per
  constraint. Distinct deletion numbers are checked with a hash set.

Shared normal-form and total-assignment slack lemmas live in
`CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm`, which this module re-exports.

The proof is by a representation invariant on the compiled state, preserved by each step, as for
`Cslib.Logic.PL.CNF.checkLRATFast_eq_checkLRATRat`. The representation and the compiled steps are
private. The structures are updated in place when
uniquely referenced. That speed is measured, not proved.

**Compiled callers run it automatically**: `Cslib.Logic.PL.VeriPB.checkRed_eq_checkRedFast` is a
`@[csimp]` lemma, so the compiler replaces `checkRed` by `checkRedFast` (and `checkRedOutput` by
`checkRedOutputFast`) in compiled code, justified by the equality theorems. The kernel and
`decide` keep reducing the reference definitions, so the text front end, the augmented pipeline
and their `decide +kernel` clients are unchanged.

## Main definitions

* `Cslib.Logic.PL.VeriPB.runTopFastState`: run the compiled steps from an initial state and
  materialize the resulting reference state.
* `Cslib.Logic.PL.VeriPB.checkRedFast`, `Cslib.Logic.PL.VeriPB.checkRedOutputFast`: the compiled
  checkers.

## Main results

* `Cslib.Logic.PL.VeriPB.runTopFastState_eq_runTop`: the compiled step runner agrees with
  `Cslib.Logic.PL.VeriPB.runTop`.
* `Cslib.Logic.PL.VeriPB.checkRedFast_eq_checkRed`,
  `Cslib.Logic.PL.VeriPB.checkRedOutputFast_eq_checkRedOutput`: they agree with the reference
  checkers.
* `Cslib.Logic.PL.VeriPB.checkRed_eq_checkRedFast`,
  `Cslib.Logic.PL.VeriPB.checkRedOutput_eq_checkRedOutputFast`: the `@[csimp]` lemmas.
-/

public section

namespace Cslib.Logic.PL

namespace PBConstr

/-! ### Fast cutting-planes operations -/

/-- `Cslib.Logic.PL.PBConstr.toLinear` with the positions of the variables hashed: linear time
instead of quadratic. -/
private def toLinearFast (ts : List (ℕ × Literal ℕ)) : List (ℕ × ℤ) :=
  (ts.foldr linStep
    ⟨Std.HashMap.emptyWithCapacity ts.length, Array.emptyWithCapacity ts.length⟩).entries.toList

private theorem toLinearFast_eq (ts : List (ℕ × Literal ℕ)) : toLinearFast ts = toLinear ts := by
  suffices ∀ init : LinAcc, init.Rep [] → (ts.foldr linStep init).Rep (toLinear ts) from
    (this _ (LinAcc.Rep.emptyWithCapacity ts.length)).entries_toList
  induction ts with
  | nil => exact fun _ h => h
  | cons t _ ih => exact fun _ h => (ih _ h).linStep t

/-- `Cslib.Logic.PL.PBConstr.normalize` in linear time. -/
private def normalizeFast (c : PBConstr) : PBConstr :=
  fromLinear (toLinearFast c.terms) ((c.degree : ℤ) - negSum c.terms)

@[simp] private theorem normalizeFast_eq (c : PBConstr) : c.normalizeFast = c.normalize := by
  simp [normalizeFast, normalize, toLinearFast_eq]

/-- `Cslib.Logic.PL.PBConstr.normalize` of terms on distinct variables, without merging. -/
private def normalizeDistinct (c : PBConstr) : PBConstr :=
  fromLinear (c.terms.map fun t => (termVar t, termCoeff t)).reverse
    ((c.degree : ℤ) - negSum c.terms)

private theorem normalizeDistinct_eq {c : PBConstr} (h : (c.terms.map termVar).Nodup) :
    c.normalizeDistinct = c.normalize := by
  simp [normalizeDistinct, normalize, toLinear_of_nodup h]

/-- `Cslib.Logic.PL.PBConstr.add` through `Cslib.Logic.PL.PBConstr.normalizeFast`. -/
private def addFast (c d : PBConstr) : PBConstr :=
  normalizeFast ⟨c.terms ++ d.terms, c.degree + d.degree⟩

/-- `Cslib.Logic.PL.PBConstr.mul` through `Cslib.Logic.PL.PBConstr.normalizeFast`. -/
private def mulFast (k : ℕ) (c : PBConstr) : PBConstr :=
  normalizeFast ⟨c.terms.map fun t => (k * t.1, t.2), k * c.degree⟩

/-- `Cslib.Logic.PL.PBConstr.div` through `Cslib.Logic.PL.PBConstr.normalizeFast`. -/
private def divFast (k : ℕ) (c : PBConstr) : PBConstr :=
  let n := c.normalizeFast
  normalizeDistinct ⟨n.terms.map fun t => (ceilDiv t.1 k, t.2), ceilDiv n.degree k⟩

/-- `Cslib.Logic.PL.PBConstr.saturate` through `Cslib.Logic.PL.PBConstr.normalizeFast`. -/
private def saturateFast (c : PBConstr) : PBConstr :=
  let n := c.normalizeFast
  normalizeDistinct ⟨n.terms.map fun t => (min t.1 n.degree, t.2), n.degree⟩

/-- `Cslib.Logic.PL.PBConstr.weaken` through `Cslib.Logic.PL.PBConstr.normalizeFast`. -/
private def weakenFast (v : ℕ) (c : PBConstr) : PBConstr :=
  let n := c.normalizeFast
  normalizeDistinct ⟨n.terms.filter (termVar · != v),
    n.degree - coeffSum (n.terms.filter (termVar · == v))⟩

/-- `Cslib.Logic.PL.PBConstr.negate` through `Cslib.Logic.PL.PBConstr.normalizeFast`. -/
private def negateFast (c : PBConstr) : PBConstr :=
  let n := c.normalizeFast
  ⟨n.terms.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2), coeffSum n.terms + 1 - n.degree⟩

@[simp] private theorem addFast_eq (c d : PBConstr) : c.addFast d = c.add d := by
  simp [addFast, add]

@[simp] private theorem mulFast_eq (k : ℕ) (c : PBConstr) : c.mulFast k = c.mul k := by
  simp [mulFast, mul]

@[simp] private theorem divFast_eq (k : ℕ) (c : PBConstr) : c.divFast k = c.div k := by
  simp only [divFast, div, normalizeFast_eq]
  refine normalizeDistinct_eq ?_
  rw [List.map_map]
  exact nodup_termVar_normalize c

@[simp] private theorem saturateFast_eq (c : PBConstr) : c.saturateFast = c.saturate := by
  simp only [saturateFast, saturate, normalizeFast_eq]
  refine normalizeDistinct_eq ?_
  rw [List.map_map]
  exact nodup_termVar_normalize c

@[simp] private theorem weakenFast_eq (v : ℕ) (c : PBConstr) : c.weakenFast v = c.weaken v := by
  simp only [weakenFast, weaken, normalizeFast_eq]
  exact normalizeDistinct_eq ((nodup_termVar_normalize c).sublist ((List.filter_sublist).map _))

end PBConstr

namespace VeriPB

open PBConstr

/-! ### Cutting planes -/

/-- `Cslib.Logic.PL.VeriPB.polEval` with the constraint numbers resolved by `look` and the
operations computed in linear time. -/
private def polEvalFast (look : ℕ → Option PBConstr) :
    List PolOp → List PBConstr → Option (List PBConstr)
  | [], st => some st
  | .id n :: ops, st => (look n).bind fun c => polEvalFast look ops (c :: st)
  | .lit l :: ops, st => polEvalFast look ops (litAxiom l :: st)
  | .add :: ops, c₂ :: c₁ :: st => polEvalFast look ops (c₁.addFast c₂ :: st)
  | .mul (k + 1) :: ops, c :: st => polEvalFast look ops (c.mulFast (k + 1) :: st)
  | .div (k + 1) :: ops, c :: st => polEvalFast look ops (c.divFast (k + 1) :: st)
  | .sat :: ops, c :: st => polEvalFast look ops (c.saturateFast :: st)
  | .weaken v :: ops, c :: st => polEvalFast look ops (c.weakenFast v :: st)
  | _, _ => none

private theorem polEvalFast_eq {look : ℕ → Option PBConstr} {db : List (ℕ × PBConstr)}
    (h : ∀ n, look n = lookup db n) (ops : List PolOp) (st : List PBConstr) :
    polEvalFast look ops st = polEval db ops st := by
  fun_induction polEval db ops st <;> simp_all [polEvalFast]

/-! ### Reverse unit propagation on a hashed trail -/

/-- A trail of literals, as a hash set. -/
private abbrev Trail := Std.HashSet (Literal ℕ)

/-- `Cslib.Logic.PL.VeriPB.slack` on a hashed trail. -/
private def slackFast (T : Trail) (c : PBConstr) : ℤ :=
  (coeffSum (c.terms.filter fun t =>
    !T.contains (Std.Internal.Sat.Literal.negate t.2)) : ℤ) - c.degree

/-- `Cslib.Logic.PL.VeriPB.propagate` on a hashed trail, the slack computed once. -/
private def propagateFast (T : Trail) (c : PBConstr) : Option Trail :=
  let s := slackFast T c
  if s < 0 then none
  else some (c.terms.foldl (fun T' t =>
    if !T.contains (Std.Internal.Sat.Literal.negate t.2) && !T.contains t.2 && decide (s < t.1) then
      T'.insert t.2
    else T') T)

/-- The hashed trail `T` holds the literals of the trail `ρ`. -/
private def Trail.Rep (T : Trail) (ρ : List (Literal ℕ)) : Prop := ∀ l, T.contains l = ρ.contains l

private theorem contains_foldl_insert (p : ℕ × Literal ℕ → Bool) :
    ∀ (ts : List (ℕ × Literal ℕ)) (T : Trail) (l : Literal ℕ),
      (ts.foldl (fun T' t => if p t then T'.insert t.2 else T') T).contains l =
        (((ts.filter p).map (·.2)).contains l || T.contains l)
  | [], T, l => by simp
  | t :: ts, T, l => by
    rw [List.foldl_cons, contains_foldl_insert p ts]
    grind

private theorem Trail.Rep.propagateFast {T : Trail} {ρ : List (Literal ℕ)} (h : T.Rep ρ)
    (c : PBConstr) :
    match VeriPB.propagateFast T c, propagate ρ c with
    | none, none => True
    | some T', some ρ' => T'.Rep ρ'
    | _, _ => False := by
  have h' : ∀ l, T.contains l = ρ.contains l := h
  have hs : slackFast T c = slack ρ c := by simp [slackFast, slack, falsified, h']
  simp only [VeriPB.propagateFast, propagate, hs]
  split_ifs
  · trivial
  · intro l
    rw [contains_foldl_insert, List.contains_append, h']
    simp only [falsified, h']

/-- `Cslib.Logic.PL.VeriPB.rupHints` with the constraint numbers resolved by `look`, on a hashed
trail. -/
private def rupHintsFast (look : ℕ → Option PBConstr) (neg : PBConstr) : List Hint → Trail → Bool
  | [], _ => false
  | h :: hs, T =>
    match (match h with | .neg => some neg | .id n => look n) with
    | none => false
    | some c =>
      match propagateFast T c with
      | none => true
      | some T' => rupHintsFast look neg hs T'

private theorem rupHintsFast_eq {look : ℕ → Option PBConstr} {db : List (ℕ × PBConstr)}
    (hl : ∀ n, look n = lookup db n) (neg : PBConstr) :
    ∀ (hs : List Hint) (T : Trail) (ρ : List (Literal ℕ)), T.Rep ρ →
      rupHintsFast look neg hs T = rupHints db neg hs ρ
  | [], _, _, _ => rfl
  | h :: hs, T, ρ, hT => by
    have hr : (match h with | .neg => some neg | .id n => look n) = resolve db neg h := by
      cases h <;> simp [resolve, hl]
    simp only [rupHintsFast, rupHints, hr]
    cases resolve db neg h with
    | none => rfl
    | some c =>
      have hp := hT.propagateFast c
      cases h₁ : VeriPB.propagateFast T c <;> cases h₂ : propagate ρ c <;>
        simp only [h₁, h₂] at hp ⊢
      exact rupHintsFast_eq hl neg hs _ _ hp

/-- `Cslib.Logic.PL.VeriPB.rup` with the constraint numbers resolved by `look`. -/
private def rupFast (look : ℕ → Option PBConstr) (c : PBConstr) (hs : List Hint) : Bool :=
  rupHintsFast look c.negateFast hs ∅

private theorem rupFast_eq {look : ℕ → Option PBConstr} {db : List (ℕ × PBConstr)}
    (hl : ∀ n, look n = lookup db n) (c : PBConstr) (hs : List Hint) :
    rupFast look c hs = rup db c hs := by
  simpa [rupFast, rup, negateFast, negate] using
    rupHintsFast_eq hl c.negate hs ∅ [] fun _ => by simp

/-! ### Distinct numbers -/

/-- The numbers of `l` are distinct, checked with a hash set of those seen. -/
private def nodupFast (l : List ℕ) : Bool := go l ∅
where
  /-- The numbers of `l` are distinct and none is in `S`. -/
  go : List ℕ → Std.HashSet ℕ → Bool
    | [], _ => true
    | x :: xs, S => if S.contains x then false else go xs (S.insert x)

private theorem nodupFast_go_iff :
    ∀ (l : List ℕ) (S : Std.HashSet ℕ),
      nodupFast.go l S = true ↔ l.Nodup ∧ ∀ x ∈ l, S.contains x = false
  | [], S => by simp [nodupFast.go]
  | x :: xs, S => by
    rw [nodupFast.go]
    split <;> simp_all [nodupFast_go_iff]
    grind

@[simp] private theorem nodupFast_eq (l : List ℕ) : nodupFast l = decide l.Nodup := by
  grind [nodupFast, nodupFast_go_iff]

/-! ### Lookup helpers -/

private theorem any_contains_eq_any_isSome_lookup (l : List (ℕ × PBConstr)) (ids : List ℕ) :
    l.any (fun e => ids.contains e.1) = ids.any fun i => (lookup l i).isSome := by
  rw [Bool.eq_iff_iff]
  grind [isSome_lookup_iff]

private theorem any_fst_beq_eq_isSome_lookup (l : List (ℕ × PBConstr)) (i : ℕ) :
    l.any (·.1 == i) = (lookup l i).isSome := by
  rw [Bool.eq_iff_iff]
  simp [isSome_lookup_iff]

/-! ### Databases -/

/-- A database of numbered constraints held for fast lookup and deletion.
* `arr` is indexed by number: `some c` for the live constraint `c`, `none` for no live
  constraint.
* `hist` lists the constraints in the order of the database, latest first, possibly with
  deleted ones: the database is `hist` filtered to the live numbers (`DB.toList`).
* `dead` counts the deletions since `hist` was last filtered. -/
private structure DB where
  /-- The constraints, latest first, live or deleted. -/
  hist : List (ℕ × PBConstr)
  /-- The live constraint of each number. -/
  arr : Array (Option PBConstr)
  /-- The number of deletions since `hist` was last filtered. -/
  dead : ℕ

namespace DB

open Cslib.ForMathlib.Array (setGrow getD_setGrow getD_setIfInBounds_self lt_size_setGrow
  size_le_size_setGrow)

/-- The live constraint numbered `n`. -/
private def get (d : DB) (n : ℕ) : Option PBConstr := d.arr.getD n none

/-- The database as a list, in the order of `hist`. -/
private def toList (d : DB) : List (ℕ × PBConstr) := d.hist.filter fun e => (d.get e.1).isSome

/-- The representation invariant: the numbers of `hist` index `arr`, and `arr` holds the first
constraint of the database with each number. -/
private structure WF (d : DB) : Prop where
  lt : ∀ e ∈ d.hist, e.1 < d.arr.size
  get : ∀ n, lookup d.toList n = d.get n

/-- The database of the list `l`. -/
private def ofList (l : List (ℕ × PBConstr)) : DB :=
  ⟨l, l.foldr (fun e a => setGrow a e.1 none (some e.2)) #[], 0⟩

/-- Delete the constraint numbered `i`. -/
private def erase (d : DB) (i : ℕ) : DB := ⟨d.hist, d.arr.setIfInBounds i none, d.dead + 1⟩

/-- Delete the constraints with the numbers `ids`. -/
private def eraseAll (d : DB) (ids : List ℕ) : DB := ids.foldl erase d

/-- Drop the deleted constraints from `hist` once they are many. -/
private def compact (d : DB) : DB :=
  if 1024 ≤ d.dead && d.arr.size ≤ 2 * d.dead then ⟨d.toList, d.arr, 0⟩ else d

/-- Add the constraint `c` numbered `m` as the latest; in place if `m` is above every number
seen. -/
private def push (d : DB) (m : ℕ) (c : PBConstr) : DB :=
  if d.arr.size ≤ m then ⟨(m, c) :: d.hist, setGrow d.arr m none (some c), d.dead⟩
  else ofList ((m, c) :: d.toList)

private theorem get_ofList (l : List (ℕ × PBConstr)) (n : ℕ) : (ofList l).get n = lookup l n := by
  induction l with
  | nil => simp [get, ofList, lookup]
  | cons e l ih =>
    simp only [get, ofList, List.foldr_cons, getD_setGrow] at ih ⊢
    rw [ih, lookup_cons]
    grind

private theorem toList_ofList (l : List (ℕ × PBConstr)) : (ofList l).toList = l :=
  List.filter_eq_self.2 fun e he => by simpa only [get_ofList, isSome_lookup_iff] using ⟨e, he, rfl⟩

private theorem wf_ofList (l : List (ℕ × PBConstr)) : (ofList l).WF where
  lt := by
    induction l with
    | nil => simp [ofList]
    | cons e l ih =>
      simp only [ofList, List.foldr_cons, List.mem_cons] at ih ⊢
      grind [lt_size_setGrow, size_le_size_setGrow]
  get n := by rw [toList_ofList, get_ofList]

private theorem toList_erase (d : DB) (i : ℕ) :
    (d.erase i).toList = d.toList.filter (·.1 != i) := by
  simp only [toList, erase, get, List.filter_filter]
  exact List.filter_congr fun e _ => by grind [getD_setIfInBounds_self]

private theorem WF.erase {d : DB} (hd : d.WF) (i : ℕ) : (d.erase i).WF where
  lt e he := by simpa [DB.erase] using hd.lt e he
  get n := by
    rw [toList_erase d, lookup_filter_ne, hd.get]
    simp only [DB.get, DB.erase, getD_setIfInBounds_self]

private theorem eraseAll_spec (ids : List ℕ) :
    ∀ (d : DB), d.WF →
      (d.eraseAll ids).WF ∧
        (d.eraseAll ids).toList = d.toList.filter fun e => !ids.contains e.1 := by
  induction ids with
  | nil => exact fun d hd => by simp [eraseAll, hd]
  | cons i ids ih =>
    intro d hd
    obtain ⟨hw, hl⟩ := ih (d.erase i) (hd.erase i)
    refine ⟨hw, ?_⟩
    rw [eraseAll, List.foldl_cons, ← eraseAll, hl, toList_erase d, List.filter_filter]
    exact List.filter_congr fun e _ => by grind

private theorem toList_compact (d : DB) : d.compact.toList = d.toList := by
  unfold compact
  split <;> simp [toList, get, List.filter_filter]

private theorem WF.compact {d : DB} (hd : d.WF) : d.compact.WF := by
  unfold DB.compact
  split
  · exact ⟨fun e he => hd.lt e (List.mem_of_mem_filter he), fun n => by
      simpa only [toList, DB.get, List.filter_filter, Bool.and_self] using hd.get n⟩
  · exact hd

private theorem push_spec {d : DB} (hd : d.WF) (m : ℕ) (c : PBConstr) :
    (d.push m c).WF ∧ (d.push m c).toList = (m, c) :: d.toList := by
  unfold push
  split
  · rename_i hm
    have htl : (⟨(m, c) :: d.hist, setGrow d.arr m none (some c), d.dead⟩ : DB).toList =
        (m, c) :: d.toList := by
      simp only [toList, get, List.filter_cons, getD_setGrow, ↓reduceIte, Option.isSome_some]
      congr 1
      exact List.filter_congr fun e he => by grind [hd.lt e he]
    refine ⟨⟨fun e he => ?_, fun n => ?_⟩, htl⟩
    · rcases List.mem_cons.1 he with rfl | he
      exacts [lt_size_setGrow _ _ _ _,
        (hd.lt e he).trans_le (size_le_size_setGrow _ _ _ _)]
    · rw [htl, lookup_cons, hd.get]
      grind [get, getD_setGrow]
  · exact ⟨wf_ofList _, toList_ofList _⟩

private theorem eraseAll_compact_spec {d : DB} (hd : d.WF) (ids : List ℕ) :
    ((d.eraseAll ids).compact).WF ∧
      ((d.eraseAll ids).compact).toList = d.toList.filter fun e => !ids.contains e.1 := by
  obtain ⟨hw, hl⟩ := eraseAll_spec ids d hd
  exact ⟨hw.compact, by rw [toList_compact, hl]⟩

end DB

/-! ### The checker -/

/-- The state of the compiled checker: the database and the core set as `DB`s, and the other
fields of a `Cslib.Logic.PL.VeriPB.State`, whose `db` and `core` are ignored. -/
private structure FState where
  /-- The database. -/
  db : DB
  /-- The core set. -/
  core : DB
  /-- The other fields. -/
  s : State

namespace FState

/-- The state of the reference checker that the compiled state represents. -/
private def toState (f : FState) : State := { f.s with db := f.db.toList, core := f.core.toList }

/-- The compiled state of a state of the reference checker. -/
private def ofState (s : State) : FState :=
  ⟨.ofList s.db, .ofList s.core, { s with db := [], core := [] }⟩

/-- The representation invariant. -/
private structure WF (f : FState) : Prop where
  db : f.db.WF
  core : f.core.WF

@[simp] private theorem toState_ofState (s : State) : (ofState s).toState = s := by
  simp [toState, ofState, DB.toList_ofList]

private theorem wf_ofState (s : State) : (ofState s).WF := ⟨DB.wf_ofList _, DB.wf_ofList _⟩

end FState

/-- **One top-level step of the compiled checker**: `pol`, `rup`, the deletions `del`, `deld`
and `delc` are computed on the compiled state; any other step by
`Cslib.Logic.PL.VeriPB.stepTop` on the state it represents. -/
private def stepTopFast (F : List PBConstr) (obj : Option Objective) (f : FState) :
    TopStep → Option FState
  | .step (.pol ops) =>
    match polEvalFast f.db.get ops [] with
    | some [c] => some ⟨f.db.push f.s.next c, f.core, { f.s with next := f.s.next + 1 }⟩
    | _ => none
  | .step (.rup c hs) =>
    if rupFast f.db.get c hs then
      some ⟨f.db.push f.s.next c.normalizeFast, f.core, { f.s with next := f.s.next + 1 }⟩
    else none
  | .step (.del ids) =>
    if nodupFast ids && ids.all (fun i => (f.db.get i).isSome) then
      let hit := ids.any fun i => (f.core.get i).isSome
      if (f.s.tcb || f.s.order.isSome) && hit then none
      else
        some ⟨(f.db.eraseAll ids).compact, (f.core.eraseAll ids).compact,
          { f.s with chk := f.s.chk && !hit }⟩
    else none
  | .deld ids =>
    if nodupFast ids && ids.all (fun i => (f.db.get i).isSome) &&
        !ids.any (fun i => (f.core.get i).isSome) then
      some ⟨(f.db.eraseAll ids).compact, f.core, f.s⟩
    else none
  | .delc ids =>
    if nodupFast ids && ids.all (fun i => (f.core.get i).isSome) &&
        (!f.s.tcb && f.s.order.isNone || f.db.toList.all (f.core.toList.contains ·)) then
      some ⟨(f.db.eraseAll ids).compact, (f.core.eraseAll ids).compact, { f.s with chk := false }⟩
    else none
  | t => (stepTop F obj f.toState t).map FState.ofState

/-- The compiled step computes the reference step on the represented state, and keeps the
invariant. -/
private theorem stepTopFast_spec (F : List PBConstr) (obj : Option Objective) {f : FState}
    (hf : f.WF) (t : TopStep) :
    (stepTopFast F obj f t).map FState.toState = stepTop F obj f.toState t ∧
      ∀ f' ∈ stepTopFast F obj f t, f'.WF := by
  have hdb : ∀ n, f.db.get n = lookup f.db.toList n := fun n => (hf.db.get n).symm
  have hcore : ∀ n, f.core.get n = lookup f.core.toList n := fun n => (hf.core.get n).symm
  have hwf {d c s} : (⟨d, c, s⟩ : FState).WF ↔ d.WF ∧ c.WF :=
    ⟨fun ⟨hd, hc⟩ => ⟨hd, hc⟩, fun ⟨hd, hc⟩ => ⟨hd, hc⟩⟩
  cases t with
  | step st =>
    cases st with
    | pol ops =>
      rw [stepTop_step_of_ne_del _ _ _ (by simp)]
      simp only [stepTopFast, runStep, FState.toState, polEvalFast_eq hdb]
      rcases polEval f.db.toList ops [] with _ | _ | ⟨c, _ | _⟩
      all_goals first
        | exact ⟨rfl, by simp⟩
        | simp [FState.toState, hwf, (DB.push_spec hf.db f.s.next c).1,
            (DB.push_spec hf.db f.s.next c).2, hf.core]
    | rup c hs =>
      rw [stepTop_step_of_ne_del _ _ _ (by simp)]
      simp only [stepTopFast, runStep, FState.toState, rupFast_eq hdb]
      split_ifs with hr <;> simp [hr, FState.toState, hwf,
        (DB.push_spec hf.db f.s.next c.normalize).1,
        (DB.push_spec hf.db f.s.next c.normalize).2, hf.core]
    | del ids =>
      obtain ⟨hw₁, hl₁⟩ := DB.eraseAll_compact_spec hf.db ids
      obtain ⟨hw₂, hl₂⟩ := DB.eraseAll_compact_spec hf.core ids
      rw [stepTop_step_del]
      simp only [stepTopFast, runStep, FState.toState, nodupFast_eq, hdb, hcore,
        any_contains_eq_any_isSome_lookup]
      split
      · split <;> simp_all [FState.toState]
      · rename_i h
        simp [h]
    | _ => simp [stepTopFast, Option.map_map, Function.comp_def, FState.wf_ofState]
  | deld ids =>
    obtain ⟨hw₁, hl₁⟩ := DB.eraseAll_compact_spec hf.db ids
    rw [stepTop_deld]
    simp only [stepTopFast, FState.toState, nodupFast_eq, hdb, hcore,
      any_contains_eq_any_isSome_lookup]
    split_ifs <;> simp [FState.toState, hwf, hl₁, hw₁, hf.core]
  | delc ids =>
    obtain ⟨hw₁, hl₁⟩ := DB.eraseAll_compact_spec hf.db ids
    obtain ⟨hw₂, hl₂⟩ := DB.eraseAll_compact_spec hf.core ids
    rw [stepTop_delc]
    simp only [stepTopFast, FState.toState, nodupFast_eq, hcore, any_fst_beq_eq_isSome_lookup]
    split_ifs <;> simp [FState.toState, hwf, hl₁, hl₂, hw₁, hw₂]
  | _ => simp [stepTopFast, Option.map_map, Function.comp_def, FState.wf_ofState]

/-- Run the top-level steps on the compiled state. -/
private def runTopFast (F : List PBConstr) (obj : Option Objective) :
    FState → List TopStep → Option FState
  | f, [] => some f
  | f, t :: ts =>
    match stepTopFast F obj f t with
    | some f' => runTopFast F obj f' ts
    | none => none

private theorem runTopFast_spec (F : List PBConstr) (obj : Option Objective) :
    ∀ (ts : List TopStep) (f : FState), f.WF →
      (runTopFast F obj f ts).map FState.toState = runTop F obj f.toState ts
  | [], f, _ => by simp [runTopFast, runTop_nil]
  | t :: ts, f, hf => by
    obtain ⟨h₁, h₂⟩ := stepTopFast_spec F obj hf t
    rw [runTopFast, runTop_cons, ← h₁]
    cases h : stepTopFast F obj f t with
    | none => rfl
    | some f' => exact runTopFast_spec F obj ts f' (h₂ f' h)

/-- Run the compiled top-level steps from `State.init F obj pres` and materialize the resulting
reference state. -/
def runTopFastState (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ))
    (ts : List TopStep) : Option State :=
  (runTopFast F obj (.ofState (State.init F obj pres)) ts).map FState.toState

/-- **The compiled step runner agrees with `runTop`** from `State.init F obj pres`. -/
theorem runTopFastState_eq_runTop (F : List PBConstr) (obj : Option Objective)
    (pres : Option (List ℕ)) (ts : List TopStep) :
    runTopFastState F obj pres ts = runTop F obj (State.init F obj pres) ts := by
  rw [runTopFastState, runTopFast_spec F obj _ _ (FState.wf_ofState _), FState.toState_ofState]

/-- **The compiled checker**, `Cslib.Logic.PL.VeriPB.checkRed` with the database and the core set
held for fast lookup and deletion, and with the cutting-planes rules and unit propagation in
linear time. -/
def checkRedFast (F : List PBConstr) (obj : Option Objective) (P : RedProof)
    (pres : Option (List ℕ) := none) : Bool :=
  match runTopFast F obj (.ofState (State.init F obj pres)) P.steps with
  | some f => checkConclusion F obj f.toState P.conclusion
  | none => false

/-- `Cslib.Logic.PL.VeriPB.checkRedOutput` on the compiled checker. -/
def checkRedOutputFast (F : List PBConstr) (obj : Option Objective) (P : RedProof)
    (pres : Option (List ℕ)) (sec : OutputSection) : Option Output :=
  match runTopFast F obj (.ofState (State.init F obj pres)) P.steps with
  | some f =>
    let s := f.toState
    let O := sec.file.getD ⟨s.coreConstrs, s.obj, s.pres⟩
    if checkConclusion F obj s P.conclusion && checkOutput s O sec.guarantee then
      some ⟨sec.guarantee, O, s.bound⟩
    else none
  | none => none

/-- **The compiled checker agrees with the reference checker** on every input. -/
theorem checkRedFast_eq_checkRed (F : List PBConstr) (obj : Option Objective) (P : RedProof)
    (pres : Option (List ℕ)) : checkRedFast F obj P pres = checkRed F obj P pres := by
  rw [checkRedFast, checkRed, ← runTopFastState_eq_runTop, runTopFastState]
  cases runTopFast F obj (.ofState (State.init F obj pres)) P.steps <;> rfl

/-- The compiled checker of output sections agrees with the reference one on every input. -/
theorem checkRedOutputFast_eq_checkRedOutput (F : List PBConstr) (obj : Option Objective)
    (P : RedProof) (pres : Option (List ℕ)) (sec : OutputSection) :
    checkRedOutputFast F obj P pres sec = checkRedOutput F obj P pres sec := by
  rw [checkRedOutputFast, checkRedOutput, ← runTopFastState_eq_runTop, runTopFastState]
  cases runTopFast F obj (.ofState (State.init F obj pres)) P.steps <;> rfl

/-- **The compiled code of `checkRed` is `checkRedFast`.** The kernel and `decide` keep reducing
the reference definition; compiled callers run the compiled checker, justified by
`Cslib.Logic.PL.VeriPB.checkRedFast_eq_checkRed`. -/
@[csimp] theorem checkRed_eq_checkRedFast : @checkRed = @checkRedFast :=
  funext fun F => funext fun obj => funext fun P => funext fun pres =>
    (checkRedFast_eq_checkRed F obj P pres).symm

/-- The compiled code of `checkRedOutput` is `checkRedOutputFast`. -/
@[csimp] theorem checkRedOutput_eq_checkRedOutputFast :
    @checkRedOutput = @checkRedOutputFast :=
  funext fun F => funext fun obj => funext fun P => funext fun pres => funext fun sec =>
    (checkRedOutputFast_eq_checkRedOutput F obj P pres sec).symm

end VeriPB

end Cslib.Logic.PL

end
