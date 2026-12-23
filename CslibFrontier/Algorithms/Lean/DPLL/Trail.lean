/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.DPLL

/-! # The DPLL search with an explicit trail

The solver `Cslib.Algorithms.Lean.DPLL.solve` searches recursively and builds a resolution
derivation as it returns. A machine without recursion runs the same search with an explicit
*trail*: the literals assumed so far, each marked as a first or a second branch
(`Cslib.Algorithms.Lean.DPLL.Trail`). One step (`Cslib.Algorithms.Lean.DPLL.Trail.step`) looks
at the partial assignment of the trail (`Cslib.Algorithms.Lean.DPLL.status`):

* if it satisfies every clause, the search ends with it;
* if it falsifies a clause, the search backtracks: it drops the second branches on top of the
  trail and turns the first branch below them into its second branch, or ends with `UNSAT` when
  there is none (`Cslib.Algorithms.Lean.DPLL.Trail.backtrack`);
* otherwise it pushes the literal the solver branches on
  (`Cslib.Algorithms.Lean.DPLL.nextLiteral`) as a first branch.

The run of the steps (`Cslib.Algorithms.Lean.DPLL.Trail.run`) explores the same tree as the
recursive search, except that it always tries the second branch of a variable, where the solver
skips it when the derivation of the first branch does not mention the variable. In that case the
second branch has no model either, since the derived clause is falsified by the partial assignment
(`Cslib.Algorithms.Lean.DPLL.dfs_eq_none_of_derivation`); so both find the same first model
(`Cslib.Algorithms.Lean.DPLL.solve_eq_sat_iff_dfs`). The run takes at most `2 ^ (N + 1)` steps,
where `N` is the number of distinct variables (`Cslib.Algorithms.Lean.DPLL.Trail.run_answer`):
one per node of the search tree.

## Main definitions

* `Cslib.Algorithms.Lean.DPLL.status`, `Cslib.Algorithms.Lean.DPLL.nextLiteral`: what the search
  does at a partial assignment.
* `Cslib.Algorithms.Lean.DPLL.dfs`: the search without skipping second branches.
* `Cslib.Algorithms.Lean.DPLL.Trail.step`, `Cslib.Algorithms.Lean.DPLL.Trail.run`: the search with
  an explicit trail.

## Main results

* `Cslib.Algorithms.Lean.DPLL.solve_eq_sat_iff_dfs`,
  `Cslib.Algorithms.Lean.DPLL.isSat_solve_eq_isSome_dfs`:
  the search without skipping finds the solver's answer and model.
* `Cslib.Algorithms.Lean.DPLL.Trail.run_answer`: the trail run reaches that answer within
  `2 ^ (N + 1)` steps.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.DPLL

open Cslib.Logic.PL Cslib.Logic.PL.CNF

/-! ### The status of a partial assignment -/

/-- Whether a partial assignment assigns the variable `x`. -/
def Assigned (π : List (Literal ℕ)) (x : ℕ) : Bool :=
  π.contains (x, true) || π.contains (x, false)

/-- The literal the solver branches on at `π`: the literal of a unit clause, or else the variable
of the first literal occurrence that `π` leaves open, `true` first. -/
def nextLiteral (φ : CNF ℕ) (π : List (Literal ℕ)) : Literal ℕ :=
  match unitLiteral? φ π with
  | some l => l
  | none => ((φ.vars.find? fun x => !Assigned π x).getD 0, true)

/-- What the search does at a partial assignment. -/
inductive Status : Type
  /-- A clause is falsified. -/
  | conflict
  /-- Every clause has a literal that holds. -/
  | sat
  /-- Branch on this literal, first assuming it true. -/
  | branch (l : Literal ℕ)
  deriving DecidableEq, Repr

/-- The status of the partial assignment `π`, tested in the order of the solver: a falsified
clause, then satisfaction, then branching. -/
def status (φ : CNF ℕ) (π : List (Literal ℕ)) : Status :=
  if (φ.find? (Falsifies π)).isSome then .conflict
  else if φ.all (fun c => c.any (Holds π)) then .sat
  else .branch (nextLiteral φ π)

/-- No variable is assumed both true and false. -/
def Consistent (π : List (Literal ℕ)) : Prop := ∀ x, ¬ ((x, true) ∈ π ∧ (x, false) ∈ π)

theorem assigned_eq_false_iff {π : List (Literal ℕ)} {x : ℕ} :
    Assigned π x = false ↔ (x, true) ∉ π ∧ (x, false) ∉ π := by
  simp [Assigned]

theorem assigned_cons (l : Literal ℕ) (π : List (Literal ℕ)) (x : ℕ) :
    Assigned (l :: π) x = (Assigned π x || x == l.1) := by
  rcases l with ⟨v, _ | _⟩ <;> by_cases hx : x = v <;> simp [Assigned, hx]

theorem assigned_negate_cons (l : Literal ℕ) (π : List (Literal ℕ)) (x : ℕ) :
    Assigned (l.negate :: π) x = Assigned (l :: π) x := by
  simp [assigned_cons, Std.Internal.Sat.Literal.negate]

/-- Assuming a literal on an unassigned variable keeps a partial assignment consistent. -/
theorem Consistent.cons {π : List (Literal ℕ)} (hπ : Consistent π) {l : Literal ℕ}
    (hl : Assigned π l.1 = false) : Consistent (l :: π) := by
  grind [Consistent, assigned_eq_false_iff]

theorem unitLiteral?_spec {φ : CNF ℕ} {π : List (Literal ℕ)} {l : Literal ℕ}
    (h : unitLiteral? φ π = some l) :
    l.1 ∈ φ.vars ∧ Std.Internal.Sat.Literal.negate l ∉ π ∧ l ∉ π := by
  obtain ⟨c, hc, hcl⟩ := List.exists_of_findSome?_eq_some h
  cases hu : Clause.unit? (c.filter fun l => !π.contains l.negate) <;>
    simp only [hu, Option.ite_none_left_eq_some, Option.some.injEq, reduceCtorEq] at hcl
  grind [CNF.mem_vars, List.mem_filter.1 (Clause.unit?_eq_some_iff.1 hu ▸ List.Mem.head [])]

private theorem assigned_of_unitLiteral? {φ : CNF ℕ} {π : List (Literal ℕ)} {l : Literal ℕ}
    (h : unitLiteral? φ π = some l) : l.1 ∈ φ.vars ∧ Assigned π l.1 = false := by
  have := unitLiteral?_spec h
  rcases l with ⟨_, _ | _⟩ <;> simp_all [assigned_eq_false_iff, Std.Internal.Sat.Literal.negate]

/-- Every variable of the formula is assigned when no variable of `φ.vars` is open. -/
theorem forall_assigned_of_find?_eq_none {φ : CNF ℕ} {π : List (Literal ℕ)}
    (h : φ.vars.find? (fun x => !Assigned π x) = none) :
    ∀ x ∈ φ.vars, (x, true) ∈ π ∨ (x, false) ∈ π := fun x hx =>
  Decidable.or_iff_not_imp_left.2 (by simpa [Assigned] using List.find?_eq_none.1 h x hx)

/-- **The branch variable is open.** -/
theorem assigned_of_status_eq_branch {φ : CNF ℕ} {π : List (Literal ℕ)} {l : Literal ℕ}
    (h : status φ π = .branch l) : l.1 ∈ φ.vars ∧ Assigned π l.1 = false := by
  simp only [status, nextLiteral] at h
  split_ifs at h with hf hs
  cases h
  cases hl : unitLiteral? φ π <;> try exact assigned_of_unitLiteral? hl
  cases hfind : φ.vars.find? (fun x => !Assigned π x) <;>
    grind [all_any_holds, forall_assigned_of_find?_eq_none, List.mem_of_find?_eq_some]

/-! ### The search without skipping -/

/-- **The search without skipping** from `π` with `fuel` levels left: the first partial assignment
satisfying every clause, trying both branches of every variable in order. -/
def dfs (φ : CNF ℕ) : ℕ → List (Literal ℕ) → Option (List (Literal ℕ))
  | 0, π =>
    match status φ π with
    | .sat => some π
    | _ => none
  | fuel + 1, π =>
    match status φ π with
    | .conflict => none
    | .sat => some π
    | .branch l => (dfs φ fuel (l :: π)).or (dfs φ fuel (l.negate :: π))

theorem status_eq_sat_iff {φ : CNF ℕ} {π : List (Literal ℕ)} :
    status φ π = .sat ↔ φ.find? (Falsifies π) = none ∧ φ.all (fun c => c.any (Holds π)) = true := by
  grind [status]

/-- A partial assignment falsifying a clause has the status `conflict`. -/
theorem status_eq_conflict {φ : CNF ℕ} {π : List (Literal ℕ)} (h : φ.any (Falsifies π) = true) :
    status φ π = .conflict := by
  simp [status, List.isSome_find?, h]

/-- A partial assignment of status `conflict` falsifies a clause. -/
theorem any_falsifies_of_status_eq_conflict {φ : CNF ℕ} {π : List (Literal ℕ)}
    (h : status φ π = .conflict) : φ.any (Falsifies π) = true := by
  grind [status, List.isSome_find?]

/-- A partial assignment falsifying no clause, with a true literal in every clause, has the status
`sat`. -/
theorem status_eq_sat {φ : CNF ℕ} {π : List (Literal ℕ)} (hc : φ.any (Falsifies π) = false)
    (ha : φ.all (fun c => c.any (Holds π)) = true) : status φ π = .sat := by
  simp [status, List.isSome_find?, hc, ha]

/-- Otherwise the status branches on `nextLiteral`. -/
theorem status_eq_branch {φ : CNF ℕ} {π : List (Literal ℕ)} (hc : φ.any (Falsifies π) = false)
    (ha : φ.all (fun c => c.any (Holds π)) = false) :
    status φ π = .branch (nextLiteral φ π) := by
  simp [status, List.isSome_find?, hc, ha]

/-- A model found by the search extends the partial assignment, stays consistent, and satisfies
every clause. -/
theorem dfs_eq_some {φ : CNF ℕ} : (fuel : ℕ) → {π π' : List (Literal ℕ)} → Consistent π →
    dfs φ fuel π = some π' →
      (∀ l ∈ π, l ∈ π') ∧ Consistent π' ∧ φ.all (fun c => c.any (Holds π')) = true
  | fuel, π, π', hπ, h => by
    cases hs : status φ π <;> cases fuel <;>
      simp only [dfs, hs, Option.or_eq_some_iff, Option.some.injEq, reduceCtorEq] at h <;>
      try exact ⟨fun _ hl => h ▸ hl, h ▸ hπ, h ▸ (status_eq_sat_iff.1 hs).2⟩
    rcases h with h' | ⟨-, h'⟩ <;>
      exact (dfs_eq_some _ (hπ.cons (by simpa [Std.Internal.Sat.Literal.negate] using
        (assigned_of_status_eq_branch hs).2)) h').imp_left fun s _ hm => s _ (.tail _ hm)

/-- **No model below a falsified derived clause**: if `π` falsifies a clause derived from `φ`, the
search from `π` finds no model. -/
theorem dfs_eq_none_of_derivation {φ : CNF ℕ} {π : List (Literal ℕ)} (hπ : Consistent π)
    {c : Clause ℕ} (d : φ.Derivation c) (hc : ∀ l ∈ c, l.negate ∈ π) (fuel : ℕ) :
    dfs φ fuel π = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h => by
    obtain ⟨hsub, hcons, hall⟩ := dfs_eq_some fuel hπ h
    obtain ⟨⟨x, b⟩, hl, hev⟩ := List.any_eq_true.1 (d.derives.eval_eq_true (eval_assignment hall))
    grind [hsub _ (hc _ hl), hcons x, Std.Internal.Sat.Literal.negate, assignment, Literal.eval]

/-! ### The search without skipping finds the solver's answer -/

/-- The open variables of `π` in the order of their first occurrences in `φ.vars`. -/
def openVars (φ : CNF ℕ) (π : List (Literal ℕ)) : List ℕ :=
  φ.vars.eraseDups.filter fun x => !Assigned π x

theorem openVars_cons (φ : CNF ℕ) (π : List (Literal ℕ)) (l : Literal ℕ) :
    openVars φ (l :: π) = (openVars φ π).erase l.1 := by
  rw [openVars, openVars, List.Nodup.erase_eq_filter (List.nodup_eraseDups.filter _),
    List.filter_filter]
  exact List.filter_congr fun x _ => by grind [assigned_cons]

theorem mem_openVars {φ : CNF ℕ} {π : List (Literal ℕ)} {x : ℕ} :
    x ∈ openVars φ π ↔ x ∈ φ.vars ∧ Assigned π x = false := by
  simp [openVars, List.mem_eraseDups]

/-- At a branching on `l`, a bound `fuel` on the open variables is positive, and the partial
assignments with a literal on the variable of `l` added have fewer. -/
theorem length_openVars_cons_le {φ : CNF ℕ} {π : List (Literal ℕ)} {l : Literal ℕ} {fuel : ℕ}
    (hs : status φ π = .branch l) (hf : (openVars φ π).length ≤ fuel) :
    ∃ f, fuel = f + 1 ∧ ∀ l' : Literal ℕ, l'.1 = l.1 → (openVars φ (l' :: π)).length ≤ f :=
  have hmem : l.1 ∈ openVars φ π := mem_openVars.2 (assigned_of_status_eq_branch hs)
  ⟨fuel - 1, by grind [List.length_pos_of_mem hmem], fun _ hl' => by
    grind [openVars_cons, List.length_erase_of_mem hmem]⟩

/-- The literal of the solver's branch is `nextLiteral` when the open variables are listed in the
order of their first occurrences. -/
theorem branchLiteral_eq {φ : CNF ℕ} {π : List (Literal ℕ)} {x : ℕ} {xs : List ℕ}
    (hvs : x :: xs = openVars φ π) : (branchLiteral φ π x xs).val = nextLiteral φ π := by
  cases hl : unitLiteral? φ π
  · simp only [branchLiteral, nextLiteral, hl, Option.getD_some, show (φ.vars.find? _) = some x by
      simpa [openVars, List.head?_filter, List.find?_eraseDups] using congrArg List.head? hvs.symm]
  · simp [branchLiteral, nextLiteral, hl, hvs ▸ mem_openVars.2 (assigned_of_unitLiteral? hl)]

/-- The model of an outcome, if it is one. -/
def Outcome.model? {φ : CNF ℕ} {π : List (Literal ℕ)} : Outcome φ π → Option (ℕ → Bool)
  | .sat σ _ => some σ
  | .unsat .. => none

theorem model?_resolveBranches {φ : CNF ℕ} {π : List (Literal ℕ)} (v : ℕ) (b : Bool)
    {c₁ c₂ : Clause ℕ} (d₁ : φ.Derivation c₁) (hc₁ : (v, !b) ∈ c₁)
    (h₁ : ∀ l ∈ c₁, l.negate ∈ (v, b) :: π) (d₂ : φ.Derivation c₂) (hc₂ : (v, b) ∈ c₂)
    (h₂ : ∀ l ∈ c₂, l.negate ∈ (v, !b) :: π) :
    (resolveBranches v b d₁ hc₁ h₁ d₂ hc₂ h₂).model? = none := by
  cases b <;> rfl

/-- **The solver's search and the search without skipping agree**: from the same partial
assignment, the solver's search returns a model exactly when the search without skipping finds
one, and then it is the model of the partial assignment found. -/
theorem model?_search (φ : CNF ℕ) : (fuel : ℕ) → (π : List (Literal ℕ)) → (vs : List ℕ) →
    (hvs : OpenVars φ π vs) → (hfuel : vs.length ≤ fuel) → vs = openVars φ π → Consistent π →
    (search φ fuel π vs hvs hfuel).model? = (dfs φ fuel π).map assignment
  | fuel, π, vs, hvs, hfuel, hvo, hπ => by
    rw [search]
    split <;> rename_i hfind
    · cases fuel <;> simp [Outcome.model?, dfs, status, hfind]
    split <;> rename_i hsat
    · cases fuel <;> simp [Outcome.model?, dfs, status_eq_sat_iff.2 ⟨hfind, hsat⟩]
    rcases vs with _ | ⟨x, xs⟩
    · grind [all_any_holds hfind, hvs.covers]
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      dsimp only
      rcases hbr : branchLiteral φ π x xs with ⟨⟨v, b⟩, hv⟩
      have hst : status φ π = .branch (v, b) := by
        simpa [status, hfind, hsat, hbr] using (branchLiteral_eq hvo).symm
      have ih (b' : Bool) := model?_search φ fuel ((v, b') :: π) _ (hvs.erase v b')
        (Nat.le_of_succ_le_succ ((List.length_erase_add_one hv).trans_le hfuel))
        (by rw [hvo, openVars_cons]) (hπ.cons (l := (v, b')) (assigned_of_status_eq_branch hst).2)
      simp only [dfs, hst, Std.Internal.Sat.Literal.negate]
      split
      · next hs₁ => cases h : dfs φ fuel ((v, b) :: π) <;> simpa [hs₁, h, Outcome.model?] using ih b
      · next c₁ d₁ h₁ hs₁ =>
        rw [show dfs φ fuel ((v, b) :: π) = none by
          simpa [hs₁, Outcome.model?] using (ih b).symm, Option.none_or]
        split
        · split <;> rename_i hs₂ <;> rw [← ih !b, hs₂] <;>
            first | rfl | (split <;> first | exact model?_resolveBranches .. | rfl)
        · simp only [Outcome.model?, Option.map_none, dfs_eq_none_of_derivation
            (hπ.cons (l := (v, !b)) (assigned_of_status_eq_branch hst).2) d₁
            (fun l hl => by grind [h₁ _ hl, negate_negate, Std.Internal.Sat.Literal.negate]) fuel]

/-- The number of distinct variables of `φ`: the depth of the search tree. -/
def depth (φ : CNF ℕ) : ℕ := φ.vars.eraseDups.length

theorem openVars_nil (φ : CNF ℕ) : openVars φ [] = φ.vars.eraseDups := by
  simp [openVars, Assigned]

theorem model?_dpll (φ : CNF ℕ) : (dpll φ).model? = (dfs φ (depth φ) []).map assignment :=
  model?_search φ _ _ _ _ _ (openVars_nil φ).symm fun _ h => by simp at h

/-- **The search without skipping finds the solver's model.** -/
theorem solve_eq_sat_iff_dfs {φ : CNF ℕ} {σ : ℕ → Bool} :
    solve φ = .sat σ ↔ ∃ π, dfs φ (depth φ) [] = some π ∧ σ = assignment π := by
  have := model?_dpll φ
  cases hd : dpll φ <;> cases hdfs : dfs φ (depth φ) [] <;> grind [solve, Outcome.model?]

/-- **The search without skipping decides satisfiability as the solver does.** -/
theorem isSat_solve_eq_isSome_dfs (φ : CNF ℕ) :
    (solve φ).isSat = (dfs φ (depth φ) []).isSome := by
  have := model?_dpll φ
  cases a : dpll φ <;> cases b : dfs φ (depth φ) [] <;> grind [solve, Result.isSat, Outcome.model?]

/-! ### The search with an explicit trail -/

/-- An entry of a trail: a literal assumed, and whether it is the second branch of its
variable. -/
structure TrailEntry where
  /-- The literal assumed. -/
  lit : Literal ℕ
  /-- Whether this is the second branch of its variable, after the first was refuted. -/
  isSecond : Bool
  deriving DecidableEq, Repr

/-- A trail: its entries, last first. -/
abbrev Trail := List TrailEntry

namespace Trail

/-- The partial assignment of a trail. -/
def lits (t : Trail) : List (Literal ℕ) := t.map TrailEntry.lit

@[simp] theorem lits_nil : lits [] = [] := rfl

@[simp] theorem lits_cons (l : Literal ℕ) (b : Bool) (t : Trail) :
    lits (⟨l, b⟩ :: t) = l :: lits t := rfl

/-- **Backtracking**: drop the second branches on top, and turn the first branch below them into
its second branch; `none` when every branch is a second branch. -/
def backtrack : Trail → Option Trail
  | [] => none
  | ⟨_, true⟩ :: t => backtrack t
  | ⟨l, false⟩ :: t => some (⟨l.negate, true⟩ :: t)

/-- The end of a run: a partial assignment satisfying every clause, or none. -/
inductive Answer : Type
  /-- The partial assignment of the trail satisfies every clause. -/
  | sat (π : List (Literal ℕ))
  /-- No partial assignment satisfies every clause. -/
  | unsat
  deriving DecidableEq, Repr

/-- **One step** of the search: end at a satisfying partial assignment, backtrack at a falsified
clause, and otherwise push the branch literal. -/
def step (φ : CNF ℕ) (t : Trail) : Answer ⊕ Trail :=
  match status φ (lits t) with
  | .sat => .inl (.sat (lits t))
  | .branch l => .inr (⟨l, false⟩ :: t)
  | .conflict =>
    match backtrack t with
    | none => .inl .unsat
    | some t' => .inr t'

theorem step_of_status_eq_conflict {φ : CNF ℕ} {t : Trail} (h : status φ (lits t) = .conflict) :
    step φ t = match backtrack t with
      | none => .inl .unsat
      | some t' => .inr t' := by
  simp [step, h]

theorem step_of_status_eq_sat {φ : CNF ℕ} {t : Trail} (h : status φ (lits t) = .sat) :
    step φ t = .inl (.sat (lits t)) := by
  simp [step, h]

theorem step_of_status_eq_branch {φ : CNF ℕ} {t : Trail} {l : Literal ℕ}
    (h : status φ (lits t) = .branch l) : step φ t = .inr (⟨l, false⟩ :: t) := by
  simp [step, h]

/-- **The run** of at most `k` steps from the trail `t`: its answer, or `none` if the steps run
out. -/
def run (φ : CNF ℕ) : ℕ → Trail → Option Answer
  | 0, _ => none
  | k + 1, t =>
    match step φ t with
    | .inl a => some a
    | .inr t' => run φ k t'

/-- The number of nodes of the search tree from `π` with `fuel` levels. -/
def nodes (φ : CNF ℕ) : ℕ → List (Literal ℕ) → ℕ
  | 0, _ => 1
  | fuel + 1, π =>
    match status φ π with
    | .branch l => nodes φ fuel (l :: π) + nodes φ fuel (l.negate :: π) + 1
    | _ => 1

theorem nodes_lt (φ : CNF ℕ) : (fuel : ℕ) → (π : List (Literal ℕ)) →
    nodes φ fuel π < 2 ^ (fuel + 1)
  | 0, _ => by simp [nodes]
  | fuel + 1, π => by
    cases hs : status φ π <;> simp only [nodes, hs] <;>
      try exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)
    grind [nodes_lt φ fuel (‹_› :: π), nodes_lt φ fuel (‹Literal ℕ›.negate :: π), Nat.pow_succ]

/-- What a run does after the subtree at the top of the trail: the model found in it, or else
the backtracked trail continuing with `k` steps. -/
def after (φ : CNF ℕ) (k : ℕ) (t : Trail) : Option (List (Literal ℕ)) → Option Answer
  | some π => some (.sat π)
  | none =>
    match backtrack t with
    | none => some .unsat
    | some t' => run φ k t'

theorem backtrack_cons_false (l : Literal ℕ) (t : Trail) :
    backtrack (⟨l, false⟩ :: t) = some (⟨l.negate, true⟩ :: t) := rfl

theorem backtrack_cons_true (l : Literal ℕ) (t : Trail) :
    backtrack (⟨l, true⟩ :: t) = backtrack t := rfl

/-- **The run explores the subtree at the top of the trail** in `nodes` steps: it ends with the
model of the subtree if there is one, and otherwise continues by backtracking. -/
theorem run_add_nodes (φ : CNF ℕ) : (fuel : ℕ) → (t : Trail) → (k : ℕ) →
    (openVars φ (lits t)).length ≤ fuel →
    run φ (k + nodes φ fuel (lits t)) t = after φ k t (dfs φ fuel (lits t))
  | fuel, t, k, hf => by
    cases hs : status φ (lits t)
    · cases fuel <;> cases hb : backtrack t <;> simp [nodes, dfs, hs, run, step, after, hb]
    · cases fuel <;> simp [nodes, dfs, hs, run, step, after]
    · rename_i l
      obtain ⟨fuel, rfl, hlen⟩ := length_openVars_cons_le hs hf
      rw [show k + nodes φ (fuel + 1) (lits t) =
          k + nodes φ fuel (l.negate :: lits t) + nodes φ fuel (l :: lits t) + 1 by grind [nodes]]
      simp only [run, step, dfs, hs]
      rw [← lits_cons l false t, run_add_nodes φ fuel (⟨l, false⟩ :: t) _ (hlen l rfl), lits_cons]
      cases dfs φ fuel (l :: lits t) <;>
        simp only [after, backtrack_cons_false, Option.none_or, Option.some_or]
      rw [← lits_cons l.negate true t, run_add_nodes φ fuel (⟨l.negate, true⟩ :: t) k (hlen _ rfl)]
      cases dfs φ fuel (l.negate :: lits t) <;> simp [after, backtrack_cons_true]
  termination_by fuel => fuel

/-- The answer of the search without skipping. -/
def answer (φ : CNF ℕ) : Answer :=
  match dfs φ (depth φ) [] with
  | some π => .sat π
  | none => .unsat

/-- **The trail run finds the answer** within `2 ^ (N + 1)` steps, where `N` is the number of
distinct variables of `φ`. -/
theorem run_answer (φ : CNF ℕ) :
    ∃ k ≤ 2 ^ (depth φ + 1), run φ k [] = some (answer φ) :=
  ⟨nodes φ (depth φ) [], (nodes_lt φ (depth φ) []).le, by
    have h := run_add_nodes φ (depth φ) [] 0 (by simp [openVars_nil, depth])
    cases hd : dfs φ (depth φ) [] <;> simpa [answer, after, backtrack, hd] using h⟩

end Trail

end Cslib.Algorithms.Lean.DPLL
