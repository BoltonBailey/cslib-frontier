/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.QueryCount
import Cslib.Foundations.Control.Monad.IsMonadHom.List

/-!
# Monadic list search with an oracle program

Running an oracle test `List.findM?` on a list evaluates against a deterministic oracle as
`List.find?` (`Cslib.OracleComp.evalPure_findM?`), satisfies a cost bound `xs.length * n` when each
test costs at most `n` (`Cslib.OracleComp.IsCostBounded.findM?`), preserves query predicates
(`Cslib.OracleComp.QueriesSatisfy.findM?`), and only returns elements of the searched list
(`Cslib.OracleComp.mem_of_some_mem_supportWith_findM?`). For `List.anyM`,
`Cslib.OracleComp.IsCostBounded.anyM` gives the corresponding `xs.length * n` cost bound. For steps
returning an `Option` via `List.findSomeM?`, `Cslib.OracleComp.evalPure_findSomeM?` and
`Cslib.OracleComp.IsCostBounded.findSomeM?` give the corresponding deterministic evaluation and
`xs.length * n` cost bound. These are the search counterparts of
`Cslib.OracleComp.IsCostBounded.mapM` and `Cslib.OracleComp.QueriesSatisfy.mapM` in
`CslibFrontier.Languages.Probabilistic.Traverse.SupportWith`.

## Main results

* `Cslib.OracleComp.evalPure_findM?`: deterministic evaluation reduces `findM?` to `List.find?`.
* `Cslib.OracleComp.evalPure_findSomeM?`: deterministic evaluation reduces `findSomeM?` to
  `List.findSome?`.
* `Cslib.OracleComp.IsCostBounded.findSomeM?`: a `findSomeM?` search over `xs` whose steps each
  cost at most `n` costs at most `xs.length * n`.
* `Cslib.OracleComp.IsCostBounded.findM?`: a search over `xs` whose tests each cost at most `n`
  costs at most `xs.length * n`.
* `Cslib.OracleComp.IsCostBounded.anyM`: an `anyM` search over `xs` whose tests each cost at most
  `n` costs at most `xs.length * n`.
* `Cslib.OracleComp.QueriesSatisfy.findM?`: a search makes only calls that its tests make.
* `Cslib.OracleComp.mem_of_some_mem_supportWith_findM?`: any element returned as `some a` by
  `findM?` belongs to the searched list.
* `Cslib.ProbOracleComp.eval_run_findSomeM?_eq_find?`: evaluate `(t.findSomeM? select).run O` to
  `PMF.pure ((t.find? pred).map extract)` when every element of `t` evaluates deterministically.
-/

public section

namespace Cslib.OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- Against a deterministic oracle, `findSomeM?` is `findSome?` on the steps' values: the search
returns the first `some` value produced. -/
@[simp]
theorem evalPure_findSomeM? (h : (q : ι) → spec q) {β : Type}
    (f : α → OracleComp spec (Option β)) (xs : List α) :
    evalPure h (xs.findSomeM? f) = xs.findSome? fun x => evalPure h (f x) := by
  change Id.run (evalPure h _) = _
  rw [(isMonadHom_evalPure h).map_listFindSomeM?, List.idRun_findSomeM?]
  rfl

/-- Against a deterministic oracle, `findM?` is `find?` on the tests' values: the search returns
the first element whose test evaluates to `true`. -/
@[simp]
theorem evalPure_findM? (h : (q : ι) → spec q) (test : α → OracleComp spec Bool) (xs : List α) :
    evalPure h (xs.findM? test) = xs.find? fun x => evalPure h (test x) := by
  change Id.run (evalPure h _) = _
  rw [(isMonadHom_evalPure h).map_listFindM?, List.idRun_findM?]
  rfl

/-- A `findSomeM?` search whose steps each cost at most `n` costs at most `xs.length * n` on
every path. The bound can be attained when no step returns `some`; it does not use that the
search stops at the first kept result. -/
theorem IsCostBounded.findSomeM? {cost : ι → ℕ} {β : Type} {f : α → OracleComp spec (Option β)}
    {n : ℕ} {xs : List α} (h : ∀ a ∈ xs, IsCostBounded cost (f a) n) :
    IsCostBounded cost (xs.findSomeM? f) (xs.length * n) := by
  induction xs with
  | nil => rw [List.findSomeM?_nil]; exact .pure _ _
  | cons a xs ih =>
    rw [List.findSomeM?_cons, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine (h a List.mem_cons_self).bind fun opt => ?_
    cases opt with
    | none => exact ih fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    | some _ => exact .pure _ _

/-- A search whose tests each cost at most `n` costs at most `xs.length * n` on every path. The
bound can be attained when no test accepts; it does not use that the search stops at the first
accepted element. -/
theorem IsCostBounded.findM? {cost : ι → ℕ} {test : α → OracleComp spec Bool} {n : ℕ}
    {xs : List α} (h : ∀ a ∈ xs, IsCostBounded cost (test a) n) :
    IsCostBounded cost (xs.findM? test) (xs.length * n) := by
  rw [List.findM?_eq_findSomeM?]
  exact IsCostBounded.findSomeM? fun a ha => (h a ha).bind fun _ => .pure _ 0

/-- A search whose tests' calls all satisfy `p` makes only calls satisfying `p`. -/
theorem QueriesSatisfy.findM? {p : ι → Prop} {test : α → OracleComp spec Bool} {xs : List α}
    (h : ∀ a ∈ xs, QueriesSatisfy p (test a)) : QueriesSatisfy p (xs.findM? test) := by
  have h' := IsCostBounded.findM? h
  rw [Nat.mul_zero] at h'
  exact h'

/-- An `anyM` search whose tests each cost at most `n` costs at most `xs.length * n` on every
path. The bound can be attained when no test accepts; it does not use that the search stops at the
first accepted element. -/
theorem IsCostBounded.anyM {cost : ι → ℕ} {test : α → OracleComp spec Bool} {n : ℕ}
    {xs : List α} (h : ∀ a ∈ xs, IsCostBounded cost (test a) n) :
    IsCostBounded cost (xs.anyM test) (xs.length * n) := by
  induction xs with
  | nil => rw [List.anyM_nil]; exact .pure false _
  | cons a xs ih =>
    rw [List.anyM_cons, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine (h a List.mem_cons_self).bind fun b => ?_
    cases b
    · exact ih fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    · exact .pure true _

/-- Any element returned as `some a` by `List.findM?` is a member of the searched list. -/
theorem mem_of_some_mem_supportWith_findM? {possible : (q : ι) → Set (spec q)}
    {test : α → OracleComp spec Bool} {xs : List α} {a : α}
    (h : some a ∈ supportWith possible (xs.findM? test)) : a ∈ xs := by
  rw [List.findM?_eq_findSomeM?] at h
  induction xs with
  | nil =>
    rw [List.findSomeM?_nil] at h
    cases eq_of_mem_supportWith_pure h
  | cons x xs ih =>
    rw [List.findSomeM?_cons, mem_supportWith_bind_iff] at h
    obtain ⟨opt, hopt, hb⟩ := h
    rw [mem_supportWith_bind_iff] at hopt
    obtain ⟨b, -, hopt⟩ := hopt
    obtain rfl := eq_of_mem_supportWith_pure hopt
    cases b with
    | false => exact List.mem_cons_of_mem x (ih hb)
    | true =>
      have hax := Option.some.inj (eq_of_mem_supportWith_pure hb)
      exact hax ▸ List.mem_cons_self

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

/-- Running `t.findSomeM? select` against an oracle `O` returns
`PMF.pure ((t.find? pred).map extract)` whenever every element `e ∈ t` evaluates `(select e).run O`
to `PMF.pure (if pred e then some (extract e) else none)`. -/
theorem eval_run_findSomeM?_eq_find? {Query Item Result : Type} {spec : Query → Type}
    (O : (q : Query) → ProbComp (spec q))
    (select : Item → ProbOracleComp spec (Option Result))
    (pred : Item → Bool) (extract : Item → Result) (t : List Item)
    (hsel : ∀ e ∈ t,
      ProbComp.eval ((select e).run O) =
        PMF.pure (if pred e then some (extract e) else none)) :
    ProbComp.eval ((t.findSomeM? select).run O) =
      PMF.pure ((t.find? pred).map extract) := by
  induction t with
  | nil => simp [List.findSomeM?_nil]
  | cons e rest ih =>
    simp only [List.findSomeM?_cons, ProbOracleComp.run_bind, ProbComp.eval_bind,
      hsel e List.mem_cons_self, PMF.pure_bind]
    cases h : pred e <;> simp [h, ih fun e' he' => hsel e' (List.mem_cons_of_mem e he')]

end Cslib.ProbOracleComp
