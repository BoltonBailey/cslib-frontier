/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.TermEncoding
public import CslibFrontier.Computability.Complexity.Problems.Unification.ValidEquivalence
public import CslibFrontier.Computability.Complexity.Classes.P
import Cslib.Foundations.Relation.Basic
import CslibFrontier.Computability.Complexity.Problems.HornSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Polynomial-time decision of finite unifiability

This is the finite decision branch of `naive-unification` in
[DworkKanellakisMitchell1984], §3, pp. 41–42, on the subterm graph.

1. Start by identifying the roots. Propagate equality to corresponding
   children and close under transitivity until the relation stops growing.
2. Check homogeneity. Distinct function symbols in one class cause failure.
3. Coalesce the classes and check for cycles. A cycle rules out a finite unifier.

We use Horn forward chaining for both closures. It applies all enabled rules
in a pass, whereas DKM alternate propagation and transitivity. The first
closure gives the same least c-e relation even on inputs that fail a later
test. The second computes nonempty paths between classes using representatives.
For example, `x = f(x, x)` passes the head test. Coalescing the two sides
turns each argument edge into a self-loop.

## Main definitions

* `identify` saturates any finite list of nodes with ordered children.
* `related` is membership in this closure on the subterms of an equation.
* `solve` decides unifiability without constructing a substitution.

## Main results

* `isLeast_identify` and `isLeast_related` characterize the relation computed in step 1.
* `subst_eq_of_related` shows that every unifier identifies all pairs in this relation.
* `solve_eq_true_iff_homogeneous_and_acyclic` gives the tests in steps 2 and 3.
* `solve_eq_true_iff` proves correctness via Proposition 1.
* `solve_eq_isSome_unify` proves agreement with the library unifier.
* `computableInPolyTime_solve` and `mem_P` bound the cost in binary input bits
  given a polynomial-time procedure for `symbolTag`.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §3, pp. 41–42.
-/

public section

open Cslib.TermRewriting Cslib.Logic.PL FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity.Unification

variable {V : Type}

/-! ### Horn closure of pairs of nodes -/

private def transitivity (ns : List V) : CNF (V × V) :=
  ns.flatMap fun x => ns.flatMap fun y => ns.map fun z =>
    Clause.imp [(x, y), (y, z)] (x, z)

private theorem eval_transitivity (ns : List V) (a : V × V → Bool) :
    (transitivity ns).eval a = true ↔
      ∀ x ∈ ns, ∀ y ∈ ns, ∀ z ∈ ns, a (x, y) → a (y, z) → a (x, z) := by
  simp [transitivity, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, and_imp]

private def saturate [DecidableEq V] (φ : CNF (V × V)) :=
  HornSAT.forced φ (φ.numVars + 1)

-- Read the least Horn model as a binary relation on nodes. Both programs
-- consist of positive rules, so the full relation witnesses satisfiability.
private theorem isLeast_saturate [DecidableEq V] (φ : CNF (V × V))
    (P : (V → V → Prop) → Prop) (horn : φ.IsHorn)
    (spec : ∀ a, φ.eval a = true ↔ P (fun x y => a (x, y) = true))
    (full : P (fun _ _ => True)) :
    IsLeast {r | P r} (fun x y => (x, y) ∈ saturate φ) := by
  classical
  have least := HornSAT.isLeast_assignment horn
    ⟨fun _ => true, (spec _).mpr (by simpa using full)⟩
  constructor
  · simpa only [HornSAT.assignment, List.contains_iff_mem, saturate, Set.mem_ofPred_eq] using
      (spec _).mp least.1
  · intro r hr x y h
    let a (v : V × V) := decide (r v.1 v.2)
    have ha : φ.eval a = true := (spec a).mpr (by simpa [a] using hr)
    have hxy := Bool.le_iff_imp.mp (least.2 ha (x, y)) (List.contains_iff_mem.mpr h)
    simpa [a] using hxy

/-! ### Step 1. Identify the roots and close under correspondence and equivalence -/

private def identificationRules (ns : List V) (children : V → List V) (u v : V) :
    CNF (V × V) :=
  [((u, v), true)] :: transitivity ns ++ ns.flatMap fun x =>
    [((x, x), true)] :: ns.flatMap fun y =>
      Clause.imp [(x, y)] (y, x) ::
        ((children x).zip (children y)).map fun uv => Clause.imp [(x, y)] uv

-- Specializing this program in callers would require a public import of the
-- CNF implementation, which the interface does not use.
/-- Saturate the pair `(u, v)` under the equivalence laws and propagation to
corresponding children. We use the same program on explicit subterms and DAG indices.
The cubic set of transitivity rules can make evaluation slow. -/
@[nospecialize]
def identify [DecidableEq V] (ns : List V) (children : V → List V) (u v : V) : List (V × V) :=
  saturate (identificationRules ns children u v)

/-- Forward chaining gives the least correspondence equivalence identifying `u` and `v`. -/
theorem isLeast_identify [DecidableEq V] (ns : List V) (children : V → List V) (u v : V) :
    IsLeast {r | CorrespondenceEquivalence ns children r ∧ r u v}
      (fun x y => (x, y) ∈ identify ns children u v) := by
  refine isLeast_saturate (identificationRules ns children u v)
    (fun r => CorrespondenceEquivalence ns children r ∧ r u v) ?_ ?_ ?_
  · simp only [CNF.IsHorn, identificationRules, transitivity, List.forall_mem_cons,
      List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
    simp [Clause.imp, Clause.impLits, Clause.IsHorn, Std.Internal.Sat.Literal.negate]
  · intro a
    simp only [identificationRules, CNF.eval_cons, CNF.eval_append, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_map_eq_true_iff, Bool.and_eq_true, eval_transitivity, Clause.eval_cons,
      Literal.eval_eq_true_iff, Clause.eval_nil, Bool.or_false, Clause.eval_imp,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    grind only [CorrespondenceEquivalence]
  · exact ⟨⟨by simp, by simp, by simp, by simp⟩, trivial⟩

/-- The least relation is computable in polynomial time when the node list,
the two vertices and access to the children are all polynomial time.
The table of children may itself depend on the input. -/
@[fun_prop]
theorem computableInPolyTime_identify [DecidableEq V] {A : Type} {e : A ↪ List Bool}
    {enc : V ↪ List Bool} {ns : A → List V} {args : A → V → List V} {u v : A → V}
    (hn : ComputableInPolyTime ns e (encList enc))
    (ha : ComputableInPolyTime (fun p : A × V => args p.1 p.2) (encProd e enc) (encList enc))
    (hu : ComputableInPolyTime u e enc) (hv : ComputableInPolyTime v e enc) :
    ComputableInPolyTime (fun a => identify (ns a) (args a) (u a) (v a)) e
      (encList (encProd enc enc)) := by
  let pair := encProd enc enc
  have hs : ComputableInPolyTime saturate (encCNFOver pair) (encList pair) :=
    HornSAT.computableInPolyTime_forced
  fun_prop [identify, identificationRules, transitivity]

variable {L : Language.{0, _}} {α : Type}

variable (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ)

/-- The pairs identified by forward chaining, including on rejected inputs.
The numbering supplies decidable equality. The relation is independent of the numbering
by uniqueness in `isLeast_related`. -/
def related (p : UnificationInstance L α) (x y : L.Term α) : Prop :=
  letI := (encTerm code).injective.decidableEq
  (x, y) ∈ identify (nodes p) children p.lhs p.rhs

/-- Forward chaining computes DKM's least c-e relation identifying the roots (p. 42). -/
theorem isLeast_related (p : UnificationInstance L α) :
    IsLeast {r | CorrespondenceEquivalence (nodes p) children r ∧ r p.lhs p.rhs}
      (related code p) := by
  let _ := (encTerm code).injective.decidableEq
  exact isLeast_identify (nodes p) children p.lhs p.rhs

variable {code} in
/-- Every unifier of the roots identifies all pairs in the least c-e relation.
Correspondence propagates to children. It need not identify two applications
whose arguments have become equal. -/
theorem subst_eq_of_related {β : Type*} {p : UnificationInstance L α} {σ : α → L.Term β}
    {x y : L.Term α} (h : IsUnifier σ p.lhs p.rhs) (hxy : related code p x y) :
    x.subst σ = y.subst σ :=
  (isLeast_related code p).2
    ⟨(ValidEquivalence.of_subst (nodes p) σ).toCorrespondenceEquivalence, h⟩ x y hxy

/-! ### Steps 2 and 3. Test homogeneity and the quotient graph -/

private def checkHeads [DecidableEq (L.Term α)] (ns : List (L.Term α))
    (pairs : List (L.Term α × L.Term α)) : Bool :=
  ns.all fun x => ns.all fun y =>
    !(pairs.contains (x, y)) || isVar x || isVar y || decide (code (root x) = code (root y))

-- Replace both ends of each child-parent edge by all representatives of their classes.
private def quotientEdges [DecidableEq (L.Term α)] (ns : List (L.Term α))
    (pairs : List (L.Term α × L.Term α)) : List (L.Term α × L.Term α) :=
  ns.flatMap fun t => (children t).flatMap fun u =>
    (ns.filter fun x => pairs.contains (x, u)).flatMap fun x =>
      (ns.filter fun y => pairs.contains (t, y)).map fun y => (x, y)

private theorem mem_quotientEdges [DecidableEq (L.Term α)] (ns : List (L.Term α))
    (pairs : List (L.Term α × L.Term α)) (x y : L.Term α) :
    (x, y) ∈ quotientEdges ns pairs ↔ QuotientChild ns (fun t u => (t, u) ∈ pairs) x y := by
  simp only [quotientEdges, List.mem_flatMap, List.mem_filter, List.contains_iff_mem,
    List.mem_map, QuotientChild]
  grind only

private def pathRules [DecidableEq (L.Term α)] (ns : List (L.Term α))
    (pairs : List (L.Term α × L.Term α)) : CNF (L.Term α × L.Term α) :=
  (quotientEdges ns pairs).map (fun e => [(e, true)]) ++ transitivity ns

private theorem mem_paths [DecidableEq (L.Term α)] (ns : List (L.Term α))
    (pairs : List (L.Term α × L.Term α)) (x y : L.Term α) :
    (x, y) ∈ saturate (pathRules ns pairs) ↔
      Relation.TransGen (QuotientChild ns (fun t u => (t, u) ∈ pairs)) x y := by
  let edge := QuotientChild ns (fun t u => (t, u) ∈ pairs)
  have least := isLeast_saturate (pathRules ns pairs)
    (fun r => edge ≤ r ∧ ∀ a ∈ ns, ∀ b ∈ ns, ∀ c ∈ ns, r a b → r b c → r a c)
    (by
      simp only [CNF.IsHorn, pathRules, transitivity, List.forall_mem_append,
        List.forall_mem_flatMap, List.forall_mem_map]
      simp [Clause.imp, Clause.impLits, Clause.IsHorn, Std.Internal.Sat.Literal.negate])
    (by
      intro a
      simp only [pathRules, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
        eval_transitivity, Clause.eval_cons, Literal.eval_eq_true_iff, Clause.eval_nil,
        Bool.or_false, Prod.forall, mem_quotientEdges]
      exact Iff.rfl)
    ⟨fun _ _ _ => trivial, by simp⟩
  constructor
  · -- The transitive closure is a model of the path rules.
    exact @least.2 (Relation.TransGen edge)
      ⟨Relation.TransGen.le_transGen, fun _ _ _ _ _ _ => Relation.TransGen.trans⟩ x y
  · -- Each nonempty path is generated by a seed and transitivity.
    intro path
    obtain ⟨step, chain⟩ := least.1
    have hx : x ∈ ns := by
      obtain ⟨_, first, _⟩ := Relation.TransGen.head'_iff.mp path
      exact first.1
    induction path with
    | single e => exact step _ _ e
    | tail pre e ih => exact chain x hx _ e.1 _ e.2.1 ih (step _ _ e)

/-- Decide finite unifiability by the three steps of DKM §3 without expanding a substitution.

`#eval` can be slow even on small inputs. Forward chaining scans transitivity rules for
every triple of subterm occurrences. For small examples with decidable equality, use
`(Cslib.TermRewriting.unify p.lhs p.rhs).isSome` (see `solve_eq_isSome_unify`).

Using pairs of terms as Horn variables lets both closures reuse
`HornSAT.computableInPolyTime_forced` without a separate cost proof for numbering subterms. -/
def solve (p : UnificationInstance L α) : Bool :=
  letI := (encTerm code).injective.decidableEq
  let ns := nodes p
  let pairs := identify ns children p.lhs p.rhs
  checkHeads code ns pairs &&
    let paths := saturate (pathRules ns pairs)
    ns.all fun x => !paths.contains (x, x)

/-- The Boolean checks in `solve` test homogeneity and absence of cycles after coalescing
the classes of the computed relation, as in [DworkKanellakisMitchell1984], §3, p. 42. -/
theorem solve_eq_true_iff_homogeneous_and_acyclic (p : UnificationInstance L α) :
    solve code p = true ↔ Homogeneous (nodes p) (related code p) ∧
      Relation.Acyclic (QuotientChild (nodes p) (related code p)) := by
  let _ := (encTerm code).injective.decidableEq
  simp only [solve, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem, mem_paths]
  apply and_congr
  · simp [checkHeads, Homogeneous, related, or_assoc, imp_iff_not_or]
  · constructor
    · refine fun h => ⟨fun x path => ?_⟩
      obtain ⟨_, edge, _⟩ := Relation.TransGen.head'_iff.mp path
      exact h x edge.1 path
    · exact fun h x _ => h.irrefl x

/-- The decider accepts exactly the equations admitting a finite unifier. -/
theorem solve_eq_true_iff (p : UnificationInstance L α) :
    solve code p = true ↔ p ∈ Unifiable L α := by
  obtain ⟨hl, hr, closed⟩ := nodes_spec p
  exact (solve_eq_true_iff_homogeneous_and_acyclic code p).trans
    (mem_unifiable_iff_of_isLeast p _ hl hr closed (isLeast_related code p)).symm

/-- The decider accepts exactly when the library unifier succeeds. -/
theorem solve_eq_isSome_unify [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (p : UnificationInstance L α) : solve code p = (unify p.lhs p.rhs).isSome := by
  rw [Bool.eq_iff_iff, solve_eq_true_iff, mem_unifiable_iff_unify]

/-! ### Polynomial time in the length of the two encoded terms -/

variable {code} (htag : ComputableInPolyTime symbolTag (encSymbol code) encNat)
include htag

/-- Polynomial time for the Boolean decider, given polynomial-time access
to the variable tag and binary function arity. -/
@[fun_prop]
theorem computableInPolyTime_solve :
    ComputableInPolyTime (solve code) (encUnificationInstance L α code) encBool := by
  let _ := (encTerm code).injective.decidableEq
  have hc : ComputableInPolyTime code (encSymbol code) encNat := .of_eq fun _ => rfl
  -- As for `identify`, prove a separate bound for the path rules so `fun_prop`
  -- does not repeat the search for their generator inside `solve`.
  let e := encTerm code
  let encPair := encProd e e
  have hs : ComputableInPolyTime saturate (encCNFOver encPair) (encList encPair) :=
    HornSAT.computableInPolyTime_forced
  have hpath : ComputableInPolyTime
      (fun p : List (L.Term α) × List (L.Term α × L.Term α) => pathRules p.1 p.2)
      (encProd (encList e) (encList encPair)) (encCNFOver encPair) := by
    fun_prop [pathRules, quotientEdges, transitivity]
  fun_prop [solve, checkHeads]

/-- Finite unifiability is in P for any symbol numbering from which a machine
can distinguish variables and read binary arities in polynomial time. -/
theorem mem_P : Unifiable L α ∈ P (encUnificationInstance L α code) :=
  ⟨solve code, computableInPolyTime_solve htag, fun p => (solve_eq_true_iff code p).symm⟩

end Cslib.Complexity.Unification
