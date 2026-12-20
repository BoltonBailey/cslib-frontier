/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.Synchronous
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.RankedTermGraph
public import Mathlib.Data.ENat.Lattice

/-!
# Principal assignments and minimum arrow depth for closed STLC terms

A principal assignment gives types at all occurrences and binders. Each valid
assignment is recovered by one simultaneous substitution. Substituting for an
atom never decreases arrow depth, so a principal assignment minimizes the maximum
depth. This is the quantity measured by the height of the quotient.

## Main results

* `Typing.exists_principalAssignment` gives a principal assignment over finitely many
  variables, starting from an ordinary CSLib typing derivation.
* `principalDepth_le_iff` characterizes upper bounds using any nonempty carrier of atoms.
* `compiled_closed_height_eq_principalDepth` identifies the quotient height with the
  minimum depth bound. Untypable terms have `principalDepth` equal to `⊤`.
* `principalDepth_le_iff_rounds_peel` characterizes this bound by synchronous
  decomposition and leaf peeling.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped TermRewriting

universe u v w

variable {Var : Type u} {Base : Type v} {X : Type w} {t : Term Var}

private def typingDepths (t : Term Var) : Set ℕ :=
  {d : ℕ | ∃ τ : TypeSlot t → Ty Unit,
    SolvesTypeConstraints τ (compileTypeConstraints (fun _ => none) [] t id) ∧
    ∀ slot, (τ slot).arrowDepth ≤ d}

/-- The least bound on the arrow depths of all node and binder types in a
solution of the closed term's equations, or `⊤` if there is no solution. -/
noncomputable def principalDepth (t : Term Var) : ℕ∞ :=
  ⨅ d : typingDepths t, (d.val : ℕ∞)

variable [DecidableEq Var]

private theorem slots_iff (τ : TypeSlot t → Ty Base) :
    SolvesTypeConstraints τ (compileTypeConstraints (fun _ => none) [] t id) ↔
      (TypeAssignment.ofSlots t τ).Satisfies [] [] :=
  solvesTypeConstraints_iff_satisfies τ (Γ := []) (free := fun _ => none) (fun _ => rfl) t [] id

/-- For a closed program, quotient readback gives a principal assignment at the
source. A single substitution recovers every occurrence and binder of any other
valid assignment, even over a different carrier of atoms. -/
theorem compiled_closed_principal {problem : TypeProblem Base (InferencePort [] t)}
    (hc : compileTypingProblem [] t = some problem)
    (h : WellFounded problem.quotient.Child) :
    let p := TypeAssignment.ofSlots t (problem.principalTypes h ∘ Sum.inl)
    p.Satisfies [] [] ∧ ∀ (Y : Type w) (q : TypeAssignment Y t), q.Satisfies [] [] →
      ∃ σ : Base ⊕ problem.Classes → Ty Y, ∀ i, (p.atSlot i).liftTypes σ = q.atSlot i := by
  have free := problem.clashFree_of_no_declarations (declarations_of_compile_closed hc)
    (problem.graph.closure problem.requests)
  refine ⟨(compiled_closed_satisfies_iff hc _).mp (problem.principalTypes_satisfies free h), ?_⟩
  intro Y q valid
  have solved := (slots_iff q.atSlot).mpr (by rwa [TypeAssignment.ofSlots_atSlot])
  let name (y : Y) : Ty (Base ⊕ Y) := .base (.inr y)
  let values : InferencePort ([] : Context Var (Ty Base)) t → Ty (Base ⊕ Y) :=
    Sum.elim (fun i => (q.atSlot i).liftTypes name) (fun _ => q.root.liftTypes name)
  have model := (compiled_closed_satisfies_iff hc values).mpr
    ((slots_iff _).mp (solved.liftTypes name))
  obtain ⟨σ, sub⟩ := problem.principalTypes_factor model h
  -- Retract the inclusion of Y. Its values on rigid atoms are immaterial.
  let forget : Base ⊕ Y → Ty Y := Sum.elim (fun _ => q.root) .base
  let f : Base ⊕ problem.Classes → Ty (Base ⊕ Y) := Sum.elim (fun b => .base (.inl b)) σ
  refine ⟨fun x => (f x).liftTypes forget, fun i => ?_⟩
  rw [TypeAssignment.atSlot_ofSlots, ← Ty.liftTypes_liftTypes]
  apply (congrArg (Ty.liftTypes forget) (sub (.inl i))).trans
  change ((q.atSlot i).liftTypes name).liftTypes forget = q.atSlot i
  rw [Ty.liftTypes_liftTypes]
  exact Ty.liftTypes_id _

/-- A closed typable term has a principal assignment over a finite set of type
variables. Every valid assignment, over any carrier, is obtained by a single
substitution at all occurrences and binders. -/
theorem Typing.exists_principalAssignment [HasFresh Var] {A : Ty Base} (typed : Typing [] t A) :
    ∃ (X : Type u) (_ : Finite X) (p : TypeAssignment X t), p.Satisfies [] [] ∧
      ∀ (Y : Type w) (q : TypeAssignment Y t), q.Satisfies [] [] →
        ∃ σ : X → Ty Y, ∀ i, (p.atSlot i).liftTypes σ = q.atSlot i := by
  obtain ⟨problem, hc, h⟩ := typed.exists_acyclic_compilation Empty
  exact ⟨Empty ⊕ problem.Classes, inferInstance, _, compiled_closed_principal hc h⟩

/-- Every bounded solution witnesses an upper bound on the principal depth.
This bound requires no construction of the principal types. -/
theorem principalDepth_le {d : ℕ} {τ : TypeSlot t → Ty Base}
    (typed : (TypeAssignment.ofSlots t τ).Satisfies [] [])
    (bound : ∀ slot, (τ slot).arrowDepth ≤ d) : principalDepth t ≤ d := by
  refine iInf_le (fun k : typingDepths t => (k.val : ℕ∞)) ⟨d, ?_⟩
  refine ⟨_, ((slots_iff τ).mpr typed).liftTypes (fun _ => .base ()), fun slot => ?_⟩
  rw [Ty.arrowDepth_rename]
  exact bound slot

/-- A natural number bounds the principal depth precisely when it bounds every
occurrence and binder of some valid assignment over any fixed nonempty carrier. -/
theorem principalDepth_le_iff [Nonempty Base] {d : ℕ} :
    principalDepth t ≤ d ↔ ∃ a : TypeAssignment Base t, a.Satisfies [] [] ∧
      ∀ slot, (a.atSlot slot).arrowDepth ≤ d := by
  constructor
  · intro h
    have lt := h.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
    unfold principalDepth at lt
    obtain ⟨⟨k, τ, solved, bound⟩, hk⟩ := iInf_lt_iff.mp lt
    have kd : k ≤ d := Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hk)
    obtain ⟨a⟩ := ‹Nonempty Base›
    refine ⟨_, (slots_iff _).mp (solved.liftTypes fun _ => .base a), fun i => ?_⟩
    rw [TypeAssignment.atSlot_ofSlots, Ty.arrowDepth_rename]
    exact (bound i).trans kd
  · rintro ⟨a, valid, bound⟩
    exact principalDepth_le (τ := a.atSlot) (by rwa [TypeAssignment.ofSlots_atSlot]) bound

omit [DecidableEq Var] in
/-- A closed solution needs an arrow at the root of an abstraction or at the
function slot of an application. The empty context cannot type a variable. -/
theorem one_le_principalDepth (t : Term Var) : 1 ≤ principalDepth t := by
  classical
  unfold principalDepth
  apply le_iInf
  rintro ⟨d, τ, solved, bound⟩
  suffices 1 ≤ d from ENat.natCast_le_natCast.mpr this
  have valid := (slots_iff τ).mp solved
  cases t with
  | bvar _ | fvar _ => simp [TypeAssignment.ofSlots, TypeAssignment.Satisfies] at valid
  | abs body =>
    simp only [TypeAssignment.ofSlots, TypeAssignment.Satisfies] at valid
    have h := bound .result
    rw [valid.1, Ty.arrowDepth] at h
    exact (Nat.le_add_right 1 _).trans h
  | app f a =>
    simp only [TypeAssignment.ofSlots, TypeAssignment.Satisfies,
      TypeAssignment.ofSlots_root] at valid
    have h := bound (.function .result)
    rw [valid.1, Ty.arrowDepth] at h
    exact (Nat.le_add_right 1 _).trans h

private theorem principalDepth_le_sup [Fintype (TypeSlot t)] {a : TypeAssignment Base t}
    (valid : a.Satisfies [] []) :
    principalDepth t ≤ ↑(Finset.univ.sup fun i => (a.atSlot i).arrowDepth) :=
  principalDepth_le (τ := a.atSlot) (by rwa [TypeAssignment.ofSlots_atSlot])
    (fun i => Finset.le_sup (f := fun j => (a.atSlot j).arrowDepth) (Finset.mem_univ i))

omit [DecidableEq Var] in
/-- A term has finite principal depth exactly when it has a closed typing over
any fixed nonempty carrier of base types. -/
theorem principalDepth_lt_top_iff [HasFresh Var] [Nonempty Base] :
    principalDepth t < ⊤ ↔ ∃ A : Ty Base, Typing [] t A := by
  classical
  constructor
  · intro h
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h.ne
    obtain ⟨a, valid, _⟩ := (principalDepth_le_iff (Base := Base)).mp hd.ge
    exact ⟨_, valid.typing List.nodupKeys_nil⟩
  · rintro ⟨A, typed⟩
    obtain ⟨ann, _, valid⟩ := (typing_iff_exists_assignment List.nodupKeys_nil).mp typed
    let : Fintype (TypeSlot t) := Fintype.ofFinite _
    exact (principalDepth_le_sup valid).trans_lt (ENat.natCast_lt_top _)

/-- A joint principal assignment realizes the least possible maximum depth.
It suffices to factor assignments over one nonempty carrier. -/
theorem principalDepth_eq_of_factor [Fintype (TypeSlot t)] [Nonempty Base]
    {p : TypeAssignment X t} (valid : p.Satisfies [] [])
    (factor : ∀ q : TypeAssignment Base t, q.Satisfies [] [] →
      ∃ σ : X → Ty Base, ∀ i, (p.atSlot i).liftTypes σ = q.atSlot i) :
    principalDepth t = ↑(Finset.univ.sup fun i => (p.atSlot i).arrowDepth) := by
  have upper := principalDepth_le_sup valid
  refine le_antisymm upper ?_
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (upper.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨q, hq, bound⟩ := (principalDepth_le_iff (Base := Base)).mp hd.ge
  obtain ⟨σ, sub⟩ := factor q hq
  rw [← hd]
  apply ENat.natCast_le_natCast.mpr
  apply Finset.sup_le
  intro i _
  have hi := (p.atSlot i).arrowDepth_le_liftTypes σ
  rw [sub] at hi
  exact hi.trans (bound i)

/-- The syntax compiler's least finite quotient has height exactly the
principal depth, for every choice of the base type carrier. -/
theorem compiled_closed_height_eq_principalDepth
    {problem : TypeProblem Base (InferencePort [] t)}
    (hc : compileTypingProblem [] t = some problem)
    (h : WellFounded problem.quotient.Child)
    [Fintype problem.Classes] :
    ↑(Finset.univ.sup (problem.quotient.height h)) = principalDepth t := by
  let : Fintype (TypeSlot t) := Fintype.ofFinite _
  have ⟨valid, factor⟩ := compiled_closed_principal hc h
  rw [compiled_closed_height_sup_eq hc h, principalDepth_eq_of_factor valid (factor Unit)]
  simp only [TypeAssignment.atSlot_ofSlots, Function.comp_apply]

/-- The depth bound `d` is attainable exactly when compilation succeeds,
the partition after `d` synchronous rounds is stable and its quotient peels
in at most `d + 1` waves. Closed terms have no rigid atoms to clash. -/
theorem principalDepth_le_iff_rounds_peel (B : Type v) {d : ℕ} :
    principalDepth t ≤ d ↔
      ∃ problem : TypeProblem B (InferencePort [] t), compileTypingProblem [] t = some problem ∧
        let s := problem.graph.rounds problem.requests d
        problem.graph.round s = s ∧ ∀ v, (problem.graph.quotientGraph s).peeled (d + 1) v := by
  constructor
  · intro bound
    obtain ⟨a, valid, _⟩ := (principalDepth_le_iff (Base := B ⊕ Unit)).mp bound
    obtain ⟨p, τ, hc, solved, _⟩ := TypeAssignment.Satisfies.exists_compiled_solution
      (Γ := []) valid List.nodupKeys_nil
    obtain ⟨_, model, _⟩ := p.exists_isModel_of_satisfies solved
    obtain ⟨free, acyclic⟩ := model.closure_clashFree_acyclic
    have h := RankedTermGraph.wellFounded_child acyclic
    let : Fintype p.Classes := Fintype.ofFinite _
    rw [← compiled_closed_height_eq_principalDepth hc h, ENat.natCast_le_natCast] at bound
    have heights := fun v => Finset.sup_le_iff.mp bound v (Finset.mem_univ v)
    refine ⟨p, hc, ?_⟩
    dsimp only
    rw [RankedTermGraph.rounds_eq_closure_of_height_bound free h heights]
    exact ⟨RankedTermGraph.round_eq_self_iff.mpr (p.graph.closure_childClosed _),
      fun v => (RankedTermGraph.peeled_iff_height_lt h _ _).mpr (Nat.lt_succ_of_le (heights v))⟩
  · rintro ⟨p, hc, fixed, peeled⟩
    rw [RankedTermGraph.rounds_eq_closure_of_fixed fixed] at peeled
    have h : WellFounded p.quotient.Child :=
      ⟨fun v => RankedTermGraph.acc_of_peeled (peeled v)⟩
    let : Fintype p.Classes := Fintype.ofFinite _
    rw [← compiled_closed_height_eq_principalDepth hc h, ENat.natCast_le_natCast]
    exact Finset.sup_le fun v _ =>
      Nat.le_of_lt_succ ((RankedTermGraph.peeled_iff_height_lt h _ _).mp (peeled v))

-- The result of (λx. x) (λy. y) has depth one. Typing the function needs depth two.
private example :
    let t : Term ℕ := .app (.abs (.bvar 0)) (.abs (.bvar 0))
    (∃ A : Ty Unit, Typing [] t A ∧ A.arrowDepth = 1) ∧ principalDepth t = 2 := by
  intro t
  let a : Ty Unit := .base ()
  let b := Ty.arrow a a
  let ann : TypeAssignment Unit t :=
    .app b (.abs (.arrow b b) b (.bvar b)) (.abs b a (.bvar a))
  have valid : ann.Satisfies [] [] := ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  refine ⟨⟨b, valid.typing List.nodupKeys_nil, rfl⟩, ?_⟩
  have upper : principalDepth t ≤ (2 : ℕ) := by
    refine (principalDepth_le_iff (Base := Unit)).mpr ⟨ann, valid, fun i => ?_⟩
    unfold t at i
    cases i with
    | result => decide
    | function j | argument j =>
      cases j with
      | result | binder => decide
      | body i =>
        cases i
        decide
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (upper.trans_lt (ENat.natCast_lt_top _)).ne
  apply le_antisymm upper
  obtain ⟨q, hq, bound⟩ := (principalDepth_le_iff (Base := Unit)).mp hd.ge
  have hi := bound (.function .result)
  rw [← TypeAssignment.ofSlots_atSlot q] at hq
  simp only [t, TypeAssignment.ofSlots, TypeAssignment.Satisfies, TypeAssignment.root] at hq
  rw [hq.1, hq.2.2.1, Ty.arrowDepth, Ty.arrowDepth] at hi
  rw [← hd]
  exact ENat.natCast_le_natCast.mpr (show 2 ≤ d by omega)

-- A self-application would force a finite type to contain itself.
private example :
    principalDepth (.abs (.app (.bvar 0) (.bvar 0)) : Term ℕ) = ⊤ := by
  by_contra finite
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite
  obtain ⟨q, hq, _⟩ := (principalDepth_le_iff (Base := Unit)).mp hd.ge
  rw [← TypeAssignment.ofSlots_atSlot q] at hq
  simp only [TypeAssignment.ofSlots, TypeAssignment.Satisfies, TypeAssignment.root,
    List.getElem?_cons_zero, Option.some.injEq] at hq
  obtain ⟨_, app, fn, arg⟩ := hq
  rw [← fn, ← arg] at app
  have h := congrArg Ty.arrowDepth app
  simp only [Ty.arrowDepth] at h
  omega

end Cslib.LambdaCalculus.LocallyNameless.Stlc
