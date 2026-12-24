/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.PinnedLeaves
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ContextRows
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.IndexedPrincipalTyping

/-!
# Principal inference for open STLC fragments

The atom prefix specifies the ports to pin to distinct constants. Its classes
are leaves exactly when none has acquired an arrow descriptor. The remaining
leaves are unknowns named by their class addresses. This naming preserves
depth and the substitution acts simultaneously at all source and stack ports.

## Main results

* `IndexedTypeGraph.exists_contextSolution_iff` characterizes solvability by
  acyclicity and the distinct leaf condition.
* `ContextLayout.height_bound` bounds the height of every quotient class.
* `exists_principalAssignment_of_openPrincipalDepth` gives a principal
  assignment for any typable fragment.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open FirstOrder Untyped TermRewriting TermRewriting.RankedTermGraph IndexedTypeGraph

variable {Var Base F X : Type*}
  {n k : ℕ} {rows : Fin n → ScopedRow n} {fit : k ≤ n}
  {scope : List (Fin n)} {root : Fin n} {t : Term Var} {names : Fin k ↪ Base}
  {Δ : List (Ty (Base ⊕ F))} {source : ResolvedLayout rows scope root t}

namespace IndexedTypeGraph

/-- The atoms use the binder ports of the first `k` rows. -/
@[expose] def atomVertex (fit : k ≤ n) (a : Fin k) : Fin (3 * n) :=
  port (atomPort fit a)

/-- Atom vertices have the first `k` odd addresses. -/
@[simp] theorem atomVertex_val (fit : k ≤ n) (a : Fin k) :
    (atomVertex fit a).val = 2 * a.val + 1 := by
  rw [atomVertex, port_val, atomPort, ScopedRow.binderPort_val]
  rfl

private def atomNames (names : Fin k ↪ Base) : Fin k ↪ (typeLanguage Base).Constants where
  toFun i := TypeSymbol.atom (names i)
  inj' _ _ he := names.injective (TypeSymbol.atom.inj he)

private theorem typeTermEquiv_pin (names : Fin k ↪ Base) (i) :
    typeTermEquiv (X := X) (.base (.inl (names i))) = (atomNames names i).term := by
  rw [typeTermEquiv_atom]
  exact congrArg (Language.Term.func (L := typeLanguage Base) (TypeSymbol.atom (names i)))
    (Subsingleton.elim _ _)

private theorem atAtom {τ : Fin (2 * n) → Ty (Base ⊕ X)}
    {value : Fin (3 * n) → (typeLanguage Base).Term X}
    (ports : ∀ p, value (port p) = typeTermEquiv (τ p))
    (ok : ContextSolution rows names fit τ) (i) :
    value (atomVertex fit i) = (atomNames names i).term := by
  rw [atomVertex, ports, ok.fixed, typeTermEquiv_pin]

private theorem positive (Base : Type*) (rows : Fin n → ScopedRow n)
    (v) {m : ℕ} {f : (typeLanguage Base).Functions m} {xs}
    (eq : (graph Base rows).node v = .app f xs) : m ≠ 0 := by
  rcases graph_binary Base rows v with hv | ⟨_, hv⟩ <;> rw [hv] at eq <;> cases eq
  decide

end IndexedTypeGraph

/-- A solution precludes cycles, aliases between atoms, and arrows at atom ports. -/
theorem ContextSolution.criterion {τ : Fin (2 * n) → Ty (Base ⊕ X)}
    (ok : ContextSolution rows names fit τ) :
    Relation.Acyclic (quotient Base rows).Child ∧
      (graph Base rows).DistinctLeaves (requests rows) (atomVertex fit) := by
  obtain ⟨_, model, ports⟩ := (numeric_iff_model rows τ).mp ok.solves
  exact ⟨model.closure_clashFree_acyclic.2,
    model.distinctLeaves (positive Base rows) (atomNames names) (atAtom ports ok)⟩

namespace IndexedTypeGraph

/-- The result of assigning constants to the pinned classes and addresses to
the others. A single substitution recovers all ports of any other model
with unknowns in `Y`. -/
structure IsPrincipalSolution (rows : Fin n → ScopedRow n) (names : Fin k ↪ Base)
    (fit : k ≤ n) (ty : Fin (2 * n) → Ty (Base ⊕ Fin (3 * n))) (Y : Type*) : Prop where
  /-- The assignment solves the equations with atoms fixed. -/
  solution : ContextSolution rows names fit ty
  /-- The same substitution works at all ports. -/
  factor (τ : Fin (2 * n) → Ty (Base ⊕ Y)) : ContextSolution rows names fit τ →
    ∃ σ : Fin (3 * n) → Ty (Base ⊕ Y), ∀ p, (ty p).subst σ = τ p

/-- Read the least quotient at any injective class addresses. A pin is
named by its atom and every unpinned class retains its address. -/
theorem principal_at_pins (names : Fin k ↪ Base) (Y : Type*)
    (pins : (graph Base rows).DistinctLeaves (requests rows) (atomVertex fit))
    (h : WellFounded (quotient Base rows).Child)
    (addr : Classes Base rows ↪ Fin (3 * n)) (name : Classes Base rows → Base ⊕ Fin (3 * n))
    (fixed : ∀ i, name (Quotient.mk _ (atomVertex fit i)) = .inl (names i))
    (rest : ∀ c, name c = .inr (addr c) ∨
      ∃ i, Quotient.mk _ (atomVertex fit i) = c) :
    let ty := fun p => (principalTypes Base rows h p).subst (fun c => .base (name c))
    IsPrincipalSolution rows names fit ty Y ∧
      ∀ p, (ty p).arrowDepth = (principalTypes Base rows h p).arrowDepth := by
  intro ty
  let leaf (c) := typeTermEquiv (Ty.base (name c))
  let val := fun v => ((quotient Base rows).readback h (Quotient.mk _ v)).subst leaf
  have marked (i) : leaf (Quotient.mk _ (atomVertex fit i)) = (atomNames names i).term := by
    unfold leaf
    rw [fixed, typeTermEquiv_pin]
  have other (c) : leaf c = .var (addr c) ∨
      ∃ i, Quotient.mk _ (atomVertex fit i) = c := by
    exact (rest c).imp_left fun eq => by unfold leaf; rw [eq, typeTermEquiv_meta]
  obtain ⟨model, pinned, factor⟩ :=
    pins.principal (graph_clashFree Base rows _) h (atomNames names) addr leaf marked other Y
  have atPort (p) : typeTermEquiv (ty p) = val (port p) := by
    unfold ty
    rw [← typeTermEquiv_subst, principalTypes, portTypes, Equiv.apply_symm_apply]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun p => ?_⟩
  · exact (numeric_iff_model rows ty).mpr ⟨val, model, fun p => (atPort p).symm⟩
  · intro i
    apply typeTermEquiv.injective
    rw [atPort, typeTermEquiv_pin]
    exact pinned i
  · intro τ ok
    obtain ⟨value, otherModel, ports⟩ := (numeric_iff_model rows τ).mp ok.solves
    obtain ⟨σ, sub⟩ := factor value otherModel (atAtom ports ok)
    refine ⟨fun v => typeTermEquiv.symm (σ v), fun p => typeTermEquiv.injective ?_⟩
    rw [← typeTermEquiv_subst, atPort, ← ports]
    simp only [Equiv.apply_symm_apply]
    exact sub _
  · exact Ty.arrowDepth_subst_base _ name

private theorem principal_of_criterion (names : Fin k ↪ Base)
    (ok : Relation.Acyclic (quotient Base rows).Child ∧
      (graph Base rows).DistinctLeaves (requests rows) (atomVertex fit)) :
    ∃ ty, IsPrincipalSolution rows names fit ty ℕ := by
  let addr : Classes Base rows ↪ Fin (3 * n) := ⟨Quotient.out, Quotient.out_injective⟩
  obtain ⟨name, fixed, rest⟩ := ok.2.exists_naming (Sum.inl ∘ names) (Sum.inr ∘ addr)
  exact ⟨_, (principal_at_pins names ℕ ok.2 (wellFounded_child ok.1) addr name fixed rest).1⟩

/-- The only obstructions to solving these binary equations with fixed
atoms are cycles, merged atoms, and atom classes with an arrow descriptor. -/
theorem exists_contextSolution_iff (names : Fin k ↪ Base) (fit : k ≤ n) :
    (∃ τ : Fin (2 * n) → Ty (Base ⊕ Fin (3 * n)), ContextSolution rows names fit τ) ↔
      Relation.Acyclic (quotient Base rows).Child ∧
        (graph Base rows).DistinctLeaves (requests rows) (atomVertex fit) := by
  refine ⟨fun ⟨_, ok⟩ => ok.criterion, fun ok => ?_⟩
  obtain ⟨value, model, fixed⟩ := (exists_isModel_pinned_iff (graph Base rows) (requests rows)
    (atomVertex fit) (atomNames names) (positive Base rows)).mpr ⟨graph_clashFree Base rows _, ok⟩
  refine ⟨_, numeric_of_model rows model, fun i => typeTermEquiv.injective ?_⟩
  rw [Equiv.apply_symm_apply, typeTermEquiv_pin]
  exact fixed i

/-- The first request from every helper attaches it to an ordinary port.
There are no isolated helper classes with unreported depth. -/
private theorem exists_port (q : Classes Base rows) : ∃ p, Quotient.mk _ (port p) = q := by
  induction q using Quotient.inductionOn with
  | _ v =>
    obtain ⟨p | i, rfl⟩ := (vertexEquiv n).surjective v
    · exact ⟨p, rfl⟩
    obtain ⟨p, edge⟩ : ∃ p, (helper i, port p) ∈ requests rows := by
      cases eq : (rows i).constraint i with
      | same lhs _ | arrow lhs _ _ =>
        exact ⟨lhs, (mem_requests_iff _ _).mpr ⟨i, 0, by rw [request, eq]; rfl⟩⟩
    exact ⟨p, (Quotient.sound (closure_request edge)).symm⟩

end IndexedTypeGraph

variable [DecidableEq Var]

namespace ContextLayout

variable (ctx : ContextLayout source names Δ)

/-- A bounded source typing provides a bounded solution at every numerical port. -/
private theorem bounded_solution {d : ℕ} (bound : openPrincipalDepth Δ t ≤ d) :
    ∃ τ : Fin (2 * n) → Ty (Base ⊕ Unit), ContextSolution rows names ctx.fit τ ∧
      ∀ p, (τ p).arrowDepth ≤ d := by
  obtain ⟨_, _, inst, valid, stack, depth⟩ := openPrincipalDepth_le_iff.mp bound
  obtain ⟨τ, ok, _, _, ports⟩ := ctx.extend inst valid
  refine ⟨τ, ok, fun p => ?_⟩
  rcases ports p with ⟨s, eq⟩ | ⟨A, hA, sub⟩
  · rw [eq]
    exact depth _
  · exact (Ty.arrowDepth_le_of_mem_subtrees sub).trans (stack A hA)

include ctx in
/-- A source depth bound suffices for both phases of binary inference.
The bound includes the supplied types even when their binders are unused. -/
theorem height_bound {d : ℕ} (bound : openPrincipalDepth Δ t ≤ d) :
    ∃ h : WellFounded (quotient Base rows).Child, ∀ q, (quotient Base rows).height h q ≤ d := by
  obtain ⟨τ, ok, depths⟩ := ctx.bounded_solution bound
  obtain ⟨_, model, _⟩ := (numeric_iff_model rows τ).mp ok.solves
  let h := wellFounded_child model.closure_clashFree_acyclic.2
  obtain ⟨σ, factor⟩ := principalTypes_factor rows h ok.solves
  refine ⟨h, fun q => ?_⟩
  obtain ⟨p, rfl⟩ := exists_port q
  have height : (quotient Base rows).height h (Quotient.mk _ (port p)) =
      (principalTypes Base rows h p).arrowDepth := height_eq_arrowDepth_portTypes port h p
  rw [height]
  apply le_trans _ (depths p)
  rw [← factor p]
  exact Ty.arrowDepth_le_subst _ _

/-- A bounded numerical solution gives a bound on the minimum joint depth. -/
theorem depth_le {d : ℕ} {τ : Fin (2 * n) → Ty (Base ⊕ X)}
    (ok : ContextSolution rows names ctx.fit τ) (bound : ∀ p, (τ p).arrowDepth ≤ d) :
    openPrincipalDepth Δ t ≤ d := by
  refine openPrincipalDepth_le (ctx.instance_of_solution ok) (ctx.satisfies ok) ?_ ?_
  · intro A ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact bound _
  · intro s
    rw [TypeAssignment.atSlot_ofSlots]
    exact bound _

/-- Restriction from numerical ports transfers principality because every
source assignment extends back to a solution at all ports. -/
theorem principal {ty : Fin (2 * n) → Ty (Base ⊕ Fin (3 * n))}
    (p : IsPrincipalSolution rows names ctx.fit ty ℕ) :
    IsPrincipalAssignment Δ t (scope.map (ty ∘ ScopedRow.binderPort)) (ty ∘ source.ports) := by
  refine ⟨ctx.instance_of_solution p.solution, ctx.satisfies p.solution, ?_⟩
  intro other a inst sat
  obtain ⟨τ, solved, stack, atSource, _⟩ := ctx.extend inst sat
  obtain ⟨σ, sub⟩ := p.factor τ solved
  refine ⟨σ, ?_, fun s => (sub _).trans (atSource s)⟩
  rw [List.map_map, ← stack]
  exact List.map_congr_left fun _ _ => sub _

include ctx in
/-- A layout is solvable exactly when the source has finite joint depth.
No memory, address order, or execution is involved. -/
theorem depth_lt_top_iff :
    openPrincipalDepth Δ t < ⊤ ↔ Relation.Acyclic (quotient Base rows).Child ∧
      (graph Base rows).DistinctLeaves (requests rows) (atomVertex ctx.fit) := by
  constructor
  · intro finite
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite.ne
    obtain ⟨_, ok, _⟩ := ctx.bounded_solution hd.ge
    exact ok.criterion
  · intro good
    obtain ⟨_, ok⟩ := (exists_contextSolution_iff names ctx.fit).mpr good
    exact openPrincipalDepth_lt_top_of_satisfies (ctx.instance_of_solution ok) (ctx.satisfies ok)

end ContextLayout

/-- A typable fragment has one principal assignment over finitely many
unknowns. No scoping assumption is necessary since the typing implies it. -/
theorem exists_principalAssignment_of_openPrincipalDepth (finite : openPrincipalDepth Δ t < ⊤) :
    ∃ (m : ℕ) (stack : List (Ty (Base ⊕ Fin m))) (slots : TypeSlot t → Ty (Base ⊕ Fin m)),
      IsPrincipalAssignment Δ t stack slots := by
  obtain ⟨free, indices⟩ := scoped_of_openPrincipalDepth finite
  obtain ⟨n, _, _, _, _, names, _, ⟨ctx⟩, _⟩ := ContextLayout.exists_layout Δ free indices
  obtain ⟨ty, principal⟩ := principal_of_criterion names (ctx.depth_lt_top_iff.mp finite)
  exact ⟨3 * n, _, _, ctx.principal principal⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc
