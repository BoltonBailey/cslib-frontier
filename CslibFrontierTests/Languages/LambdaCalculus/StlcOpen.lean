/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelOpen
import Mathlib.Tactic.FinCases

/-!
# Fixed and shared assumptions in open STLC inference

Apply two named variables from a context that shares a type tree.
Vary only their owners to force an atom clash or application of an atom.
A second example tests whether two fragments agree about a shared unknown.
-/

-- No fixtures from this module are part of the library API.
set_option linter.privateModule false

namespace CslibFrontierTests.StlcOpen

open Cslib Cslib.PRAM Cslib.LambdaCalculus.LocallyNameless
open Stlc Stlc.IndexedTypeGraph Untyped TermRewriting.RankedTermGraph.Parallel

private def A : Ty (Fin 2) := .base 0
private def B : Ty (Fin 2) := .base 1

private def ty (i : Fin 3) : Ty (Fin 2) :=
  match i.val with
  | 0 => A
  | 1 => B
  | _ => .arrow A B

private def row : Fin 3 ↪ Fin 6 := Fin.castLEEmb (by decide)
private def names : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
private def term : Term ℕ := .app (.bvar 0) (.bvar 1)

private def rows (f x : Fin 3) (i : Fin 6) : ScopedRow 6 :=
  match i.val with
  | 0 => .leaf 0
  | 1 => .leaf 1
  | 2 => .arrow 0 1
  | 3 => .bound (row f)
  | 4 => .bound (row x)
  | _ => .app 3 4

private def source (f x : Fin 3) :
    ResolvedLayout (rows f x) [row f, row x, 2] 5 term :=
  .app (fnRow := 3) (argRow := 4) rfl
    (.bound (owner := row f) rfl rfl) (.bound (owner := row x) rfl rfl)

private def env (f x : Fin 3) : Context ℕ (Ty (Fin 2)) :=
  [⟨8, ty f⟩, ⟨9, ty x⟩, ⟨10, .arrow A B⟩]

private def fixed (f x : Fin 3) := schematicStack (stackOf (env f x)) Empty

private def table (f x : Fin 3) : ContextLayout (source f x) names (fixed f x) where
  count := 3
  row := row
  type i := (ty i).liftTypes fun b => .base (.inl b)
  roots := [f, x, 2]
  owners := rfl
  stack := rfl
  partition := by
    change [5, 3, 4, 0, 1, 2].Perm (List.finRange 6)
    decide
  subtree i := by
    refine List.mem_flatMap.mpr ⟨.arrow (.base (.inl 0)) (.base (.inl 1)), ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    fin_cases i <;> simp [ty, A, B, Ty.liftTypes, Ty.subtrees]
  fit := by decide
  atomRow a := by
    refine ⟨a.castLE (by decide), rfl, ?_⟩
    fin_cases a <;> rfl
  leaf i b h := by
    fin_cases i <;> cases h <;> refine ⟨rfl, ?_⟩ <;>
      intro j hj <;> fin_cases j <;> cases hj <;> rfl
  atom i b h := by
    fin_cases i <;> cases h
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
  arrow i C D h := by
    fin_cases i <;> cases h
    exact ⟨0, 1, rfl, rfl, rfl⟩

private theorem wf (f x : Fin 3) : HasWellFormed.wf (env f x) := by
  change [8, 9, 10].Nodup
  decide

private theorem typed : Typing (env 2 0) (openStack 0 (env 2 0).keys term) B :=
  .app (.var (wf 2 0) (List.mem_cons_self ..))
    (.var (wf 2 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private theorem types {X : Type} {stack : List (Ty (Fin 2 ⊕ X))}
    {slots : TypeSlot term → Ty (Fin 2 ⊕ X)}
    (joint : IsPrincipalAssignment (fixed 2 0) term stack slots) :
    slots (.function .result) = .arrow (.base (.inl 0)) (.base (.inl 1)) ∧
      slots (.argument .result) = .base (.inl 0) ∧ slots .result = .base (.inl 1) := by
  have valid := joint.valid
  rw [stackInstance_fixed.mp joint.inst] at valid
  obtain ⟨eq, fn, arg⟩ := valid
  have lhs : slots (.function .result) = .arrow (.base (.inl 0)) (.base (.inl 1)) :=
    (Option.some.inj fn).symm
  exact ⟨lhs, (Option.some.inj arg).symm, (Ty.arrow.inj (eq.symm.trans lhs)).2⟩

private theorem depth : openPrincipalDepth (fixed 2 0) term = 1 := by
  have finite := (openPrincipalDepth_lt_top_iff (wf 2 0) (source 2 0).no_free).mpr ⟨_, typed⟩
  obtain ⟨_, _, _, p⟩ := exists_principalAssignment_of_openPrincipalDepth finite
  obtain ⟨fn, arg, out⟩ := types p
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr ?_)
  · rw [fixed, ← ENat.natCast_one, p.depth_le_iff]
    constructor
    · rw [stackInstance_fixed.mp p.inst]
      simp [schematicStack, stackOf, env, ty, A, B, Ty.liftTypes, Ty.arrowDepth]
    · intro s
      cases s with
      | result => simp [out, Ty.arrowDepth]
      | function s => cases s; simp [fn, Ty.arrowDepth]
      | argument s => cases s; simp [arg, Ty.arrowDepth]
  · intro zero
    have low := ((p.depth_le_iff (d := 0)).mp zero.le).2 (.function .result)
    simp [fn, Ty.arrowDepth] at low

private theorem impossible (f x : Fin 3) (wrong : f = 0 ∨ x = 1) :
    ¬∃ C, Typing (env f x) (openStack 0 (env f x).keys term) C := by
  rintro ⟨C, h⟩
  have assn := (typing_openStack_iff (wf f x) (source f x).no_free).mp h
  simp only [term, hasAssignment_app, hasAssignment_bvar] at assn
  obtain ⟨arg, fn, eq⟩ := assn
  change some (ty f) = some (.arrow arg C) at fn
  change some (ty x) = some arg at eq
  have impossible := Option.some.inj fn
  rw [← Option.some.inj eq] at impossible
  rcases wrong with rfl | rfl
  · cases impossible
  · fin_cases f <;> cases impossible

variable {rule : WriteRule} {M P w : ℕ}

private def input (solver : OpenSolver rule 6 M P w) (f x : Fin 3) : Memory M w :=
  solver.binary.layout.compiler.input (rows f x) ⟨0, Nat.two_pow_pos _⟩

private theorem encoded (solver : OpenSolver rule 6 M P w) (f x : Fin 3) :
    solver.binary.layout.compiler.Encodes (input solver f x) (rows f x) :=
  solver.binary.layout.compiler.encodes_input _ _ solver.binary.width

private def Success (solver : OpenSolver rule 6 M P w) : Prop :=
  (solver.program (table 2 0).fit).FramedSpec rule (input solver 2 0) Set.univ (solver.limit 2)
    (fun m => PinCheck.Accepts solver.buffer m ∧
      ∃ (labels : Fin 18 → Fin 18)
        (dag : WellFounded (AtomCheck.returned solver.binary.layout (Fin 2) m).Child),
        solver.binary.layout.finish.round.graph.components.ReadsFlatLabels m labels ∧
        AtomCheck.readType names dag labels ((source 2 0).ports .result) = .base (.inl 1))

private theorem success (solver : OpenSolver rule 6 M P w) : Success solver := by
  obtain ⟨d, hd, spec⟩ := solver.of_typing (table 2 0) _ (encoded solver 2 0) typed
  have : d = 1 := by exact_mod_cast hd.symm.trans depth
  subst d
  refine spec.map ?_
  rintro m ⟨accepted, result⟩
  obtain ⟨labels, dag, flat, joint⟩ := result.joint_readback (table 2 0) accepted
  exact ⟨accepted, labels, dag, flat, (types joint).2.2⟩

private def Rejection (solver : OpenSolver rule 6 M P w) (f x : Fin 3) : Prop :=
  (solver.program (table f x).fit).FramedSpec rule (input solver f x) Set.univ
    (solver.limit 19) (fun m => ¬PinCheck.Accepts solver.buffer m)

private theorem rejection (solver : OpenSolver rule 6 M P w) (f x : Fin 3)
    (wrong : f = 0 ∨ x = 1) : Rejection solver f x :=
  (solver.decides_typing (table f x) (wf f x) _ (encoded solver f x)).map
    fun {_} status => mt status.mp (impossible f x wrong)

example : Success (openMinCrcwSolver (crcwWorkspaceWords_le 6) (crcwWidth 6)) :=
  success _

example : Success (openCrewSolver (crewWorkspaceWords_le 6) (crewWidth 6)) :=
  success _

example : Rejection (openMinCrcwSolver (crcwWorkspaceWords_le 6) (crcwWidth 6)) 2 1 :=
  rejection _ _ _ (.inr rfl)

example : Rejection (openCrewSolver (crewWorkspaceWords_le 6) (crewWidth 6)) 0 1 :=
  rejection _ _ _ (.inl rfl)

-- Refer to any binder of an arbitrarily long stack of atoms. No arrow
-- is introduced by the encoding, even when several binders share a type.
private theorem atomic_depth {xs : List (Fin 2)} {i : ℕ} (hi : i < xs.length) :
    openPrincipalDepth (schematicStack (xs.map Ty.base) Empty)
      (.bvar i : Term ℕ) = 0 := by
  refine le_antisymm ?_ bot_le
  change openPrincipalDepth _ _ ≤ ↑(0 : ℕ)
  let a : TypeAssignment (Fin 2 ⊕ Unit) (.bvar i : Term ℕ) := .bvar (.base (.inl xs[i]))
  refine openPrincipalDepth_le_iff_fixed.mpr ⟨?_, a, ?_, ?_⟩
  · intro C hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    exact le_rfl
  · simp [a, TypeAssignment.Satisfies, schematicStack, List.getElem?_eq_getElem hi,
      List.getElem?_map, Ty.liftTypes]
  · intro s
    cases s
    exact le_rfl

example {xs : List (Fin 2)} {i : ℕ} (hi : i < xs.length)
    {n k : ℕ} {rows : Fin n → ScopedRow n} {scope : List (Fin n)}
    {root : Fin n} {names : Fin k ↪ Fin 2}
    {src : ResolvedLayout rows scope root (.bvar i : Term ℕ)}
    (ctx : ContextLayout src names (schematicStack (xs.map Ty.base) Empty))
    (solver : OpenSolver rule n M P w)
    (mem : Memory M w) (valid : solver.binary.layout.compiler.Encodes mem rows) :
    (solver.program ctx.fit).FramedSpec rule mem Set.univ (solver.limit 1)
      (fun out => PinCheck.Accepts solver.buffer out ∧
        AtomCheck.Result solver.binary.layout ctx.fit solver.buffer (Fin 2) rows out 1) :=
  solver.of_openPrincipalDepth ctx mem valid (D := 0) (atomic_depth hi)

-- Close the outer free name under a local abstraction.
example : ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n))
    (r : Fin n) (names : Fin k ↪ Fin 2)
    (src : ResolvedLayout rows scope r (.abs (.bvar 2) : Term ℕ)),
    Nonempty (ContextLayout src names (schematicStack [A, B] Empty)) ∧ n ≤ 4 := by
  let Γ : Context ℕ (Ty (Fin 2 ⊕ Empty)) := [⟨8, .base (.inl 0)⟩, ⟨9, .base (.inl 1)⟩]
  exact (ContextLayout.exists_named_layout (Γ := Γ) (t := .abs (.fvar 9))
    ((Term.lcAt_iff_LC _).mp rfl) (by decide)).2

private def decls : List (Ty (Unit ⊕ Unit)) :=
  [.base (.inr ()), .base (.inl ()), .arrow (.base (.inr ())) (.base (.inl ()))]

-- The third entry is unused. The application forces its shared unknown
-- to be an arrow, making this entry deeper than any source type.
example : openPrincipalDepth decls term = 2 := by
  let A : Ty (Unit ⊕ Unit) := .base (.inl ())
  let T := Ty.arrow A A
  let a : TypeAssignment (Unit ⊕ Unit) term := .app A (.bvar T) (.bvar A)
  have inst : StackInstance decls [T, A, .arrow T A] := ⟨fun _ => T, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ∞) = ↑(2 : ℕ) by norm_cast]
    refine openPrincipalDepth_le (a := a) inst ⟨rfl, rfl, rfl⟩ ?_ ?_
    · intro B hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> decide
    · intro s
      cases s with
      | result => exact Nat.zero_le _
      | function i | argument i => cases i; decide
  · by_contra! lt
    obtain ⟨d, eq⟩ := ENat.ne_top_iff_exists.mp (lt.trans_le le_top).ne
    rw [← eq] at lt
    have small : d < 2 := by exact_mod_cast lt
    obtain ⟨_, b, ⟨g, rfl⟩, ok, outer, _⟩ := openPrincipalDepth_le_iff.mp eq.ge
    have app : HasAssignment [] _ term b.root := ⟨b, rfl, ok⟩
    simp only [term, hasAssignment_app, hasAssignment_bvar] at app
    obtain ⟨X, fn, _⟩ := app
    have force : g () = .arrow X b.root := Option.some.inj fn
    have higher : (Ty.arrow (g ()) A).arrowDepth ≤ d := outer _ (by
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [force] at higher
    change 1 + max (1 + max X.arrowDepth b.root.arrowDepth) A.arrowDepth ≤ d at higher
    omega

namespace Shared

-- f : A → B → A, g : B → B, x : ?α. The fragment results B → A and B
-- fit but the two forced instantiations of ?α are different.
private def template : List (Ty (Fin 2 ⊕ Unit)) :=
  [.arrow (.base (.inl 0)) (.arrow (.base (.inl 1)) (.base (.inl 0))),
    .arrow (.base (.inl 1)) (.base (.inl 1)), .base (.inr ())]

private def left : Term ℕ := .app (.bvar 0) (.bvar 2)
private def right : Term ℕ := .app (.bvar 1) (.bvar 2)

private def stack {X : Type} (a : Ty (Fin 2 ⊕ X)) : List (Ty (Fin 2 ⊕ X)) :=
  [.arrow (.base (.inl 0)) (.arrow (.base (.inl 1)) (.base (.inl 0))),
    .arrow (.base (.inl 1)) (.base (.inl 1)), a]

private theorem inst {X : Type} (a : Ty (Fin 2 ⊕ X)) : StackInstance template (stack a) :=
  ⟨fun _ => a, rfl⟩

private theorem separate :
    let a : Ty (Fin 2 ⊕ Unit) := .base (.inl 0)
    let b : Ty (Fin 2 ⊕ Unit) := .base (.inl 1)
    (StackInstance template (stack a) ∧ HasAssignment [] (stack a) left (.arrow b a)) ∧
    (StackInstance template (stack b) ∧ HasAssignment [] (stack b) right b) := by
  refine ⟨⟨inst _, ?_⟩, inst _, ?_⟩
  · simp only [left, hasAssignment_app, hasAssignment_bvar]
    exact ⟨.base (.inl 0), rfl, rfl⟩
  · simp only [right, hasAssignment_app, hasAssignment_bvar]
    exact ⟨.base (.inl 1), rfl, rfl⟩

-- On an accepting run, read both the inferred type of x in the context
-- and the types of the argument and the result from the same memory.
variable {n k : ℕ} {rows : Fin n → ScopedRow n} {scope : List (Fin n)}
  {root : Fin n} {names : Fin k ↪ Fin 2} {src : ResolvedLayout rows scope root left}

private def SpecializesX (ctx : ContextLayout src names template)
    (solver : OpenSolver rule n M P w) : Prop :=
  let mem := solver.binary.layout.compiler.input rows ⟨0, Nat.two_pow_pos w⟩
  ∃ out, (solver.program ctx.fit).run rule mem = some out ∧
    PinCheck.Accepts solver.buffer out.memory ∧ ∃ (labels : Fin (3 * n) → Fin (3 * n))
      (dag : WellFounded (AtomCheck.returned solver.binary.layout (Fin 2) out.memory).Child),
      let ty := AtomCheck.readType names dag labels
      solver.binary.layout.finish.round.graph.components.ReadsFlatLabels out.memory labels ∧
      scope.map (ty ∘ ScopedRow.binderPort) = stack (.base (.inl 0)) ∧
      ty (src.ports (.argument .result)) = .base (.inl 0) ∧
      ty (src.ports .result) = .arrow (.base (.inl 1)) (.base (.inl 0))

private theorem specializesX {ctx : ContextLayout src names template}
    {solver : OpenSolver rule n M P w} {S a b lanes shared live width : ℕ}
    (h : OpenSolver.Infers ctx solver S a b lanes shared live width) : SpecializesX ctx solver := by
  obtain ⟨inst, ann, _, valid⟩ := separate.1
  have finite := openPrincipalDepth_lt_top_of_satisfies inst valid
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite.ne
  obtain ⟨out, ran, _, _, _, accept, finish⟩ := h.run _
    (solver.binary.layout.compiler.encodes_input rows ⟨0, Nat.two_pow_pos _⟩ solver.binary.width)
  obtain ⟨_, _, labels, dag, flat, p⟩ := finish d hd.symm
  obtain ⟨g, eq⟩ := p.inst
  have assignment := p.valid
  rw [← eq] at assignment
  let ty := AtomCheck.readType names dag labels
  let slots := ty ∘ src.ports
  have fn : Ty.arrow (.base (.inl 0)) (.arrow (.base (.inl 1)) (.base (.inl 0))) =
      slots (.function .result) := Option.some.inj assignment.2.1
  have arg : g () = slots (.argument .result) := Option.some.inj assignment.2.2
  have solved := Ty.arrow.inj (fn.trans assignment.1)
  have pinned := arg.trans solved.1.symm
  refine ⟨out, ran, accept.mpr finite, labels, dag, flat,
    eq.symm.trans ?_, solved.1.symm, solved.2.symm⟩
  change stack (g ()) = _
  rw [pinned]

example : ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n))
    (r : Fin n) (names : Fin k ↪ Fin 2) (src : ResolvedLayout rows scope r left)
    (ctx : ContextLayout src names template),
    SpecializesX ctx (openMinCrcwSolver (crcwWorkspaceWords_le n) (crcwWidth n)) ∧
    SpecializesX ctx (openCrewSolver (crewWorkspaceWords_le n) (crewWidth n)) := by
  obtain ⟨_, _, _, _, _, _, _, ctx, _, both⟩ :=
    OpenSolver.compact (Δ := template) (t := left) rfl (by decide)
  exact ⟨_, _, _, _, _, _, _, ctx, specializesX both.minCrcw, specializesX both.crew⟩

private theorem incompatible : openPrincipalDepth template (.app left right) = ⊤ := by
  by_contra ne
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp ne
  obtain ⟨_, a, ⟨f, rfl⟩, valid, _⟩ := openPrincipalDepth_le_iff.mp hd.ge
  have app : HasAssignment [] _ (.app left right) a.root := ⟨a, rfl, valid⟩
  simp only [left, right, hasAssignment_app, hasAssignment_bvar] at app
  obtain ⟨Y, ⟨P, fn, arg⟩, Q, gn, arg'⟩ := app
  have p : f () = P := Option.some.inj arg
  have q : f () = Q := Option.some.inj arg'
  have argEq := p.symm.trans q
  have forced : Ty.base (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Unit) = .base (.inl 1) :=
    (Ty.arrow.inj (Option.some.inj fn)).1.trans
      (argEq.trans (Ty.arrow.inj (Option.some.inj gn)).1.symm)
  exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (Ty.base.inj forced))

example {n k : ℕ} {rows : Fin n → ScopedRow n} {scope : List (Fin n)} {root : Fin n}
    {names : Fin k ↪ Fin 2} {src : ResolvedLayout rows scope root (.app left right)}
    (ctx : ContextLayout src names template) (solver : OpenSolver rule n M P w)
    (mem : Memory M w) (valid : solver.binary.layout.compiler.Encodes mem rows) :
    (solver.program ctx.fit).FramedSpec rule mem Set.univ (solver.limit (3 * n + 1))
      (fun out => ¬PinCheck.Accepts solver.buffer out) :=
  (solver.spec ctx mem valid).map fun {_} status accepted =>
    (status.1.mp accepted).ne incompatible

end Shared

end CslibFrontierTests.StlcOpen
