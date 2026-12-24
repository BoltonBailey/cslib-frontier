/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option

/-!
# Type equations for locally nameless STLC

A type assignment supplies a type for each subterm occurrence and each lambda binder.
The constraints check variable lookup and arrow types at applications and abstractions.
`Ty.liftTypes` acts on every leaf. For types with atoms and unknowns,
`Ty.subst` only replaces unknowns. Both actions preserve solutions.

## Main results

* `typing_iff_exists_assignment` characterizes CSLib typing by assignments.
* `solvesTypeConstraints_iff_satisfies` relates solutions of the generated
  equations to the assignments induced by the port map.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped Untyped.Term Context

universe u v w z

variable {Var : Type u} {Base : Type v}

namespace Ty

variable {X : Type w} {Y : Type z}

/-- Replace each base leaf by a type and preserve arrows. -/
@[expose] def liftTypes {A : Type w} {B : Type z} (f : A → Ty B) : Ty A → Ty B
  | .base a => f a
  | .arrow a b => .arrow (liftTypes f a) (liftTypes f b)

@[simp] theorem liftTypes_id (A : Ty Base) : A.liftTypes Ty.base = A := by
  induction A <;> simp_all [liftTypes]

/-- Successive substitutions act by composition on the leaves. -/
theorem liftTypes_liftTypes (A : Ty Base) (f : Base → Ty X) (g : X → Ty Y) :
    (A.liftTypes f).liftTypes g = A.liftTypes (fun a => (f a).liftTypes g) := by
  induction A <;> simp_all [liftTypes]

/-- Substitute for unknowns, keeping atoms fixed. -/
@[expose] def subst (σ : X → Ty (Base ⊕ Y)) : Ty (Base ⊕ X) → Ty (Base ⊕ Y) :=
  liftTypes (Sum.elim (fun b => .base (.inl b)) σ)

/-- A substitution into an inferred type also acts on the images of the first substitution. -/
theorem subst_subst {F : Type*} (A : Ty (Base ⊕ F)) (σ : F → Ty (Base ⊕ X))
    (τ : X → Ty (Base ⊕ Y)) : (A.subst σ).subst τ = A.subst fun x => (σ x).subst τ := by
  unfold subst
  rw [liftTypes_liftTypes]
  congr 1
  funext b
  cases b <;> rfl

/-- Arrow depth counts edges along a longest root-to-leaf path. -/
@[expose] def arrowDepth : Ty Base → ℕ
  | .base _ => 0
  | .arrow a b => 1 + max a.arrowDepth b.arrowDepth

/-- Replacing leaves by types can only increase arrow depth. -/
theorem arrowDepth_le_liftTypes {A : Type w} {B : Type z} (t : Ty A) (f : A → Ty B) :
    t.arrowDepth ≤ (t.liftTypes f).arrowDepth := by
  induction t with
  | base => exact Nat.zero_le _
  | arrow _ _ iha ihb => exact Nat.add_le_add_left (max_le_max iha ihb) 1

/-- Substituting for unknowns cannot decrease arrow depth. -/
theorem arrowDepth_le_subst (A : Ty (Base ⊕ X)) (σ : X → Ty (Base ⊕ Y)) :
    A.arrowDepth ≤ (A.subst σ).arrowDepth :=
  A.arrowDepth_le_liftTypes _

/-- Renaming atoms preserves the entire arrow shape and hence its depth. -/
theorem arrowDepth_rename (A : Ty Base) (f : Base → X) :
    (A.liftTypes (fun b => .base (f b))).arrowDepth = A.arrowDepth := by
  induction A with
  | base => rfl
  | arrow _ _ ih₁ ih₂ => simp only [Ty.liftTypes, Ty.arrowDepth, ih₁, ih₂]

/-- Replacing each unknown by a single leaf leaves the arrow shape unchanged. -/
theorem arrowDepth_subst_base (A : Ty (Base ⊕ X)) (f : X → Base ⊕ Y) :
    (A.subst fun x => .base (f x)).arrowDepth = A.arrowDepth := by
  let g := Sum.elim (fun b : Base => Sum.inl b) f
  have eq : Sum.elim (fun b => Ty.base (.inl b)) (fun x => Ty.base (f x)) =
      (fun x => Ty.base (g x)) := by funext x; cases x <;> rfl
  rw [subst, eq, arrowDepth_rename]

end Ty

/-- Substituting types for base leaves in a derivation preserves typing when
the same substitution is applied to the context. -/
theorem Typing.liftTypes {A : Type v} {B : Type w}
    {Γ : Context Var (Ty A)} {t : Term Var} {T : Ty A} (derivation : Typing Γ t T)
    (σ : A → Ty B) :
    Typing (Γ.map (Sigma.map id fun _ => Ty.liftTypes σ)) t (T.liftTypes σ) := by
  classical
  induction derivation with
  | var wf lookup =>
    apply Typing.var
    · exact List.NodupKeys.map₂ _ _ wf
    · exact List.mem_map_of_mem lookup
  | abs except _ ih => exact Typing.abs except ih
  | app _ _ ihFn ihArg => exact Typing.app ihFn ihArg

/-- Types attached to occurrences and binders of a locally nameless term. -/
inductive TypeAssignment (Base : Type v) : Term Var → Type (max u v)
  /-- The assigned type of a bound variable occurrence. -/
  | bvar {i : ℕ} (type : Ty Base) : TypeAssignment Base (.bvar i)
  /-- The assigned type of a free variable occurrence. -/
  | fvar {x : Var} (type : Ty Base) : TypeAssignment Base (.fvar x)
  /-- The assigned result and binder types and assignments in the body. -/
  | abs {body : Term Var} (result binder : Ty Base) (assignment : TypeAssignment Base body) :
      TypeAssignment Base (.abs body)
  /-- The assigned result type and assignments in the function and argument. -/
  | app {f a : Term Var} (result : Ty Base) (fn : TypeAssignment Base f)
      (arg : TypeAssignment Base a) : TypeAssignment Base (.app f a)

namespace TypeAssignment

/-- The type at the root of the assignment. -/
@[expose] def root {t : Term Var} : TypeAssignment Base t → Ty Base
  | .bvar A | .fvar A | .abs A _ _ | .app A _ _ => A

variable [DecidableEq Var]

/-- Satisfaction of all the type equations, with innermost bound variables first. -/
@[expose] def Satisfies (Γ : Context Var (Ty Base)) (Δ : List (Ty Base)) {t : Term Var} :
    TypeAssignment Base t → Prop
  | .bvar (i := i) A => Δ[i]? = some A
  | .fvar (x := x) A => Γ.dlookup x = some A
  | .abs A B body => A = .arrow B body.root ∧ body.Satisfies Γ (B :: Δ)
  | .app A f a => f.root = .arrow a.root A ∧ f.Satisfies Γ Δ ∧ a.Satisfies Γ Δ

end TypeAssignment

variable [DecidableEq Var]

/-- A simultaneous typing under named hypotheses and enclosing de Bruijn binders,
with a specified root type. -/
@[expose] def HasAssignment (Γ : Context Var (Ty Base)) (Δ : List (Ty Base))
    (t : Term Var) (A : Ty Base) : Prop :=
  ∃ ann : TypeAssignment Base t, ann.root = A ∧ ann.Satisfies Γ Δ

/-- A bound variable obtains its type from the enclosing stack. -/
@[simp] theorem hasAssignment_bvar (Γ : Context Var (Ty Base)) (Δ : List (Ty Base))
    (i : ℕ) (A : Ty Base) : HasAssignment Γ Δ (.bvar i) A ↔ Δ[i]? = some A := by
  constructor
  · rintro ⟨ann, rfl, h⟩
    cases ann with
    | bvar B => exact h
  · intro h
    exact ⟨.bvar A, rfl, h⟩

/-- A free variable obtains its type from the named context. -/
@[simp] private theorem hasAssignment_fvar (Γ : Context Var (Ty Base)) (Δ : List (Ty Base))
    (x : Var) (A : Ty Base) : HasAssignment Γ Δ (.fvar x) A ↔ Γ.dlookup x = some A := by
  constructor
  · rintro ⟨ann, rfl, h⟩
    cases ann with
    | fvar B => exact h
  · intro h
    exact ⟨.fvar A, rfl, h⟩

/-- An abstraction extends the stack with its domain type. -/
@[simp] private theorem hasAssignment_abs (Γ : Context Var (Ty Base)) (Δ : List (Ty Base))
    (body : Term Var) (T : Ty Base) :
    HasAssignment Γ Δ (.abs body) T ↔
      ∃ A B, T = .arrow A B ∧ HasAssignment Γ (A :: Δ) body B := by
  constructor
  · rintro ⟨ann, rfl, h⟩
    cases ann with
    | abs T A a => exact ⟨A, a.root, h.1, a, rfl, h.2⟩
  · rintro ⟨A, B, rfl, a, rfl, h⟩
    exact ⟨.abs (.arrow A a.root) A a, rfl, rfl, h⟩

/-- Application requires compatible root types under the same hypotheses. -/
@[simp] theorem hasAssignment_app (Γ : Context Var (Ty Base)) (Δ : List (Ty Base))
    (f a : Term Var) (B : Ty Base) :
    HasAssignment Γ Δ (.app f a) B ↔
      ∃ A, HasAssignment Γ Δ f (.arrow A B) ∧ HasAssignment Γ Δ a A := by
  constructor
  · rintro ⟨ann, rfl, h⟩
    cases ann with
    | app B f a => exact ⟨a.root, ⟨f, h.1, h.2.1⟩, ⟨a, rfl, h.2.2⟩⟩
  · rintro ⟨A, ⟨f', hf, hfc⟩, a', rfl, hac⟩
    exact ⟨.app B f' a', rfl, hf, hfc, hac⟩

/-- Opening the outermost enclosing binder with a fresh name preserves the
possible root types. The inner stack keeps its original de Bruijn indices. -/
theorem hasAssignment_openRec {t : Term Var} {x : Var} (fresh : x ∉ t.fv)
    (Γ : Context Var (Ty Base)) (Δ : List (Ty Base)) (A B : Ty Base) :
    HasAssignment Γ (Δ ++ [A]) t B ↔
      HasAssignment (⟨x, A⟩ :: Γ) Δ (openRec Δ.length (.fvar x) t) B := by
  induction t generalizing Δ B with
  | bvar i =>
    rw [openRec_bvar]
    by_cases h : i = Δ.length
    · subst i
      rw [ite_eq_left rfl, hasAssignment_bvar, hasAssignment_fvar, List.getElem?_concat_length,
        List.dlookup_cons_eq]
    · rw [ite_eq_right (Ne.symm h), hasAssignment_bvar, hasAssignment_bvar]
      by_cases hi : i < Δ.length
      · rw [List.getElem?_append_left hi]
      · have hΔ : (Δ ++ [A]).length ≤ i := by
          rw [List.length_append, List.length_singleton]
          omega
        rw [List.getElem?_eq_none hΔ, List.getElem?_eq_none (by omega)]
  | fvar y =>
    have h : y ≠ x := by simpa [eq_comm] using fresh
    rw [openRec_fvar, hasAssignment_fvar, hasAssignment_fvar]
    rw [List.dlookup_cons_ne Γ ⟨x, A⟩ h]
  | abs t ih =>
    simp only [openRec_abs, hasAssignment_abs]
    exact exists_congr fun P => exists_congr fun Q =>
      and_congr_right fun _ => ih (by simpa using fresh) (P :: Δ) Q
  | app f a ihf iha =>
    have hf : x ∉ f.fv := fun hm => fresh (by simp [hm])
    have ha : x ∉ a.fv := fun hm => fresh (by simp [hm])
    simp only [openRec_app, hasAssignment_app, ihf hf, iha ha]

private theorem hasAssignment_of_typing [HasFresh Var] {Γ : Context Var (Ty Base)}
    {t : Term Var} {A : Ty Base} (h : Typing Γ t A) : HasAssignment Γ [] t A := by
  induction h with
  | var wf hm =>
    exact (hasAssignment_fvar ..).mpr (List.mem_dlookup wf hm)
  | @abs A Γ t B L _ ih =>
    obtain ⟨x, hx⟩ := fresh_exists (L ∪ t.fv)
    rcases Finset.notMem_union.1 hx with ⟨hxL, hxt⟩
    exact (hasAssignment_abs ..).mpr
      ⟨A, B, rfl, (hasAssignment_openRec hxt Γ [] A B).mpr (ih x hxL)⟩
  | app _ _ ihf iha =>
    exact (hasAssignment_app ..).mpr ⟨_, ihf, iha⟩

private theorem typing_of_hasAssignment {t : Term Var}
    {Γ : Context Var (Ty Base)} {A : Ty Base} (wf : HasWellFormed.wf Γ)
    (h : HasAssignment Γ [] t A) : Typing Γ t A := by
  induction t using Term.strong_ind_on_depth generalizing Γ A with
  | bvar i => simp at h
  | fvar x =>
    exact .var wf (List.of_mem_dlookup ((hasAssignment_fvar ..).mp h))
  | app f a ihf iha =>
    obtain ⟨P, hf, ha⟩ := (hasAssignment_app ..).mp h
    exact .app (ihf wf hf) (iha wf ha)
  | abs body _ ih =>
    obtain ⟨P, Q, rfl, ha⟩ := (hasAssignment_abs ..).mp h
    apply Typing.abs (body.fv ∪ Γ.dom)
    intro x hx
    rcases Finset.notMem_union.1 hx with ⟨hxt, hxΓ⟩
    have ext : HasWellFormed.wf (⟨x, P⟩ :: Γ) := by
      simpa only [Context.haswellformed_def, List.nodupKeys_cons, Context.dom,
        List.mem_toFinset] using And.intro hxΓ wf
    exact ih (body ^ fvar x) (body.depth_open_fvar_eq_depth x).le ext
      ((hasAssignment_openRec hxt Γ [] P Q).mp ha)

/-- A satisfying assignment types the term at its root type. Soundness does
not require a supply of fresh names. -/
theorem TypeAssignment.Satisfies.typing {Γ : Context Var (Ty Base)} {t : Term Var}
    {a : TypeAssignment Base t} (valid : a.Satisfies Γ []) (wf : HasWellFormed.wf Γ) :
    Typing Γ t a.root :=
  typing_of_hasAssignment wf ⟨a, rfl, valid⟩

/-- A term has a CSLib typing precisely when its node and binder type equations admit an
assignment. The context has distinct keys. Extracting an assignment at a lambda
uses a fresh name outside the finite exception set of the typing rule. -/
theorem typing_iff_exists_assignment [HasFresh Var] {Γ : Context Var (Ty Base)}
    {t : Term Var} {A : Ty Base} (wf : HasWellFormed.wf Γ) :
    Typing Γ t A ↔ ∃ ann : TypeAssignment Base t, ann.root = A ∧ ann.Satisfies Γ [] :=
  ⟨hasAssignment_of_typing, typing_of_hasAssignment wf⟩

/-- An occurrence or lambda binder that receives a type in an elaboration. -/
inductive TypeSlot : Term Var → Type u
  /-- The root occurrence. -/
  | result {t} : TypeSlot t
  /-- The bound variable of the outer lambda. -/
  | binder {t} : TypeSlot (.abs t)
  /-- An occurrence or binder in the body of a lambda. -/
  | body {t} : TypeSlot t → TypeSlot (.abs t)
  /-- An occurrence or binder in the function of an application. -/
  | function {t s} : TypeSlot t → TypeSlot (.app t s)
  /-- An occurrence or binder in the argument of an application. -/
  | argument {t s} : TypeSlot s → TypeSlot (.app t s)

instance (t : Term Var) : Finite (TypeSlot t) := by
  induction t with
  | bvar i =>
    apply Finite.of_injective (fun _ : TypeSlot (.bvar i) => ())
    intro a b _
    cases a
    cases b
    rfl
  | fvar x =>
    apply Finite.of_injective (fun _ : TypeSlot (.fvar x) => ())
    intro a b _
    cases a
    cases b
    rfl
  | abs t _ =>
    let place : TypeSlot t.abs → Option (Option (TypeSlot t))
      | .result => none
      | .binder => some none
      | .body i => some (some i)
    apply Finite.of_injective place
    intro a b h
    cases a <;> cases b <;> simp_all [place]
  | app f a _ _ =>
    let place : TypeSlot (f.app a) → Option (TypeSlot f ⊕ TypeSlot a)
      | .result => none
      | .function i => some (.inl i)
      | .argument i => some (.inr i)
    apply Finite.of_injective place
    intro x y h
    cases x <;> cases y <;> simp_all [place]

namespace TypeAssignment

/-- Read the type at a particular occurrence or binder. -/
@[expose] def atSlot {t : Term Var} (a : TypeAssignment Base t) : TypeSlot t → Ty Base
  | .result => a.root
  | .binder => let .abs _ binder _ := a; binder
  | .body i => let .abs _ _ body := a; atSlot body i
  | .function i => let .app _ fn _ := a; atSlot fn i
  | .argument i => let .app _ _ arg := a; atSlot arg i

omit [DecidableEq Var] in
@[simp] theorem atSlot_result {t : Term Var} (a : TypeAssignment Base t) :
    a.atSlot .result = a.root := by
  cases a <;> rfl

/-- Build an assignment from a type at each occurrence and binder. -/
@[expose] def ofSlots : (t : Term Var) → (TypeSlot t → Ty Base) → TypeAssignment Base t
  | .bvar _, τ => .bvar (τ .result)
  | .fvar _, τ => .fvar (τ .result)
  | .abs t, τ => .abs (τ .result) (τ .binder) (ofSlots t (fun s => τ (.body s)))
  | .app f a, τ => .app (τ .result) (ofSlots f (fun s => τ (.function s)))
      (ofSlots a (fun s => τ (.argument s)))

omit [DecidableEq Var] in
@[simp] theorem ofSlots_root (t : Term Var) (τ : TypeSlot t → Ty Base) :
    (ofSlots t τ).root = τ .result := by
  cases t <;> rfl

omit [DecidableEq Var] in
@[simp] theorem ofSlots_atSlot {t : Term Var} (a : TypeAssignment Base t) :
    ofSlots t a.atSlot = a := by
  induction a with
  | bvar | fvar => rfl
  | abs _ _ _ ih => exact congrArg (TypeAssignment.abs _ _) ih
  | app _ _ _ ihf iha => exact congrArg₂ (TypeAssignment.app _) ihf iha

omit [DecidableEq Var] in
@[simp] theorem atSlot_ofSlots (t : Term Var) (τ : TypeSlot t → Ty Base) (slot : TypeSlot t) :
    (ofSlots t τ).atSlot slot = τ slot := by
  induction t with
  | bvar | fvar =>
    cases slot
    rfl
  | abs _ ih => cases slot <;> simp [atSlot, ofSlots, root, ih]
  | app _ _ ihf iha => cases slot <;> simp [atSlot, ofSlots, root, ihf, iha]

end TypeAssignment

/-- A type equation between compiler vertices. Each right-hand side is one vertex
or a single arrow with two vertex arguments. -/
inductive TypeConstraint (Vertex : Type w)
  /-- The two vertices have equal types. -/
  | same (lhs rhs : Vertex)
  /-- The first vertex has an arrow type with the specified domain and codomain. -/
  | arrow (lhs domain codomain : Vertex)

namespace TypeConstraint

/-- Satisfaction of one compiled equation by a vertex valuation. -/
@[expose] def Holds {Vertex : Type w} (τ : Vertex → Ty Base) : TypeConstraint Vertex → Prop
  | .same a b => τ a = τ b
  | .arrow a b c => τ a = .arrow (τ b) (τ c)

end TypeConstraint

variable {Vertex : Type w}

/-- Generate the local type equations. An unresolved free variable or out-of-range bound
index causes generation to fail. The bound list starts with the innermost binder. -/
@[expose] def compileTypeConstraints (free : Var → Option Vertex) (bound : List Vertex) :
    (t : Term Var) → (TypeSlot t → Vertex) → Option (List (TypeConstraint Vertex))
  | .bvar i, port => bound[i]?.map fun b => [.same (port .result) b]
  | .fvar x, port => (free x).map fun f => [.same (port .result) f]
  | .abs body, port =>
    (compileTypeConstraints free (port .binder :: bound) body (fun s => port (.body s))).map
      fun constraints => .arrow (port .result) (port .binder) (port (.body .result)) :: constraints
  | .app f a, port => do
    let fConstraints ← compileTypeConstraints free bound f (fun s => port (.function s))
    let aConstraints ← compileTypeConstraints free bound a (fun s => port (.argument s))
    return .arrow (port (.function .result)) (port (.argument .result)) (port .result) ::
      (fConstraints ++ aConstraints)

/-- Type equations generated successfully and satisfied by a vertex valuation. -/
@[expose] def SolvesTypeConstraints (τ : Vertex → Ty Base)
    (output : Option (List (TypeConstraint Vertex))) : Prop :=
  ∃ constraints, output = some constraints ∧ ∀ c ∈ constraints, c.Holds τ

/-- Substitution for atoms preserves the type equations. -/
theorem SolvesTypeConstraints.liftTypes {X : Type z} {τ : Vertex → Ty Base}
    {output : Option (List (TypeConstraint Vertex))} (h : SolvesTypeConstraints τ output)
    (f : Base → Ty X) : SolvesTypeConstraints (fun i => (τ i).liftTypes f) output := by
  obtain ⟨eqs, he, holds⟩ := h
  refine ⟨eqs, he, fun c hc => ?_⟩
  cases c <;> exact congrArg (Ty.liftTypes f) (holds _ hc)

private theorem solves_cons (τ : Vertex → Ty Base) (c : TypeConstraint Vertex)
    (r : Option (List (TypeConstraint Vertex))) :
    SolvesTypeConstraints τ (r.map (c :: ·)) ↔ c.Holds τ ∧ SolvesTypeConstraints τ r := by
  cases r <;> simp [SolvesTypeConstraints]

private theorem solves_app (τ : Vertex → Ty Base) (c : TypeConstraint Vertex)
    (r s : Option (List (TypeConstraint Vertex))) :
    SolvesTypeConstraints τ (do
      let lhs ← r
      let rhs ← s
      return c :: (lhs ++ rhs)) ↔
      c.Holds τ ∧ SolvesTypeConstraints τ r ∧ SolvesTypeConstraints τ s := by
  cases r <;> cases s <;> simp [SolvesTypeConstraints, or_imp, forall_and]

private theorem solves_same (τ : Vertex → Ty Base) (a : Vertex) (b : Option Vertex) :
    SolvesTypeConstraints τ (b.map fun v => [.same a v]) ↔ b.map τ = some (τ a) := by
  cases b <;> simp [SolvesTypeConstraints, TypeConstraint.Holds, eq_comm]

/-- The generated equations characterize the assignment induced by the vertex valuation.
Free-variable ports must agree with the lookup of the typing context. -/
theorem solvesTypeConstraints_iff_satisfies {free : Var → Option Vertex} (τ : Vertex → Ty Base)
    {Γ : Context Var (Ty Base)} (hΓ : ∀ x, (free x).map τ = Γ.dlookup x)
    (t : Term Var) (bound : List Vertex) (port : TypeSlot t → Vertex) :
    SolvesTypeConstraints τ (compileTypeConstraints free bound t port) ↔
      (TypeAssignment.ofSlots t (τ ∘ port)).Satisfies Γ (bound.map τ) := by
  induction t generalizing bound with
  | bvar i =>
    simp [compileTypeConstraints, solves_same, TypeAssignment.ofSlots, TypeAssignment.Satisfies]
  | fvar x =>
    simp [compileTypeConstraints, solves_same, hΓ, TypeAssignment.ofSlots,
      TypeAssignment.Satisfies]
  | abs t ih =>
    simp only [compileTypeConstraints, solves_cons, TypeConstraint.Holds, TypeAssignment.ofSlots,
      TypeAssignment.Satisfies, TypeAssignment.ofSlots_root, Function.comp_apply]
    exact and_congr_right fun _ => ih (port .binder :: bound) (fun s => port (.body s))
  | app f a ihf iha =>
    simp only [compileTypeConstraints, solves_app, ihf, iha, TypeAssignment.ofSlots,
      TypeAssignment.Satisfies, TypeAssignment.ofSlots_root, TypeConstraint.Holds,
      Function.comp_def]

/-- Substitution preserves a simultaneous assignment when applied to its
enclosing types as well as its source slots. -/
theorem TypeAssignment.Satisfies.map_slots {t : Term Var} {X : Type w} {Y : Type z}
    {a : TypeAssignment X t} {stack : List (Ty X)}
    (valid : a.Satisfies [] stack) (f : X → Ty Y) :
    (TypeAssignment.ofSlots t (fun s => (a.atSlot s).liftTypes f)).Satisfies []
      (stack.map (Ty.liftTypes f)) := by
  have solves := (solvesTypeConstraints_iff_satisfies id (Γ := [])
    (free := fun _ => none) (fun _ => rfl) t stack a.atSlot).mpr (by
      simpa only [Function.id_comp, List.map_id, TypeAssignment.ofSlots_atSlot] using valid)
  exact (solvesTypeConstraints_iff_satisfies (Ty.liftTypes f) (Γ := [])
    (free := fun _ => none) (fun _ => rfl) t stack a.atSlot).mp (solves.liftTypes f)

/-- Substituting for the unknowns in a solution preserves the equations
when the same substitution acts on the entire stack and every slot. -/
theorem TypeAssignment.Satisfies.subst {t : Term Var} {X : Type w} {Y : Type z}
    {a : TypeAssignment (Base ⊕ X) t} {stack : List (Ty (Base ⊕ X))}
    (valid : a.Satisfies [] stack) (σ : X → Ty (Base ⊕ Y)) :
    (TypeAssignment.ofSlots t (fun s => (a.atSlot s).subst σ)).Satisfies []
      (stack.map (Ty.subst σ)) :=
  valid.map_slots _

end Cslib.LambdaCalculus.LocallyNameless.Stlc
