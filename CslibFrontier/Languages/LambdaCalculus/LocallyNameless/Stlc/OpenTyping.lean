/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.PrincipalDepth
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.Stack

/-!
# Joint principal depth under prescribed enclosing types

Both input and output stacks are innermost first. In `Ty (Base ⊕ F)` each
atom on the left is fixed, and the occurrences of each unknown on the
right share a monotype across the whole stack. The output can become the
input of a second inference. Joint depth includes unused entries since
the entire stack belongs to the input. Identifying all output unknowns
preserves this depth.

The list of keys of an ordinary CSLib context opens the fragment without
adding abstractions. The types at matching indices constitute the stack.

## Main results

* `IsPrincipalAssignment.app_iff` composes independently inferred fragments
  by matching their enclosing stacks and their root types.
* `IsPrincipalAssignment.abs` discharges a fresh unknown at an abstraction.
* `IsPrincipalAssignment.depth_le_iff` identifies the simultaneous depth of
  the inferred stack and slots with the least such bound.
* `openPrincipalDepth_le_iff` characterizes depth bounds by assignments.
* `openPrincipalDepth_nil` specializes to closed principal depth.
* `typing_openStack_iff` relates ordinary typing to the assignment equations.
* `openPrincipalDepth_lt_top_iff_instances` characterizes typability of some
  instance of a named context. `IsPrincipalAssignment.typing_iff` describes
  the typings for each such instance.
* `openPrincipalDepth_lt_top_iff` specializes the decision to a fixed context.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped

universe u v f w z

variable {Var : Type u} {Base : Type v} {F : Type f} {X : Type w} {Y : Type z}
  {t : Term Var} {Δ : List (Ty (Base ⊕ F))} {stack : List (Ty (Base ⊕ X))}

/-- Embed a fixed stack of monotypes into types with unknowns. -/
@[expose] def schematicStack (Δ : List (Ty Base)) (X : Type w) : List (Ty (Base ⊕ X)) :=
  Δ.map (Ty.liftTypes fun a => .base (.inl a))

/-- One substitution instantiates all the input types together. -/
@[expose] def StackInstance (Δ : List (Ty (Base ⊕ F))) (stack : List (Ty (Base ⊕ X))) : Prop :=
  ∃ σ : F → Ty (Base ⊕ X), Δ.map (Ty.subst σ) = stack

/-- A stack without unknowns has just its original types as an instance. -/
@[simp] theorem stackInstance_fixed {Γ : List (Ty Base)} :
    StackInstance (schematicStack Γ Empty) stack ↔ stack = schematicStack Γ X := by
  have eq (σ : Empty → Ty (Base ⊕ X)) :
      (schematicStack Γ Empty).map (Ty.subst σ) = schematicStack Γ X := by
    simp only [schematicStack, Ty.subst, List.map_map, Function.comp_def, Ty.liftTypes_liftTypes]
    rfl
  exact ⟨fun ⟨σ, h⟩ => h.symm.trans (eq σ), fun h => ⟨Empty.elim, (eq _).trans h.symm⟩⟩

/-- An instance of an instance is obtained by composing both substitutions. -/
theorem StackInstance.map (inst : StackInstance Δ stack) (σ : X → Ty (Base ⊕ Y)) :
    StackInstance Δ (stack.map (Ty.subst σ)) := by
  obtain ⟨g, rfl⟩ := inst
  exact ⟨fun i => (g i).subst σ, by simp only [List.map_map, Function.comp_def, Ty.subst_subst]⟩

private def unknowns : Ty (Base ⊕ Y) → List Y
  | .base (.inl _) => []
  | .base (.inr y) => [y]
  | .arrow A B => unknowns A ++ unknowns B

/-- A finite family of types can be renamed to natural-number unknowns and
back. The default covers indices absent from the family. -/
private theorem number_unknowns (ts : List (Ty (Base ⊕ Y))) (fallback : Ty (Base ⊕ Y)) :
    ∃ (encode : Y → Ty (Base ⊕ ℕ)) (decode : ℕ → Ty (Base ⊕ Y)),
      ∀ A ∈ ts, (A.subst encode).subst decode = A := by
  classical
  let ys := ts.flatMap unknowns
  let encode (y : Y) : Ty (Base ⊕ ℕ) := .base (.inr (ys.idxOf y))
  let decode (i : ℕ) : Ty (Base ⊕ Y) := ys[i]?.elim fallback fun y => .base (.inr y)
  refine ⟨encode, decode, fun A hA => ?_⟩
  have sub : ∀ y ∈ unknowns A, y ∈ ys := fun _ hy => List.mem_flatMap.mpr ⟨A, hA, hy⟩
  clear hA
  induction A with
  | base b =>
    cases b with
    | inl => rfl
    | inr y =>
      change decode (ys.idxOf y) = _
      simp [decode, List.getElem?_idxOf (sub y (by simp [unknowns]))]
  | arrow A B ha hb =>
    simp only [unknowns, List.mem_append] at sub
    exact congrArg₂ Ty.arrow (ha fun y hy => sub y (.inl hy)) (hb fun y hy => sub y (.inr hy))

section

variable [DecidableEq Var]

/-- A principal assignment describes the entire family of solutions by one stack
and one type per source slot. A common substitution must recover both together. -/
structure IsPrincipalAssignment (Δ : List (Ty (Base ⊕ F))) (t : Term Var)
    (stack : List (Ty (Base ⊕ X))) (slots : TypeSlot t → Ty (Base ⊕ X)) : Prop where
  /-- The inferred stack preserves sharing and fixes atoms. -/
  inst : StackInstance Δ stack
  /-- The source types solve all typing equations. -/
  valid : (TypeAssignment.ofSlots t slots).Satisfies [] stack
  /-- It suffices to test principality on numbered unknowns. See `factor` for any carrier. -/
  factorNat {other : List (Ty (Base ⊕ ℕ))} {a : TypeAssignment (Base ⊕ ℕ) t} :
    StackInstance Δ other → a.Satisfies [] other →
      ∃ σ : X → Ty (Base ⊕ ℕ),
        stack.map (Ty.subst σ) = other ∧ ∀ s, (slots s).subst σ = a.atSlot s

namespace IsPrincipalAssignment

variable {slots : TypeSlot t → Ty (Base ⊕ X)}
  (p : IsPrincipalAssignment Δ t stack slots)

include p

/-- Every solution over any carrier is a simultaneous instance. Only finitely
many unknowns occur in the stack and the slots, even for a large carrier. -/
theorem factor {other : List (Ty (Base ⊕ Y))} {a : TypeAssignment (Base ⊕ Y) t}
    (inst : StackInstance Δ other) (valid : a.Satisfies [] other) :
    ∃ σ : X → Ty (Base ⊕ Y),
      stack.map (Ty.subst σ) = other ∧ ∀ s, (slots s).subst σ = a.atSlot s := by
  classical
  let : Fintype (TypeSlot t) := Fintype.ofFinite _
  obtain ⟨enc, dec, back⟩ := number_unknowns (other ++ Finset.univ.toList.map a.atSlot) a.root
  obtain ⟨σ, eq, atSlot⟩ := p.factorNat (inst.map enc) (valid.subst enc)
  refine ⟨fun i => (σ i).subst dec, ?_, fun s => ?_⟩
  · have h := congrArg (List.map (Ty.subst dec)) eq
    rw [List.map_map] at h
    simp only [Function.comp_def, Ty.subst_subst] at h
    rw [h, List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    exact fun A hA => back A (List.mem_append_left _ hA)
  · rw [← Ty.subst_subst, atSlot, TypeAssignment.atSlot_ofSlots]
    exact back _ (List.mem_append_right _ (List.mem_map_of_mem (by simp)))

/-- The joint assignment is a solution exactly up to substitution on its
unknowns. In particular substitution cannot specialize an atom. -/
theorem assignment_iff {other : List (Ty (Base ⊕ Y))}
    {a : TypeAssignment (Base ⊕ Y) t} :
    StackInstance Δ other ∧ a.Satisfies [] other ↔
      ∃ σ : X → Ty (Base ⊕ Y),
        stack.map (Ty.subst σ) = other ∧ ∀ s, (slots s).subst σ = a.atSlot s := by
  refine ⟨fun h => p.factor h.1 h.2, ?_⟩
  rintro ⟨σ, rfl, eq⟩
  refine ⟨p.inst.map σ, ?_⟩
  have lifted := p.valid.subst σ
  simp only [TypeAssignment.atSlot_ofSlots] at lifted
  rwa [funext eq, TypeAssignment.ofSlots_atSlot] at lifted

/-- Retain only the inferred stack and the root. The same substitution
must still account for both. -/
theorem root_iff {other : List (Ty (Base ⊕ Y))} {A : Ty (Base ⊕ Y)} :
    StackInstance Δ other ∧ HasAssignment [] other t A ↔
      ∃ σ : X → Ty (Base ⊕ Y),
        stack.map (Ty.subst σ) = other ∧ (slots .result).subst σ = A := by
  constructor
  · rintro ⟨inst, a, rfl, valid⟩
    obtain ⟨σ, eq, slots⟩ := p.factor inst valid
    exact ⟨σ, eq, by simpa only [TypeAssignment.atSlot_result] using slots .result⟩
  · rintro ⟨σ, rfl, rfl⟩
    have mapped := p.valid.subst σ
    simp only [TypeAssignment.atSlot_ofSlots] at mapped
    exact ⟨p.inst.map σ, _, TypeAssignment.ofSlots_root .., mapped⟩

/-- Application combines two independently inferred fragments precisely when
their instantiated stacks agree and the two root types fit. The substitutions
can differ because the two sets of unknowns are local to their runs. -/
theorem app_iff {s : Term Var} {Z : Type*} {stack' : List (Ty (Base ⊕ Z))}
    {slots' : TypeSlot s → Ty (Base ⊕ Z)}
    (q : IsPrincipalAssignment Δ s stack' slots')
    {other : List (Ty (Base ⊕ Y))} {A : Ty (Base ⊕ Y)} :
    StackInstance Δ other ∧ HasAssignment [] other (.app t s) A ↔
      ∃ (σ : X → Ty (Base ⊕ Y)) (τ : Z → Ty (Base ⊕ Y)),
        stack.map (Ty.subst σ) = other ∧ stack'.map (Ty.subst τ) = other ∧
          (slots .result).subst σ = .arrow ((slots' .result).subst τ) A := by
  rw [hasAssignment_app]
  constructor
  · rintro ⟨inst, B, fn, arg⟩
    obtain ⟨σ, fs, ft⟩ := p.root_iff.mp ⟨inst, fn⟩
    obtain ⟨τ, gs, gt⟩ := q.root_iff.mp ⟨inst, arg⟩
    exact ⟨σ, τ, fs, gs, by rw [gt]; exact ft⟩
  · rintro ⟨σ, τ, fs, gs, eq⟩
    obtain ⟨inst, fn⟩ := p.root_iff.mpr ⟨σ, fs, eq⟩
    exact ⟨inst, _, fn, (q.root_iff.mpr ⟨τ, gs, rfl⟩).2⟩

omit p in
private theorem weak (σ : Option F → Ty (Base ⊕ X)) :
    (Δ.map (Ty.subst fun i => .base (.inr (some i)))).map (Ty.subst σ) =
      Δ.map (Ty.subst (σ ∘ some)) := by
  simp only [List.map_map, Function.comp_def, Ty.subst_subst]
  rfl

omit p in
/-- Weaken the outer unknowns by `some` and use `none` for the new binder.
Discharging this entry leaves the sharing in the outer stack intact. -/
theorem abs {A : Ty (Base ⊕ X)}
    (body : IsPrincipalAssignment
      (.base (.inr none) :: Δ.map (Ty.subst fun i => .base (.inr (some i)))) t
      (A :: stack) slots) :
    let a := TypeAssignment.abs (.arrow A (slots .result)) A (TypeAssignment.ofSlots t slots)
    IsPrincipalAssignment Δ (.abs t) stack a.atSlot := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨σ, eq⟩ := body.inst
    rw [List.map_cons, weak] at eq
    exact ⟨σ ∘ some, (List.cons.inj eq).2⟩
  · rw [TypeAssignment.ofSlots_atSlot]
    exact ⟨by rw [TypeAssignment.ofSlots_root], body.valid⟩
  · rintro _ a ⟨g, rfl⟩ valid
    cases a with
    | abs B C a =>
      obtain ⟨rfl, ok⟩ := valid
      let g' : Option F → Ty (Base ⊕ ℕ) := fun i => i.elim C g
      obtain ⟨σ, hs, atSlot⟩ := body.factorNat ⟨g', by rw [List.map_cons, weak]; rfl⟩ ok
      obtain ⟨binder, stackEq⟩ := List.cons.inj hs
      refine ⟨σ, stackEq, fun i => ?_⟩
      cases i with
      | result =>
        exact congrArg₂ Ty.arrow binder ((atSlot .result).trans (TypeAssignment.atSlot_result _))
      | binder => exact binder
      | body s => simpa only [TypeAssignment.atSlot, TypeAssignment.atSlot_ofSlots] using atSlot s

end IsPrincipalAssignment

/-- A joint bound covers every instantiated enclosing type, occurrence and binder. -/
@[expose] def HasOpenDepth (Δ : List (Ty (Base ⊕ F))) (t : Term Var) (d : ℕ) : Prop :=
  ∃ (stack : List (Ty (Base ⊕ Unit))) (a : TypeAssignment (Base ⊕ Unit) t),
    StackInstance Δ stack ∧ a.Satisfies [] stack ∧
      (∀ A ∈ stack, A.arrowDepth ≤ d) ∧ ∀ s, (a.atSlot s).arrowDepth ≤ d

/-- Minimum joint arrow depth, or infinity if no instance of the stack types
the fragment. A single atom or unknown can give depth zero. -/
noncomputable def openPrincipalDepth (Δ : List (Ty (Base ⊕ F))) (t : Term Var) : ℕ∞ :=
  ⨅ d : {d // HasOpenDepth Δ t d}, (d.val : ℕ∞)

/-- An assignment over any carrier of extra names bounds joint depth. -/
theorem openPrincipalDepth_le {d : ℕ} {a : TypeAssignment (Base ⊕ X) t}
    (inst : StackInstance Δ stack) (valid : a.Satisfies [] stack)
    (enclosing : ∀ A ∈ stack, A.arrowDepth ≤ d) (bound : ∀ s, (a.atSlot s).arrowDepth ≤ d) :
    openPrincipalDepth Δ t ≤ d := by
  let σ (_ : X) : Ty (Base ⊕ Unit) := .base (.inr ())
  have same (A : Ty (Base ⊕ X)) : (A.subst σ).arrowDepth = A.arrowDepth :=
    A.arrowDepth_subst_base (fun _ => .inr ())
  refine iInf_le (fun k : {d // HasOpenDepth Δ t d} => (k.val : ℕ∞))
    ⟨d, _, _, inst.map σ, valid.subst σ, ?_, fun s => ?_⟩
  · intro A ha
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp ha
    exact (same B).le.trans (enclosing B hb)
  · rw [TypeAssignment.atSlot_ofSlots]
    exact (same _).le.trans (bound s)

/-- The minimum is attained whenever it is finite. -/
theorem openPrincipalDepth_le_iff {d : ℕ} :
    openPrincipalDepth Δ t ≤ d ↔ HasOpenDepth Δ t d := by
  constructor
  · intro h
    have lt := h.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
    unfold openPrincipalDepth at lt
    obtain ⟨⟨k, Γ, a, inst, valid, enclosing, bound⟩, hk⟩ := iInf_lt_iff.mp lt
    have kd : k ≤ d := Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hk)
    exact ⟨Γ, a, inst, valid, fun A hA => (enclosing A hA).trans kd, fun s => (bound s).trans kd⟩
  · rintro ⟨_, _, inst, valid, enclosing, bound⟩
    exact openPrincipalDepth_le inst valid enclosing bound

/-- The minimum is the depth of the principal assignment, including its
inferred enclosing stack. No readback of any other solution can be shallower. -/
theorem IsPrincipalAssignment.depth_le_iff {slots : TypeSlot t → Ty (Base ⊕ X)}
    (p : IsPrincipalAssignment Δ t stack slots) {d : ℕ} :
    openPrincipalDepth Δ t ≤ d ↔
      (∀ A ∈ stack, A.arrowDepth ≤ d) ∧ ∀ s, (slots s).arrowDepth ≤ d := by
  constructor
  · intro h
    obtain ⟨other, a, inst, valid, enclosing, bound⟩ := openPrincipalDepth_le_iff.mp h
    obtain ⟨σ, stackEq, slotEq⟩ := p.factor inst valid
    constructor
    · intro A hA
      have mem : A.subst σ ∈ stack.map (Ty.subst σ) := List.mem_map_of_mem hA
      rw [stackEq] at mem
      exact (A.arrowDepth_le_subst σ).trans (enclosing _ mem)
    · intro i
      exact ((slots i).arrowDepth_le_subst σ).trans
        ((congrArg Ty.arrowDepth (slotEq i)).le.trans (bound i))
  · rintro ⟨enclosing, bound⟩
    refine openPrincipalDepth_le p.inst p.valid enclosing ?_
    simpa only [TypeAssignment.atSlot_ofSlots] using bound

/-- A joint typing of the fragment and its enclosing stack gives finite depth. -/
theorem openPrincipalDepth_lt_top_of_satisfies {a : TypeAssignment (Base ⊕ X) t}
    (inst : StackInstance Δ stack) (valid : a.Satisfies [] stack) :
    openPrincipalDepth Δ t < ⊤ := by
  classical
  let : Fintype (TypeSlot t) := Fintype.ofFinite _
  let depth := fun s => (a.atSlot s).arrowDepth
  let d := max (stack.toFinset.sup Ty.arrowDepth) (Finset.univ.sup depth)
  refine lt_of_le_of_lt (openPrincipalDepth_le (d := d) inst valid ?_ ?_) (ENat.natCast_lt_top d)
  · intro A hA
    exact le_max_of_le_left (Finset.le_sup (f := Ty.arrowDepth) (List.mem_toFinset.mpr hA))
  · intro s
    exact le_max_of_le_right (Finset.le_sup (f := depth) (Finset.mem_univ s))

private theorem scoped_of_satisfies {stack : List (Ty X)} {a : TypeAssignment X t}
    (ok : a.Satisfies [] stack) : t.fv = ∅ ∧ t.LcAt stack.length := by
  induction a generalizing stack with
  | bvar =>
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp ok
    simp [h]
  | fvar => simp [TypeAssignment.Satisfies] at ok
  | abs _ _ _ ih =>
    obtain ⟨free, lc⟩ := ih ok.2
    rw [List.length_cons] at lc
    simp [free, Term.LcAt, lc]
  | app _ _ _ ih₁ ih₂ =>
    obtain ⟨ff, lf⟩ := ih₁ ok.2.1
    obtain ⟨fa, la⟩ := ih₂ ok.2.2
    simp [ff, fa, lf, la]

/-- A finite depth witnesses scoping, including when the stack is empty. -/
theorem scoped_of_openPrincipalDepth (finite : openPrincipalDepth Δ t < ⊤) :
    t.fv = ∅ ∧ t.LcAt Δ.length := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite.ne
  obtain ⟨_, _, ⟨g, rfl⟩, valid, _⟩ := openPrincipalDepth_le_iff.mp hd.ge
  simpa only [List.length_map] using scoped_of_satisfies valid

/-- In the fixed context, depth counts every supplied type without substitution. -/
theorem openPrincipalDepth_le_iff_fixed {Δ : List (Ty Base)} {d : ℕ} :
    openPrincipalDepth (schematicStack Δ Empty) t ≤ d ↔
      (∀ A ∈ Δ, A.arrowDepth ≤ d) ∧
        ∃ a : TypeAssignment (Base ⊕ Unit) t, a.Satisfies [] (schematicStack Δ Unit) ∧
          ∀ s, (a.atSlot s).arrowDepth ≤ d := by
  rw [openPrincipalDepth_le_iff]
  simp only [HasOpenDepth, stackInstance_fixed, exists_and_left, exists_eq_left]
  simp only [schematicStack, List.forall_mem_map, Ty.arrowDepth_rename,
    and_left_comm (b := ∀ A ∈ Δ, A.arrowDepth ≤ d), exists_and_left]

/-- The empty stack specializes to closed principal depth for any input unknowns. -/
theorem openPrincipalDepth_nil (Base : Type v) (F : Type f) (t : Term Var) :
    openPrincipalDepth ([] : List (Ty (Base ⊕ F))) t = principalDepth t := by
  refine eq_of_forall_ge_iff fun d => ?_
  induction d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    rw [openPrincipalDepth_le_iff, principalDepth_le_iff (Base := Base ⊕ Unit)]
    constructor
    · rintro ⟨_, a, ⟨σ, rfl⟩, ok, _, bound⟩
      exact ⟨a, ok, bound⟩
    · rintro ⟨a, ok, bound⟩
      exact ⟨[], a, ⟨fun _ => .base (.inr ()), rfl⟩, ok, by simp, bound⟩

end

/-- The stack of types of a named context in de Bruijn order. -/
@[expose] def stackOf (Γ : Context Var (Ty Base)) : List (Ty Base) :=
  Γ.map Sigma.snd

variable [DecidableEq Var] {Γ : Context Var (Ty Base)}

private theorem opening_iff (wf : HasWellFormed.wf Γ) (free : t.fv = ∅)
    (Δ : List (Ty Base)) (A : Ty Base) :
    HasAssignment Γ Δ (openStack Δ.length Γ.keys t) A ↔
      HasAssignment [] (Δ ++ stackOf Γ) t A := by
  induction Γ generalizing Δ with
  | nil => simp [stackOf, openStack]
  | cons pair Γ ih =>
    obtain ⟨x, B⟩ := pair
    obtain ⟨fresh, tail⟩ := List.nodupKeys_cons.mp wf
    have hx := fresh_openStack (t := t) (by simp [free]) fresh (Δ.length + 1)
    rw [List.keys_cons, openStack, ← hasAssignment_openRec hx]
    have step := ih tail (Δ ++ [B])
    rw [List.length_append, List.length_singleton] at step
    simpa only [stackOf, List.map_cons, List.append_assoc, List.singleton_append] using step

variable [HasFresh Var]

/-- The source has no named free variables before opening. The context
supplies one distinct key per entry, including unused entries. -/
theorem typing_openStack_iff (wf : HasWellFormed.wf Γ) (free : t.fv = ∅) {A : Ty Base} :
    Typing Γ (openStack 0 Γ.keys t) A ↔ HasAssignment [] (stackOf Γ) t A :=
  (typing_iff_exists_assignment wf).trans (opening_iff wf free [] A)

/-- Embed a fixed context into a type language with additional unknowns. -/
@[expose] def schematicContext (Γ : Context Var (Ty Base)) (X : Type w) :
    Context Var (Ty (Base ⊕ X)) :=
  Γ.map (Sigma.map id fun _ => Ty.liftTypes (fun a => .base (.inl a)))

/-- Apply a single substitution to all types of a named context. -/
@[expose] def substContext (Γ : Context Var (Ty (Base ⊕ F))) (σ : F → Ty (Base ⊕ X)) :
    Context Var (Ty (Base ⊕ X)) :=
  Γ.map (Sigma.map id fun _ => Ty.subst σ)

/-- Interpreting the stack after substitution agrees with named typing. -/
theorem typing_substContext_iff {Γ : Context Var (Ty (Base ⊕ F))}
    (wf : HasWellFormed.wf Γ) (free : t.fv = ∅) (σ : F → Ty (Base ⊕ X)) {A : Ty (Base ⊕ X)} :
    Typing (substContext Γ σ) (openStack 0 Γ.keys t) A ↔
      HasAssignment [] ((stackOf Γ).map (Ty.subst σ)) t A := by
  have valid : HasWellFormed.wf (substContext Γ σ) := List.NodupKeys.map₂ _ _ wf
  simpa only [substContext, List.keys, stackOf, List.map_map, Function.comp_def, Sigma.map, id_eq]
    using typing_openStack_iff (A := A) valid free

/-- Some instance of a named context types the opened term exactly when
the joint depth is finite. One unknown suffices for existence. -/
theorem openPrincipalDepth_lt_top_iff_instances {Γ : Context Var (Ty (Base ⊕ F))}
    (wf : HasWellFormed.wf Γ) (free : t.fv = ∅) :
    openPrincipalDepth (stackOf Γ) t < ⊤ ↔
      ∃ (f : F → Ty (Base ⊕ Unit)) (A : Ty (Base ⊕ Unit)),
        Typing (substContext Γ f) (openStack 0 Γ.keys t) A := by
  constructor
  · intro finite
    obtain ⟨d, eq⟩ := ENat.ne_top_iff_exists.mp finite.ne
    obtain ⟨_, a, ⟨f, rfl⟩, ok, _⟩ := openPrincipalDepth_le_iff.mp eq.ge
    exact ⟨f, a.root, (typing_substContext_iff wf free f).mpr ⟨a, rfl, ok⟩⟩
  · rintro ⟨f, A, typed⟩
    obtain ⟨a, _, ok⟩ := (typing_substContext_iff wf free f).mp typed
    exact openPrincipalDepth_lt_top_of_satisfies ⟨f, rfl⟩ ok

/-- A named typing of a chosen instance is obtained by a single substitution
on the principal stack and result. Validity already gives the scoping of the term. -/
theorem IsPrincipalAssignment.typing_iff {Γ : Context Var (Ty (Base ⊕ F))}
    {slots : TypeSlot t → Ty (Base ⊕ X)} (p : IsPrincipalAssignment (stackOf Γ) t stack slots)
    (wf : HasWellFormed.wf Γ) (f : F → Ty (Base ⊕ Y)) {A : Ty (Base ⊕ Y)} :
    Typing (substContext Γ f) (openStack 0 Γ.keys t) A ↔
      ∃ σ : X → Ty (Base ⊕ Y),
        stack.map (Ty.subst σ) = (stackOf Γ).map (Ty.subst f) ∧ (slots .result).subst σ = A := by
  rw [typing_substContext_iff wf (scoped_of_satisfies p.valid).1, ← p.root_iff]
  exact (and_iff_right ⟨f, rfl⟩).symm

/-- Typability over a nonempty ground signature is equivalent to finite
joint depth. Unknowns can all be instantiated with one base type. -/
theorem openPrincipalDepth_lt_top_iff [Nonempty Base]
    (wf : HasWellFormed.wf Γ) (free : t.fv = ∅) :
    openPrincipalDepth (schematicStack (stackOf Γ) Empty) t < ⊤ ↔
      ∃ A, Typing Γ (openStack 0 Γ.keys t) A := by
  classical
  constructor
  · intro finite
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite.ne
    obtain ⟨_, a, valid, _⟩ := openPrincipalDepth_le_iff_fixed.mp hd.ge
    obtain ⟨b⟩ := ‹Nonempty Base›
    have ground := valid.map_slots (Sum.elim Ty.base (fun _ => .base b))
    have eq : (schematicStack (stackOf Γ) Unit).map
        (Ty.liftTypes (Sum.elim Ty.base (fun _ => .base b))) = stackOf Γ := by
      simp only [schematicStack, List.map_map, Function.comp_def, Ty.liftTypes_liftTypes,
        Ty.liftTypes, Sum.elim_inl, Ty.liftTypes_id]
      exact List.map_id _
    rw [eq] at ground
    exact ⟨_, (typing_openStack_iff wf free).mpr ⟨_, rfl, ground⟩⟩
  · rintro ⟨A, typed⟩
    obtain ⟨a, _, valid⟩ := (typing_openStack_iff wf free).mp typed
    exact openPrincipalDepth_lt_top_of_satisfies (stackInstance_fixed.mpr rfl)
      (valid.map_slots (fun b => .base (.inl b : Base ⊕ Unit)))

end Cslib.LambdaCalculus.LocallyNameless.Stlc
