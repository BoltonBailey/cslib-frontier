/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.PinCheck
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenPrincipalTyping
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelInference

/-!
# The meaning and stopping wave of open inference

After peeling, the atom table fixes exactly the leaves reached by the
atom ports. Every remaining leaf retains its address as an unknown.
The same naming accounts for every stack entry, occurrence and binder.
The maximum depth of their inferred types determines the first complete
peeling wave.

## Main results

* `AtomCheck.Result.accepts_iff_depth` identifies acceptance with typability.
* `AtomCheck.readType_leaf` identifies an atom or unknown from its published word.
* `AtomCheck.Result.joint_readback` characterizes all simultaneous
  assignments to the enclosing stack and the source.
* `AtomCheck.Result.waves_eq_openPrincipalDepth` identifies the exact first
  complete wave whenever the check succeeds.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped PRAM TermRewriting.RankedTermGraph IndexedTypeGraph

namespace IndexedTypeGraph.AtomCheck

open FirstOrder TermRewriting.RankedTermGraph.Parallel

variable {n k M w e : ℕ} {Base : Type*} {rows : Fin n → ScopedRow n} {waves : ℕ}
  {layout : InferenceLayout n M} {fit : k ≤ n} {buffer : Block (2 ^ e) M}
  {mem : Memory M w} {label : Fin (3 * n) → Fin (3 * n)}

/-- The mark is one exactly at a binder port in the atom prefix. The mask
depends on table dimensions alone. -/
private def mark (k : ℕ) (v : Fin (3 * n)) : ℕ :=
  if v.val % 2 = 1 ∧ v.val / 2 < k then 1 else 0

/-- Exactly the atom vertices are marked. -/
private theorem mark_ne_zero_iff (fit : k ≤ n) (v : Fin (3 * n)) :
    mark k v ≠ 0 ↔ ∃ a, atomVertex fit a = v := by
  simp only [mark, ne_eq, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_not]
  constructor
  · rintro ⟨odd, small⟩
    exact ⟨⟨v.val / 2, small⟩, Fin.ext (by rw [atomVertex_val]; dsimp; omega)⟩
  · rintro ⟨a, rfl⟩
    rw [atomVertex_val]
    omega

/-- A static mask and one checking lane per input atom. -/
def pins (fit : k ≤ n) : Pins (3 * n) k where
  vertex := ⟨atomVertex fit, by
    intro a b eq
    have h := congrArg Fin.val eq
    rw [atomVertex_val, atomVertex_val] at h
    exact Fin.ext (by omega)⟩
  mark := mark k
  bit v := by unfold mark; split <;> decide
  marked := mark_ne_zero_iff fit

/-- The instance of the generic pin check for the type graph. -/
abbrev Result (layout : InferenceLayout n M) (fit : k ≤ n) (buffer : Block (2 ^ e) M)
    (Base : Type*) (rows : Fin n → ScopedRow n) (memory : Memory M w) (waves : ℕ) : Prop :=
  PinCheck.Result layout.finish (pins fit) buffer (graph Base rows) TypeSymbol.arrow
    (requests rows) memory waves

/-- The binary descriptors, prior to identifying the interned leaves. -/
abbrev returned (layout : InferenceLayout n M) (Base : Type*) (mem : Memory M w) :=
  decodeBinaryGraph (L := typeLanguage Base) layout.finish.peel.binary mem TypeSymbol.arrow

/-- The publisher stores the vertex `2 * i + 1` for atom `i` and `3 * n`
if the class has no atom. Unmarked leaves retain their label address. -/
private def leafName (layout : InferenceLayout n M) (names : Fin k ↪ Base)
    (mem : Memory M w) (c : Fin (3 * n)) : Base ⊕ Fin (3 * n) :=
  let word := (mem (layout.finish.round.graph.anchors.cell c)).val
  if h : word / 2 < k then .inl (names ⟨word / 2, h⟩) else .inr c

/-- Decode one numerical port of the shared result. Reading a tree is
mathematical interpretation of the output, outside the machine cost. -/
noncomputable def readType (names : Fin k ↪ Base)
    (dag : WellFounded (returned layout Base mem).Child)
    (label : Fin (3 * n) → Fin (3 * n)) (p : Fin (2 * n)) : Ty (Base ⊕ Fin (3 * n)) :=
  (typeTermEquiv.symm ((returned layout Base mem).readback dag (label (port p)))).subst
    (fun c => .base (leafName layout names mem c))

/-- Decode a leaf using only the tag and the published word at its label.
The atom at index `i` publishes `2 * i + 1`. With no atom the publisher
writes `3 * n`, so the unknown is the label itself. -/
theorem readType_leaf (names : Fin k ↪ Base)
    (dag : WellFounded (returned layout Base mem).Child)
    (label : Fin (3 * n) → Fin (3 * n)) (p : Fin (2 * n))
    (tag : (mem (layout.finish.peel.binary.tag.cell (label (port p)))).val = 0) :
    let c := label (port p)
    let i := (mem (layout.finish.round.graph.anchors.cell c)).val / 2
    readType names dag label p = .base (if h : i < k then .inl (names ⟨i, h⟩) else .inr c) := by
  have leaf : (returned layout Base mem).node (label (port p)) = .var :=
    decodeBinaryGraph_var (L := typeLanguage Base) TypeSymbol.arrow tag
  rw [readType, readback_var leaf, ← typeTermEquiv_meta, Equiv.symm_apply_apply]
  rfl

private theorem leafName_of_winner {names : Fin k ↪ Base} {a : Fin k} {c : Fin (3 * n)}
    (win : (mem (layout.finish.round.graph.anchors.cell c)).val = (atomVertex fit a).val) :
    leafName layout names mem c = .inl (names a) := by
  unfold leafName
  rw [win, atomVertex_val]
  dsimp only
  split
  · congr 2
    exact Fin.ext (by dsimp; omega)
  · omega

private theorem published_name
    (pub : PinCheck.Published layout.finish (pins fit) mem label)
    (names : Fin k ↪ Base) (c : Fin (3 * n)) :
    leafName layout names mem c = .inr c ∨
      ∃ a, label (atomVertex fit a) = c := by
  by_cases found : ∃ v, label v = c ∧ mark k v ≠ 0
  · obtain ⟨i, _, ⟨eq, marked⟩, _⟩ := pub.minimum found
    obtain ⟨a, rfl⟩ := (mark_ne_zero_iff fit i).mp marked
    exact .inr ⟨a, eq⟩
  · have empty : (mem (layout.finish.round.graph.anchors.cell c)).val = 3 * n :=
      pub.empty c (fun v eq => by_contra fun ne => found ⟨v, eq, ne⟩)
    left
    simp [leafName, empty, show ¬ 3 * n / 2 < k by omega]

/-- The decoded type at every numerical port is the principal solution
with its pins named. No arrow depth changes at any port. -/
theorem Result.principal (result : Result layout fit buffer Base rows mem waves)
    (names : Fin k ↪ Base) (Y : Type*) (accepted : PinCheck.Accepts buffer mem) :
    ∃ (labels : Fin (3 * n) → Fin (3 * n))
      (dag : WellFounded (returned layout Base mem).Child)
      (h : WellFounded (quotient Base rows).Child),
      let ty := readType names dag labels
      layout.finish.round.graph.components.ReadsFlatLabels mem labels ∧
      IsPrincipalSolution rows names fit ty Y ∧
      ∀ p, (ty p).arrowDepth = (principalTypes Base rows h p).arrowDepth := by
  obtain ⟨ac, good⟩ := result.criterion.mp accepted
  let h := wellFounded_child ac
  have binary : InferenceResult layout Base rows mem waves := result.binary
  obtain ⟨labels, addr, dag, reads, atLabel, read⟩ := binary.readback_matches_principalTypes h
  let name := leafName layout names mem ∘ addr
  have atPort (p) : readType names dag labels p =
      (principalTypes Base rows h p).subst (fun c => .base (name c)) := by
    unfold readType
    rw [read, Ty.subst_subst]
    rfl
  refine ⟨labels, dag, h, reads, ?_⟩
  rw [funext atPort]
  refine principal_at_pins names Y good h addr name ?_ ?_
  · intro i
    unfold name
    rw [Function.comp_apply, atLabel]
    exact leafName_of_winner (fit := fit) (((result.accepts_iff reads).mp accepted).2 i).1
  · intro c
    rcases published_name (layout := layout) (result.published reads) names (addr c) with
      free | ⟨i, eq⟩
    · exact .inl free
    · exact .inr ⟨i, addr.injective ((atLabel _).trans eq)⟩

variable {Var F : Type*} [DecidableEq Var] {Δ : List (Ty (Base ⊕ F))}
  {scope : List (Fin n)} {root : Fin n} {t : Term Var} {names : Fin k ↪ Base}
  {source : ResolvedLayout rows scope root t}
  (ctx : ContextLayout source names Δ) (result : Result layout ctx.fit buffer Base rows mem waves)

include result

/-- The final status recognizes exactly the fragments with a joint typing.
The program receives no typing or depth witness. -/
theorem Result.accepts_iff_depth : PinCheck.Accepts buffer mem ↔ openPrincipalDepth Δ t < ⊤ :=
  result.criterion.trans ctx.depth_lt_top_iff.symm

/-- Read the stack and every source slot from the same memory. One substitution
of the output unknowns determines the stack and all slots together. -/
theorem Result.joint_readback (accepted : PinCheck.Accepts buffer mem) :
    ∃ (labels : Fin (3 * n) → Fin (3 * n)) (dag : WellFounded (returned layout Base mem).Child),
      let ty := readType names dag labels
      layout.finish.round.graph.components.ReadsFlatLabels mem labels ∧
      IsPrincipalAssignment Δ t (scope.map (ty ∘ ScopedRow.binderPort)) (ty ∘ source.ports) := by
  obtain ⟨labels, dag, _, flat, p, _⟩ := result.principal names ℕ accepted
  exact ⟨labels, dag, flat, ctx.principal p⟩

/-- On acceptance, the first complete wave is the joint minimum depth
plus one, counting the wave that processes leaves. -/
theorem Result.waves_eq_openPrincipalDepth (accepted : PinCheck.Accepts buffer mem) :
    (waves : ℕ∞) = openPrincipalDepth Δ t + 1 := by
  obtain ⟨_, _, h, _, p, same⟩ := result.principal names ℕ accepted
  have binary : InferenceResult layout Base rows mem waves := result.binary
  have complete := binary.isLeast_complete ⟨h.transGen.irrefl.irrefl⟩
  have pos : 0 < waves := by
    have done := complete.1 (Quotient.mk _ (port (ScopedRow.resultPort root)))
    exact (Nat.zero_le _).trans_lt ((peeled_iff_height_lt h _ _).mp done)
  have depth : openPrincipalDepth Δ t ≤ ↑(waves - 1) := by
    refine ctx.depth_le p.solution (fun p => ?_)
    have done := (peeled_iff_height_lt h _ _).mp (complete.1 (Quotient.mk _ (port p)))
    rw [same]
    have height : (quotient Base rows).height h (Quotient.mk _ (port p)) =
        (principalTypes Base rows h p).arrowDepth := height_eq_arrowDepth_portTypes port h p
    rw [height] at done
    omega
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (depth.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨_, bounds⟩ := ctx.height_bound hd.ge
  have le := binary.waves_le_height h bounds
  rw [← hd, ENat.natCast_le_natCast] at depth
  rw [← hd]
  exact_mod_cast (show waves = d + 1 by omega)

end IndexedTypeGraph.AtomCheck

end Cslib.LambdaCalculus.LocallyNameless.Stlc
