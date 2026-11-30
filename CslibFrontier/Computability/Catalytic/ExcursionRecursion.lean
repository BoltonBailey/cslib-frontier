/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.VertexEquality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.SharedRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-!
# Nested excursion procedures in the space of one constant frame per level

A `Cslib.Catalytic.ExcursionProc` visits its two endpoints alternately and keeps, over a visit,
only its phase and a local value. Here an endpoint is itself computed by such a procedure, to any
depth. All levels share one catalytic memory and one cursor. The cursor is moved to an endpoint
before a visit and back after it, so that a suspended level stores neither its node nor its
memory, but only its phase and its local value.

`Cslib.Catalytic.ExcursionRecursion.Program.Computes.inSpace` is the space bound: the shared
cursor and memory, once, and a constant number of bits per level. It is an instance of
`Turing.MultiTapeTM.ComputableInSpace.recWithState`.

## Main definitions

* `Cslib.Catalytic.ExcursionRecursion.Program`: the procedure at a node, the moves of the cursor,
  the values at the leaves and the value of a node.
* `Cslib.Catalytic.ExcursionRecursion.Program.Computes`: the program computes given values and its
  runs restore the memory.
* `Cslib.Catalytic.ExcursionRecursion.Program.InSpace`: the parts of the program are computable
  within the space of their registers plus a bound.

## Main results

* `Cslib.Catalytic.ExcursionRecursion.Program.Computes.inSpace`: the value of a node, within the
  space of one cursor, one memory and a constant per level.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 9.6, Lemma 9.9 (`lem:fp-catalytic`), for nested excursions with a constant local frame.
  The program format and the certificate here are original to cslib-frontier.
-/

@[expose] public section

namespace Cslib.Catalytic.ExcursionRecursion

open Turing MultiTapeTM ComputableInSpace

variable {α κ χ L β : Type} {m : ℕ}

/-- The state after the phases from `j` on. -/
private def runFrom (P : ExcursionProc (m + 1) β (χ × L)) (x y : β) (j : ℕ) (s : χ × L) : χ × L :=
  ((List.finRange (m + 1)).drop j).foldl (fun s p => P.step p (bif P.side p then y else x) s) s

private theorem runFrom_zero (P : ExcursionProc (m + 1) β (χ × L)) (x y : β) (s : χ × L) :
    runFrom P x y 0 s = P.run x y s := by
  simp only [runFrom, List.drop_zero, ExcursionProc.run, Fin.foldl_eq_finRange_foldl]

private theorem runFrom_val (P : ExcursionProc (m + 1) β (χ × L)) (x y : β) (p : Fin (m + 1))
    (s : χ × L) : runFrom P x y p s =
      runFrom P x y (p + 1 : ℕ) (P.step p (bif P.side p then y else x) s) := by
  rw [runFrom, List.drop_eq_getElem_cons (by simpa using p.isLt)]
  simp [runFrom]

private theorem runFrom_last (P : ExcursionProc (m + 1) β (χ × L)) (x y : β) (s : χ × L) :
    runFrom P x y (m + 1) s = s := by
  simp [runFrom, List.drop_eq_nil_of_le]

/-- A nested excursion procedure with `m + 1` visits per level on inputs `α`, with cursors `κ`,
catalytic memories `χ`, local values `L` and node values `β`. -/
structure Program (α κ χ L β : Type) (m : ℕ) where
  /-- The procedure, which may depend on the input through its parameters. -/
  proc : α → ExcursionProc (m + 1) β (χ × L)
  /-- The endpoint that a phase visits, for every input. -/
  side : Fin (m + 1) → Bool
  /-- The value at a leaf, and `none` at an inner node. -/
  leaf : κ × α → Option β
  /-- Move the cursor to an endpoint of its node. -/
  enter : (Bool × κ) × α → κ
  /-- Move the cursor back from an endpoint to its node. -/
  leave : (Bool × κ) × α → κ
  /-- The initial local value. -/
  loc : L
  /-- The value of a node, from its cursor and the final local value. -/
  out : (κ × L) × α → β

/-- A waiting phase and the local value kept over it, or a call that has not started. -/
private abbrev Frame (L : Type) (m : ℕ) : Type := Option (Fin (m + 1) × L)

variable (R : Program α κ χ L β m) (v₀ : β)

/-- The visit at a phase, as a function of stored values and the input. -/
def Program.step : ((Fin (m + 1) × β) × χ × L) × α → χ × L
  | (((p, v), s), a) => (R.proc a).step p v s

/-- The node to which a resumed phase belongs. -/
private def Program.node : ((Frame L m × Option β) × κ × χ) × α → κ
  | (((pending, _), k, _), a) => R.leave ((R.side (pending.getD (0, R.loc)).1, k), a)

/-- The shared and the local state after a resumed phase. -/
private def Program.after : ((Frame L m × Option β) × κ × χ) × α → χ × L
  | (((pending, returned), _, memory), a) =>
    let (p, l) := pending.getD (0, R.loc)
    R.step (((p, returned.getD v₀), memory, l), a)

/-- The body of the recursion. -/
private def Program.body (x : ((Frame L m × Option β) × κ × χ) × α) :
    ((Frame L m × Frame L m) ⊕ β) × κ × χ :=
  if x.1.1.1.isSome then
    if (x.1.1.1.getD (0, R.loc)).1 = Fin.last m then
      (.inr (R.out ((R.node x, (R.after v₀ x).2), x.2)), R.node x, (R.after v₀ x).1)
    else
      (.inl (some ((x.1.1.1.getD (0, R.loc)).1 + 1, (R.after v₀ x).2), none),
        R.enter ((R.side ((x.1.1.1.getD (0, R.loc)).1 + 1), R.node x), x.2), (R.after v₀ x).1)
  else
    if (R.leaf (x.1.2.1, x.2)).isSome then
      (.inr ((R.leaf (x.1.2.1, x.2)).getD v₀), x.1.2)
    else
      (.inl (some (0, R.loc), none), R.enter ((R.side 0, x.1.2.1), x.2), x.1.2.2)

section Space

variable [Finite L] {encA : α ↪ List Bool} {encK : κ ↪ List Bool} {encC : χ ↪ List Bool}
  {encB : β ↪ List Bool} {S : α → ℕ}

/-- The encoding of an endpoint and a cursor: the side bit of the endpoint, then the cursor. The
input follows in the registers of a move, as `encPair (encEndpoint encK) encA`. -/
abbrev encEndpoint (encK : κ ↪ List Bool) : Bool × κ ↪ List Bool := encPair encBool encK

/-- The parts of a program are computable within the space of their registers, plus `S`. The
registers of a visit are the phase, the visited value, the memory and the local value. -/
structure Program.InSpace (encA : α ↪ List Bool) (encK : κ ↪ List Bool) (encC : χ ↪ List Bool)
    (encB : β ↪ List Bool) (S : α → ℕ) : Prop where
  /-- The values at the leaves. -/
  leaf : ComputableInSpace R.leaf (encPair encK encA) (encOption encB)
    fun q => (encK q.1).length + S q.2
  /-- The moves to an endpoint. -/
  enter : ComputableInSpace R.enter (encPair (encEndpoint encK) encA) encK
    fun q => (encEndpoint encK q.1).length + S q.2
  /-- The moves back from an endpoint. -/
  leave : ComputableInSpace R.leave (encPair (encEndpoint encK) encA) encK
    fun q => (encEndpoint encK q.1).length + S q.2
  /-- The visits. -/
  step : ComputableInSpace R.step
    (encPair (encPair (encPair (encFinite (Fin (m + 1))) encB) (encPair encC (encFinite L))) encA)
    (encPair encC (encFinite L)) fun q =>
      (encPair (encPair (encFinite (Fin (m + 1))) encB) (encPair encC (encFinite L)) q.1).length +
        S q.2
  /-- The values of inner nodes. -/
  out : ComputableInSpace R.out (encPair (encPair encK (encFinite L)) encA) encB
    fun q => (encPair encK (encFinite L) q.1).length + S q.2

variable (encK encC encB) in
/-- A frame in control. -/
private noncomputable abbrev encControl : (Frame L m × Option β) × κ × χ ↪ List Bool :=
  encPair (encPair (encFinite (Frame L m)) (encOption encB)) (encPair encK encC)

private theorem body_inSpace (h : R.InSpace encA encK encC encB S) :
    ComputableInSpace (R.body v₀) (encPair (encControl encK encC encB) encA)
      (encPair (encSum (encPair (encFinite (Frame L m)) (encFinite (Frame L m))) encB)
        (encPair encK encC))
      fun x => (encControl (L := L) (m := m) encK encC encB x.1).length + S x.2 +
        Nat.log2 (encA x.2).length := by
  set Bs : ((Frame L m × Option β) × κ × χ) × α → ℕ := fun x =>
    (encControl (L := L) (m := m) encK encC encB x.1).length + S x.2 +
      Nat.log2 (encA x.2).length with hBs
  have hctx : CoversContext (encControl (L := L) (m := m) encK encC encB) encA Bs :=
    .of_le fun x => by dsimp only [Bs]; omega
  have hS : (fun x : ((Frame L m × Option β) × κ × χ) × α => S x.2) ≼ Bs :=
    .of_le fun x => by dsimp only [Bs]; omega
  have hreg := budget_registers hctx
  have hf := hreg.fst'.fst'
  have ho := hreg.fst'.snd'
  have hk := hreg.snd'.fst'
  have hc := hreg.snd'.snd'
  have hphase := budget_finite (encC := encFinite (Fin (m + 1)))
    (fun f : Frame L m => (f.getD (0, R.loc)).1) hf
  have hloc := budget_finite (encC := encFinite L)
    (fun f : Frame L m => (f.getD (0, R.loc)).2) hf
  have hside := budget_finite (encC := encBool)
    (fun f : Frame L m => R.side (f.getD (0, R.loc)).1) hf
  have hnext := budget_finite (encC := encBool)
    (fun f : Frame L m => R.side ((f.getD (0, R.loc)).1 + 1)) hf
  have hlast := budget_finite (encC := encBool)
    (fun f : Frame L m => decide ((f.getD (0, R.loc)).1 = Fin.last m)) hf
  have hsome := budget_finite (encC := encBool) (fun f : Frame L m => f.isSome) hf
  have hleaveArg := budget_prod hside hk
  have hnode := budget_let hleaveArg h.leave hctx hS
  have hstepArg := budget_prod (budget_prod hphase (budget_optionGetD v₀ ho))
    (budget_prod hc hloc)
  have hafter := budget_let hstepArg h.step hctx hS
  have houtArg := budget_prod hnode hafter.snd'
  have hout := budget_let houtArg h.out hctx hS
  have henterArg := budget_prod hnext hnode
  have henter := budget_let henterArg h.enter hctx hS
  have hleaf := budget_let hk h.leaf hctx hS
  have hfirstArg := budget_prod (budget_const (encB := encBool) (R.side 0)) hk
  have hfirst := budget_let hfirstArg h.enter hctx hS
  have hsaved := budget_finite (encC := encFinite (Frame L m))
    (fun q : Frame L m × L => (some ((q.1.getD (0, R.loc)).1 + 1, q.2) : Frame L m))
    (budget_prod hf hafter.snd')
  have hnone : ComputableInSpace (fun _ => none)
      (encPair (encControl (L := L) (m := m) encK encC encB) encA) (encFinite (Frame L m)) Bs :=
    budget_const _
  exact (budget_ite hsome
    (budget_ite hlast
      (budget_prod (budget_sumInr hout) (budget_prod hnode hafter.fst'))
      (budget_prod (budget_sumInl (budget_prod hsaved hnone)) (budget_prod henter hafter.fst')))
    (budget_ite (budget_optionIsSome hleaf)
      (budget_prod (budget_sumInr (budget_optionGetD v₀ hleaf)) (budget_prod hk hc))
      (budget_prod (budget_sumInl (budget_prod (budget_const (some (0, R.loc))) hnone))
        (budget_prod hfirst hc)))).of_enc_eq fun x => by
    simp only [Program.body, decide_eq_true_eq]
    rfl

/-! ### The equations of the recursion -/

section Equations

variable (value : α → κ → β)

/-- The state after the phases from `j` on, at the node `k`. -/
private def Program.rest (a : α) (k : κ) (j : ℕ) (s : χ × L) : χ × L :=
  runFrom (R.proc a) (value a (R.enter ((false, k), a))) (value a (R.enter ((true, k), a))) j s

/-- The value and the final state of a frame in control. -/
private def Program.val (a : α) (c : (Frame L m × Option β) × κ × χ) : β × κ × χ :=
  if c.1.1.isSome then
    let s := R.rest value a (R.node (c, a)) ((c.1.1.getD (0, R.loc)).1 + 1) (R.after v₀ (c, a))
    (R.out ((R.node (c, a), s.2), a), R.node (c, a), s.1)
  else (value a c.2.1, c.2)

/-- The frames in control that occur. -/
private def Program.Reach (ValidK : α → κ → Prop) (ValidC : α → χ → Prop) (a : α)
    (c : (Frame L m × Option β) × κ × χ) : Prop :=
  ValidC a c.2.2 ∧ ValidK a c.2.1 ∧
    match c.1.1 with
    | none => c.1.2 = none
    | some (p, _) => c.1.2 = some (value a c.2.1) ∧ ∃ k, ValidK a k ∧ R.leaf (k, a) = none ∧
        c.2.1 = R.enter ((R.side p, k), a)

/-- The distance of a node from the leaves, in frames. -/
private def Program.level (height : α → κ → ℕ) (a : α) (c : (Frame L m × Option β) × κ × χ) : ℕ :=
  if c.1.1.isSome then height a (R.node (c, a)) else height a c.2.1

/-- The phases that remain, counted over the levels. -/
private def Program.rank (height : α → κ → ℕ) (a : α) (c : (Frame L m × Option β) × κ × χ) : ℕ :=
  (m + 2) * R.level height a c +
    if c.1.1.isSome then m - (c.1.1.getD (0, R.loc)).1.val else m + 1

end Equations

/-- The program computes `value`, on the nodes in `ValidK`, and its runs restore the memories in
`ValidC`. -/
structure Program.Computes (value : α → κ → β) (height : α → κ → ℕ) (ValidK : α → κ → Prop)
    (ValidC : α → χ → Prop) : Prop where
  /-- The endpoint that a phase visits does not depend on the input. -/
  side (a : α) : (R.proc a).side = R.side
  /-- The values at the leaves. -/
  leaf {a : α} {k : κ} {v : β} : ValidK a k → R.leaf (k, a) = some v → value a k = v
  /-- The endpoints of an inner node are nodes. -/
  valid {a : α} {k : κ} (b : Bool) : ValidK a k → R.leaf (k, a) = none →
    ValidK a (R.enter ((b, k), a))
  /-- The height decreases from an inner node to its endpoints. -/
  height_lt {a : α} {k : κ} (b : Bool) : ValidK a k → R.leaf (k, a) = none →
    height a (R.enter ((b, k), a)) < height a k
  /-- The cursor moves back to the node from which it came. -/
  leave {a : α} {k : κ} (b : Bool) : ValidK a k → R.leaf (k, a) = none →
    R.leave ((b, R.enter ((b, k), a)), a) = k
  /-- A visit keeps the memory valid. -/
  step {a : α} {k : κ} {c : χ} (p : Fin (m + 1)) (l : L) : ValidK a k → ValidC a c →
    ValidC a ((R.proc a).step p (value a k) (c, l)).1
  /-- A run on the values of the endpoints restores the memory and gives the value of the node. -/
  run {a : α} {k : κ} {c : χ} : ValidK a k → R.leaf (k, a) = none → ValidC a c →
    ∃ l, (R.proc a).run (value a (R.enter ((false, k), a))) (value a (R.enter ((true, k), a)))
      (c, R.loc) = (c, l) ∧ R.out ((k, l), a) = value a k

section Correct

omit [Finite L]

variable {R v₀} {value : α → κ → β} {height : α → κ → ℕ} {ValidK : α → κ → Prop}
  {ValidC : α → χ → Prop} (h : R.Computes value height ValidK ValidC)

include h

private theorem body_call {a : α} {c : (Frame L m × Option β) × κ × χ} {saved child : Frame L m}
    {s : κ × χ} (hc : R.Reach value ValidK ValidC a c)
    (hb : R.body v₀ (c, a) = (.inl (saved, child), s)) :
    let r := R.val v₀ value a ((child, none), s)
    R.Reach value ValidK ValidC a ((child, none), s) ∧
    R.Reach value ValidK ValidC a ((saved, some r.1), r.2) ∧
    child = none ∧ R.level height a ((child, none), s) < R.level height a c ∧
    R.level height a ((saved, some r.1), r.2) = R.level height a c ∧
    R.rank height a ((saved, some r.1), r.2) < R.rank height a c ∧
    R.val v₀ value a c = R.val v₀ value a ((saved, some r.1), r.2) := by
  obtain ⟨⟨f, o⟩, k, cat⟩ := c
  obtain ⟨hcat, hk, hc⟩ := hc
  rcases f with _ | ⟨p, l⟩
  · rcases hl : R.leaf (k, a) with _ | v
    · simp only [Program.body, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hl,
        Prod.mk.injEq, Sum.inl.injEq] at hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
      have hleave := h.leave (R.side 0) hk hl
      obtain ⟨l', hrun, hout⟩ := h.run hk hl hcat
      refine ⟨⟨hcat, h.valid _ hk hl, rfl⟩,
        ⟨hcat, h.valid _ hk hl, rfl, k, hk, hl, rfl⟩, rfl, ?_, ?_, ?_, ?_⟩
      · simpa [Program.level] using h.height_lt (R.side 0) hk hl
      · simp [Program.level, Program.val, Program.node, hleave]
      · simp [Program.rank, Program.level, Program.val, Program.node, hleave]
      · have hside : (R.proc a).side = R.side := h.side a
        have h₀ := runFrom_val (R.proc a) (value a (R.enter ((false, k), a)))
          (value a (R.enter ((true, k), a))) 0 (cat, R.loc)
        rw [Fin.val_zero, runFrom_zero, hrun, hside] at h₀
        simp only [Program.val, Program.node, hleave, Program.after, Program.step, Program.rest,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
          Option.getD_some, Fin.val_zero]
        cases hb : R.side 0 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h₀ <;>
          rw [← h₀, hout]
    · simp [Program.body, hl] at hb
  · obtain ⟨ho, k', hk', hl, hkk⟩ := hc
    dsimp only at ho hkk hk hcat
    subst ho
    subst hkk
    have hleave := h.leave (R.side p) hk' hl
    by_cases hp : p = Fin.last m
    · simp [Program.body, hp] at hb
    · simp only [Program.body, Option.isSome_some, ↓reduceIte, Option.getD_some, hp, Program.node,
        hleave, Prod.mk.injEq, Sum.inl.injEq, Program.after, Program.step] at hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
      have hleave' := h.leave (R.side (p + 1)) hk' hl
      have hval : ((p + 1 : Fin (m + 1)) : ℕ) = p + 1 :=
        Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hp)
      have hcat' := h.step p l hk hcat
      refine ⟨⟨hcat', h.valid _ hk' hl, rfl⟩,
        ⟨hcat', h.valid _ hk' hl, rfl, k', hk', hl, rfl⟩, rfl, ?_, ?_, ?_, ?_⟩
      · simpa [Program.level, Program.node, hleave] using h.height_lt (R.side (p + 1)) hk' hl
      · simp [Program.level, Program.val, Program.node, hleave, hleave']
      · have := p.isLt
        have : p.val ≠ m := fun e => hp (Fin.ext e)
        simp [Program.rank, Program.level, Program.val, Program.node, hleave, hleave', hval]
        omega
      · have h₁ := runFrom_val (R.proc a) (value a (R.enter ((false, k'), a)))
          (value a (R.enter ((true, k'), a))) (p + 1)
          ((R.proc a).step p (value a (R.enter ((R.side p, k'), a))) (cat, l))
        rw [hval, h.side a] at h₁
        simp only [Program.val, Program.node, hleave, hleave', Program.after, Program.step,
          Program.rest, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
          Option.getD_some, hval, h₁]
        cases hb : R.side (p + 1) <;> simp

private theorem body_ret {a : α} {c : (Frame L m × Option β) × κ × χ} {v : β} {s : κ × χ}
    (hc : R.Reach value ValidK ValidC a c) (hb : R.body v₀ (c, a) = (.inr v, s)) :
    R.val v₀ value a c = (v, s) := by
  obtain ⟨⟨f, o⟩, k, cat⟩ := c
  obtain ⟨hcat, hk, hc⟩ := hc
  rcases f with _ | ⟨p, l⟩
  · rcases hl : R.leaf (k, a) with _ | w
    · simp [Program.body, hl] at hb
    · simp only [Program.body, hl, Option.isSome_none, Option.isSome_some, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Sum.inr.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp [Program.val, h.leaf hk hl]
  · by_cases hp : p = Fin.last m
    · subst hp
      simp only [Program.body, Option.isSome_some, Option.getD_some, ↓reduceIte, Prod.mk.injEq,
        Sum.inr.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp [Program.val, Program.rest, runFrom_last]
    · simp [Program.body, hp] at hb

end Correct

/-- **Nested excursion procedures in the space of one constant frame per level.** Let the parts
of a program be computable within the space of their registers plus `S`, and let `G a` bound the
lengths of the cursors, memories and values on the input `a`. Then the value of a node of height
`h` is computable within space `O(S + G + h + log n)` on inputs of length `n`. In the proof all
levels work on one cursor and one memory, which every level restores by `Program.Computes.leave`
and `Program.Computes.run`. -/
theorem Program.Computes.inSpace {value : α → κ → β} {height : α → κ → ℕ}
    {ValidK : α → κ → Prop} {ValidC : α → χ → Prop}
    (h : R.Computes value height ValidK ValidC) (hR : R.InSpace encA encK encC encB S)
    {k₀ : α → κ} {c₀ : α → χ} {G : α → ℕ}
    (hk₀ : ComputableInSpace k₀ encA encK S) (hc₀ : ComputableInSpace c₀ encA encC S)
    (hValidK : ∀ a, ValidK a (k₀ a)) (hValidC : ∀ a, ValidC a (c₀ a))
    (hlenK : ∀ a k, ValidK a k → (encK k).length ≤ G a)
    (hlenC : ∀ a c, ValidC a c → (encC c).length ≤ G a)
    (hlenB : ∀ a k, ValidK a k → (encB (value a k)).length ≤ G a) :
    ComputableInSpace (fun a => value a (k₀ a)) encA encB fun a =>
      S a + G a + height a (k₀ a) + Nat.log2 (encA a).length := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact (hk₀.of_enc_eq fun a => isEmptyElim a).mono_le fun a => isEmptyElim a
  let v₀ : β := value a₀ (k₀ a₀)
  let K := Nat.card (Frame L m)
  let W (a : α) : ℕ := 4 * K + 7 * G a + 12 + S a + Nat.log2 (encA a).length
  have hlen (a : α) (c : (Frame L m × Option β) × κ × χ)
      (hc : R.Reach value ValidK ValidC a c) :
      (encControl (L := L) (m := m) encK encC encB c).length ≤ 4 * K + 7 * G a + 12 := by
    obtain ⟨⟨f, o⟩, k, cat⟩ := c
    obtain ⟨hcat, hk, hc⟩ := hc
    have h₁ := length_encFinite_lt f
    have h₂ := hlenK a k hk
    have h₃ := hlenC a cat hcat
    have h₄ : (encOption encB o).length ≤ G a + 1 := by
      rcases f with _ | ⟨p, l⟩
      · obtain rfl : o = none := hc
        simp
      · obtain rfl : o = some (value a k) := hc.1
        simpa using hlenB a k hk
    simp only [length_encPair]
    change (encFinite (Frame L m) f).length < K at h₁
    omega
  have hrec := recWithState (R.val v₀ value) (R.rank height)
    (fun a c => R.level height a c * (K + 1) + W a) (R.Reach value ValidK ValidC)
    (init := fun a => ((none : Frame L m), k₀ a, c₀ a))
    (B := fun a => height a (k₀ a) * (K + 1) + W a)
    (budget_prod (budget_const (encB := encFinite (Frame L m)) none) (budget_prod hk₀ hc₀))
    (body_inSpace R v₀ hR)
    (fun a => ⟨hValidC a, hValidK a, rfl⟩)
    (fun a c saved child s hc hb => by
      obtain ⟨h₁, h₂, rfl, h₄, h₅, h₆, h₇⟩ := body_call h hc hb
      refine ⟨h₁, h₂, ?_, h₆, h₇⟩
      have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt h₄)
      simp only [Program.rank, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mul_succ] at this
      omega)
    (fun a c saved child s hc hb => by
      obtain ⟨h₁, h₂, rfl, h₄, h₅, h₆, h₇⟩ := body_call h hc hb
      refine ⟨?_, by rw [h₅]⟩
      have h₈ := length_encFinite_lt saved
      change (encFinite (Frame L m) saved).length < K at h₈
      have := Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt h₄)
      rw [Nat.succ_mul] at this
      omega)
    (fun a c v s hc hb => body_ret h hc hb)
    (fun a c hc => by
      have := hlen a c hc
      dsimp only [W, K] at this ⊢
      omega)
    (fun a c hc => by
      have := hlen a c hc
      change (encControl (L := L) (m := m) encK encC encB c).length ≤ _
      dsimp only [W, K] at this ⊢
      omega)
    (fun a => by simp [Program.level])
  refine (hrec.fst'.of_enc_eq fun a => by simp [Program.val]).weaken ⟨5 * K + 30, fun a => ?_⟩
  dsimp only [W]
  nlinarith [Nat.zero_le (K * S a), Nat.zero_le (K * G a), Nat.zero_le (K * height a (k₀ a)),
    Nat.zero_le (K * Nat.log2 (encA a).length)]

end Space

end Cslib.Catalytic.ExcursionRecursion
