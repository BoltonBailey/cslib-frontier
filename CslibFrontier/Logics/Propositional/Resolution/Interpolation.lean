/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Cslib.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Circuit.Monotone.Synthesis

/-!
# Feasible interpolation for resolution

Split the variables of an unsatisfiable formula into shared variables `x`, variables `y` private to
a formula `A(x, y)` and variables `z` private to a formula `B(x, z)`, and conjoin the two formulas
(`Cslib.Logic.PL.CNF.appendShared`). An *interpolant* (`Cslib.Logic.PL.CNF.IsInterpolant`) is a
Boolean function `f` of the shared variables with `A(x, y) → f(x)` and `f(x) → ¬B(x, z)`: it is
true on every assignment `a` of `x` that extends to a model of `A`, and false on every `a` that
extends to a model of `B`. In other words, `f a = false` certifies that `A(a, ·)` is unsatisfiable
and `f a = true` that `B(a, ·)` is. An interpolant exists exactly when `A ∧ B` is unsatisfiable
(`Cslib.Logic.PL.CNF.exists_isInterpolant_iff`). The point of *feasible interpolation* is that a
resolution refutation of `A ∧ B` yields an interpolant computed by a circuit whose size is linear
in the number of lines of the refutation
[Krajíček, Theorem 6.1][Krajicek1997], [Pudlák, Theorem 1][Pudlak1997]
(`Cslib.Logic.PL.CNF.IsProof.exists_interpolant`,
`Cslib.Logic.PL.CNF.RefutableInSize.exists_interpolant`).

The circuit follows the refutation line by line, as in Pudlák's construction. A clause of `A` gets
the constant `false` and a clause of `B` the constant `true`. The resolvent of `c₁ ∋ v` and
`c₂ ∋ ¬v` gets the disjunction of the gates of `c₁` and `c₂` if `v` is private to `A`, their
conjunction if `v` is private to `B`, and the selector `if x then g₂ else g₁` of their gates `g₁`,
`g₂` if `v` is a shared variable `x`. The value at a line tells on which side the line survives
once the shared variables are fixed: if the gate of a line `c` is `false` at `a`, then every model
`y` of `A(a, ·)` satisfies a literal of `c` on a shared or `A`-private variable, and dually if the
gate is `true`. At the empty clause this is the interpolation property. In the De Morgan basis the
selector costs four gates (one negation, two conjunctions and a disjunction) and every other line
one gate, so the circuit has at most four gates per line of the refutation, independently of the
number of variables.

**Monotone interpolation.** If the shared variables occur only positively in `A`, the selector
can be replaced by the monotone gate `(x ∨ g₁) ∧ g₂` [Pudlák, Theorem 2 and its proof][Pudlak1997];
if they occur only negatively in `B`, by the dual gate `(x ∧ g₂) ∨ g₁`. The interpolant is then
computed by a monotone circuit with at most two gates per line
(`Cslib.Logic.PL.CNF.IsProof.exists_monotone_interpolant_of_positive`,
`Cslib.Logic.PL.CNF.IsProof.exists_monotone_interpolant_of_negative`). For the first polarity,
`A` sees only the positive shared literals of a line, which loses nothing on its own clauses. The
monotone gate differs from the selector only at `x = false`, `g₁ = true`, `g₂ = false`; there `A`
sees `c₂` without its literal `¬x`, and so sees the resolvent. The second polarity is dual. A
lower bound on monotone circuits separating the two sets then bounds the size of resolution
refutations from below.

Line-based refutations (`Cslib.Logic.PL.CNF.IsProof`) are propositions, so the circuit is
obtained by induction on the refutation rather than computed from it; the existence statements
here certify its size and correctness, not the running time of extracting it. The invariant of the
construction is public (`Cslib.Logic.PL.CNF.IsInterpolantAt`), for an arbitrary type of shared
variables, and so is that of the monotone construction
(`Cslib.Logic.PL.CNF.IsMonotoneInterpolantAt`);
`CslibFrontier.Logics.Propositional.Resolution.Interpolation.Extraction` and
`CslibFrontier.Logics.Propositional.Resolution.Interpolation.MonotoneExtraction` use them to compute
the circuits from the lines of a refutation, and
`CslibFrontier.Logics.Propositional.Resolution.Interpolation.PolyTime` bounds the running times.

## Main definitions

* `Cslib.Logic.PL.CNF.appendShared`: the conjunction `A(x, y) ∧ B(x, z)` as one formula over
  `X ⊕ (Y ⊕ Z)`.
* `Cslib.Logic.PL.CNF.IsInterpolant`: a Boolean function of the shared variables separating the
  assignments extendible to `A` from those extendible to `B`.
* `Cslib.Logic.PL.CNF.IsInterpolantAt`: the invariant of the construction at a line of a
  refutation.
* `Cslib.Logic.PL.CNF.IsMonotoneInterpolantAt`: the invariant of the monotone construction, for
  either polarity.

## Main results

* `Cslib.Logic.PL.CNF.eval_appendShared`: `A.appendShared B` is the conjunction of `A` and `B`.
* `Cslib.Logic.PL.CNF.IsInterpolant.not_satisfiable`,
  `Cslib.Logic.PL.CNF.exists_isInterpolant_iff`: an interpolant exists exactly when the
  conjunction is unsatisfiable.
* `Cslib.Logic.PL.CNF.IsProof.exists_interpolant`,
  `Cslib.Logic.PL.CNF.RefutableInSize.exists_interpolant`: **feasible interpolation**, a
  refutation with `s` lines gives an interpolant computed by a De Morgan circuit with at most
  `4 s` gates.
* `Cslib.Logic.PL.CNF.IsProof.exists_monotone_interpolant_of_positive`,
  `Cslib.Logic.PL.CNF.IsProof.exists_monotone_interpolant_of_negative`,
  `Cslib.Logic.PL.CNF.RefutableInSize.exists_monotone_interpolant_of_positive`,
  `Cslib.Logic.PL.CNF.RefutableInSize.exists_monotone_interpolant_of_negative`: **monotone
  feasible interpolation**, when the shared variables occur only positively in `A` or only
  negatively in `B`: a refutation with `s` lines gives an interpolant computed by a monotone
  circuit with at most `2 s` gates.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Circuits

variable {X Y Z : Type*}

/-! ### Formulas with shared variables -/

/-- The conjunction `A(x, y) ∧ B(x, z)` of a formula `A` over shared variables `X` and private
variables `Y` and a formula `B` over the same shared variables and private variables `Z`, as one
formula over `X ⊕ (Y ⊕ Z)`: the clauses of `A`, followed by those of `B`. -/
@[expose] def CNF.appendShared (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) : CNF (X ⊕ (Y ⊕ Z)) :=
  A.relabel (Sum.map id Sum.inl) ++ B.relabel (Sum.map id Sum.inr)

/-- `A.appendShared B` holds when `A` holds on the shared and `A`-private variables and `B` on
the shared and `B`-private variables. -/
@[simp] theorem CNF.eval_appendShared (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) (a : X → Bool)
    (y : Y → Bool) (z : Z → Bool) :
    (A.appendShared B).eval (Sum.elim a (Sum.elim y z)) =
      (A.eval (Sum.elim a y) && B.eval (Sum.elim a z)) := by
  simp [CNF.appendShared, Sum.elim_comp_map]

/-- A Boolean function `f` of the shared variables is an **interpolant** of `A(x, y)` and
`B(x, z)` when `A(x, y) → f(x)` and `f(x) → ¬B(x, z)` are valid: `f` is true on every assignment
of the shared variables that extends to a model of `A`, and false on every one that extends to a
model of `B`. So `f a = false` certifies that `A(a, ·)` is unsatisfiable, and `f a = true` that
`B(a, ·)` is. -/
@[expose] def CNF.IsInterpolant (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) (f : (X → Bool) → Bool) :
    Prop :=
  (∀ a y, A.eval (Sum.elim a y) = true → f a = true) ∧
    ∀ a z, B.eval (Sum.elim a z) = true → f a = false

/-- A conjunction `A(x, y) ∧ B(x, z)` with an interpolant is unsatisfiable. -/
theorem CNF.IsInterpolant.not_satisfiable {A : CNF (X ⊕ Y)} {B : CNF (X ⊕ Z)}
    {f : (X → Bool) → Bool} (h : A.IsInterpolant B f) : ¬ (A.appendShared B).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [← Sum.elim_comp_inl_inr σ, ← Sum.elim_comp_inl_inr (σ ∘ Sum.inr),
    CNF.eval_appendShared, Bool.and_eq_true] at hσ
  exact Bool.noConfusion ((h.1 _ _ hσ.1).symm.trans (h.2 _ _ hσ.2))

/-- **Craig interpolation for CNF formulas.** `A(x, y)` and `B(x, z)` have an interpolant exactly
when their conjunction is unsatisfiable; whether an assignment of the shared variables extends to
a model of `A` is one. This interpolant need not be easy to compute. -/
theorem CNF.exists_isInterpolant_iff {A : CNF (X ⊕ Y)} {B : CNF (X ⊕ Z)} :
    (∃ f, A.IsInterpolant B f) ↔ ¬ (A.appendShared B).Satisfiable := by
  classical
  exact ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    ⟨fun a => decide (∃ y, A.eval (Sum.elim a y) = true), fun a y hA => decide_eq_true ⟨y, hA⟩,
      fun a z hB => decide_eq_false fun ⟨y, hA⟩ =>
        h ⟨Sum.elim a (Sum.elim y z), by simp [hA, hB]⟩⟩⟩

/-! ### Partial assignments satisfying clauses -/

section Satisfies

variable {V : Type*}

/-- A partial assignment satisfies a clause when it makes one of its literals true. -/
private def Satisfies (ρ : V → Option Bool) (c : Clause V) : Prop :=
  ∃ l ∈ c, ρ l.1 = some l.2

/-- A clause relabelled along `g` is satisfied by `ρ` if one of its literals `l` has
`ρ (g l.1) = some l.2`. -/
private theorem satisfies_relabel {W : Type*} {ρ : V → Option Bool} {g : W → V} {c : Clause W}
    {l : Literal W} (hl : l ∈ c) (hρ : ρ (g l.1) = some l.2) : Satisfies ρ (c.relabel g) :=
  ⟨(g l.1, l.2), List.mem_map_of_mem (f := Prod.map g id) hl, hρ⟩

variable [DecidableEq V]

/-- A partial assignment satisfying the first premise satisfies the resolvent, unless it satisfies
the first premise only through the resolved literal. -/
private theorem Satisfies.resolvent_left {ρ : V → Option Bool} {c₁ c₂ : Clause V} {v : V}
    (h : Satisfies ρ c₁) (hv : ρ v ≠ some true) : Satisfies ρ (c₁.resolvent c₂ v) :=
  let ⟨l, hl, hρ⟩ := h
  ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, fun heq => hv (by simpa [heq] using hρ)⟩), hρ⟩

/-- A partial assignment satisfying the second premise satisfies the resolvent, unless it satisfies
the second premise only through the resolved literal. -/
private theorem Satisfies.resolvent_right {ρ : V → Option Bool} {c₁ c₂ : Clause V} {v : V}
    (h : Satisfies ρ c₂) (hv : ρ v ≠ some false) : Satisfies ρ (c₁.resolvent c₂ v) :=
  let ⟨l, hl, hρ⟩ := h
  ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, fun heq => hv (by simpa [heq] using hρ)⟩), hρ⟩

/-- A partial assignment satisfying both premises satisfies the resolvent. -/
private theorem Satisfies.resolvent {ρ : V → Option Bool} {c₁ c₂ : Clause V} {v : V}
    (h₁ : Satisfies ρ c₁) (h₂ : Satisfies ρ c₂) : Satisfies ρ (c₁.resolvent c₂ v) :=
  if hv : ρ v = some true then h₂.resolvent_right (by simp [hv]) else h₁.resolvent_left hv

end Satisfies

section LineInvariant

/-! ### Partial assignments seen from each side -/

/-- The partial assignment fixing the shared variables by `a` and the `A`-private variables by
`y`. -/
private def leftPart (a : X → Bool) (y : Y → Bool) : X ⊕ (Y ⊕ Z) → Option Bool :=
  Sum.elim (some ∘ a) (Sum.elim (some ∘ y) fun _ => none)

/-- The partial assignment fixing the shared variables by `a` and the `B`-private variables by
`z`. -/
private def rightPart (a : X → Bool) (z : Z → Bool) : X ⊕ (Y ⊕ Z) → Option Bool :=
  Sum.elim (some ∘ a) (Sum.elim (fun _ => none) (some ∘ z))

/-- The partial assignment fixing the `A`-private variables by `y` and the shared variables that
`a` sets, leaving those that `a` clears free: it satisfies the positive shared literals true at
`a`, and no negative shared literal. -/
private def leftPos (a : X → Bool) (y : Y → Bool) : X ⊕ (Y ⊕ Z) → Option Bool :=
  Sum.elim (fun i => if a i then some true else none) (Sum.elim (some ∘ y) fun _ => none)

/-- The partial assignment fixing the `B`-private variables by `z` and the shared variables that
`a` clears, leaving those that `a` sets free: it satisfies the negative shared literals true at
`a`, and no positive shared literal. -/
private def rightNeg (a : X → Bool) (z : Z → Bool) : X ⊕ (Y ⊕ Z) → Option Bool :=
  Sum.elim (fun i => if a i then none else some false) (Sum.elim (fun _ => none) (some ∘ z))

/-! ### The invariant -/

/-- The invariant of the interpolant at a line `c` with gate `f`, relative to the partial
assignments `ρA` and `ρB` through which each side sees the line: if `f a = false`, every model
`y` of `A(a, ·)` makes `ρA a y` satisfy `c`; if `f a = true`, every model `z` of `B(a, ·)` makes
`ρB a z` satisfy `c`. -/
private def Good (ρA : (X → Bool) → (Y → Bool) → X ⊕ (Y ⊕ Z) → Option Bool)
    (ρB : (X → Bool) → (Z → Bool) → X ⊕ (Y ⊕ Z) → Option Bool)
    (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) (c : Clause (X ⊕ (Y ⊕ Z)))
    (f : (X → Bool) → Bool) : Prop :=
  (∀ a y, A.eval (Sum.elim a y) = true → f a = false → Satisfies (ρA a y) c) ∧
    ∀ a z, B.eval (Sum.elim a z) = true → f a = true → Satisfies (ρB a z) c

variable {ρA : (X → Bool) → (Y → Bool) → X ⊕ (Y ⊕ Z) → Option Bool}
  {ρB : (X → Bool) → (Z → Bool) → X ⊕ (Y ⊕ Z) → Option Bool}
  {A : CNF (X ⊕ Y)} {B : CNF (X ⊕ Z)}

/-- At the empty clause the invariant is the interpolation property. -/
private theorem isInterpolant_of_good {f : (X → Bool) → Bool} (h : Good ρA ρB A B [] f) :
    A.IsInterpolant B f :=
  ⟨fun a y hA => Bool.eq_true_of_not_eq_false fun hf => by simpa [Satisfies] using h.1 a y hA hf,
   fun a z hB => Bool.eq_false_iff.2 fun hf => by simpa [Satisfies] using h.2 a z hB hf⟩

/-- Extending the literal set of a clause preserves `Good`. -/
private theorem Good.of_subset {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))} {f : (X → Bool) → Bool}
    (h : Good ρA ρB A B c₁ f) (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    Good ρA ρB A B c₂ f :=
  ⟨fun a y hA hf => let ⟨l, hl, hρ⟩ := h.1 a y hA hf; ⟨l, hsub l hl, hρ⟩,
   fun a z hB hf => let ⟨l, hl, hρ⟩ := h.2 a z hB hf; ⟨l, hsub l hl, hρ⟩⟩

/-- A clause of `A` gets the constant `false`, if `ρA a y` satisfies every literal of it true at
`(a, y)`. -/
private theorem good_false {d : Clause (X ⊕ Y)} (hd : d ∈ A)
    (hρ : ∀ a y, ∀ l ∈ d, Sum.elim a y l.1 = l.2 → ρA a y (Sum.map id Sum.inl l.1) = some l.2) :
    Good ρA ρB A B (d.relabel (Sum.map id Sum.inl)) fun _ => false :=
  ⟨fun a y hA _ =>
    let ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff _ _).1 ((CNF.eval_eq_true_iff _ _).1 hA d hd)
    satisfies_relabel hl (hρ a y l hl he), fun _ _ _ hf => Bool.noConfusion hf⟩

/-- A clause of `B` gets the constant `true`, if `ρB a z` satisfies every literal of it true at
`(a, z)`. -/
private theorem good_true {d : Clause (X ⊕ Z)} (hd : d ∈ B)
    (hρ : ∀ a z, ∀ l ∈ d, Sum.elim a z l.1 = l.2 → ρB a z (Sum.map id Sum.inr l.1) = some l.2) :
    Good ρA ρB A B (d.relabel (Sum.map id Sum.inr)) fun _ => true :=
  ⟨fun _ _ _ hf => Bool.noConfusion hf, fun a z hB _ =>
    let ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff _ _).1 ((CNF.eval_eq_true_iff _ _).1 hB d hd)
    satisfies_relabel hl (hρ a z l hl he)⟩

/-! ### The invariant as a public notion -/

/-- **The invariant of feasible interpolation** at a line `c` of a refutation of
`A(x, y) ∧ B(x, z)`, a semantic form of the invariant in the proof of
[Pudlák, Theorem 1][Pudlak1997]. A Boolean function `f` of the shared variables is an
*interpolant at* `c` when, for every assignment `a` of the shared variables:
`f a = false` implies that every model `y` of `A(a, ·)` makes true some literal of `c` on a shared
or `A`-private variable, and `f a = true` implies that every model `z` of `B(a, ·)` makes true some
literal of `c` on a shared or `B`-private variable. Clauses of `A` have the interpolant `false` and
clauses of `B` the interpolant `true`; resolution steps combine interpolants at their premises
(`Cslib.Logic.PL.CNF.IsInterpolantAt.resolvent_inl` and its neighbours); and an interpolant at the
empty clause is an interpolant of `A` and `B` (`Cslib.Logic.PL.CNF.IsInterpolantAt.isInterpolant`).
-/
def CNF.IsInterpolantAt (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) (c : Clause (X ⊕ (Y ⊕ Z)))
    (f : (X → Bool) → Bool) : Prop :=
  Good leftPart rightPart A B c f

/-- An interpolant at the empty clause is an interpolant of `A` and `B`. -/
theorem CNF.IsInterpolantAt.isInterpolant {f : (X → Bool) → Bool}
    (h : A.IsInterpolantAt B [] f) : A.IsInterpolant B f :=
  isInterpolant_of_good h

/-- A clause of `A` has the interpolant `false`. -/
theorem CNF.isInterpolantAt_relabel_inl {d : Clause (X ⊕ Y)} (hd : d ∈ A) :
    A.IsInterpolantAt B (d.relabel (Sum.map id Sum.inl)) fun _ => false :=
  good_false hd fun _ _ ⟨v, _⟩ _ he => by cases v <;> simpa [leftPart] using he

/-- A clause of `B` has the interpolant `true`. -/
theorem CNF.isInterpolantAt_relabel_inr {d : Clause (X ⊕ Z)} (hd : d ∈ B) :
    A.IsInterpolantAt B (d.relabel (Sum.map id Sum.inr)) fun _ => true :=
  good_true hd fun _ _ ⟨v, _⟩ _ he => by cases v <;> simpa [rightPart] using he

/-! ### The monotone invariant -/

/-- **The invariant of monotone feasible interpolation** at a line `c` of a refutation of
`A(x, y) ∧ B(x, z)`, for one of the two polarities of [Pudlák, Theorem 2][Pudlak1997]; it
strengthens `Cslib.Logic.PL.CNF.IsInterpolantAt` on one side. For `pos = true`, meant for shared
variables that occur only positively in `A`: if `f a = false`, every model `y` of `A(a, ·)` makes
true some literal of `c` that is on an `A`-private variable or is a positive shared literal; if
`f a = true`, every model `z` of `B(a, ·)` makes true some literal of `c` on a shared or `B`-private
variable. For `pos = false`, meant for shared variables that occur only negatively in `B`, the
sides are dual: the condition at `f a = false` is that of `IsInterpolantAt`, and if `f a = true`,
every model `z` of `B(a, ·)` makes true some literal of `c` that is on a `B`-private variable or is
a negative shared literal. Under the polarity hypothesis, clauses of `A` have the interpolant
`false` and clauses of `B` the interpolant `true`; a resolution on a shared variable `xᵢ` has the
monotone interpolant `(xᵢ ∨ f₁) ∧ f₂` for `pos = true` and `(xᵢ ∧ f₂) ∨ f₁` for `pos = false`; and
an interpolant at the empty clause is an interpolant of `A` and `B`
(`Cslib.Logic.PL.CNF.IsMonotoneInterpolantAt.isInterpolant`). -/
def CNF.IsMonotoneInterpolantAt (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) (pos : Bool)
    (c : Clause (X ⊕ (Y ⊕ Z))) (f : (X → Bool) → Bool) : Prop :=
  match pos with
  | true => Good leftPos rightPart A B c f
  | false => Good leftPart rightNeg A B c f

/-- A monotone interpolant at the empty clause is an interpolant of `A` and `B`. -/
theorem CNF.IsMonotoneInterpolantAt.isInterpolant {pos : Bool} {f : (X → Bool) → Bool}
    (h : A.IsMonotoneInterpolantAt B pos [] f) : A.IsInterpolant B f := by
  cases pos <;> exact isInterpolant_of_good h

/-- Any clause `c₂` containing every literal of `c₁` (such as `c₁.eraseDups`) preserves
`CNF.IsMonotoneInterpolantAt`. -/
theorem CNF.IsMonotoneInterpolantAt.of_subset {pos : Bool} {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))}
    {f : (X → Bool) → Bool} (h : A.IsMonotoneInterpolantAt B pos c₁ f)
    (hsub : ∀ l ∈ c₁, l ∈ c₂) : A.IsMonotoneInterpolantAt B pos c₂ f := by
  cases pos <;> exact Good.of_subset h hsub

/-- A clause of `A` has the monotone interpolant `false`, if the shared variables occur only
positively in `A` when `pos = true`. -/
theorem CNF.isMonotoneInterpolantAt_relabel_inl {pos : Bool}
    (hpos : pos = true → ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → b = true) {d : Clause (X ⊕ Y)}
    (hd : d ∈ A) :
    A.IsMonotoneInterpolantAt B pos (d.relabel (Sum.map id Sum.inl)) fun _ => false := by
  cases pos
  · exact good_false hd fun _ _ l _ he => by rcases l with ⟨_ | _, b⟩ <;> simpa [leftPart] using he
  · exact good_false hd fun _ _ l hl he => by
      rcases l with ⟨i | _, b⟩
      · simpa [leftPos, hpos rfl d hd i b hl] using he
      · simpa [leftPos] using he

/-- A clause of `B` has the monotone interpolant `true`, if the shared variables occur only
negatively in `B` when `pos = false`. -/
theorem CNF.isMonotoneInterpolantAt_relabel_inr {pos : Bool}
    (hneg : pos = false → ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → b = false) {d : Clause (X ⊕ Z)}
    (hd : d ∈ B) :
    A.IsMonotoneInterpolantAt B pos (d.relabel (Sum.map id Sum.inr)) fun _ => true := by
  cases pos
  · exact good_true hd fun _ _ l hl he => by
      rcases l with ⟨i | _, b⟩
      · simpa [rightNeg, hneg rfl d hd i b hl] using he
      · simpa [rightNeg] using he
  · exact good_true hd fun _ _ l _ he => by rcases l with ⟨_ | _, b⟩ <;> simpa [rightPart] using he

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- A resolution on an `A`-private variable gets the disjunction of the premises' gates. -/
private theorem good_or (hρB : ∀ a z j, ρB a z (.inr (.inl j)) = none) {c₁ c₂ : Clause _}
    {f₁ f₂ : (X → Bool) → Bool} (j : Y) (h₁ : Good ρA ρB A B c₁ f₁)
    (h₂ : Good ρA ρB A B c₂ f₂) :
    Good ρA ρB A B (c₁.resolvent c₂ (.inr (.inl j))) fun a => f₁ a || f₂ a :=
  ⟨fun a y hA hf =>
    (h₁.1 a y hA (Bool.or_eq_false_iff.1 hf).1).resolvent
      (h₂.1 a y hA (Bool.or_eq_false_iff.1 hf).2),
   fun a z hB hf => (Bool.or_eq_true_iff.1 hf).elim
      (fun h => (h₁.2 a z hB h).resolvent_left (by simp [hρB]))
      fun h => (h₂.2 a z hB h).resolvent_right (by simp [hρB])⟩

/-- A resolution on a `B`-private variable gets the conjunction of the premises' gates. -/
private theorem good_and (hρA : ∀ a y k, ρA a y (.inr (.inr k)) = none) {c₁ c₂ : Clause _}
    {f₁ f₂ : (X → Bool) → Bool} (k : Z) (h₁ : Good ρA ρB A B c₁ f₁)
    (h₂ : Good ρA ρB A B c₂ f₂) :
    Good ρA ρB A B (c₁.resolvent c₂ (.inr (.inr k))) fun a => f₁ a && f₂ a :=
  ⟨fun a y hA hf => (Bool.and_eq_false_iff.1 hf).elim
      (fun h => (h₁.1 a y hA h).resolvent_left (by simp [hρA]))
      fun h => (h₂.1 a y hA h).resolvent_right (by simp [hρA]),
   fun a z hB hf =>
    (h₁.2 a z hB (Bool.and_eq_true_iff.1 hf).1).resolvent
      (h₂.2 a z hB (Bool.and_eq_true_iff.1 hf).2)⟩

/-- Combining two premises on a shared variable `xᵢ` via any Boolean connective `g` whose false
outputs route to a premise surviving `ρA` and whose true outputs route to one surviving `ρB`. -/
private theorem good_shared {g : Bool → Bool → Bool → Bool} {c₁ c₂ : Clause _}
    {f₁ f₂ : (X → Bool) → Bool} (i : X) (h₁ : Good ρA ρB A B c₁ f₁) (h₂ : Good ρA ρB A B c₂ f₂)
    (hL : ∀ a y, g (a i) (f₁ a) (f₂ a) = false →
      (f₁ a = false ∧ ρA a y (.inl i) ≠ some true) ∨ (f₂ a = false ∧ ρA a y (.inl i) ≠ some false))
    (hR : ∀ a z, g (a i) (f₁ a) (f₂ a) = true →
      (f₁ a = true ∧ ρB a z (.inl i) ≠ some true) ∨ (f₂ a = true ∧ ρB a z (.inl i) ≠ some false)) :
    Good ρA ρB A B (c₁.resolvent c₂ (.inl i)) fun a => g (a i) (f₁ a) (f₂ a) :=
  ⟨fun a y hA hf => (hL a y hf).elim (fun ⟨h, hn⟩ => (h₁.1 a y hA h).resolvent_left hn)
      fun ⟨h, hn⟩ => (h₂.1 a y hA h).resolvent_right hn,
   fun a z hB hf => (hR a z hf).elim (fun ⟨h, hn⟩ => (h₁.2 a z hB h).resolvent_left hn)
      fun ⟨h, hn⟩ => (h₂.2 a z hB h).resolvent_right hn⟩

/-- A resolution on a shared variable `xᵢ` has the interpolant `if xᵢ then f₂ else f₁`, for
interpolants `f₁` and `f₂` at its premises. -/
theorem CNF.IsInterpolantAt.resolvent_inl {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))}
    {f₁ f₂ : (X → Bool) → Bool} (i : X) (h₁ : A.IsInterpolantAt B c₁ f₁)
    (h₂ : A.IsInterpolantAt B c₂ f₂) :
    A.IsInterpolantAt B (c₁.resolvent c₂ (.inl i)) fun a => (!a i && f₁ a) || (a i && f₂ a) :=
  good_shared (g := fun x b₁ b₂ => (!x && b₁) || (x && b₂)) i h₁ h₂
    (fun a _ => by cases h : a i <;> cases f₁ a <;> cases f₂ a <;> simp [leftPart, h])
    (fun a _ => by cases h : a i <;> cases f₁ a <;> cases f₂ a <;> simp [rightPart, h])

/-- A resolution on an `A`-private variable has the interpolant `f₁ ∨ f₂`, for interpolants `f₁`
and `f₂` at its premises. -/
theorem CNF.IsInterpolantAt.resolvent_inr_inl {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))}
    {f₁ f₂ : (X → Bool) → Bool} (j : Y) (h₁ : A.IsInterpolantAt B c₁ f₁)
    (h₂ : A.IsInterpolantAt B c₂ f₂) :
    A.IsInterpolantAt B (c₁.resolvent c₂ (.inr (.inl j))) fun a => f₁ a || f₂ a :=
  good_or (fun _ _ _ => rfl) j h₁ h₂

/-- A resolution on a `B`-private variable has the interpolant `f₁ ∧ f₂`, for interpolants `f₁`
and `f₂` at its premises. -/
theorem CNF.IsInterpolantAt.resolvent_inr_inr {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))}
    {f₁ f₂ : (X → Bool) → Bool} (k : Z) (h₁ : A.IsInterpolantAt B c₁ f₁)
    (h₂ : A.IsInterpolantAt B c₂ f₂) :
    A.IsInterpolantAt B (c₁.resolvent c₂ (.inr (.inr k))) fun a => f₁ a && f₂ a :=
  good_and (fun _ _ _ => rfl) k h₁ h₂

/-- For `pos = true`, a resolution on a shared variable `xᵢ` has the monotone interpolant
`(xᵢ ∨ f₁) ∧ f₂`, for monotone interpolants `f₁` and `f₂` at its premises
[Pudlák, proof of Theorem 2][Pudlak1997]. -/
theorem CNF.IsMonotoneInterpolantAt.resolvent_inl_true {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))}
    {f₁ f₂ : (X → Bool) → Bool} (i : X) (h₁ : A.IsMonotoneInterpolantAt B true c₁ f₁)
    (h₂ : A.IsMonotoneInterpolantAt B true c₂ f₂) :
    A.IsMonotoneInterpolantAt B true (c₁.resolvent c₂ (.inl i)) fun a => (a i || f₁ a) && f₂ a :=
  good_shared (g := fun x b₁ b₂ => (x || b₁) && b₂) i h₁ h₂
    (fun a _ => by cases h : a i <;> cases f₁ a <;> cases f₂ a <;> simp [leftPos, h])
    (fun a _ => by cases h : a i <;> cases f₁ a <;> cases f₂ a <;> simp [rightPart, h])

/-- For `pos = false`, a resolution on a shared variable `xᵢ` has the monotone interpolant
`(xᵢ ∧ f₂) ∨ f₁`, for monotone interpolants `f₁` and `f₂` at its premises. -/
theorem CNF.IsMonotoneInterpolantAt.resolvent_inl_false {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))}
    {f₁ f₂ : (X → Bool) → Bool} (i : X) (h₁ : A.IsMonotoneInterpolantAt B false c₁ f₁)
    (h₂ : A.IsMonotoneInterpolantAt B false c₂ f₂) :
    A.IsMonotoneInterpolantAt B false (c₁.resolvent c₂ (.inl i)) fun a => (a i && f₂ a) || f₁ a :=
  good_shared (g := fun x b₁ b₂ => (x && b₂) || b₁) i h₁ h₂
    (fun a _ => by cases h : a i <;> cases f₁ a <;> cases f₂ a <;> simp [leftPart, h])
    (fun a _ => by cases h : a i <;> cases f₁ a <;> cases f₂ a <;> simp [rightNeg, h])

/-- A resolution on an `A`-private variable has the monotone interpolant `f₁ ∨ f₂`, for monotone
interpolants `f₁` and `f₂` at its premises. -/
theorem CNF.IsMonotoneInterpolantAt.resolvent_inr_inl {pos : Bool}
    {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))} {f₁ f₂ : (X → Bool) → Bool} (j : Y)
    (h₁ : A.IsMonotoneInterpolantAt B pos c₁ f₁) (h₂ : A.IsMonotoneInterpolantAt B pos c₂ f₂) :
    A.IsMonotoneInterpolantAt B pos (c₁.resolvent c₂ (.inr (.inl j))) fun a => f₁ a || f₂ a := by
  cases pos <;> exact good_or (fun _ _ _ => rfl) j h₁ h₂

/-- A resolution on a `B`-private variable has the monotone interpolant `f₁ ∧ f₂`, for monotone
interpolants `f₁` and `f₂` at its premises. -/
theorem CNF.IsMonotoneInterpolantAt.resolvent_inr_inr {pos : Bool}
    {c₁ c₂ : Clause (X ⊕ (Y ⊕ Z))} {f₁ f₂ : (X → Bool) → Bool} (k : Z)
    (h₁ : A.IsMonotoneInterpolantAt B pos c₁ f₁) (h₂ : A.IsMonotoneInterpolantAt B pos c₂ f₂) :
    A.IsMonotoneInterpolantAt B pos (c₁.resolvent c₂ (.inr (.inr k))) fun a => f₁ a && f₂ a := by
  cases pos <;> exact good_and (fun _ _ _ => rfl) k h₁ h₂

end LineInvariant

section Interpolant

variable {n : ℕ} [DecidableEq Y] [DecidableEq Z]
  {ρA : (Fin n → Bool) → (Y → Bool) → Fin n ⊕ (Y ⊕ Z) → Option Bool}
  {ρB : (Fin n → Bool) → (Z → Bool) → Fin n ⊕ (Y ⊕ Z) → Option Bool}
  {A : CNF (Fin n ⊕ Y)} {B : CNF (Fin n ⊕ Z)}

/-- **Assembling the interpolant.** Fix how each side sees the lines (`ρA`, `ρB`), so that clauses
of `A` and of `B` satisfy the invariant with the constants `false` and `true` (`hA`, `hB`). If
constants, disjunctions and conjunctions cost at most `cost` gates, and a resolution on a shared
variable has a gate satisfying the invariant within `cost` gates, then a refutation with `s` lines
gives an interpolant computed with at most `cost * s` gates. -/
private theorem exists_circuit_of_good {σ : Signature} {I : Interpretation σ Bool} {cost : ℕ}
    (hρA : ∀ a y k, ρA a y (.inr (.inr k)) = none) (hρB : ∀ a z j, ρB a z (.inr (.inl j)) = none)
    (hA : ∀ d ∈ A, Good ρA ρB A B (d.relabel (Sum.map id Sum.inl)) fun _ => false)
    (hB : ∀ d ∈ B, Good ρA ρB A B (d.relabel (Sum.map id Sum.inr)) fun _ => true)
    (hconst : ∀ b, Synthesis I (inputs n) {fun _ => b} 1)
    (hor : ∀ {S} {f₁ f₂ : (Fin n → Bool) → Bool},
      Synthesis I S {f₁} 0 → Synthesis I S {f₂} 0 → Synthesis I S {fun a => f₁ a || f₂ a} 1)
    (hand : ∀ {S} {f₁ f₂ : (Fin n → Bool) → Bool},
      Synthesis I S {f₁} 0 → Synthesis I S {f₂} 0 → Synthesis I S {fun a => f₁ a && f₂ a} 1)
    (hshared : ∀ {S c₁ c₂ f₁ f₂} (i : Fin n),
      Good ρA ρB A B c₁ f₁ → Good ρA ρB A B c₂ f₂ →
      Synthesis I S {f₁} 0 → Synthesis I S {f₂} 0 → Synthesis I S {fun a => a i} 0 →
        ∃ f, Good ρA ρB A B (c₁.resolvent c₂ (.inl i)) f ∧ Synthesis I S {f} (cost + 1))
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))} (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls) :
    ∃ C : Circuit σ n 1, C.size ≤ (cost + 1) * ls.length ∧
      A.IsInterpolant B fun a => C.eval I a 0 := by
  let P (ls' : List _) := ∃ T, Synthesis I (inputs n) T ((cost + 1) * ls'.length) ∧
    ∀ c ∈ ls', ∃ f ∈ T, Good ρA ρB A B c f
  have hstep {ls' c T S f k} (hT : Synthesis I (inputs n) T ((cost + 1) * ls'.length))
      (hg : ∀ e ∈ ls', ∃ g ∈ T, Good ρA ρB A B e g) (hS : S ⊆ inputs n ∪ T) (hk : k ≤ cost + 1)
      (hf : Good ρA ρB A B c f) (hs : Synthesis I S {f} k) : P (c :: ls') :=
    ⟨T ∪ {f},
      by simpa only [List.length_cons, Nat.mul_succ] using hT.comp (hs.mono hS Set.Subset.rfl hk),
      List.forall_mem_cons.2 ⟨⟨f, Set.mem_union_right _ rfl, hf⟩,
        fun e he => (hg e he).imp fun _ ⟨h, hge⟩ => ⟨Set.mem_union_left _ h, hge⟩⟩⟩
  have hsyn : P ls := by
    clear hnil
    induction h with
    | nil => exact ⟨∅, Synthesis.of_subset (Set.empty_subset _), by simp⟩
    | @mem _ _ _ hc ih =>
      obtain ⟨T, hT, hg⟩ := ih
      rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exacts [hstep hT hg Set.subset_union_left (Nat.succ_pos _) (hA d hd) (hconst false),
        hstep hT hg Set.subset_union_left (Nat.succ_pos _) (hB d hd) (hconst true)]
    | @resolvent _ c₁ c₂ v _ h₁ h₂ _ _ ih =>
      obtain ⟨T, hT, hg⟩ := ih
      obtain ⟨f₁, hf₁, hg₁⟩ := hg c₁ h₁
      obtain ⟨f₂, hf₂, hg₂⟩ := hg c₂ h₂
      rcases v with i | j | k
      · obtain ⟨f, hf, hs⟩ := hshared (S := inputs n ∪ T) i hg₁ hg₂ (Synthesis.of_mem (Or.inr hf₁))
          (Synthesis.of_mem (Or.inr hf₂)) (Synthesis.of_mem (Or.inl ⟨i, rfl⟩))
        exact hstep hT hg Set.Subset.rfl le_rfl hf hs
      · exact hstep hT hg Set.Subset.rfl (Nat.succ_pos _) (good_or hρB j hg₁ hg₂)
          (hor (Synthesis.of_mem (Or.inr hf₁)) (Synthesis.of_mem (Or.inr hf₂)))
      · exact hstep hT hg Set.Subset.rfl (Nat.succ_pos _) (good_and hρA k hg₁ hg₂)
          (hand (Synthesis.of_mem (Or.inr hf₁)) (Synthesis.of_mem (Or.inr hf₂)))
  obtain ⟨T, hT, hg⟩ := hsyn
  obtain ⟨f, hf, hgf⟩ := hg [] hnil
  obtain ⟨C, hC, hsize⟩ :=
    (hT.mono Set.Subset.rfl (Set.singleton_subset_iff.2 hf) le_rfl).exists_circuit
  exact ⟨C, hsize, (funext fun a => by rw [hC a, single_apply] : f = fun a => C.eval I a 0) ▸
    isInterpolant_of_good hgf⟩

private theorem exists_circuit_of_refutable {σ : Signature} {I : Interpretation σ Bool} {k s : ℕ}
    (h : (A.appendShared B).RefutableInSize s)
    (hf : ∀ {ls}, (A.appendShared B).IsProof ls → [] ∈ ls →
      ∃ C : Circuit σ n 1, C.size ≤ k * ls.length ∧ A.IsInterpolant B fun a => C.eval I a 0) :
    ∃ C : Circuit σ n 1, C.size ≤ k * s ∧ A.IsInterpolant B fun a => C.eval I a 0 :=
  let ⟨_, hp, hnil, hlen⟩ := h
  let ⟨C, hs, hC⟩ := hf hp hnil
  ⟨C, hs.trans (Nat.mul_le_mul_left k hlen), hC⟩

/-! ### The general interpolant -/

/-- **Feasible interpolation for resolution** [Pudlák, Theorem 1][Pudlak1997],
[Krajíček, Theorem 6.1][Krajicek1997]. A resolution refutation of `A(x, y) ∧ B(x, z)` with `s`
lines gives an interpolant of `A` and `B` computed by a De Morgan circuit with at most `4 s`
gates. -/
theorem CNF.IsProof.exists_interpolant {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls) :
    ∃ C : Circuit Boolean.signature n 1, C.size ≤ 4 * ls.length ∧
      A.IsInterpolant B fun a => C.eval Boolean.interpretation a 0 :=
  exists_circuit_of_good (ρA := leftPart) (ρB := rightPart) (cost := 3) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ hd => isInterpolantAt_relabel_inl hd)
    (fun _ hd => isInterpolantAt_relabel_inr hd) Synthesis.const Synthesis.or Synthesis.and
    (fun i h₁ h₂ s₁ s₂ si => ⟨_, CNF.IsInterpolantAt.resolvent_inl i h₁ h₂,
      (si.not.and s₁).or (si.and s₂)⟩) h hnil

/-- **Feasible interpolation for resolution**, by refutation size: if `A(x, y) ∧ B(x, z)` has a
resolution refutation with at most `s` lines, then `A` and `B` have an interpolant computed by a
De Morgan circuit with at most `4 s` gates. -/
theorem CNF.RefutableInSize.exists_interpolant {s : ℕ} (h : (A.appendShared B).RefutableInSize s) :
    ∃ C : Circuit Boolean.signature n 1, C.size ≤ 4 * s ∧
      A.IsInterpolant B fun a => C.eval Boolean.interpretation a 0 :=
  exists_circuit_of_refutable h fun hp hnil => hp.exists_interpolant hnil

/-! ### The monotone interpolant -/

/-- **Monotone feasible interpolation for resolution**, when the shared variables occur only
positively in `A` [Pudlák, Theorem 2][Pudlak1997], [Krajíček, Theorem 6.1][Krajicek1997]. A
resolution refutation of `A(x, y) ∧ B(x, z)` with `s` lines gives an interpolant of `A` and `B`
computed by a monotone circuit with at most `2 s` gates. -/
theorem CNF.IsProof.exists_monotone_interpolant_of_positive
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))} (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hpos : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → b = true) :
    ∃ C : Circuit Monotone.signature n 1, C.size ≤ 2 * ls.length ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 :=
  exists_circuit_of_good (ρA := leftPos) (ρB := rightPart) (cost := 1) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ hd => isMonotoneInterpolantAt_relabel_inl (pos := true) (fun _ => hpos) hd)
    (fun _ hd => isMonotoneInterpolantAt_relabel_inr (pos := true) nofun hd)
    Synthesis.monotone_const Synthesis.monotone_or Synthesis.monotone_and
    (fun i h₁ h₂ s₁ s₂ si => ⟨_, CNF.IsMonotoneInterpolantAt.resolvent_inl_true i h₁ h₂,
      (si.monotone_or s₁).monotone_and s₂⟩) h hnil

/-- **Monotone feasible interpolation for resolution**, when the shared variables occur only
negatively in `B` [Pudlák, Theorem 2][Pudlak1997], [Krajíček, Theorem 6.1][Krajicek1997]. A
resolution refutation of `A(x, y) ∧ B(x, z)` with `s` lines gives an interpolant of `A` and `B`
computed by a monotone circuit with at most `2 s` gates. -/
theorem CNF.IsProof.exists_monotone_interpolant_of_negative
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))} (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hneg : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → b = false) :
    ∃ C : Circuit Monotone.signature n 1, C.size ≤ 2 * ls.length ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 :=
  exists_circuit_of_good (ρA := leftPart) (ρB := rightNeg) (cost := 1) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ hd => isMonotoneInterpolantAt_relabel_inl (pos := false) nofun hd)
    (fun _ hd => isMonotoneInterpolantAt_relabel_inr (pos := false) (fun _ => hneg) hd)
    Synthesis.monotone_const Synthesis.monotone_or Synthesis.monotone_and
    (fun i h₁ h₂ s₁ s₂ si => ⟨_, CNF.IsMonotoneInterpolantAt.resolvent_inl_false i h₁ h₂,
      (si.monotone_and s₂).monotone_or s₁⟩) h hnil

/-- **Monotone feasible interpolation for resolution**, by refutation size, when the shared
variables occur only positively in `A`. -/
theorem CNF.RefutableInSize.exists_monotone_interpolant_of_positive {s : ℕ}
    (h : (A.appendShared B).RefutableInSize s) (hpos : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → b = true) :
    ∃ C : Circuit Monotone.signature n 1, C.size ≤ 2 * s ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 :=
  exists_circuit_of_refutable h fun hp hnil => hp.exists_monotone_interpolant_of_positive hnil hpos

/-- **Monotone feasible interpolation for resolution**, by refutation size, when the shared
variables occur only negatively in `B`. -/
theorem CNF.RefutableInSize.exists_monotone_interpolant_of_negative {s : ℕ}
    (h : (A.appendShared B).RefutableInSize s)
    (hneg : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → b = false) :
    ∃ C : Circuit Monotone.signature n 1, C.size ≤ 2 * s ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 :=
  exists_circuit_of_refutable h fun hp hnil => hp.exists_monotone_interpolant_of_negative hnil hneg

end Interpolant

end Cslib.Logic.PL
