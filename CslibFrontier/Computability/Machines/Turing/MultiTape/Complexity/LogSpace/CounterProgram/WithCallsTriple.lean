/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCalls

/-!
# Triples for counter programs with calls

Rules to prove that a statement of a counter program with calls runs
(`Turing.CounterProgram.WithCalls.Runs`) without building the run by hand. A triple
`P.Triple w W G n pre s post` says that from all registers satisfying `pre`, the statement `s`
runs within the widths `W`, `G` and the budget `n` to registers satisfying `post`: total
correctness, since a run ends. There is one rule for each statement, a rule of consequence and
one of a larger budget. A loop is proved with an invariant and a variant that its body decreases.

Procedures are proved against specifications (`Turing.CounterProgram.WithCalls.Spec`): for each
procedure a precondition on the global registers and the arguments, a postcondition on the global
registers and the value at its end, and the budget it needs. A call is proved by the call rule
`Turing.CounterProgram.WithCalls.Spec.call` from the specification of the callee, at a smaller
value of a well-founded measure. The one induction theorem
`Turing.CounterProgram.WithCalls.Spec.holdsAt` then gives every specification; it is the only
place where the termination of calls is argued.

## Main definitions

* `Turing.CounterProgram.WithCalls.Triple`: a statement takes registers satisfying a precondition
  to registers satisfying a postcondition.
* `Turing.CounterProgram.WithCalls.Spec`: specifications of the procedures of a program.
* `Turing.CounterProgram.WithCalls.Spec.HoldsAt`: a procedure meets its specification on given
  global registers and arguments.
* `Turing.CounterProgram.WithCalls.Spec.Call`: a call meets the specification of a procedure,
  within a budget.

## Main results

* `Turing.CounterProgram.WithCalls.Triple.loop`: the loop rule, with an invariant and a variant.
* `Turing.CounterProgram.WithCalls.Spec.call`: the call rule, from the specification of the callee.
* `Turing.CounterProgram.WithCalls.Spec.holdsAt`: procedures meet their specifications if their
  bodies do, assuming the specifications at smaller values of a well-founded measure.
* `Turing.CounterProgram.WithCalls.Spec.HoldsAt.returns`: the value of a procedure that meets its
  specification.
-/

public section

namespace Turing.CounterProgram.WithCalls

/-- `P.Triple w W G n pre s post`: on the input word `w`, from all registers (global, local)
satisfying `pre`, the statement `s` runs within the widths `W` (local) and `G` (global) and the
budget `n` to registers satisfying `post`. -/
@[expose] def Triple (P : WithCalls) (w : List Bool) (W G n : ℕ)
    (pre : List ℕ × List ℕ → Prop) (s : Stmt) (post : List ℕ × List ℕ → Prop) : Prop :=
  ∀ x, pre x → ∃ x', P.Runs w W G s x n x' ∧ post x'

namespace Triple

variable {P : WithCalls} {w : List Bool} {W G n : ℕ} {pre post : List ℕ × List ℕ → Prop}
  {s t : Stmt}

/-- **Consequence**: a stronger precondition and a weaker postcondition. -/
theorem conseq {pre' post' : List ℕ × List ℕ → Prop} (h : P.Triple w W G n pre s post)
    (hpre : ∀ x, pre' x → pre x) (hpost : ∀ x, post x → post' x) :
    P.Triple w W G n pre' s post' := fun x hx =>
  let ⟨x', hr, hq⟩ := h x (hpre x hx)
  ⟨x', hr, hpost x' hq⟩

/-- A larger budget. -/
theorem mono {n' : ℕ} (h : P.Triple w W G n pre s post) (hn : n ≤ n') :
    P.Triple w W G n' pre s post := fun x hx =>
  let ⟨x', hr, hq⟩ := h x hx
  ⟨x', hr.mono hn, hq⟩

/-- **Postconditions combine**, since runs are deterministic: if the statement runs from every
start with `pre` to registers with `Q i` for each `i`, it runs to registers with all of them. -/
theorem forall_post {ι : Sort*} (i₀ : ι) {Q : ι → List ℕ × List ℕ → Prop}
    (h : ∀ i, P.Triple w W G n pre s (Q i)) : P.Triple w W G n pre s fun y => ∀ i, Q i y := by
  intro x hx
  obtain ⟨y, hy, -⟩ := h i₀ x hx
  refine ⟨y, hy, fun i => ?_⟩
  obtain ⟨y', hy', hq⟩ := h i x hx
  rwa [hy.det hy']

/-- `skip`: the registers fit and meet the postcondition. -/
theorem skip (h : ∀ x, pre x → Fits W G x ∧ post x) : P.Triple w W G n pre .skip post :=
  fun x hx => ⟨x, .skip (h x hx).1, (h x hx).2⟩

/-- Assignment: the registers fit before and after the write, which meets the postcondition. -/
theorem assign {i : ℕ} {e : Expr}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ Fits W G (g, write r i (e.eval r)) ∧
      post (g, write r i (e.eval r))) :
    P.Triple w W G n pre (.assign i e) post := fun ⟨g, r⟩ hx =>
  let ⟨h₁, h₂, h₃⟩ := h g r hx
  ⟨_, .assign h₁ h₂, h₃⟩

/-- Input read: the registers fit before and after the code of the bit is written, which meets the
postcondition. -/
theorem read {i : ℕ} {e : Expr}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ Fits W G (g, write r i (readCode w[e.eval r]?)) ∧
      post (g, write r i (readCode w[e.eval r]?))) :
    P.Triple w W G n pre (.read i e) post := fun ⟨g, r⟩ hx =>
  let ⟨h₁, h₂, h₃⟩ := h g r hx
  ⟨_, .read h₁ h₂, h₃⟩

/-- Load: the registers fit before and after the global register is copied, which meets the
postcondition. -/
theorem load {i j : ℕ}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ Fits W G (g, write r i (g.getD j 0)) ∧
      post (g, write r i (g.getD j 0))) :
    P.Triple w W G n pre (.load i j) post := fun ⟨g, r⟩ hx =>
  let ⟨h₁, h₂, h₃⟩ := h g r hx
  ⟨_, .load h₁ h₂, h₃⟩

/-- Store: the registers fit before and after the global register is written, which meets the
postcondition. -/
theorem store {j : ℕ} {e : Expr}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ Fits W G (write g j (e.eval r), r) ∧
      post (write g j (e.eval r), r)) :
    P.Triple w W G n pre (.store j e) post := fun ⟨g, r⟩ hx =>
  let ⟨h₁, h₂, h₃⟩ := h g r hx
  ⟨_, .store h₁ h₂, h₃⟩

/-- Primitive: the registers fit before and after its value is written, which meets the
postcondition. -/
theorem prim {i k : ℕ} {args : List Expr}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧
      Fits W G (g, write r i ((P.prim k).f (args.map (·.eval r), w))) ∧
      post (g, write r i ((P.prim k).f (args.map (·.eval r), w)))) :
    P.Triple w W G n pre (.prim i k args) post := fun ⟨g, r⟩ hx =>
  let ⟨h₁, h₂, h₃⟩ := h g r hx
  ⟨_, .prim h₁ h₂, h₃⟩

/-- Sequence, through an intermediate condition `mid`. -/
theorem seq {mid : List ℕ × List ℕ → Prop} (h₁ : P.Triple w W G n pre s mid)
    (h₂ : P.Triple w W G n mid t post) : P.Triple w W G n pre (.seq s t) post := fun x hx =>
  let ⟨x₁, hr₁, hq₁⟩ := h₁ x hx
  let ⟨x₂, hr₂, hq₂⟩ := h₂ x₁ hq₁
  ⟨x₂, .seq hr₁ hr₂, hq₂⟩

/-- Branch: each branch meets the postcondition under its test. -/
theorem ite {a b : Expr}
    (h₁ : P.Triple w W G n (fun x => pre x ∧ a.eval x.2 < b.eval x.2) s post)
    (h₂ : P.Triple w W G n (fun x => pre x ∧ b.eval x.2 ≤ a.eval x.2) t post) :
    P.Triple w W G n pre (.ite a b s t) post := fun x hx => by
  by_cases hc : a.eval x.2 < b.eval x.2
  · obtain ⟨x', hr, hq⟩ := h₁ x ⟨hx, hc⟩
    exact ⟨x', .ite_lt hc hr, hq⟩
  · obtain ⟨x', hr, hq⟩ := h₂ x ⟨hx, Nat.not_lt.mp hc⟩
    exact ⟨x', .ite_ge (Nat.not_lt.mp hc) hr, hq⟩

/-- **The loop rule.** If the body keeps the invariant `I` and decreases the variant `V` while the
test holds, the loop ends with the invariant and the test failed. -/
theorem loop {a b : Expr} {I : List ℕ × List ℕ → Prop} (V : List ℕ × List ℕ → ℕ)
    (hfit : ∀ x, I x → b.eval x.2 ≤ a.eval x.2 → Fits W G x)
    (hbody : ∀ k, P.Triple w W G n (fun x => I x ∧ a.eval x.2 < b.eval x.2 ∧ V x = k) s
      fun x => I x ∧ V x < k) :
    P.Triple w W G n I (.loop a b s) fun x => I x ∧ b.eval x.2 ≤ a.eval x.2 := by
  intro x hx
  induction hk : V x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hc : a.eval x.2 < b.eval x.2
    · obtain ⟨x₁, hr₁, hI₁, hV₁⟩ := hbody k x ⟨hx, hc, hk⟩
      obtain ⟨x₂, hr₂, hq⟩ := ih (V x₁) hV₁ x₁ hI₁ rfl
      exact ⟨x₂, .loop_lt hc hr₁ hr₂, hq⟩
    · have hc' := Nat.not_lt.mp hc
      exact ⟨x, .loop_ge (hfit x hx hc') hc', hx, hc'⟩

end Triple

/-- Specifications of the procedures of a program. Procedure `p`, started with the global
registers `g` and the arguments `args` such that `pre p g args`, runs within the budget
`need p g args` and ends with global registers `g'` and value `v` such that
`post p g args g' v`. -/
structure Spec where
  /-- The precondition, on the procedure, the global registers and the arguments. -/
  pre : ℕ → List ℕ → List ℕ → Prop
  /-- The postcondition, on the procedure, the global registers and the arguments at the start and
  the global registers and the value at the end. -/
  post : ℕ → List ℕ → List ℕ → List ℕ → ℕ → Prop
  /-- The budget that the procedure needs. -/
  need : ℕ → List ℕ → List ℕ → ℕ

namespace Spec

variable (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ)

/-- Procedure `p` meets its specification when started with the global registers `g` and the
arguments `args`. -/
@[expose] def HoldsAt (p : ℕ) (g args : List ℕ) : Prop :=
  S.pre p g args → P.Triple w W G (S.need p g args) (· = (g, args)) (P.body p)
    fun y => S.post p g args y.1 (y.2.getD 0 0)

/-- A call of procedure `p` on the arguments `args` meets the specification `S` within the
budget `n`, and its postcondition gives `Q`. -/
@[expose] def Call (p : ℕ) (g args : List ℕ) (n : ℕ) (Q : List ℕ → ℕ → Prop) : Prop :=
  S.HoldsAt P w W G p g args ∧ S.pre p g args ∧ S.need p g args ≤ n ∧
    ∀ g' v, S.post p g args g' v → Q g' v

/-- All procedures meet their specifications at the values of the measure `μ` below `m`. -/
@[expose] def Below {β : Type*} (rel : β → β → Prop) (μ : ℕ → List ℕ → List ℕ → β) (m : β) :
    Prop :=
  ∀ q g args, rel (μ q g args) m → S.HoldsAt P w W G q g args

variable {S P w W G}

/-- **The call rule.** A call of procedure `p` that meets its specification at the values of the
measure below `m` runs if the arguments are at a smaller value of the measure and satisfy the
precondition of `p`, the budget covers the registers of the caller and the budget of `p`, and
the postcondition of `p` gives that of the call. -/
theorem call {β : Type*} {rel : β → β → Prop} {μ : ℕ → List ℕ → List ℕ → β} {m : β}
    (hS : S.Below P w W G rel μ m) {n i p : ℕ} {args : List Expr}
    {pre post : List ℕ × List ℕ → Prop}
    (h : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ rel (μ p g (args.map (·.eval r))) m ∧
      S.pre p g (args.map (·.eval r)) ∧ width r + 1 + S.need p g (args.map (·.eval r)) ≤ n ∧
      ∀ g' v, S.post p g (args.map (·.eval r)) g' v →
        Fits W G (g', write r i v) ∧ post (g', write r i v)) :
    P.Triple w W G n pre (.call i p args) post := fun ⟨g, r⟩ hx => by
  obtain ⟨hfit, hrel, hpre, hn, hpost⟩ := h g r hx
  obtain ⟨⟨g', r'⟩, hr, hq⟩ := hS p g _ hrel hpre _ rfl
  exact ⟨_, .call hfit hr (hpost g' _ hq).1 hn, (hpost g' _ hq).2⟩

/-- **Procedures meet their specifications** if the body of each procedure meets its
specification, assuming that all procedures meet theirs at smaller values of a well-founded
measure `μ`. -/
theorem holdsAt {β : Type*} {rel : β → β → Prop} (hwf : WellFounded rel)
    (μ : ℕ → List ℕ → List ℕ → β)
    (h : ∀ p g args, S.pre p g args → S.Below P w W G rel μ (μ p g args) →
      P.Triple w W G (S.need p g args) (· = (g, args)) (P.body p)
        fun y => S.post p g args y.1 (y.2.getD 0 0))
    (p : ℕ) (g args : List ℕ) : S.HoldsAt P w W G p g args := by
  suffices ∀ m, ∀ p g args, μ p g args = m → S.HoldsAt P w W G p g args from this _ p g args rfl
  intro m
  induction m using hwf.induction with
  | _ m ih =>
    rintro p g args rfl hpre
    exact h p g args hpre fun q g' args' hq => ih _ hq q g' args' rfl

/-- The value of a procedure that meets its specification. -/
theorem HoldsAt.returns {p : ℕ} {g args : List ℕ} (h : S.HoldsAt P w W G p g args)
    (hpre : S.pre p g args) :
    ∃ v, P.Returns w W G p g args (S.need p g args) v ∧ ∃ g', S.post p g args g' v :=
  let ⟨x, hr, hq⟩ := h hpre _ rfl
  ⟨_, ⟨x, hr, rfl⟩, x.1, hq⟩

/-- A call of a procedure that meets its specification, within its budget and with its
postcondition. -/
theorem HoldsAt.call {p : ℕ} {g args : List ℕ} (h : S.HoldsAt P w W G p g args)
    (hpre : S.pre p g args) : S.Call P w W G p g args (S.need p g args) (S.post p g args) :=
  ⟨h, hpre, le_rfl, fun _ _ hq => hq⟩

/-- A call with a postcondition gives every weaker postcondition. -/
theorem Call.imp {p : ℕ} {g args : List ℕ} {n : ℕ} {Q Q' : List ℕ → ℕ → Prop}
    (h : S.Call P w W G p g args n Q) (hQ : ∀ g' v, Q g' v → Q' g' v) :
    S.Call P w W G p g args n Q' :=
  ⟨h.1, h.2.1, h.2.2.1, fun g' v hq => hQ g' v (h.2.2.2 g' v hq)⟩

/-- The specification that takes the specification of each procedure from the family `sel`, so
that the procedures of one program can be specified separately. -/
def pick (sel : ℕ → Spec) : Spec where
  pre p := (sel p).pre p
  post p := (sel p).post p
  need p := (sel p).need p

/-- A call under `Turing.CounterProgram.WithCalls.Spec.pick` is a call under the specification of
the callee. -/
theorem pick_call {sel : ℕ → Spec} {p : ℕ} {g args : List ℕ} {n : ℕ} {Q : List ℕ → ℕ → Prop} :
    (pick sel).Call P w W G p g args n Q ↔ (sel p).Call P w W G p g args n Q :=
  Iff.rfl

end Spec

end Turing.CounterProgram.WithCalls
