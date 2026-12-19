/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Recursion over stored frames and the input, within the space of the deepest chain

A recursive procedure is given by its *body*, a function of a frame, of the value that a call has
just returned to the frame, if any, and of the read-only input. The body answers with a call, the
frame to resume when the call returns together with the frame of the callee, or with the value
that the frame returns:

`body : (φ × Option β) × α → (φ × φ) ⊕ β`.

`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWith` runs such a body on a stack of frames. The
space is
that of the frames saved along one chain of calls, of the body and of a position counter, with a
constant that does not depend on the depth of the recursion. It is the case of
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns` without a shared state, in which the
body cannot inspect the waiting frames. Composition by recomputation multiplies the bound by
a constant for every level.

The caller gives the value `val` of each reachable frame and a rank that decreases both on
a call and on resumption. The space potential `need` must cover the body budget at every
reachable frame. A call requires the saved encoding, one separator and the child's need.
The resumption must fit within the caller's original potential.

For example, let `F` bound the body budget and each saved encoding's length plus one. If
depth decreases on calls and never increases on resumption, `(depth + 1) * F` covers these
costs. A sum over shrinking frames can give a smaller bound.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWith`: the value of a recursion whose body is
  any
  function of a frame, a returned value and the input, within the space of the deepest chain of
  saved frames.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

variable {α φ β γ : Type} {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encC : γ ↪ List Bool}

/-- **Recursion over stored frames and the input.** The body takes a frame, the value that a call
has just returned to it, if any, and the input. It answers `.inl (saved, child)` to call the frame
`child` and resume the frame `saved` with the value of the call, or `.inr v` to return `v`. Let
the body be computable within a budget `T`, and on every input let

* `Reach` hold of the frames that occur, starting from `(init a, none)`;
* `val` be the value that a reachable frame returns: the value of its resumption after a call,
  and the value that the body returns;
* `rank` decrease from a calling frame to its callee and to its resumption;
* `need` be at least the budget of the body on a reachable frame, and for a calling frame at
  least its saved frame, one more unit and the need of the callee, and at least the need of its
  resumption.

Then the value of the frame `init a` is computable within space `O(S + B + log n)` on inputs of
length `n`, where `B a` bounds the need of the first frame. The constant does not depend on the
depth of the recursion. -/
theorem recWith {body : (φ × Option β) × α → (φ × φ) ⊕ β} {init : α → φ} {S B : α → ℕ}
    {T : (φ × Option β) × α → ℕ} (val : α → φ × Option β → β)
    (rank need : α → φ × Option β → ℕ) (Reach : α → φ × Option β → Prop)
    (hinit : ComputableInSpaceWithOutput init encA encF S)
    (hbody : ComputableInSpaceWithOutput body (encProd (encProd encF (encSilentOption encB)) encA)
      (encSum (encProd encF encF) encB) T)
    (hstart : ∀ a, Reach a (init a, none))
    (hcall : ∀ a c saved child, Reach a c → body (c, a) = .inl (saved, child) →
      Reach a (child, none) ∧ Reach a (saved, some (val a (child, none))) ∧
      rank a (child, none) < rank a c ∧ rank a (saved, some (val a (child, none))) < rank a c ∧
      val a c = val a (saved, some (val a (child, none))))
    (hspace : ∀ a c saved child, Reach a c → body (c, a) = .inl (saved, child) →
      (encF saved).length + 1 + need a (child, none) ≤ need a c ∧
      need a (saved, some (val a (child, none))) ≤ need a c)
    (hret : ∀ a c v, Reach a c → body (c, a) = .inr v → val a c = v)
    (hneed : ∀ a c, Reach a c → T (c, a) ≤ need a c)
    (hB : ∀ a, need a (init a, none) ≤ B a) :
    ComputableInSpaceWithOutput (fun a => val a (init a, none)) encA encB
      fun a => S a + B a + Nat.log2 (encA a).length := by
  have hruns (a : α) (N : ℕ) : ∀ c l, rank a c = N → Reach a c →
      Runs (σ := Unit) (fun p => (body (p.1.1.1, p.2), ())) (fun p => T (p.1.1.1, p.2)) encF a l
        (c, ()) (need a c) (val a c, ()) := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rintro c l rfl hR
      have hT := (hneed a _ hR).trans (Nat.le_add_right _ (CallStack.cost encF l))
      rcases hb : body (c, a) with ⟨saved, child⟩ | v
      · obtain ⟨h₁, h₂, hr₁, hr₂, hval⟩ := hcall a _ _ _ hR hb
        obtain ⟨hn₁, hn₂⟩ := hspace a _ _ _ hR hb
        rw [hval]
        exact .call (congrArg (·, ()) hb) hT (ih _ hr₁ _ _ rfl h₁) (ih _ hr₂ _ _ rfl h₂) hn₁ hn₂
      · rw [hret a _ _ hR hb]
        exact .ret (congrArg (·, ()) hb) hT
  exact (recWithRuns_proj (encS := encUnit) (proj := fun q => q.1.1) (by fun_prop)
    (budget_prod hinit (budget_const ())) (budget_prod hbody (budget_const ()))
    fun a => (hruns a _ _ [] rfl (hstart a)).mono (hB a)).fst'

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
