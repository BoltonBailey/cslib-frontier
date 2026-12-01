/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Recursion with readable waiting frames

A recursion over a shared state, such as borrowed memory or a cursor, in which the body also reads
the frames that wait for a value. A callee can so recompute the parameters of its call, or of a call
further up, from the frames of its ancestors. They need not be passed or stored.

The correctness of a run is a derivation and not a potential with a value and a rank for every
intermediate frame: `Turing.MultiTapeTM.Runs` says that control returns a value and a state, and
that it needs at most a given space. A body whose budget is a multiple of the cost of the waiting
frames, such as one that reads all of them, is covered by a slack in that space that is the same
for all calls, and so is charged once.

## Main definitions

* `Turing.MultiTapeTM.Runs`: the runs of a body.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.recWithRuns`: the value and the final state of a recursion
  with readable waiting frames, within the space of its runs.
* `Turing.MultiTapeTM.ComputableInSpace.recWithRuns_proj`: the same for a body that reads only a
  part of the registers, with the budget on that part.
-/

public section

namespace Turing.MultiTapeTM

/-! ### The cost of the waiting frames -/

namespace CallStack

variable {φ : Type} (encF : φ ↪ List Bool)

/-- The cost of the waiting frames: their encodings, and one unit each. -/
@[expose] def cost (l : List φ) : ℕ := (l.map fun g => (encF g).length + 1).sum

@[simp] theorem cost_nil : cost encF [] = 0 := rfl

@[simp] theorem cost_cons (g : φ) (l : List φ) :
    cost encF (g :: l) = (encF g).length + 1 + cost encF l := by
  simp [cost]

/-- The encoded list of waiting frames is within twice their cost. -/
theorem length_encList_le (l : List φ) : (encList encF l).length ≤ 2 * cost encF l := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [cost_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

end CallStack

open ComputableInSpace CallStack

variable {α φ β σ : Type}

section Runs

variable (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)
  (T : (((φ × Option β) × List φ) × σ) × α → ℕ) (encF : φ ↪ List Bool) (a : α)

/-- `Runs body T encF a l c n r`: above the waiting frames `l`, control with the frame, the
returned value and the state `c` returns the value and the state `r`. The budget of every step,
and the cost of the frames that wait at that step, are at most `n` plus the cost of `l`. -/
inductive Runs : List φ → (φ × Option β) × σ → ℕ → β × σ → Prop
  /-- The body returns a value. -/
  | ret {l : List φ} {c : φ × Option β} {s s' : σ} {v : β} {n : ℕ} :
    body (((c, l), s), a) = (.inr v, s') → T (((c, l), s), a) ≤ n + cost encF l →
    Runs l (c, s) n (v, s')
  /-- The body calls `child`, and `saved` resumes with its value. -/
  | call {l : List φ} {c : φ × Option β} {s s' : σ} {saved child : φ} {n n₁ n₂ : ℕ}
      {r₁ r₂ : β × σ} :
    body (((c, l), s), a) = (.inl (saved, child), s') → T (((c, l), s), a) ≤ n + cost encF l →
    Runs (saved :: l) ((child, none), s') n₁ r₁ → Runs l ((saved, some r₁.1), r₁.2) n₂ r₂ →
    (encF saved).length + 1 + n₁ ≤ n → n₂ ≤ n → Runs l (c, s) n r₂

variable {body T encF a}

namespace Runs

/-- A run fits in any larger space. -/
theorem mono {l : List φ} {c : (φ × Option β) × σ} {n n' : ℕ} {r : β × σ}
    (h : Runs body T encF a l c n r) (hn : n ≤ n') : Runs body T encF a l c n' r := by
  cases h with
  | ret hb hT => exact .ret hb (by omega)
  | call hb hT h₁ h₂ hn₁ hn₂ => exact .call hb (by omega) h₁ h₂ (by omega) (by omega)

/-- A run determines its result. -/
theorem unique {l : List φ} {c : (φ × Option β) × σ} {n n' : ℕ} {r r' : β × σ}
    (h : Runs body T encF a l c n r) (h' : Runs body T encF a l c n' r') : r = r' := by
  induction h generalizing n' r' with
  | ret hb =>
    cases h' with
    | ret hb' => rw [hb] at hb'; simp only [Prod.mk.injEq, Sum.inr.injEq] at hb' ⊢; exact hb'
    | call hb' => simp [hb] at hb'
  | call hb _ _ _ _ _ ih₁ ih₂ =>
    cases h' with
    | ret hb' => simp [hb] at hb'
    | call hb' _ h₁' h₂' =>
      rw [hb] at hb'
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hb'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb'
      obtain rfl := ih₁ h₁'
      exact ih₂ h₂'

end Runs

end Runs

namespace FrameRecursion

/-- The registers of the loop: the frame in control with the returned value, the waiting frames
and the shared state, as the body reads them, and whether the recursion has returned. -/
private structure Registers (φ β σ : Type) where
  /-- What the body reads. -/
  control : ((φ × Option β) × List φ) × σ
  /-- Whether the recursion has returned its value. -/
  done : Bool

/-- Registers as their fields. -/
private enc_structure encRegisters (φ : Type) (β : Type) (σ : Type) (encF : φ ↪ List Bool)
    (encB : β ↪ List Bool) (encS : σ ↪ List Bool) : Registers φ β σ logspace where
  control : (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS),
  done : encBool

/-- The registers after `r` is returned to the innermost waiting frame, if any. The frame `d` fills
the registers once no frame is left. -/
private def deliver (d : φ) (l : List φ) (r : β × σ) : Registers φ β σ :=
  ⟨(((l.headD d, some r.1), l.tail), r.2), l.isEmpty⟩

/-- The registers after the body has answered, above the waiting frames `l`. -/
private def advance (d : φ) (l : List φ) (q : ((φ × φ) ⊕ β) × σ) : Registers φ β σ :=
  q.1.elim (fun c => ⟨(((c.2, none), c.1 :: l), q.2), false⟩) fun v => deliver d l (v, q.2)

/-- A round of the loop, for a body that reads the part `proj` of the control. -/
private def step {χ : Type} (d : φ) (proj : ((φ × Option β) × List φ) × σ → χ)
    (body : χ × α → ((φ × φ) ⊕ β) × σ) (p : Registers φ β σ × α) : Option (Registers φ β σ) :=
  if p.1.done then none else some (advance d p.1.control.1.2 (body (proj p.1.control, p.2)))

section Space

variable {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool}

private theorem advance_inSpace (d : φ) :
    ComputableInSpace (fun p : (((φ × φ) ⊕ β) × σ) × List φ => advance d p.2 p.1)
      (encPair (encPair (encSum (encPair encF encF) encB) encS) (encList encF))
      (encRegisters φ β σ encF encB encS)
      fun p =>
        (encPair (encPair (encSum (encPair encF encF) encB) encS) (encList encF) p).length := by
  have hcall : ComputableInSpace
      (fun p : (φ × φ) × σ × List φ =>
        (⟨(((p.1.2, none), p.1.1 :: p.2.2), p.2.1), false⟩ : Registers φ β σ))
      (encPair (encPair encF encF) (encPair encS (encList encF)))
      (encRegisters φ β σ encF encB encS)
      fun p => (encPair (encPair encF encF) (encPair encS (encList encF)) p).length := by
    have hc := fst (encPair encF encF) (encPair encS (encList encF))
    have hs := snd (encPair encF encF) (encPair encS (encList encF))
    exact encRegisters_mk_budget φ β σ encF encB encS
      (budget_prod (budget_prod (budget_prod hc.snd' (budget_const none))
        (budget_cons hc.fst' hs.snd')) hs.fst') (budget_const false)
  have hret : ComputableInSpace (fun p : β × σ × List φ => deliver d p.2.2 (p.1, p.2.1))
      (encPair encB (encPair encS (encList encF))) (encRegisters φ β σ encF encB encS)
      fun p => (encPair encB (encPair encS (encList encF)) p).length := by
    have hv := fst encB (encPair encS (encList encF))
    have hs := snd encB (encPair encS (encList encF))
    exact encRegisters_mk_budget φ β σ encF encB encS
      (budget_prod (budget_prod (budget_prod (budget_headD d hs.snd') (budget_optionSome hv))
        (budget_tail hs.snd')) hs.fst') (budget_isEmpty hs.snd')
  have hp := fst (encPair (encSum (encPair encF encF) encB) encS) (encList encF)
  have hl := snd (encPair (encSum (encPair encF encF) encB) encS) (encList encF)
  refine (budget_comp_linear (sumElimFst hcall hret)
    (budget_prod hp.fst' (budget_prod hp.snd' hl))).of_enc_eq fun p => ?_
  rcases p with ⟨⟨c | v, s⟩, l⟩ <;> rfl

private theorem step_inSpace {χ : Type} {encX : χ ↪ List Bool} (d : φ)
    {proj : ((φ × Option β) × List φ) × σ → χ} {body : χ × α → ((φ × φ) ⊕ β) × σ}
    {T : χ × α → ℕ}
    (hproj : ComputableInLogSpace proj
      (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encX)
    (hbody : ComputableInSpace body (encPair encX encA)
      (encPair (encSum (encPair encF encF) encB) encS) T) :
    ComputableInSpace (step d proj body) (encPair (encRegisters φ β σ encF encB encS) encA)
      (encOption (encRegisters φ β σ encF encB encS)) fun p =>
        (encRegisters φ β σ encF encB encS p.1).length + Nat.log2 (encA p.2).length +
          if p.1.done then 0 else T (proj p.1.control, p.2) +
            (encRegisters φ β σ encF encB encS p.1).length + Nat.log2 (encA p.2).length := by
  have hreg : ComputableInSpace (fun p : Registers φ β σ × α => p.1)
      (encPair (encRegisters φ β σ encF encB encS) encA) (encRegisters φ β σ encF encB encS)
      fun p => (encRegisters φ β σ encF encB encS p.1).length + Nat.log2 (encA p.2).length :=
    (ComputableInLogSpace.fst _ encA).inSpace_context (.of_le fun _ => Nat.le_add_right _ _)
  have hcontrol : ComputableInLogSpace (fun p : Registers φ β σ × α => p.1.control)
      (encPair (encRegisters φ β σ encF encB encS) encA)
      (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) := by
    fun_prop
  have hbody' : ComputableInSpace
      (fun p : Registers φ β σ × α => body (proj p.1.control, p.2))
      (encPair (encRegisters φ β σ encF encB encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS)
      fun p => T (proj p.1.control, p.2) + (encRegisters φ β σ encF encB encS p.1).length +
        Nat.log2 (encA p.2).length :=
    (hbody.comp_logSpace (f := fun p : Registers φ β σ × α => (proj p.1.control, p.2))
      (.pair (hproj.comp' hcontrol) (.snd _ encA))).weaken ⟨3, fun p => by
      have := log2_length_encPair_le (encRegisters φ β σ encF encB encS) encA p
      dsimp only
      omega⟩
  have hl := (encRegisters_control_budget φ β σ encF encB encS hreg).fst'.snd'
  have hadv := budget_optionSome (budget_comp_linear (advance_inSpace d)
    (budget_prod hbody' (hl.mono_le fun p => by omega)))
  exact ((encRegisters_done_budget φ β σ encF encB encS hreg).ite (constZero none) hadv).of_enc_eq
    fun _ => rfl

end Space

section Invariant

variable {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {T : (((φ × Option β) × List φ) × σ) × α → ℕ} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool} {a : α} {d : φ}

variable (encF encB encS) in
/-- The frame in control, the returned value and the state have length at most `M`. -/
private def Short (M : ℕ) (c : (φ × Option β) × σ) : Prop :=
  (encF c.1.1).length ≤ M ∧ (encOption encB c.1.2).length ≤ M + 1 ∧ (encS c.2).length ≤ M

variable (body T encF encB encS a d) in
/-- The loop ends in `m` rounds at `z`, with budgets and waiting frames within `K` and the rest of
the registers within `M`. -/
private inductive Ends (K M : ℕ) (z : Registers φ β σ) : ℕ → Registers φ β σ → Prop
  | stop : z.done = true → Ends K M z 0 z
  | step {m : ℕ} {c : ((φ × Option β) × List φ) × σ} : T (c, a) ≤ K →
    Short encF encB encS M (c.1.1, c.2) → cost encF c.1.2 ≤ K →
    Ends K M z m (advance d c.1.2 (body (c, a))) → Ends K M z (m + 1) ⟨c, false⟩

/-- The loop runs a frame and goes on with its result, which is short. -/
private theorem ends_of_runs {K M k : ℕ} {z : Registers φ β σ}
    (hk : ∀ p, (encPair (encSum (encPair encF encF) encB) encS (body p)).length ≤ k * (T p + 1))
    (hM : k * (K + 1) ≤ M) {l : List φ} {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ}
    (h : Runs body T encF a l c n r) (hK : cost encF l + n ≤ K) (hc : Short encF encB encS M c) :
    ((encB r.1).length ≤ M ∧ (encS r.2).length ≤ M) ∧
      ∀ m, Ends body T encF encB encS a d K M z m (deliver d l r) →
        ∃ m', Ends body T encF encB encS a d K M z m' ⟨((c.1, l), c.2), false⟩ := by
  have hout {p} (hp : T p ≤ K) :
      (encPair (encSum (encPair encF encF) encB) encS (body p)).length ≤ M :=
    (hk p).trans ((Nat.mul_le_mul_left k (by omega)).trans hM)
  induction h with
  | @ret l c s s' v n hb hT =>
    have hl := hout (hT.trans (by omega))
    rw [hb, length_encPair, encSum_inr, List.length_cons] at hl
    refine ⟨by dsimp only at hl ⊢; omega, fun m hr => ⟨m + 1, .step (hT.trans (by omega)) hc
      (by dsimp only; omega) ?_⟩⟩
    dsimp only
    rwa [hb]
  | @call l c s s' saved child n n₁ n₂ r₁ r₂ hb hT _ _ hn₁ hn₂ ih₁ ih₂ =>
    have hl := hout (hT.trans (by omega))
    rw [hb, length_encPair, encSum_inl, List.length_cons, length_encPair] at hl
    dsimp only at hl
    obtain ⟨hr₁, h₁⟩ := ih₁ (by rw [cost_cons]; omega)
      ⟨by dsimp only; omega, by simp, by dsimp only; omega⟩
    obtain ⟨hr₂, h₂⟩ := ih₂ (by omega)
      ⟨by dsimp only; omega, by simpa using hr₁.1, hr₁.2⟩
    refine ⟨hr₂, fun m hr => ?_⟩
    obtain ⟨m₂, h₂⟩ := h₂ m hr
    obtain ⟨m₁, h₁⟩ := h₁ m₂ h₂
    refine ⟨m₁ + 1, .step (hT.trans (by omega)) hc (by dsimp only; omega) ?_⟩
    dsimp only
    rwa [hb]

end Invariant

end FrameRecursion

namespace ComputableInSpace

open FrameRecursion

variable {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool}

/-- **Recursion with a body that reads a part of the registers**, given by a logspace projection
`proj` of the frame in control, the returned value, the waiting frames and the state. The budget of
the body is that on this part. -/
theorem recWithRuns_proj {χ : Type} {encX : χ ↪ List Bool}
    {proj : ((φ × Option β) × List φ) × σ → χ} {body : χ × α → ((φ × φ) ⊕ β) × σ}
    {init : α → φ × σ} {f : α → β × σ} {S B : α → ℕ} {T : χ × α → ℕ}
    (hproj : ComputableInLogSpace proj
      (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encX)
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body (encPair encX encA)
      (encPair (encSum (encPair encF encF) encB) encS) T)
    (h : ∀ a, Runs (fun p => body (proj p.1, p.2)) (fun p => T (proj p.1, p.2)) encF a []
      (((init a).1, none), (init a).2) (B a) (f a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + B a + Nat.log2 (encA a).length := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact (hinit.of_enc_eq (encC := encPair encB encS) fun a => isEmptyElim a).mono_le
      fun a => isEmptyElim a
  obtain ⟨c₀, hc₀⟩ := hinit.length_le
  obtain ⟨k, hk⟩ := hbody.length_le
  let d : φ := (init a₀).1
  let M (a : α) : ℕ := c₀ * (S a + 1) + k * (B a + 1)
  let W (a : α) : ℕ := 100 * M a + 100 * B a + 100 * (encF d).length + 100 +
    2 * Nat.log2 (encA a).length
  have hstart : ComputableInSpace
      (fun a => (⟨(((((init a).1, none), []), (init a).2)), false⟩ : Registers φ β σ)) encA
      (encRegisters φ β σ encF encB encS) S :=
    encRegisters_mk_budget φ β σ encF encB encS
      (budget_prod (budget_prod (budget_prod hinit.fst' (budget_const none)) (budget_const []))
        hinit.snd') (budget_const false)
  have hends (a : α) := ends_of_runs (encB := encB) (encS := encS) (d := d)
    (z := deliver d [] (f a)) (K := B a) (M := M a) (fun p => hk (proj p.1, p.2))
    (by dsimp only [M]; omega) (h a) (by simp)
    (by
      have := hc₀ a
      simp only [length_encPair] at this
      refine ⟨?_, by simp, ?_⟩ <;> dsimp only [M] <;> omega)
  have hloop := loopWith_of_invariant (f := fun a => deliver d [] (f a)) (B := W)
    (fun a m s => Ends (fun p => body (proj p.1, p.2)) (fun p => T (proj p.1, p.2)) encF encB encS
      a d (B a) (M a) (deliver d [] (f a)) m s)
    hstart (step_inSpace d hproj hbody) (fun a => (hends a).2 0 (.stop rfl))
    (fun a m s s' h hs => by
      cases h with
      | stop => simp [FrameRecursion.step, deliver] at hs
      | step _ _ _ h =>
        simp only [FrameRecursion.step, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
        exact ⟨_, Nat.lt_succ_self _, hs ▸ h⟩)
    (fun a m s h hs => by
      cases h with
      | stop => rfl
      | step => simp [FrameRecursion.step] at hs)
    (fun a m s h => by
      cases h with
      | stop =>
        have hr := (hends a).1
        simp only [List.isEmpty_nil, ↓reduceIte, deliver, encRegisters_apply, encRegistersFields,
          length_encPair, encOption_some, List.length_cons, List.headD_nil, List.tail_nil,
          encList_nil, List.length_nil, encBool_apply]
        dsimp only [W]
        omega
      | @step m c hT hc hl =>
        obtain ⟨hc₁, hc₂, hc₃⟩ := hc
        dsimp only at hT
        have h₂ := CallStack.length_encList_le encF c.1.2
        simp only [Bool.false_eq_true, ↓reduceIte, encRegisters_apply, encRegistersFields,
          length_encPair, encBool_apply, List.length_singleton]
        dsimp only [W] at hc₁ hc₂ hc₃ ⊢
        omega)
  have hcontrol := encRegisters_control_budget φ β σ encF encB encS hloop
  have hval := budget_prod (budget_optionGetD (f a₀).1 hcontrol.fst'.fst'.snd') hcontrol.snd'
  refine (hval.of_enc_eq fun _ => rfl).weaken
    ⟨200 * c₀ + 200 * k + 100 * (encF d).length + 300, fun a => ?_⟩
  dsimp only [W, M]
  generalize hL : S a + B a + Nat.log2 (encA a).length + 1 = L
  have h₀ : c₀ * (S a + 1) ≤ c₀ * L := Nat.mul_le_mul_left c₀ (by omega)
  have h₁ : k * (B a + 1) ≤ k * L := Nat.mul_le_mul_left k (by omega)
  have h₂ : (encF d).length ≤ (encF d).length * L := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : (200 * c₀ + 200 * k + 100 * (encF d).length + 300) * L =
      200 * (c₀ * L) + 200 * (k * L) + 100 * ((encF d).length * L) + 300 * L := by ring
  rw [h₃]
  omega

/-- **Recursion with readable waiting frames.** The body takes a frame, the value that a call has
just returned to it, if any, the waiting frames, the innermost first, the shared state and the
input. It answers `(.inl (saved, child), s)` to call the frame `child` on the state `s` and resume
the frame `saved`, or `(.inr v, s)` to return `v` and leave the state `s`. Let the body be
computable within a budget `T`, and on every input `a` let the first frame run within the space
`B a`. Then the value and the final state are computable within space `O(S + B + log n)` on inputs
of length `n`. The constant does not depend on the depth of the recursion. -/
theorem recWithRuns {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
    {init : α → φ × σ} {f : α → β × σ} {S B : α → ℕ}
    {T : (((φ × Option β) × List φ) × σ) × α → ℕ}
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) T)
    (h : ∀ a, Runs body T encF a [] (((init a).1, none), (init a).2) (B a) (f a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + B a + Nat.log2 (encA a).length :=
  recWithRuns_proj (proj := id) (.of_eq fun _ => rfl) hinit hbody h

end ComputableInSpace

end Turing.MultiTapeTM
