/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Recursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Recursion over a shared state

A recursive procedure whose calls all work on one shared state, such as borrowed memory or a
cursor. The body is a function of a frame, of the value that a call has just returned to the
frame, if any, of the shared state and of the read-only input. It answers with a call or a
returned value, and with the new state:

`body : ((φ × Option β) × σ) × α → ((φ × φ) ⊕ β) × σ`.

`Turing.MultiTapeTM.ComputableInSpace.recWithState` runs such a body on a stack of frames. A
waiting frame does not hold the state, so the space is that of the frames saved along one chain
of calls plus that of the state, once: a potential `need` charges a saved frame and a constant at
each call, and covers the budget of the body and the length of the frame in control with the
state. It is derived from
`Turing.MultiTapeTM.ComputableInSpace.recWith` by passing the state with the callee and with the
returned value.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.recWithState`: the value and the final state of a
  recursion over a shared state, within the space of the deepest chain of saved frames.
-/

namespace Turing.MultiTapeTM.SharedRecursion

open ComputableInSpace

variable {α φ β σ : Type}

/-- The frame, the returned value and the shared state of a frame in control. The state is the
one returned with the value, or else the one passed with the call. -/
def decode (d : σ) (x : (Option σ × φ) × Option (β × σ)) : (φ × Option β) × σ :=
  x.2.elim ((x.1.2, none), x.1.1.getD d) fun r => ((x.1.2, some r.1), r.2)

/-- Pass the shared state with the callee or with the returned value. -/
def encode (q : ((φ × φ) ⊕ β) × σ) :
    ((Option σ × φ) × (Option σ × φ)) ⊕ (β × σ) :=
  q.1.elim (fun c => .inl ((none, c.1), (some q.2, c.2))) fun v => .inr (v, q.2)

variable (encF : φ ↪ List Bool) (encB : β ↪ List Bool) (encS : σ ↪ List Bool)

/-- A frame in control: the frame and the returned value, framed, followed by the state. -/
abbrev encControl : (φ × Option β) × σ ↪ List Bool :=
  encPair (encPair encF (encOption encB)) encS

/-- A frame of the underlying recursion: the state passed with a call, framed, and the frame. -/
abbrev encFrame : Option σ × φ ↪ List Bool := encPair (encOption encS) encF

/-- A configuration of the underlying recursion: the frame, framed, and the returned value with
the returned state, if any. -/
abbrev encConfig : (Option σ × φ) × Option (β × σ) ↪ List Bool :=
  encPair (encFrame encF encS) (encOption (encPair encB encS))

theorem decode_inLogSpace (d : σ) (b : β) :
    ComputableInLogSpace (decode (φ := φ) (β := β) d) (encConfig encF encB encS)
      (encControl encF encB encS) := by
  have hframe := ComputableInLogSpace.fst (encFrame encF encS) (encOption (encPair encB encS))
  have hvalue := ComputableInLogSpace.snd (encFrame encF encS) (encOption (encPair encB encS))
  have hF := (ComputableInLogSpace.snd (encOption encS) encF).comp' hframe
  have hS := (ComputableInLogSpace.optionGetD d).comp'
    ((ComputableInLogSpace.fst (encOption encS) encF).comp' hframe)
  have hret := (ComputableInLogSpace.optionGetD (b, d)).comp' hvalue
  have hB := ComputableInLogSpace.optionSome.comp'
    ((ComputableInLogSpace.fst encB encS).comp' hret)
  have hnone : ComputableInLogSpace
      (fun x : (Option σ × φ) × Option (β × σ) => x.2.isNone) (encConfig encF encB encS)
      encBool :=
    (ComputableInLogSpace.of_isEmpty (encIn := encOption (encPair encB encS))
      (f := Option.isNone) fun o => by cases o <;> simp).comp' hvalue
  refine (ComputableInLogSpace.ite hnone
    (.pair (.pair hF (.const (none : Option β))) hS)
    (.pair (.pair hF hB) ((ComputableInLogSpace.snd encB encS).comp' hret))).congr ?_
  rintro ⟨⟨o, f⟩, _ | ⟨v, s⟩⟩ <;> rfl

theorem encode_inSpace :
    ComputableInSpace (encode (φ := φ) (β := β) (σ := σ))
      (encPair (encSum (encPair encF encF) encB) encS)
      (encSum (encPair (encFrame encF encS) (encFrame encF encS)) (encPair encB encS))
      fun q => (encPair (encSum (encPair encF encF) encB) encS q).length := by
  have hc := fst (encPair encF encF) encS
  have hs := snd (encPair encF encF) encS
  have hcall := budget_comp_linear
    (of_inO (ComputableInO.inl (encPair (encFrame encF encS) (encFrame encF encS))
      (encPair encB encS)))
    (budget_prod (budget_prod (budget_const (encB := encOption encS) none) hc.fst')
      (budget_prod (budget_optionSome hs) hc.snd'))
  have hret := of_inO (ComputableInO.inr
    (encPair (encFrame encF encS) (encFrame encF encS)) (encPair encB encS))
  exact sumElimFst hcall hret

/-- The body of the underlying recursion. -/
def lift (d : σ) (body : ((φ × Option β) × σ) × α → ((φ × φ) ⊕ β) × σ)
    (p : ((Option σ × φ) × Option (β × σ)) × α) :
    ((Option σ × φ) × (Option σ × φ)) ⊕ (β × σ) :=
  encode (body (decode d p.1, p.2))

theorem lift_inSpace {encA : α ↪ List Bool} (d : σ) (b : β)
    {body : ((φ × Option β) × σ) × α → ((φ × φ) ⊕ β) × σ} {T : ((φ × Option β) × σ) × α → ℕ}
    (hbody : ComputableInSpace body (encPair (encControl encF encB encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) T) :
    ComputableInSpace (lift d body) (encPair (encConfig encF encB encS) encA)
      (encSum (encPair (encFrame encF encS) (encFrame encF encS)) (encPair encB encS))
      fun p => T (decode d p.1, p.2) + (2 * (encConfig encF encB encS p.1).length +
        Nat.log2 (encA p.2).length + 2) :=
  (budget_comp_linear (encode_inSpace encF encB encS)
    (hbody.comp_logSpace (f := fun p : ((Option σ × φ) × Option (β × σ)) × α =>
        (decode d p.1, p.2))
      (.pair ((decode_inLogSpace encF encB encS d b).comp' (.fst _ encA)) (.snd _ encA)))).weaken
    ⟨4, fun p => by
      have h := log2_length_encPair_le (encConfig encF encB encS) encA p
      dsimp only
      omega⟩

/-- The configurations that occur: a resumed frame holds no state. -/
def Waits (x : (Option σ × φ) × Option (β × σ)) : Prop := x.2 = none ∨ x.1.1 = none

theorem length_encConfig_le {d : σ} {x : (Option σ × φ) × Option (β × σ)} (hx : Waits x) :
    (encConfig encF encB encS x).length ≤
      8 * ((encControl encF encB encS (decode d x)).length + 1) := by
  rcases x with ⟨⟨o, f⟩, r⟩
  rcases o with _ | s <;> rcases r with _ | ⟨v, t⟩ <;> simp [Waits] at hx <;>
    simp [decode] <;> omega

end Turing.MultiTapeTM.SharedRecursion

public section

namespace Turing.MultiTapeTM.ComputableInSpace

open SharedRecursion

variable {α φ β σ : Type} {encA : α ↪ List Bool} {encF : φ ↪ List Bool}
  {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

/-- **Recursion over a shared state.** The body takes a frame, the value that a call has just
returned to it, if any, the shared state and the input. It answers `(.inl (saved, child), s)` to
call the frame `child` on the state `s` and resume the frame `saved` with the value and the state
that the call returns, or `(.inr v, s)` to return `v` and leave the state `s`. Let the body be
computable within a budget `T`, and on every input let

* `Reach` hold of the frames and states that occur, starting from `init a`;
* `val` be the value and the final state of a reachable frame;
* `rank` decrease from a calling frame to its callee and to its resumption;
* `need` be at least the budget of the body on a reachable frame and the length of that frame
  with the state, and for a calling frame at least its saved frame, one more unit and the need of
  the callee, and at least the need of its resumption.

Then the value and the final state of the first frame are computable within space
`O(S + B + log n)` on inputs of length `n`, where `B a` bounds the need of that frame. The saved
frame at a call is charged without the state, and the constant does not depend on the depth of
the recursion. -/
theorem recWithState {body : ((φ × Option β) × σ) × α → ((φ × φ) ⊕ β) × σ} {init : α → φ × σ}
    {S B : α → ℕ} {T : ((φ × Option β) × σ) × α → ℕ}
    (val : α → (φ × Option β) × σ → β × σ) (rank need : α → (φ × Option β) × σ → ℕ)
    (Reach : α → (φ × Option β) × σ → Prop)
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body
      (encPair (encPair (encPair encF (encOption encB)) encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) T)
    (hstart : ∀ a, Reach a (((init a).1, none), (init a).2))
    (hcall : ∀ a c saved child s, Reach a c → body (c, a) = (.inl (saved, child), s) →
      let r := val a ((child, none), s)
      Reach a ((child, none), s) ∧ Reach a ((saved, some r.1), r.2) ∧
      rank a ((child, none), s) < rank a c ∧ rank a ((saved, some r.1), r.2) < rank a c ∧
      val a c = val a ((saved, some r.1), r.2))
    (hspace : ∀ a c saved child s, Reach a c → body (c, a) = (.inl (saved, child), s) →
      let r := val a ((child, none), s)
      (encF saved).length + 1 + need a ((child, none), s) ≤ need a c ∧
      need a ((saved, some r.1), r.2) ≤ need a c)
    (hret : ∀ a c v s, Reach a c → body (c, a) = (.inr v, s) → val a c = (v, s))
    (hneed : ∀ a c, Reach a c → T (c, a) ≤ need a c)
    (hlength : ∀ a c, Reach a c →
      (encPair (encPair encF (encOption encB)) encS c).length ≤ need a c)
    (hB : ∀ a, need a (((init a).1, none), (init a).2) ≤ B a) :
    ComputableInSpace (fun a => val a (((init a).1, none), (init a).2)) encA
      (encPair encB encS) fun a => S a + B a + Nat.log2 (encA a).length := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact (hinit.of_enc_eq (encC := encPair encB encS) fun a => isEmptyElim a).mono_le
      fun a => isEmptyElim a
  let d : σ := (init a₀).2
  let b : β := (val a₀ (((init a₀).1, none), (init a₀).2)).1
  have hinit' : ComputableInSpace (fun a => (some (init a).2, (init a).1)) encA
      (encFrame encF encS) S :=
    budget_prod (budget_optionSome hinit.snd') hinit.fst'
  have hcall' : ∀ (a : α) (x y z) , lift d body (x, a) = .inl (y, z) →
      ∃ saved child s, body (decode d x, a) = (.inl (saved, child), s) ∧
        y = (none, saved) ∧ z = (some s, child) := by
    intro a x y z h
    rcases hb : body (decode d x, a) with ⟨⟨saved, child⟩ | v, s⟩
    · simp only [lift, hb, encode, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h
      exact ⟨saved, child, s, rfl, h.1.symm, h.2.symm⟩
    · simp [lift, hb, encode] at h
  refine (recWith (B := fun a => 17 * B a + 18 + Nat.log2 (encA a).length)
    (fun a x => val a (decode d x)) (fun a x => rank a (decode d x))
    (fun a x => 17 * need a (decode d x) + 18 + Nat.log2 (encA a).length)
    (fun a x => Reach a (decode d x) ∧ Waits x) hinit'
    (lift_inSpace encF encB encS d b hbody)
    (fun a => ⟨hstart a, .inl rfl⟩) ?_ ?_ ?_ ?_ ?_).weaken ⟨40, fun a => ?_⟩
  · rintro a x y z ⟨hR, hw⟩ h
    obtain ⟨saved, child, s, hb, rfl, rfl⟩ := hcall' a x y z h
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hcall a _ _ _ _ hR hb
    exact ⟨⟨h₁, .inl rfl⟩, ⟨h₂, .inr rfl⟩, h₃, h₄, h₅⟩
  · rintro a x y z ⟨hR, hw⟩ h
    obtain ⟨saved, child, s, hb, rfl, rfl⟩ := hcall' a x y z h
    obtain ⟨h₁, h₂⟩ := hspace a _ _ _ _ hR hb
    refine ⟨?_, ?_⟩
    · simp only [length_encPair, encOption_none, List.length_nil]
      change _ + _ + (17 * need a ((child, none), s) + 18 + _) ≤ _
      omega
    · change 17 * need a ((saved, some (val a ((child, none), s)).1),
        (val a ((child, none), s)).2) + 18 + _ ≤ _
      omega
  · rintro a x ⟨v, s⟩ ⟨hR, hw⟩ h
    rcases hb : body (decode d x, a) with ⟨⟨saved, child⟩ | w, t⟩
    · simp [lift, hb, encode] at h
    · simp only [lift, hb, encode, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hret a _ _ _ hR hb
  · rintro a x ⟨hR, hw⟩
    have h₁ := hneed a _ hR
    have h₂ := hlength a _ hR
    have h₃ := length_encConfig_le encF encB encS (d := d) hw
    dsimp only [encControl] at h₃
    dsimp only
    omega
  · intro a
    have := hB a
    change 17 * need a (((init a).1, none), (init a).2) + 18 + _ ≤ _
    omega
  · dsimp only
    omega

end Turing.MultiTapeTM.ComputableInSpace
