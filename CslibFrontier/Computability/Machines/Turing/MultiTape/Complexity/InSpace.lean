/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (after crei/tidy-universal lands)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration

/-!
# Space bounds on plain machines

`Turing.MultiTapeTM.ComputableInSpaceWithOutput` tracks work space (with encoded output charged to
the bound) while leaving running time existentially quantified. This file provides its direct plain
combinator calculus — weakening, encoding transport, composition, pairs, concatenation,
conditionals, finite lookup, binary-counted iteration and list folds — built directly from
`Turing.MultiTapeTM.ComputableInOWithOutput` without routing through tidy computability.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_inO`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.exists_inO`: conversion with
  `ComputableInOWithOutput`, retaining the realizing machine.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.weaken`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.mono_le`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.length_le`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_enc_eq`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_encIn_eq`: bound weakening, output-length
  extraction and encoding transport.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.comp`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.prod`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.append`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.ite`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.constZero`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.const`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.fst`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.snd`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.fst'`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.snd'`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.of_finite`: plain closure rules for composition,
  pairing, concatenation, branching, constants, projections and finite lookup.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.iterate`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.foldl`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.foldlWith`: plain space-bounded loops and list
  folds.
-/

public section

namespace Turing.MultiTapeTM

namespace ComputableInSpaceWithOutput

section Combinators

variable {α β γ δ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
  {encC : γ ↪ List Bool} {encD : δ ↪ List Bool} {S S₁ S₂ : α → ℕ}

/-- Forget the explicit time bound of a `ComputableInOWithOutput` certificate, retaining its
machine. -/
theorem of_inO {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S : α → ℕ}
    {f : α → β} {T : α → ℕ} (h : ComputableInOWithOutput f encIn encB T S) :
    ComputableInSpaceWithOutput f encIn encB S :=
  let ⟨c, hc, hl⟩ := h
  ⟨fun a => c * (T a + 1), c, hc, hl⟩

/-- Recover an existentially quantified `ComputableInOWithOutput` certificate from
`ComputableInSpaceWithOutput`, retaining the same realizing machine. -/
theorem exists_inO {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) :
    ∃ T, ComputableInOWithOutput f encIn encB T S := by
  obtain ⟨t, c, hc, hl⟩ := h
  refine ⟨t, max c 1, hc.mono (fun a => ?_) (fun a => ?_), fun a => (hl a).trans ?_⟩
  · have : 1 ≤ max c 1 := le_max_right c 1
    nlinarith
  · exact Nat.mul_le_mul_right _ (le_max_left c 1)
  · exact Nat.mul_le_mul_right _ (le_max_left c 1)

/-- Weaken the charged workspace bound up to a constant factor via `BigOLe`. -/
theorem weaken {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S S₁ : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) (hS : S ≼ S₁) :
    ComputableInSpaceWithOutput f encIn encB S₁ :=
  let ⟨_, hT⟩ := h.exists_inO
  of_inO (hT.weaken (.refl _) hS)

/-- Weaken the charged workspace bound using a pointwise inequality. -/
theorem mono_le {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S S₁ : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) (hS : ∀ a, S a ≤ S₁ a) :
    ComputableInSpaceWithOutput f encIn encB S₁ :=
  h.weaken (.of_le hS)

/-- The encoded output length is bounded up to a constant factor by the charged workspace bound. -/
theorem length_le {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S : α → ℕ}
    {f : α → β} (h : ComputableInSpaceWithOutput f encIn encB S) :
    (fun a => (encB (f a)).length) ≼ S :=
  let ⟨_, c, _, hl⟩ := h
  ⟨c, hl⟩

/-- Transport a charged workspace certificate to a function with identical encoded outputs. -/
theorem of_enc_eq {α β γ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {S : α → ℕ} {f : α → β} {g : α → γ}
    (h : ComputableInSpaceWithOutput f encIn encB S) (he : ∀ a, encC (g a) = encB (f a)) :
    ComputableInSpaceWithOutput g encIn encC S :=
  let ⟨_, hT⟩ := h.exists_inO
  of_inO (hT.of_enc_eq he)

/-- Pull back a charged workspace certificate along an input map preserving the encoded word. -/
theorem of_encIn_eq {α α' β : Type*} {encIn : α ↪ List Bool} {encIn' : α' ↪ List Bool}
    {encB : β ↪ List Bool} {S : α → ℕ} {f : α → β} (e : α' → α)
    (h : ComputableInSpaceWithOutput f encIn encB S) (he : ∀ a, encIn' a = encIn (e a)) :
    ComputableInSpaceWithOutput (fun a => f (e a)) encIn' encB fun a => S (e a) :=
  let ⟨_, hT⟩ := h.exists_inO
  of_inO (hT.of_encIn_eq e fun a => (he a).symm)

/-- Compose two charged workspace-bounded functions, adding their space bounds. -/
theorem comp {α β γ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {S₁ : α → ℕ} {f : α → β} {g : β → γ} {S₂ : β → ℕ}
    (hg : ComputableInSpaceWithOutput g encB encC S₂)
      (hf : ComputableInSpaceWithOutput f encIn encB S₁) :
    ComputableInSpaceWithOutput (fun a => g (f a)) encIn encC fun a => S₁ a + S₂ (f a) :=
  let ⟨_, hg⟩ := hg.exists_inO
  let ⟨_, hf⟩ := hf.exists_inO
  of_inO (hg.comp hf)

/-- Pair two charged workspace-bounded functions under `encProd`, adding their space bounds. -/
theorem prod {f : α → β} {g : α → γ} (hf : ComputableInSpaceWithOutput f encIn encB S₁)
    (hg : ComputableInSpaceWithOutput g encIn encC S₂) :
    ComputableInSpaceWithOutput (fun a => (f a, g a)) encIn (encProd encB encC)
      fun a => S₁ a + S₂ a :=
  let ⟨_, hf⟩ := hf.exists_inO
  let ⟨_, hg⟩ := hg.exists_inO
  of_inO (hf.prod hg)

/-- Concatenate the encoded outputs of two space-bounded functions, adding their space bounds. -/
theorem append {α β γ δ : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {encD : δ ↪ List Bool} {S₁ S₂ : α → ℕ}
    {f₁ : α → β} {f₂ : α → γ} {g : α → δ}
    (h₁ : ComputableInSpaceWithOutput f₁ encIn encB S₁)
      (h₂ : ComputableInSpaceWithOutput f₂ encIn encC S₂)
    (hg : ∀ x, encD (g x) = encB (f₁ x) ++ encC (f₂ x)) :
    ComputableInSpaceWithOutput g encIn encD fun x => S₁ x + S₂ x :=
  let ⟨_, h₁⟩ := h₁.exists_inO
  let ⟨_, h₂⟩ := h₂.exists_inO
  of_inO (h₁.append h₂ hg)

/-- Branch on a space-bounded Boolean guard, charging the guard and the selected branch. -/
theorem ite {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {S₁ S₂ : α → ℕ}
    {c : α → Bool} {f g : α → β} {Sc : α → ℕ}
    (hc : ComputableInSpaceWithOutput c encIn encBool Sc)
      (hf : ComputableInSpaceWithOutput f encIn encB S₁)
    (hg : ComputableInSpaceWithOutput g encIn encB S₂) :
    ComputableInSpaceWithOutput (fun a => if c a then f a else g a) encIn encB
      fun a => Sc a + if c a then S₁ a else S₂ a :=
  let ⟨_, hc⟩ := hc.exists_inO
  let ⟨_, hf⟩ := hf.exists_inO
  let ⟨_, hg⟩ := hg.exists_inO
  of_inO (hc.ite hf hg)

/-- A fixed output is computed within constant workspace, even when its input is unbounded: the
zero envelope is realized within `c * (0 + 1)` cells, as in `ComputableInOWithOutput.constZero`,
and weakens to any other bound by `mono_le`. -/
theorem constZero {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} (b : β) :
    ComputableInSpaceWithOutput (fun _ : α => b) encIn encB fun _ => 0 :=
  of_inO (ComputableInOWithOutput.constZero b)

/-- A constant function is computable within workspace linear in the encoded input length. -/
theorem const {α β : Type*} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} (b : β) :
    ComputableInSpaceWithOutput (fun _ : α => b) encIn encB fun a => (encIn a).length :=
  of_inO (ComputableInOWithOutput.const b)

/-- First projection of a framed pair in workspace linear in the encoded pair length. -/
theorem fst (enc₁ : β ↪ List Bool) (enc₂ : γ ↪ List Bool) :
    ComputableInSpaceWithOutput Prod.fst (encProd enc₁ enc₂) enc₁
      fun p => (encProd enc₁ enc₂ p).length :=
  of_inO (ComputableInOWithOutput.fst enc₁ enc₂)

/-- Second projection of a framed pair in workspace linear in the encoded pair length. -/
theorem snd (enc₁ : β ↪ List Bool) (enc₂ : γ ↪ List Bool) :
    ComputableInSpaceWithOutput Prod.snd (encProd enc₁ enc₂) enc₂
      fun p => (encProd enc₁ enc₂ p).length :=
  of_inO (ComputableInOWithOutput.snd enc₁ enc₂)

/-- First projection of a space-bounded pair-valued function, preserving its workspace bound. -/
theorem fst' {f : α → β × γ} (h : ComputableInSpaceWithOutput f encIn (encProd encB encC) S) :
    ComputableInSpaceWithOutput (fun a => (f a).1) encIn encB S :=
  let ⟨_, h⟩ := h.exists_inO
  of_inO (ComputableInOWithOutput.fst' h)

/-- Second projection of a space-bounded pair-valued function, preserving its workspace bound. -/
theorem snd' {f : α → β × γ} (h : ComputableInSpaceWithOutput f encIn (encProd encB encC) S) :
    ComputableInSpaceWithOutput (fun a => (f a).2) encIn encC S :=
  let ⟨_, h⟩ := h.exists_inO
  of_inO (ComputableInOWithOutput.snd' h)

/-- Any function on a finite domain is computable within workspace linear in the input length. -/
theorem of_finite {α β : Type*} [Finite α] {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : α → β) :
    ComputableInSpaceWithOutput f encIn encB fun a => (encIn a).length :=
  of_inO (ComputableInDegree.of_finite f).inO_one

/-- **Iterating a step a computed number of times**, within the space of the counter, of the
initial state, of a round and of the states. -/
theorem iterate [Inhabited β] {n : α → ℕ} {init : α → β} {step : β → β} {Sn Si Q B : α → ℕ}
    {Ss : β → ℕ} (hn : ComputableInSpaceWithOutput n encIn encNat Sn)
    (hinit : ComputableInSpaceWithOutput init encIn encB Si)
    (hstep : ComputableInSpaceWithOutput step encB encB Ss)
    (hspace : ∀ x, ∀ k ≤ n x, Ss (step^[k] (init x)) ≤ Q x)
    (hstate : ∀ x, ∀ k ≤ n x, (encB (step^[k] (init x))).length ≤ B x) :
    ComputableInSpaceWithOutput (fun x => step^[n x] (init x)) encIn encB
      fun x => Sn x + Si x + Q x + B x + (encNat (n x)).length := by
  obtain ⟨_, hn⟩ := hn.exists_inO
  obtain ⟨_, hinit⟩ := hinit.exists_inO
  obtain ⟨Ts, hstep⟩ := hstep.exists_inO
  exact of_inO (ComputableInOWithOutput.iterate hn hinit hstep
    (R := fun x => listMax (fun k => Ts (step^[k] (init x))) (List.range (n x + 1)))
    (fun x k hk => le_listMax (f := fun k => Ts (step^[k] (init x)))
      (List.mem_range.mpr (Nat.lt_succ_of_le hk))) hspace hstate)

/-- **Left folds**, within the space of the list, of the initial state, of a round and of the
states. -/
theorem foldl {encA : δ ↪ List Bool} {encL : List δ ↪ List Bool} [ListEncoding encA encL]
    [SizedListEncoding encA encL] {list : α → List δ} {init : α → β} {step : β → δ → β}
    {Sl Si Q B : α → ℕ} {Ss : β × δ → ℕ}
    (hlist : ComputableInSpaceWithOutput list encIn encL Sl)
    (hinit : ComputableInSpaceWithOutput init encIn encB Si)
    (hstep :
      ComputableInSpaceWithOutput (fun p : β × δ => step p.1 p.2) (encProd encB encA) encB Ss)
    (hspace : ∀ x i (hi : i < (list x).length),
      Ss (((list x).take i).foldl step (init x), (list x)[i]) ≤ Q x)
    (hstate : ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl step (init x))).length ≤ B x) :
    ComputableInSpaceWithOutput (fun x => (list x).foldl step (init x)) encIn encB
      fun x => Sl x + Si x + Q x + B x + (encL (list x)).length := by
  obtain ⟨_, hlist⟩ := hlist.exists_inO
  obtain ⟨_, hinit⟩ := hinit.exists_inO
  obtain ⟨Ts, hstep⟩ := hstep.exists_inO
  exact of_inO (ComputableInOWithOutput.foldl hlist hinit hstep
    (R := fun x => listMax (fun i => ((list x)[i]?).elim 0 fun a =>
      Ts (((list x).take i).foldl step (init x), a)) (List.range (list x).length))
    (fun x i hi => by
      have := le_listMax (f := fun i => ((list x)[i]?).elim 0 fun a =>
        Ts (((list x).take i).foldl step (init x), a)) (List.mem_range.mpr hi)
      simpa [List.getElem?_eq_getElem hi] using this) hspace hstate)

/-- **Left folds with a parameter**, within the space of the parameter, the list, the initial
state, a round and the states. -/
theorem foldlWith {π : Type} {encP : π ↪ List Bool} {encA : δ ↪ List Bool}
    {encL : List δ ↪ List Bool} [ListEncoding encA encL] [SizedListEncoding encA encL]
    {par : α → π} {list : α → List δ} {init : α → β} {step : π → β → δ → β}
    {Sp Sl Si Q B : α → ℕ} {Ss : (π × β) × δ → ℕ}
    (hpar : ComputableInSpaceWithOutput par encIn encP Sp)
    (hlist : ComputableInSpaceWithOutput list encIn encL Sl)
    (hinit : ComputableInSpaceWithOutput init encIn encB Si)
    (hstep : ComputableInSpaceWithOutput (fun p : (π × β) × δ => step p.1.1 p.1.2 p.2)
      (encProd (encProd encP encB) encA) encB Ss)
    (hspace : ∀ x i (hi : i < (list x).length),
      Ss ((par x, ((list x).take i).foldl (step (par x)) (init x)), (list x)[i]) ≤ Q x)
    (hstate : ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl (step (par x)) (init x))).length ≤ B x) :
    ComputableInSpaceWithOutput (fun x => (list x).foldl (step (par x)) (init x)) encIn encB
      fun x => Sp x + Sl x + Si x + Q x + B x + (encP (par x)).length + (encL (list x)).length := by
  obtain ⟨_, hpar⟩ := hpar.exists_inO
  obtain ⟨_, hlist⟩ := hlist.exists_inO
  obtain ⟨_, hinit⟩ := hinit.exists_inO
  obtain ⟨Ts, hstep⟩ := hstep.exists_inO
  exact of_inO (ComputableInOWithOutput.foldlWith hpar hlist hinit hstep
    (R := fun x => listMax (fun i => ((list x)[i]?).elim 0 fun a =>
      Ts ((par x, ((list x).take i).foldl (step (par x)) (init x)), a))
      (List.range (list x).length))
    (fun x i hi => by
      have := le_listMax (f := fun i => ((list x)[i]?).elim 0 fun a =>
        Ts ((par x, ((list x).take i).foldl (step (par x)) (init x)), a))
        (List.mem_range.mpr hi)
      simpa [List.getElem?_eq_getElem hi] using this) hspace hstate)

end Combinators

end ComputableInSpaceWithOutput

end Turing.MultiTapeTM
