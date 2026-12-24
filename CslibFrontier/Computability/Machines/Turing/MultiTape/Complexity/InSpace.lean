/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (after crei/tidy-universal lands)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith -- shake: keep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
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
