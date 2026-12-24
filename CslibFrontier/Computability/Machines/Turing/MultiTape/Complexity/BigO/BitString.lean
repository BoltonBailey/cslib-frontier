/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Equality

/-!
# Linear-time bitstring combinators and primitives

Collects lightweight linear-time `ComputableInOWithOutput` and degree-1 `ComputableInDegree`
bitstring
primitives reused across alternating time–space simulations and hierarchy proofs.

## Main definitions

* `Turing.MultiTapeTM.repeatPow2`: repeated bitstring doubling (`2 ^ k * w.length`).

## Main results

* `Turing.MultiTapeTM.length_repeatPow2`: length of `repeatPow2 k w`.
* `Turing.MultiTapeTM.ComputableInDegree.bitsReplicate`: producing `List.replicate m b` from unary
  `m` in linear time and space (degree 1).
* `Turing.MultiTapeTM.ComputableInDegree.bitsEq` and
  `Turing.MultiTapeTM.ComputableInOWithOutput.bitsEq`:
  linear-time bitstring equality via `Internal.NativeCompiler.wordEqT` (unlike the quadratic
  `ComputableInOWithOutput.eqWords`).
* `Turing.MultiTapeTM.ComputableInOWithOutput.repeatPow2`: linear-time and linear-space
  `repeatPow2 k`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.linPair` and
  `Turing.MultiTapeTM.ComputableInOWithOutput.linAppend`:
  linear-time pairing composition and bitstring concatenation.
-/

public section

namespace Turing.MultiTapeTM

/-- Repeated bitstring doubling: `repeatPow2 k w` has length `2 ^ k * w.length`. -/
@[expose] def repeatPow2 : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w => let u := repeatPow2 k w; u ++ u

/-- `repeatPow2 k w` multiplies the bit-length of `w` by `2 ^ k`. -/
theorem length_repeatPow2 (k : ℕ) (w : List Bool) :
    (repeatPow2 k w).length = 2 ^ k * w.length := by
  induction k with
  | zero => simp [repeatPow2]
  | succ k ih =>
    simp only [repeatPow2, List.length_append, ih, pow_succ', two_mul, Nat.add_mul]

/-- Producing `m` copies of a fixed bit `b` from unary `m` in linear time and space
(degree 1). -/
theorem ComputableInDegree.bitsReplicate (b : Bool) :
    ComputableInDegree (fun m : ℕ => List.replicate m b) encUnary encBits 1 1 :=
  ComputableInDegree.of_transducer (Internal.WordMachines.mapT fun _ => b) fun m => by
    rw [show (Internal.WordMachines.mapT fun _ => b).q₀ = () from rfl,
      Internal.WordMachines.mapT_run, encUnary_apply, encBits_apply, List.map_replicate]

/-- Linear-time bitstring equality (degree 1) via `Internal.NativeCompiler.wordEqT`. -/
theorem ComputableInDegree.bitsEq :
    ComputableInDegree (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool 1 1 :=
  Internal.NativeCompiler.wordEqT.computableInDegree fun p =>
    (Internal.NativeCompiler.wordEqT_run_q₀ p.1 p.2).symm

namespace ComputableInOWithOutput

/-- Linear-time bitstring equality via `Internal.NativeCompiler.wordEqT`. -/
theorem bitsEq :
    ComputableInOWithOutput (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  ComputableInDegree.bitsEq.inO_one

/-- Linear-time composition of a linear-time binary function with two linear-time projections. -/
theorem linPair {α β₁ β₂ γ : Type} {eX : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {eγ : γ ↪ List Bool} {f : β₁ × β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInOWithOutput f (encProd e₁ e₂) eγ
      (fun p => (encProd e₁ e₂ p).length) (fun p => (encProd e₁ e₂ p).length))
    (h₁ : ComputableInOWithOutput g₁ eX e₁ (fun x => (eX x).length) (fun x => (eX x).length))
    (h₂ : ComputableInOWithOutput g₂ eX e₂ (fun x => (eX x).length) (fun x => (eX x).length)) :
    ComputableInOWithOutput (fun x => f (g₁ x, g₂ x)) eX eγ
      (fun x => (eX x).length) (fun x => (eX x).length) :=
  hf.comp_linear ((h₁.prod h₂).mono (T' := fun x => (eX x).length)
    (S' := fun x => (eX x).length) 2 (fun _ => by omega) (fun _ => by omega))

/-- Linear-time concatenation of two linear-time bitstring maps. -/
theorem linAppend {α : Type} {eX : α ↪ List Bool} {g₁ g₂ : α → List Bool}
    (h₁ : ComputableInOWithOutput g₁ eX encBits (fun x => (eX x).length) (fun x => (eX x).length))
    (h₂ : ComputableInOWithOutput g₂ eX encBits (fun x => (eX x).length) (fun x => (eX x).length)) :
    ComputableInOWithOutput (fun x => g₁ x ++ g₂ x) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
  (h₁.bitsAppend' h₂).mono (T' := fun x => (eX x).length)
    (S' := fun x => (eX x).length) 2 (fun _ => by omega) (fun _ => by omega)

/-- Repeated bitstring doubling `repeatPow2 k` in linear time and space. -/
theorem repeatPow2 (k : ℕ) :
    ComputableInOWithOutput (Turing.MultiTapeTM.repeatPow2 k) encBits encBits
      (fun w => w.length) (fun w => w.length) := by
  induction k with
  | zero => exact ComputableInOWithOutput.of_eq fun _ => rfl
  | succ _ ih => exact linAppend ih ih

end ComputableInOWithOutput

end Turing.MultiTapeTM
