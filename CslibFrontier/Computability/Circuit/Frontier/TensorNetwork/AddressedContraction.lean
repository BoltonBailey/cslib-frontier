/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork

/-!
# Definitions and composition combinators for addressed tensor evaluations

This module gives definitions and composition combinators only. It supplies no concrete
shrinking evaluator. An evaluator receives a reader for scalars and bit strings keyed by
addresses local to each output vertex. Its tensor callback is indexed by the fiber of
the vertex map.
Correctness is required only for the original tensors and readers returning actual values.

## Main definitions

* `ContractionReads` interprets keyed scalar and field reads.
* `AddressedEvaluation` packages a reader with correctness for actual inputs.
* `AddressedEvaluation.identity` reads the unique old factor at the same vertex.
* `AddressedEvaluation.rekey` changes the address type by mapping keys forward.
* `AddressedEvaluation.append` composes vertex maps and routes both stages' reads
  through the final address family.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- Interpret a local scalar or field read with its actual value and physical key. -/
structure ContractionReads (A K : Type*) where
  /-- Read the scalar of one map occurrence. -/
  scalar : A → K → K
  /-- Read a field with its exact bit width. -/
  field : A → (w : ℕ) → BitString w → BitString w

namespace ContractionReads

/-- Interpret reads by the given actual values. -/
def actual (A K : Type*) : ContractionReads A K := ⟨fun _ k => k, fun _ _ b => b⟩

/-- Interpret reads by mapping each local key to a key of the supplied reader. -/
def rekey {A B K : Type*} (reads : ContractionReads B K) (key : A → B) :
    ContractionReads A K where
  scalar a := reads.scalar (key a)
  field a := reads.field (key a)

end ContractionReads

/-- A selected evaluator with a typed reader for each position's local records. -/
structure AddressedEvaluation {V E W F K : Type*} {src dst : E → V} {src' dst' : F → W}
    (N : WidthNetwork src dst K) (M : WidthNetwork src' dst' K) (place : V → W)
    (Address : W → Type*) where
  /-- Evaluate after supplying the original factor callback and the typed reader. -/
  read : (v : W) → ({u : V // place u = v} → ((e : E) → BitString (N.width e)) → K) →
    ContractionReads (Address v) K → ((e : F) → BitString (M.width e)) → K
  /-- Actual field words and map values recover the actual selected coefficient. -/
  correct : ∀ v bits, read v (fun u => N.tensor u.val) (ContractionReads.actual _ _) bits =
    M.tensor v bits

namespace AddressedEvaluation

variable {V E W F U H K : Type*} {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type*} {B C : U → Type*}

/-- A map of keys changes only the addresses, preserving the evaluated coefficient. -/
def rekey (a : AddressedEvaluation N M first A) {A' : W → Type*}
    (key : ∀ v, A v → A' v) : AddressedEvaluation N M first A' where
  read v old reads := a.read v old (reads.rekey (key v))
  correct v bits := a.correct v bits

/-- An empty sequence reads only the old tensor at the same vertex. -/
def identity (N : WidthNetwork src dst K) (A : V → Type*) : AddressedEvaluation N N id A where
  read v old _ bits := old ⟨v, rfl⟩ bits
  correct _ _ := rfl

/-- Compose evaluations and forward each intermediate key to the final record family. -/
def append (a : AddressedEvaluation N M first A) (b : AddressedEvaluation M T last B)
    (before : ∀ v (mid : {w // last w = v}), A mid.val → C v)
    (after : ∀ v, B v → C v) : AddressedEvaluation N T (last ∘ first) C where
  read v old reads bits := b.read v (fun mid => a.read mid.val (fun u =>
    old ⟨u.val, (congrArg last u.property).trans mid.property⟩)
      (reads.rekey (before v mid))) (reads.rekey (after v)) bits
  correct v bits := by
    calc
      _ = b.read v (fun mid => M.tensor mid.val) (ContractionReads.actual _ _) bits := by
        apply congrArg (fun inputs => b.read v inputs (ContractionReads.actual _ _) bits)
        funext mid assignment
        exact a.correct mid.val assignment
      _ = _ := b.correct v bits

end AddressedEvaluation

end Cslib.Circuits.Frontier.ShrinkPacking
