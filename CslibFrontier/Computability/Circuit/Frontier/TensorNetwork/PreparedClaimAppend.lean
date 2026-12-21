/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial

/-!
# Scalar counts under composition of prepared contractions

A scalar bank on an appended contraction consists of the bank at the output vertex
and one bank for each intermediate vertex above it. The resulting claim adds the
counts from these banks, using the assignments supplied by the upper stage.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace PreparedContraction

open Finset

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}

/-- The scalar bank of an appended contraction: an upper map is numbered by the upper bank,
and a lower map at a middle position by the bank of that position. -/
def ScalarBank.append (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {v : U}
    (upper : b.ScalarBank v scalar)
    (lower : ∀ mid : {z // last z = v}, a.ScalarBank mid.val scalar) :
    (a.append b earlierKey decode).ScalarBank v scalar where
  number
    | .inl m => upper.number m
    | .inr ⟨mid, m⟩ => (lower mid).number m
  value_eq
    | .inl m => upper.value_eq m
    | .inr ⟨mid, m⟩ => (lower mid).value_eq m

/-- The claim of an appended contraction is the upper claim plus the lower claims of all middle
positions, each on the old assignment handed down by the upper stage. -/
theorem claim_append (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {v : U}
    (upper : b.ScalarBank v scalar)
    (lower : ∀ mid : {z // last z = v}, a.ScalarBank mid.val scalar)
    (z : (a.append b earlierKey decode).Hidden v) (bits : (e : H) → BitString (T.width e))
    (j : Fin k) :
    letI := Fintype.ofFinite {z // last z = v}
    (a.append b earlierKey decode).claim v (ScalarBank.append earlierKey decode upper lower) z bits
        j =
      b.claim v upper z.1 bits j + ∑ mid, a.claim mid.val (lower mid) (z.2 mid)
        (b.oldAssignment v z.1 bits mid) j := by
  let Mid := {z // last z = v}
  let : Fintype Mid := Fintype.ofFinite _
  let : Fintype (b.Map v) := @Fintype.ofFinite _ (b.mapFinite v)
  let (mid : Mid) : Fintype (a.Map mid.val) := @Fintype.ofFinite _ (a.mapFinite mid.val)
  let : Fintype ((a.append b earlierKey decode).Map v) :=
    @Fintype.ofFinite _ ((a.append b earlierKey decode).mapFinite v)
  let e : (a.append b earlierKey decode).Map v ≃ (b.Map v ⊕ ((mid : Mid) × a.Map mid.val)) :=
    Equiv.refl _
  unfold claim
  refine (Fintype.sum_equiv e _ (fun m => (a.append b earlierKey decode).occurrenceCount v
    (ScalarBank.append earlierKey decode upper lower) z bits (e.symm m) j) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

variable {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}

/-- The upper part of a scalar bank of an appended contraction. -/
def ScalarBank.upper (bank : (a.append b earlierKey decode).ScalarBank v scalar) :
    b.ScalarBank v scalar :=
  ⟨fun m => bank.number (.inl m), fun m => bank.value_eq (.inl m)⟩

/-- The part of a scalar bank of an appended contraction at one middle position. -/
def ScalarBank.lower (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    (mid : {z // last z = v}) : a.ScalarBank mid.val scalar :=
  ⟨fun m => bank.number (.inr ⟨mid, m⟩), fun m => bank.value_eq (.inr ⟨mid, m⟩)⟩

/-- A scalar bank of an appended contraction is the appended bank of its parts. -/
theorem ScalarBank.append_upper_lower
    (bank : (a.append b earlierKey decode).ScalarBank v scalar) :
    ScalarBank.append earlierKey decode bank.upper bank.lower = bank := by
  cases bank
  unfold ScalarBank.append
  congr 1
  funext m
  rcases m with m | ⟨mid, m⟩ <;> rfl

end PreparedContraction

end Cslib.Circuits.Frontier.ShrinkPacking
