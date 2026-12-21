/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Exact XOR decoding and permutations of a catalytic seed

Given an address `y` and a seed `s`, a decoder reads three coordinates of `code x` and
XORs the answers. For each of its three queries separately we require the size of every
coordinate fiber to be independent of the address. This permits nonuniform marginals and
repeated probes. Correctness is required on every seed, on the undamaged codeword.

## Main results

* `threeQueryXor_iff` is an original equivalence with six alternating permutations on
  the seed and output bit. The data blocks XOR a fixed probe into the output. The address
  blocks permute the seed. The seed is restored without an initialized work register.
-/

public section

namespace Cslib.Catalytic

open Equiv
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_card_fiber_eq)

variable {X Y I Ω : Type*}

/-- Read the bit at the current seed and XOR it into the output. -/
def xorRead (g : Ω → Bool) : Perm (Ω × Bool) :=
  prodShear (Equiv.refl Ω) fun s => Equiv.addRight (g s)

@[simp]
theorem xorRead_apply (g : Ω → Bool) (s : Ω) (t : Bool) :
    xorRead g (s, t) = (s, t ^^ g s) := by rfl

private theorem queryFiberCard_iff [Nonempty Y] [Finite Ω] (q : Y → Ω → I) :
    (∀ y z i, Nat.card {s // q y s = i} = Nat.card {s // q z s = i}) ↔
    ∃ (a : Ω → I) (ρ : Y → Perm Ω), ∀ y s, a (ρ y s) = q y s := by
  constructor
  · intro h
    obtain ⟨z⟩ := ‹Nonempty Y›
    choose ρ hρ using fun y ↦ exists_apply_eq_iff_card_fiber_eq.mpr (h y z)
    exact ⟨q z, ρ, hρ⟩
  · rintro ⟨a, ρ, he⟩ y z
    exact exists_apply_eq_iff_card_fiber_eq.mp
      ⟨(ρ y).trans (ρ z).symm, fun s ↦ by simp [← he]⟩

/-- The three coordinate maps on the right are fixed before seeing the address.
The six permutations act from right to left. The equivalence holds for this restricted
form of data and address blocks, with exactly the original seed set. A decoder uses a
nonempty seed set. For empty `Ω`, both correctness conditions are vacuous. -/
theorem threeQueryXor_iff (code : X → I → Bool) (f : X → Y → Bool) (Ω : Type*)
    [Nonempty Y] [Finite Ω] :
    (∃ q₁ q₂ q₃ : Y → Ω → I,
      (∀ q ∈ [q₁, q₂, q₃], ∀ y z i, Nat.card {s // q y s = i} = Nat.card {s // q z s = i}) ∧
      ∀ x y s, (code x (q₁ y s) ^^ code x (q₂ y s) ^^ code x (q₃ y s)) = f x y) ↔
    ∃ (a b c : Ω → I) (σ τ υ : Y → Perm Ω), ∀ x y s t,
      ((υ y).prodCongr (Equiv.refl Bool) * xorRead (code x ∘ c) *
       (τ y).prodCongr (Equiv.refl Bool) * xorRead (code x ∘ b) *
       (σ y).prodCongr (Equiv.refl Bool) * xorRead (code x ∘ a)) (s, t) =
        (s, t ^^ f x y) := by
  constructor
  · rintro ⟨q₁, q₂, q₃, hf, hx⟩
    obtain ⟨a, α, ha⟩ := (queryFiberCard_iff q₁).mp (hf _ (by simp))
    obtain ⟨b, β, hb⟩ := (queryFiberCard_iff q₂).mp (hf _ (by simp))
    obtain ⟨c, γ, hc⟩ := (queryFiberCard_iff q₃).mp (hf _ (by simp))
    refine ⟨a, b, c, fun y => (α y).symm.trans (β y),
      fun y => (β y).symm.trans (γ y), fun y => (γ y).symm.trans (α y), ?_⟩
    intro x y s t
    obtain ⟨r, rfl⟩ := (α y).surjective s
    rw [← hx x y r]
    simp [ha, hb, hc]
  · rintro ⟨a, b, c, σ, τ, υ, h⟩
    refine ⟨fun _ => a, fun y s => b (σ y s), fun y s => c (τ y (σ y s)), ?_, ?_⟩
    · intro q hq
      apply (queryFiberCard_iff q).mpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨a, fun _ => Equiv.refl _, fun _ _ => rfl⟩
      · exact ⟨b, σ, fun _ _ => rfl⟩
      · exact ⟨c, fun y => (σ y).trans (τ y), fun _ _ => rfl⟩
    · intro x y s
      simpa using congrArg Prod.snd (h x y s false)

end Cslib.Catalytic
