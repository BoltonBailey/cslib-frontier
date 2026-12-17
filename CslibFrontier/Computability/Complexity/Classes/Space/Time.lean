/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime

/-!
# Comparing deterministic time and space classes

Time bounds space linearly, while a halting space-bounded computation can run for at most its
number of readable configurations. These are the encoded-instance inclusions corresponding
to cslib pull request #767; no hierarchy theorem is needed.

## Main results

* `Cslib.Complexity.mem_DSPACE_iff_computableInSpace`: `DSPACE` in terms of textbook uncharged
  `Turing.MultiTapeTM.ComputableInSpace`.
* `Cslib.Complexity.DTIME_subset_DSPACE`: `DTIME t ⊆ DSPACE t`.
* `Cslib.Complexity.exists_mem_DTIME_of_mem_DSPACE`: a problem in `DSPACE s` lies in
  `DTIME ((n + 2) * 2 ^ (c * s n))` for some machine-dependent constant `c`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.4][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 4.1][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

variable {α : Type*} {enc : α ↪ List Bool} {A : Set α}

/-- **Membership in `DSPACE` via `ComputableInSpace`**: a problem lies in `DSPACE enc s`
exactly when some Boolean decider is computable within work space `O(s |enc a|)`. -/
theorem mem_DSPACE_iff_computableInSpace {s : ℕ → ℕ} :
    A ∈ DSPACE enc s ↔
      ∃ f : α → Bool, ComputableInSpace f enc encBool (fun a => s (enc a).length) ∧
        ∀ a, a ∈ A ↔ f a = true := by
  rw [mem_DSPACE_iff]
  constructor
  · rintro ⟨c₁, c₂, t, h⟩
    obtain ⟨f, hf, hA⟩ := decidableInTimeAndSpace_iff.mp h
    exact ⟨f, ⟨t, c₁ + c₂, hf.mono (fun _ => le_rfl) fun a => by
      dsimp only
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
      omega⟩, hA⟩
  · rintro ⟨f, ⟨t, c, hf⟩, hA⟩
    exact ⟨c, c, t, decidableInTimeAndSpace_iff.mpr
      ⟨f, hf.mono (fun _ => le_rfl) fun _ => by rw [Nat.mul_add, Nat.mul_one], hA⟩⟩

/-- **Time bounds space**: a machine visits at most one new cell per work tape and step, so
`DTIME t ⊆ DSPACE t`. -/
theorem DTIME_subset_DSPACE {t : ℕ → ℕ} : DTIME enc t ⊆ DSPACE enc t :=
  fun _ ⟨c₁, c₂, hA⟩ => ⟨c₁, c₂, fun n => c₁ * t n + c₂, hA⟩

/-- **Space bounds time exponentially** (`DSPACE s ⊆ DTIME ((n + 2) * 2 ^ O(s))`, for encoded
instances, corresponding to the space-to-time inclusion of cslib pull request #767): a decider
within space `O(s n)` halts within its number of configurations, `O((n + 2) * 2 ^ (c * s n))` for
a constant `c` of the decider. -/
theorem exists_mem_DTIME_of_mem_DSPACE {s : ℕ → ℕ} (h : A ∈ DSPACE enc s) :
    ∃ c, A ∈ DTIME enc fun n => (n + 2) * 2 ^ (c * s n) := by
  obtain ⟨c₁, c₂, t, hA⟩ := h
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.exists_time_two_pow (s := fun n => c₁ * s n + c₂) hA
  refine ⟨c * c₁, mem_DTIME_iff_exists_space.mpr
    ⟨c * 2 ^ (c * c₂), 0, fun n => c₁ * s n + c₂, ComputableInTimeAndSpace.mono h
      (fun a => ?_) fun _ => le_rfl⟩⟩
  dsimp only
  rw [Nat.mul_add, pow_add, ← Nat.mul_assoc c c₁]
  apply le_of_eq
  ring

end Cslib.Complexity
