/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigOLe
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Foundations.Data.Nat.Log2
import Mathlib.Tactic.Linarith

/-!
# Time bounds and combinators for uncharged space-bounded computations

A halting computation within a space bound can be given an explicit configuration-counting time
bound without increasing its space. The bound counts the machine's readable configurations: the
input head position and work-tape storage. This is the encoded-function form of the space-to-time
inclusion in cslib pull request #767, using the configuration count of
`Turing.MultiTapeTM.haltsAt_le_card`.

This module also provides the basic machine-preserving interface for textbook uncharged
`Turing.MultiTapeTM.ComputableInSpace` (`of_inO`, `exists_inO`,
`computableInSpace_iff_exists_computableInO`, `of_bounds`, `weaken`, `mono_le`, `of_enc_eq`,
`of_encIn_eq`) alongside its configuration-counting time and logarithmic output-length bounds.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_time_of_length`: replace an arbitrary
  time bound by a bound on the encoded input length.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_time_two_pow`: the time is at most
  `(n + 2) * c * 2 ^ (c * s n)` for a machine-dependent constant `c`.
* `Turing.MultiTapeTM.computableInSpace_iff_exists_computableInO`: uncharged
  `ComputableInSpace` is equivalent to existentially timed `ComputableInO`.
* `Turing.MultiTapeTM.ComputableInSpace.exists_time_of_length`: length-indexed time bound for
  `ComputableInSpace`.
* `Turing.MultiTapeTM.ComputableInSpace.exists_time_two_pow`: configuration-counting time bound
  for textbook uncharged `ComputableInSpace` into `ComputableInO`, for arbitrary `S : α → ℕ`.
* `Turing.MultiTapeTM.ComputableInSpace.exists_log2_output_le`: the logarithmic output length
  `Nat.log2 ((encOut (f a)).length + 1)` is bounded by `K * (S a + Nat.log2 n + 1)`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_log2_output_le`: the same bound for an
  exact length-indexed space certificate.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.4][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 4.1][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- **A computation within space `s n` halts within a time bound of `n`.** A function computable
within space `s n` on encoded inputs of length `n`, within any time bound, is computable within the
same space and some time bound that depends only on `n`; for an explicit bound see
`Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_time_two_pow`. -/
theorem ComputableInTimeAndSpace.exists_time_of_length {f : α → β} {t : α → ℕ} {s : ℕ → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t fun a => s (encIn a).length) :
    ∃ t' : ℕ → ℕ, ComputableInTimeAndSpaceOfLength f encIn encOut t' s := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  let := Fintype.ofFinite State
  exact ⟨fun n => (n + 2) * storageBound Bool State k (s n), k, State, hfin, tm,
    fun a => (htm a).of_card⟩

/-- **The configuration-counting bound**: a function computable within space `s n` on encoded
inputs of length `n` is computable within the same space and time `(n + 2) * c * 2 ^ (c * s n)`,
for a constant `c` of the machine. -/
theorem ComputableInTimeAndSpace.exists_time_two_pow {f : α → β} {t : α → ℕ} {s : ℕ → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t fun a => s (encIn a).length) :
    ∃ c, ComputableInTimeAndSpaceOfLength f encIn encOut (fun n => (n + 2) * c * 2 ^ (c * s n))
      s := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  let := Fintype.ofFinite State
  set c := storageBoundBase Bool State k + storageBoundExp Bool k
  have h' : tm.ComputesFunInTimeAndSpace encIn encOut f
      (fun a => ((encIn a).length + 2) * storageBound Bool State k (s (encIn a).length))
      fun a => s (encIn a).length := fun a => (htm a).of_card
  refine ⟨c, k, State, hfin, tm, h'.mono (fun a => ?_) fun _ => le_rfl⟩
  dsimp only
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ((storageBound_le_base_mul_pow _).trans
    (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))))

/-! ### Uncharged `ComputableInSpace` interface and configuration-counting bounds -/

/-- Forget the explicit time bound of an uncharged `ComputableInO` certificate, retaining the same
realizing machine. -/
theorem ComputableInSpace.of_inO {f : α → β} {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) : ComputableInSpace f encIn encOut S :=
  let ⟨c, hc⟩ := h
  ⟨fun a => c * (T a + 1), c, hc⟩

/-- Recover an existentially quantified `ComputableInO` certificate from `ComputableInSpace`,
retaining the same realizing machine. -/
theorem ComputableInSpace.exists_inO {f : α → β} {S : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) : ∃ T, ComputableInO f encIn encOut T S := by
  obtain ⟨t, c, hc⟩ := h
  refine ⟨t, max c 1, hc.mono (fun a => ?_)
    (fun a => Nat.mul_le_mul_right _ (le_max_left c 1))⟩
  have : 1 ≤ max c 1 := le_max_right c 1
  nlinarith

/-- Uncharged space computability is exactly `ComputableInO` for some time bound. -/
theorem computableInSpace_iff_exists_computableInO {f : α → β} {S : α → ℕ} :
    ComputableInSpace f encIn encOut S ↔ ∃ T, ComputableInO f encIn encOut T S :=
  ⟨ComputableInSpace.exists_inO, fun ⟨_, h⟩ => .of_inO h⟩

/-- Work-space bound up to a constant factor from an exact plain machine bound. -/
theorem ComputableInSpace.of_bounds {f : α → β} {t s S : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) (hs : s ≼ S) :
    ComputableInSpace f encIn encOut S :=
  let ⟨k, hk⟩ := hs
  ⟨t, k, h.mono (fun _ => le_rfl) hk⟩

/-- Weaken an uncharged work-space bound up to a constant factor. -/
theorem ComputableInSpace.weaken {f : α → β} {S S' : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) (hS : S ≼ S') :
    ComputableInSpace f encIn encOut S' :=
  let ⟨_, c, hc⟩ := h
  .of_bounds hc
    ((BigOLe.const_mul c (u := fun a => S a + 1) (.of_le_linear 1 1 fun _ => by omega)).trans hS)

/-- Pointwise larger work-space bounds preserve uncharged space computability. -/
theorem ComputableInSpace.mono_le {f : α → β} {S S' : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) (hS : ∀ a, S a ≤ S' a) :
    ComputableInSpace f encIn encOut S' :=
  h.weaken (.of_le hS)

/-- An equal encoded output reuses the same machine and uncharged work-space budget. -/
theorem ComputableInSpace.of_enc_eq {γ : Type*} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    {S : α → ℕ} (h : ComputableInSpace f encIn encOut S)
    (hg : ∀ a, encC (g a) = encOut (f a)) : ComputableInSpace g encIn encC S := by
  obtain ⟨t, c, k, State, hfinite, tm, htm⟩ := h
  exact ⟨t, c, k, State, hfinite, tm, fun a => hg a ▸ htm a⟩

/-- Pull back an uncharged space certificate along an input map preserving the encoded word. -/
theorem ComputableInSpace.of_encIn_eq {δ : Type*} {encD : δ ↪ List Bool} {f : α → β} {S : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) (g : δ → α) (hg : ∀ a, encIn (g a) = encD a) :
    ComputableInSpace (f ∘ g) encD encOut (S ∘ g) := by
  obtain ⟨t, c, k, State, hfinite, tm, htm⟩ := h
  exact ⟨t ∘ g, c, k, State, hfinite, tm, fun a => hg a ▸ htm (g a)⟩

/-- **Length-indexed time bound for `ComputableInSpace`**: a function computable within work space
`O(s |encIn a|)` halts within a time bound depending only on `|encIn a|` and the same work space
`c * (s |encIn a| + 1)`. -/
theorem ComputableInSpace.exists_time_of_length {f : α → β} {s : ℕ → ℕ}
    (h : ComputableInSpace f encIn encOut fun a => s (encIn a).length) :
    ∃ (t : ℕ → ℕ) (c : ℕ),
      ComputableInTimeAndSpaceOfLength f encIn encOut t fun n => c * (s n + 1) := by
  obtain ⟨_, c, hc⟩ := h
  obtain ⟨t', ht'⟩ := hc.exists_time_of_length (s := fun n => c * (s n + 1))
  exact ⟨t', c, ht'⟩

/-- **Configuration-counting time bound for `ComputableInSpace`**: a function computable within
work space `O(S a)` halts within time `O((|encIn a| + 2) * 2 ^ (c * (S a + 1)))` and work space
`O(S a)` for a machine-dependent constant `c`, with the write-only output uncharged. -/
theorem ComputableInSpace.exists_time_two_pow {f : α → β} {S : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) :
    ∃ c, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 2) * 2 ^ (c * (S a + 1))) S := by
  obtain ⟨t, c₀, k, State, hfin, tm, htm⟩ := h
  let := Fintype.ofFinite State
  set B := storageBoundBase Bool State k
  set E := storageBoundExp Bool k
  have h' : tm.ComputesFunInTimeAndSpace encIn encOut f
      (fun a => ((encIn a).length + 2) * storageBound Bool State k (c₀ * (S a + 1)))
      fun a => c₀ * (S a + 1) := fun a => (htm a).of_card
  refine ⟨E * c₀, max B c₀, k, State, hfin, tm,
    h'.mono (fun a => ?_) (fun a => Nat.mul_le_mul_right _ (le_max_right B c₀))⟩
  have hsb : storageBound Bool State k (c₀ * (S a + 1)) ≤ B * 2 ^ (E * c₀ * (S a + 1)) := by
    rw [Nat.mul_assoc]
    exact storageBound_le_base_mul_pow _
  calc ((encIn a).length + 2) * storageBound Bool State k (c₀ * (S a + 1))
      ≤ ((encIn a).length + 2) * (B * 2 ^ (E * c₀ * (S a + 1))) :=
        Nat.mul_le_mul_left _ hsb
    _ = B * (((encIn a).length + 2) * 2 ^ (E * c₀ * (S a + 1))) :=
        Nat.mul_left_comm _ _ _
    _ ≤ max B c₀ * (((encIn a).length + 2) * 2 ^ (E * c₀ * (S a + 1)) + 1) :=
        Nat.mul_le_mul (le_max_left B c₀) (Nat.le_succ _)

/-- **Logarithmic output-length bound for `ComputableInSpace`**: if `f` is computable within
work space `O(S a)`, then `Nat.log2 ((encOut (f a)).length + 1)` is bounded by
`K * (S a + Nat.log2 (encIn a).length + 1)` for a machine-dependent constant `K`. -/
theorem ComputableInSpace.exists_log2_output_le {f : α → β} {S : α → ℕ}
    (h : ComputableInSpace f encIn encOut S) :
    ∃ K, ∀ a, Nat.log2 ((encOut (f a)).length + 1) ≤
      K * (S a + Nat.log2 (encIn a).length + 1) := by
  obtain ⟨e, C, k, State, hfin, tm, htm⟩ := h.exists_time_two_pow
  refine ⟨e + (2 * C + 2).size + 4, fun a => ?_⟩
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt_of_runsInTime (htm a).2.1
  have hout_le : (encOut (f a)).length ≤
      ((encIn a).length + 2) * (2 * C * 2 ^ (e * (S a + 1))) := by
    rw [← output_haltsAt (htm a).1 hu]
    have hlen_u : (tm.runFrom (tm.initCfg (encIn a)) u).output.length ≤ u := by
      simpa only [MultiTapeNTM.initCfg, Cfg.init, List.length_nil, Nat.zero_add] using
        tm.length_output_runFrom_le (tm.initCfg (encIn a)) u
    have hpos : 1 ≤ ((encIn a).length + 2) * 2 ^ (e * (S a + 1)) :=
      Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    have h2 : ((encIn a).length + 2) * 2 ^ (e * (S a + 1)) + 1 ≤
        2 * (((encIn a).length + 2) * 2 ^ (e * (S a + 1))) := by omega
    calc (tm.runFrom (tm.initCfg (encIn a)) u).output.length
        ≤ u := hlen_u
      _ ≤ C * (((encIn a).length + 2) * 2 ^ (e * (S a + 1)) + 1) := hu_le
      _ ≤ C * (2 * (((encIn a).length + 2) * 2 ^ (e * (S a + 1)))) := Nat.mul_le_mul_left C h2
      _ = ((encIn a).length + 2) * (2 * C * 2 ^ (e * (S a + 1))) := by
          rw [← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_left_comm, Nat.mul_assoc]
  have h1 := Nat.log2_mono_le (Nat.le_succ ((encOut (f a)).length + 1))
  have h2 := Nat.log2_add_two_of_exp_bound hout_le
  have h3 := Nat.log2_add_le_sum (encIn a).length 2
  have hlog2 : Nat.log2 2 = 1 := by decide
  nlinarith

/-- **Logarithmic output-length bound from space**: if `f` is computable within space `s n` on
encoded inputs of length `n`, then `Nat.log2 ((encOut (f a)).length + 1)` is bounded by
`K * (s n + Nat.log2 n + 1)` for a machine-dependent constant `K`. -/
theorem ComputableInTimeAndSpace.exists_log2_output_le {f : α → β} {t : α → ℕ} {s : ℕ → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t fun a => s (encIn a).length) :
    ∃ K, ∀ a, Nat.log2 ((encOut (f a)).length + 1) ≤
      K * (s (encIn a).length + Nat.log2 (encIn a).length + 1) :=
  ComputableInSpace.exists_log2_output_le (ComputableInSpace.of_bounds h (.refl _))

end Turing.MultiTapeTM
