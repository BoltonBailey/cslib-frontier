/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reversible time-space complexity classes (`RevTISP`, `RevDTIME`)

Defines the reversible deterministic time-space complexity classes `Cslib.Complexity.RevTISP` and
`Cslib.Complexity.RevDTIME` directly on `Turing.MultiTapeTM.IsReversible`, and proves Bennett's
(1973) linear-time reversible simulation theorems `TISP_subset_RevTISP_timeSpace` and
`RevDTIME_eq_DTIME` [Bennett1973].

## Main definitions

* `Cslib.Complexity.RevComputableInTimeAndSpace`, `Cslib.Complexity.RevDecidableInTimeAndSpace`.
* `Cslib.Complexity.RevTISP`, `Cslib.Complexity.RevDTIME`.

## Main results

* `Cslib.Complexity.RevTISP_subset_TISP`, `Cslib.Complexity.RevDTIME_subset_DTIME`.
* `Cslib.Complexity.RevTISP_mono_of_le_mul_add`.
* `Cslib.Complexity.TISP_subset_RevTISP_timeSpace`, `Cslib.Complexity.RevDTIME_eq_DTIME`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
  {enc : α ↪ List Bool} {A : Set α}

/-- Computability by a reversible deterministic multi-tape Turing machine with binary alphabet and
finitely many states within the supplied time and space bounds. -/
@[expose] def RevComputableInTimeAndSpace (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (t s : α → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    tm.IsReversible ∧ tm.ComputesFunInTimeAndSpace encIn encOut f t s

/-- Decidability of a set by an `IsReversible` `MultiTapeTM` within the supplied bounds. -/
@[expose] def RevDecidableInTimeAndSpace (L : Set α) (enc : α ↪ List Bool)
    (t s : α → ℕ) : Prop :=
  RevComputableInTimeAndSpace (indicator L) enc encBool t s

/-- Any reversibly computable function is deterministically computable in the same bounds. -/
theorem RevComputableInTimeAndSpace.computableInTimeAndSpace {f : α → β} {t s : α → ℕ}
    (h : RevComputableInTimeAndSpace f encIn encOut t s) :
    ComputableInTimeAndSpace f encIn encOut t s :=
  let ⟨k, State, hfin, tm, _, htm⟩ := h
  ⟨k, State, hfin, tm, htm⟩

/-- `RevComputableInTimeAndSpace` is monotone in both resource bounds. -/
theorem RevComputableInTimeAndSpace.mono {f : α → β} {t s t' s' : α → ℕ}
    (h : RevComputableInTimeAndSpace f encIn encOut t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    RevComputableInTimeAndSpace f encIn encOut t' s' :=
  let ⟨k, State, hfin, tm, hrev, htm⟩ := h
  ⟨k, State, hfin, tm, hrev, htm.mono ht hs⟩

/-- Any reversibly decidable language is deterministically decidable in the same bounds. -/
theorem RevDecidableInTimeAndSpace.decidableInTimeAndSpace {L : Set α} {t s : α → ℕ}
    (h : RevDecidableInTimeAndSpace L enc t s) : DecidableInTimeAndSpace L enc t s :=
  h.computableInTimeAndSpace

/-- **Simultaneous reversible deterministic time and space (`RevTISP`)** [Bennett1973]:
languages decided by a single halting `IsReversible` machine within time `O(t n)` and visited
work-tape space `O(s n)` simultaneously. -/
@[expose] def RevTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, RevDecidableInTimeAndSpace A enc (fun a => c₁ * t (enc a).length + c₂)
    fun a => c₁ * s (enc a).length + c₂}

/-- **Reversible deterministic time (`RevDTIME`)**: `RevTISP enc t t` [Bennett1973]. -/
abbrev RevDTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) := RevTISP enc t t

/-- `RevTISP ⊆ TISP`. -/
theorem RevTISP_subset_TISP {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    RevTISP enc t s ⊆ TISP enc t s := by
  rintro A ⟨c₁, c₂, h⟩
  rw [mem_TISP_iff_computableInO]
  refine ⟨c₁ + c₂ + 1, h.decidableInTimeAndSpace.mono (fun a => ?_) (fun a => ?_), fun a => ?_⟩
  · nlinarith
  · nlinarith
  · simp only [encBool_apply, List.length_singleton]
    nlinarith

/-- `RevDTIME ⊆ DTIME`. -/
theorem RevDTIME_subset_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    RevDTIME enc t ⊆ DTIME enc t :=
  RevTISP_subset_TISP.trans TISP_subset_DTIME

/-- `RevTISP` is monotone in both bounds up to affine rescaling. -/
theorem RevTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    RevTISP enc t₁ s₁ ⊆ RevTISP enc t₂ s₂ := by
  rintro A ⟨c₁, c₂, hA⟩
  refine ⟨c₁ * C, c₁ * C + c₂, hA.mono (fun a => ?_) fun a => ?_⟩
  · have := ht (enc a).length
    nlinarith
  · have := hs (enc a).length
    nlinarith

/-- **Bennett (1973) linear-time reversible simulation**: every language in `TISP enc t s` is
decidable by an `IsReversible` `MultiTapeTM` in time `O(t n)` and space `O(t n + s n)`
[Bennett1973]. -/
theorem TISP_subset_RevTISP_timeSpace {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    TISP enc t s ⊆ RevTISP enc t (fun n => t n + s n) := by
  classical
  rintro A hA
  rw [mem_TISP_iff_computableInO] at hA
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := hA
  have : Fintype State := Fintype.ofFinite State
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let W := histWidth k State
  refine ⟨(8 * W + 10) * c + 2 * W * c + c + 1,
    (8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8,
    k + 1, Bennett73State k State, inferInstance, bennett73TM tm emptyAns,
    bennett73TM_isReversible tm emptyAns, fun a => ?_⟩
  have ha := htm a
  simp only [encBool_apply] at ha ⊢
  have hempty : enc a = [] → emptyAns = indicator A a := by
    intro hnil
    have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
    simp only [emptyAns, hex, ↓reduceDIte]
    rw [enc.injective ((Classical.choose_spec hex).trans hnil.symm)]
  obtain ⟨hcomp, -⟩ := bennett73TM_spec tm emptyAns ha hempty
  let tn := t (enc a).length
  let sn := s (enc a).length
  have ht_bd : (4 * W + 5) * (2 * (c * (tn + 1)) + 2) + 6 ≤
      ((8 * W + 10) * c + 2 * W * c + c + 1) * tn +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) :=
    Nat.le.intro (k := (2 * W * c + c + 1) * tn + 2 * W * (c + 1) + c + 2) (by ring)
  have hs_bd : c * (sn + 1) + W * (2 * (c * (tn + 1)) + 2) + 2 ≤
      ((8 * W + 10) * c + 2 * W * c + c + 1) * (tn + sn) +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) :=
    Nat.le.intro (k := ((8 * W + 10) * c + c + 1) * tn +
      ((8 * W + 10) * c + 2 * W * c + 1) * sn + (8 * W + 10) * (c + 1) + 6) (by ring)
  exact ⟨hcomp.1, hcomp.2.1.mono ht_bd, hcomp.2.2.mono hs_bd⟩

/-- **Bennett (1973) reversible deterministic time**: `RevDTIME enc t = DTIME enc t`
[Bennett1973]. -/
theorem RevDTIME_eq_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    RevDTIME enc t = DTIME enc t := by
  refine Set.Subset.antisymm RevDTIME_subset_DTIME fun A hA => ?_
  have h1 : A ∈ RevTISP enc t (fun n => t n + t n) :=
    TISP_subset_RevTISP_timeSpace (DTIME_subset_TISP hA)
  exact RevTISP_mono_of_le_mul_add (C := 2) (fun n => by omega) (fun n => by omega) h1

end Cslib.Complexity
