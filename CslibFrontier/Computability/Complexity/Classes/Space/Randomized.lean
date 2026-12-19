/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.Basic
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification

/-!
# Parametric randomized space classes (`RPSPACE` and `BPSPACE`)

Parametric fair-coin space classes on native multi-tape probabilistic Turing machines
(`Turing.MultiTapePTM`, read-once fair coins, every branch halting within space `c * (s n + 1)` on
encoded inputs of length `n`), generalizing `Cslib.Complexity.RL` and `Cslib.Complexity.BPL`
(`CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized`) to arbitrary space bounds
`s : ℕ → ℕ` [SaksZhou1999], [Hoza2022].

* `Cslib.Complexity.RPSPACE enc s`: one-sided error (members accepted on at least `1 / 2` of coin
  strings of a halting length `t`, non-members on `0`).
* `Cslib.Complexity.BPSPACE enc s`: bounded two-sided error (members accepted on at least `2 / 3`
  of coin strings, non-members on at most `1 / 3`).
* `Cslib.Complexity.PrSPACE enc s`: unbounded two-sided error (members accepted on strictly more
  than `1 / 2` of coin strings, non-members on at most `1 / 2`), generalizing `Cslib.Complexity.PL`.

At `s = Nat.log2`, these definitions agree definitionally with `RL`, `BPL`, and `PL`
(`Cslib.Complexity.RPSPACE_log2_eq_RL`, `Cslib.Complexity.BPSPACE_log2_eq_BPL`,
`Cslib.Complexity.PrSPACE_log2_eq_PL`). Deterministic
space embeds into one-sided randomized space (`Cslib.Complexity.DSPACE_subset_RPSPACE`), two-run
amplification via `Turing.MultiTapePTM.orElse` embeds one-sided into bounded two-sided error
(`Cslib.Complexity.RPSPACE_subset_BPSPACE`), and one-sided randomized space embeds into
nondeterministic space (`Cslib.Complexity.RPSPACE_subset_NSPACE`). (Whether
`BPSPACE enc s ⊆ NSPACE enc s` holds in general is open, matching `BPL ⊆ NL`.)

## Main definitions

* `Cslib.Complexity.RPSPACE`: parametric one-sided-error randomized space.
* `Cslib.Complexity.BPSPACE`: parametric bounded two-sided-error randomized space.
* `Cslib.Complexity.PrSPACE`: parametric unbounded-error probabilistic space.

## Main results

* `Cslib.Complexity.DSPACE_subset_RPSPACE`, `Cslib.Complexity.RPSPACE_subset_BPSPACE`:
  deterministic and one-sided inclusions.
* `Cslib.Complexity.RPSPACE_subset_NSPACE`: one-sided randomized space is contained in `NSPACE`.
* `Cslib.Complexity.RPSPACE_mono_of_le_mul_add`, `Cslib.Complexity.BPSPACE_mono_of_le_mul_add`,
  `Cslib.Complexity.RPSPACE_mono`, `Cslib.Complexity.BPSPACE_mono`: monotonicity and absorption of
  affine constants.

## References

* [M. Saks, S. Zhou, *BP_H SPACE(S) ⊆ DSPACE(S^{3/2})*][SaksZhou1999]
* [W. Hoza, *Recent progress on derandomizing space-bounded computation*][Hoza2022]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.7][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {s s₁ s₂ : ℕ → ℕ}

/-- **One-sided-error randomized space `RPSPACE enc s`** on native `MultiTapePTM` (read-once fair
coins, every branch halting and visiting at most `c * (s n + 1)` work-tape cells on `enc a` of
length `n`, acceptance `≥ 1 / 2` for members and `0` for non-members) [SaksZhou1999]. -/
@[expose] def RPSPACE (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (s (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A → 2 ^ t ≤ 2 * M.acceptCoins (enc a) t) ∧
        (a ∉ A → M.acceptCoins (enc a) t = 0)}

/-- **Bounded two-sided-error randomized space `BPSPACE enc s`** on native `MultiTapePTM`
(read-once fair coins, every branch halting and visiting at most `c * (s n + 1)` work-tape cells on
`enc a` of length `n`, acceptance `≥ 2 / 3` for members and `≤ 1 / 3` for non-members)
[SaksZhou1999], [Hoza2022]. -/
@[expose] def BPSPACE (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (s (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A → 2 * 2 ^ t ≤ 3 * M.acceptCoins (enc a) t) ∧
        (a ∉ A → 3 * M.acceptCoins (enc a) t ≤ 2 ^ t)}

/-- `RPSPACE` at `Nat.log2` coincides with `RL`. -/
theorem RPSPACE_log2_eq_RL : RPSPACE enc Nat.log2 = RL enc := rfl

/-- `BPSPACE` at `Nat.log2` coincides with `BPL`. -/
theorem BPSPACE_log2_eq_BPL : BPSPACE enc Nat.log2 = BPL enc := rfl

/-- **Parametric unbounded-error probabilistic space `PrSPACE enc s`** on native `MultiTapePTM`
(read-once fair coins, every branch halting in space `c * (s |enc a| + 1)`, strict-majority
acceptance `2 ^ t < 2 * M.acceptCoins (enc a) t`), generalizing `Cslib.Complexity.PL`. -/
@[expose] def PrSPACE (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (s (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A ↔ 2 ^ t < 2 * M.acceptCoins (enc a) t)}

/-- `PrSPACE` at `Nat.log2` coincides definitionally with `PL`. -/
@[simp] theorem PrSPACE_log2_eq_PL : PrSPACE enc Nat.log2 = PL enc := rfl

/-- **Deterministic space is contained in one-sided randomized space**: a deterministic decider run
as a fair-coin machine ignores its coins and accepts members on all coin strings and non-members on
none. -/
theorem DSPACE_subset_RPSPACE : DSPACE enc s ⊆ RPSPACE enc s := by
  rintro A ⟨c₁, c₂, t, hA⟩
  obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hfA⟩ := decidableInTimeAndSpace_iff.mp hA
  refine ⟨k, State, hfin, MultiTapePTM.ofDeterministic tm, c₁ + c₂, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, -, hspace⟩ := htm a
  rw [MultiTapePTM.toNTM_ofDeterministic]
  have hspace' : tm.toMultiTapeNTM.RunsInSpace (enc a) ((c₁ + c₂) * (s (enc a).length + 1)) :=
    hspace.mono (by dsimp only; nlinarith)
  have hacc := acceptCoins_ofDeterministic_of_halted tm hhalt hout
  refine ⟨hspace', u, MultiTapeTM.runsInTime_of_halted hhalt, fun ha => ?_, fun ha => ?_⟩
  · simp only [hacc, (hfA a).mp ha, ↓reduceIte]
    omega
  · simp [hacc, mt (hfA a).mpr ha]

/-- **One-sided randomized space is contained in bounded two-sided randomized space**: running an
`RPSPACE` machine twice on independent coins via `MultiTapePTM.orElse` reduces one-sided error on
members from `1 / 2` to `1 / 4 < 1 / 3` while keeping `0` acceptance on non-members. -/
theorem RPSPACE_subset_BPSPACE : RPSPACE enc s ⊆ BPSPACE enc s := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k + k + 1, _, inferInstance, M.orElse M, (k + k + 1) * (2 * c + 1), fun a => ?_⟩
  obtain ⟨hs, t, ht, hmem, hnot⟩ := hM a
  have hs' : (M.orElse M).toNTM.RunsInSpace (enc a)
      ((k + k + 1) * (2 * c + 1) * (s (enc a).length + 1)) := by
    refine (MultiTapePTM.runsInSpace_toNTM_orElse M M hs hs).mono ?_
    set L := s (enc a).length + 1
    have hL : 1 ≤ L := Nat.le_add_left 1 _
    rw [max_self, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  set T := t + ((enc a).length + 2 + t)
  have hT : (M.orElse M).toNTM.RunsInTime (enc a) T :=
    MultiTapePTM.runsInTime_toNTM_orElse M M ht ht
  have hprod := MultiTapePTM.acceptCoins_orElse M M ht ht
  have hpos : 0 < 2 ^ t * 2 ^ t := Nat.mul_pos (Nat.two_pow_pos t) (Nat.two_pow_pos t)
  have hle := (M.orElse M).acceptCoins_le (enc a) T
  refine ⟨hs', T, hT, fun ha => ?_, fun ha => ?_⟩
  · have h₁ : 2 * (2 ^ t - M.acceptCoins (enc a) t) ≤ 2 ^ t := by
      have := hmem ha
      have := M.acceptCoins_le (enc a) t
      omega
    have hrej : 4 * (2 ^ T - (M.orElse M).acceptCoins (enc a) T) ≤ 2 ^ T := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 4 * (2 ^ T - (M.orElse M).acceptCoins (enc a) T) * (2 ^ t * 2 ^ t)
          = (2 * (2 ^ t - M.acceptCoins (enc a) t)) *
              (2 * (2 ^ t - M.acceptCoins (enc a) t)) * 2 ^ T := by
            rw [Nat.mul_assoc, hprod]; ring
        _ ≤ 2 ^ t * 2 ^ t * 2 ^ T :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₁)
        _ = 2 ^ T * (2 ^ t * 2 ^ t) := by ring
    omega
  · rw [hnot ha, Nat.sub_zero, ← Nat.mul_comm (2 ^ T)] at hprod
    have hsub := Nat.eq_of_mul_eq_mul_right hpos hprod
    have := Nat.two_pow_pos T
    have hzero : (M.orElse M).acceptCoins (enc a) T = 0 := by dsimp only [T] at *; omega
    simp [hzero]

/-- **One-sided randomized space is contained in nondeterministic space**: the nondeterministic
view of an `RPSPACE` machine accepts members (which have at least one accepting coin string) and
rejects non-members (which have none). -/
theorem RPSPACE_subset_NSPACE : RPSPACE enc s ⊆ NSPACE enc s := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k, State, hfin, M.toNTM, c, c, fun a => ⟨?_, ?_⟩, fun a => ?_⟩
  · exact (hM a).1.mono (by rw [Nat.mul_add, Nat.mul_one])
  · obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
    rw [M.accepts_toNTM_iff ht]
    constructor
    · intro ha
      have := hmem ha
      have := Nat.two_pow_pos t
      omega
    · intro hpos
      by_contra ha
      rw [hnot ha] at hpos
      exact Nat.lt_irrefl 0 hpos
  · obtain ⟨t, ht, -⟩ := (hM a).2
    exact ⟨t, ht⟩

/-- `RPSPACE` absorbs multiplicative and additive constants in the space bound. -/
theorem RPSPACE_mono_of_le_mul_add {C : ℕ} (h : ∀ n, s₁ n ≤ C * s₂ n + C) :
    RPSPACE enc s₁ ⊆ RPSPACE enc s₂ := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k, State, hfin, M, c * (C + 1), fun a => ⟨(hM a).1.mono ?_, (hM a).2⟩⟩
  have := h (enc a).length
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (by nlinarith)

/-- `BPSPACE` absorbs multiplicative and additive constants in the space bound. -/
theorem BPSPACE_mono_of_le_mul_add {C : ℕ} (h : ∀ n, s₁ n ≤ C * s₂ n + C) :
    BPSPACE enc s₁ ⊆ BPSPACE enc s₂ := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k, State, hfin, M, c * (C + 1), fun a => ⟨(hM a).1.mono ?_, (hM a).2⟩⟩
  have := h (enc a).length
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (by nlinarith)

/-- `RPSPACE` is monotone in the space bound. -/
theorem RPSPACE_mono (h : ∀ n, s₁ n ≤ s₂ n) : RPSPACE enc s₁ ⊆ RPSPACE enc s₂ :=
  RPSPACE_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `BPSPACE` is monotone in the space bound. -/
theorem BPSPACE_mono (h : ∀ n, s₁ n ≤ s₂ n) : BPSPACE enc s₁ ⊆ BPSPACE enc s₂ :=
  BPSPACE_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

end Cslib.Complexity
