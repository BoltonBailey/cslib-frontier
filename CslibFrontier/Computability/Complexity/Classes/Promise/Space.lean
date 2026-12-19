/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space.Randomized

/-!
# Parametric promise probabilistic space classes (`PromiseBPSPACE`, `PromisePrSPACE`)

Defines parametric bounded-error and unbounded-error promise probabilistic space classes on native
multi-tape probabilistic Turing machines (`Turing.MultiTapePTM`, read-once fair coins, every branch
halting within space `c * (s n + 1)` on encoded inputs of length `n`), together with their
logarithmic-space specializations `PromiseBPL` and `PromisePL` ([KouckyMertzPyneSami2025], §3).

## Main definitions

* `Cslib.Complexity.PromiseBPSPACE`, `Cslib.Complexity.PromiseBPL`: bounded-error (`≥ 2 / 3` vs.
  `≤ 1 / 3`) promise probabilistic space and logarithmic space.
* `Cslib.Complexity.PromisePrSPACE`, `Cslib.Complexity.PromisePL`: unbounded-error (strict majority
  vs. non-strict majority) promise probabilistic space and logarithmic space.

## Main results

* `Cslib.Complexity.ofSet_mem_PromisePrSPACE`: a decision problem belongs to `PromisePrSPACE` iff
  it belongs to `PrSPACE`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3, Theorem 7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {s : ℕ → ℕ}

/-- **Parametric promise bounded-error probabilistic space `PromiseBPSPACE enc s`**: every encoded
input halts in space `c * (s |enc a| + 1)`, with acceptance `≥ 2 / 3` on `Q.yes` and `≤ 1 / 3` on
`Q.no` ([KouckyMertzPyneSami2025], §3, Theorem 7). -/
@[expose] def PromiseBPSPACE (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (PromiseProblem α) :=
  {Q | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (s (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ Q.yes → 2 * 2 ^ t ≤ 3 * M.acceptCoins (enc a) t) ∧
        (a ∈ Q.no → 3 * M.acceptCoins (enc a) t ≤ 2 ^ t)}

/-- Promise bounded-error logarithmic space `PromiseBPL := PromiseBPSPACE enc Nat.log2`. -/
abbrev PromiseBPL (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseBPSPACE enc Nat.log2

/-- **Parametric promise unbounded-error probabilistic space `PromisePrSPACE enc s`**: every
encoded input halts in space `c * (s |enc a| + 1)`, with strict-majority acceptance on `Q.yes`
and non-strict-majority acceptance on `Q.no` ([KouckyMertzPyneSami2025], §3, Theorem 7). -/
@[expose] def PromisePrSPACE (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (PromiseProblem α) :=
  {Q | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (s (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ Q.yes → 2 ^ t < 2 * M.acceptCoins (enc a) t) ∧
        (a ∈ Q.no → 2 * M.acceptCoins (enc a) t ≤ 2 ^ t)}

/-- Promise unbounded-error logarithmic space `PromisePL := PromisePrSPACE enc Nat.log2`. -/
abbrev PromisePL (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromisePrSPACE enc Nat.log2

/-- A decision problem lies in `PromisePrSPACE` iff it lies in `PrSPACE`. -/
@[simp] theorem ofSet_mem_PromisePrSPACE {A : Set α} :
    PromiseProblem.ofSet A ∈ PromisePrSPACE enc s ↔ A ∈ PrSPACE enc s := by
  simp only [PromisePrSPACE, PrSPACE, PromiseProblem.ofSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
  refine exists_congr fun k => exists_congr fun State => exists_congr fun _ =>
    exists_congr fun M => exists_congr fun c => forall_congr' fun a =>
      and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨hy, fun hgt => ?_⟩
    by_contra hna
    have := hn hna
    omega
  · intro h
    refine ⟨h.mp, fun hna => ?_⟩
    by_contra hgt
    exact hna (h.mpr (by omega))

end Cslib.Complexity
