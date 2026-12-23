/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow

/-!
# One group of the list of a candidate row, step by step

The position with number `o` in the list after group `j` of a candidate row
(`Cslib.RowCompression.CandidateRow.pos`) is that of the candidate number `o` among the kept
candidates of group `j`, if it is a representative. That candidate is either an entry `c` of the
list before the group or a term `e` of the group. This file names that step
(`Cslib.RowCompression.CandidateRow.route`) and shows that it is undone by counting: the number
`o` is the number of kept candidates below the candidate. So a program that walks from a position
of the last list down to the term that supplied it, one group at a time, can walk back without
storing the numbers it passed.

## Main definitions

* `Cslib.RowCompression.CandidateRow.route`: the entry of the old list or the term behind a
  number of the new list.
* `Cslib.RowCompression.CandidateRow.unroute`: the candidate of an entry or a term.

## Main results

* `Cslib.RowCompression.CandidateRow.pos_succ_eq_route`: the positions of the new list through
  the step.
* `Cslib.RowCompression.CandidateRow.route_eq_some_iff`: the step and its inverse, by counting.
* `Cslib.RowCompression.CandidateRow.route_inj`: different numbers take different steps.
-/

public section

namespace Cslib.RowCompression.CandidateRow

open Finset

variable {ι : Type*} {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (n : ℕ → ℕ)

/-- The candidate `c` of group `j` as an entry of the old list (`.inl c`) or as a term of the
group (`.inr e`). -/
def split (j c : ℕ) : ℕ ⊕ ℕ :=
  if c < oldLen n j then .inl c else .inr (c - oldLen n j)

/-- The candidate of group `j` of an entry of the old list or of a term. -/
@[expose] def unroute (j : ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl c => c
  | .inr e => oldLen n j + e

/-- **One step of the list of a candidate row**: the number `o` of the list after group `j` names
the kept candidate number `o` of the group, as an entry of the old list or a term. -/
noncomputable def route (j o : ℕ) : Option (ℕ ⊕ ℕ) :=
  (nthCand (X.count n j) (fun c => X.keep j c = true) o).map (split n j)

variable {X n}

theorem unroute_split (j c : ℕ) : unroute n j (split n j c) = c := by
  unfold split
  split_ifs with h
  · rfl
  · simp only [unroute]
    omega

/-- A candidate is split as `r` exactly if it is `unroute r` and an old entry lies in the old
list. -/
theorem split_eq_iff {j c : ℕ} {r : ℕ ⊕ ℕ} :
    split n j c = r ↔ c = unroute n j r ∧ ∀ c', r = .inl c' → c' < oldLen n j := by
  constructor
  · rintro rfl
    refine ⟨(unroute_split j c).symm, fun c' h => ?_⟩
    unfold split at h
    split_ifs at h with hc
    · cases h
      exact hc
  · rintro ⟨rfl, hr⟩
    cases r with
    | inl c' =>
      simp only [unroute, split, hr c' rfl, ↓reduceIte]
    | inr e =>
      have : ¬ oldLen n j + e < oldLen n j := by omega
      simp [unroute, split, this]

/-- The candidates of a group through the split: an old entry has the position of the old list,
a term has its endpoint. -/
theorem cand_eq_split (j c : ℕ) :
    X.cand n j c = (split n j c).elim (X.pos n j) (X.term j) := by
  unfold cand candPos split
  split_ifs <;> rfl

/-- **The positions of the new list through the step**: the number `o` has the position of its
candidate if that is a representative. -/
theorem pos_succ_eq_route (j o : ℕ) :
    X.pos n (j + 1) o = (X.route n j o).bind fun r => X.repPos n j (unroute n j r) := by
  rw [pos_succ, route, Option.bind_map]
  congr 1
  funext c
  rw [Function.comp_apply, unroute_split]

/-- **The step and its inverse**: the number `o` steps to `r` exactly if the candidate of `r` is
below the number of candidates and kept, an old entry lies in the old list, and `o` kept
candidates lie below that of `r`. -/
theorem route_eq_some_iff {j o : ℕ} {r : ℕ ⊕ ℕ} :
    X.route n j o = some r ↔ unroute n j r < X.count n j ∧ X.keep j (unroute n j r) = true ∧
      (∀ c, r = .inl c → c < oldLen n j) ∧
      #{c ∈ range (unroute n j r) | X.keep j c = true} = o := by
  simp only [route, Option.map_eq_some_iff, nthCand_eq_some_iff, split_eq_iff,
    filter_congr_decidable _ _ fun _ => Classical.propDecidable _]
  constructor
  · rintro ⟨c, ⟨hc, hk, rfl⟩, rfl, hr⟩
    exact ⟨hc, hk, hr, rfl⟩
  · rintro ⟨hc, hk, hr, rfl⟩
    exact ⟨_, ⟨hc, hk, rfl⟩, rfl, hr⟩

/-- **Different numbers take different steps.** -/
theorem route_inj {j o o' : ℕ} {r : ℕ ⊕ ℕ} (h : X.route n j o = some r)
    (h' : X.route n j o' = some r) : o = o' :=
  (route_eq_some_iff.mp h).2.2.2.symm.trans (route_eq_some_iff.mp h').2.2.2

end Cslib.RowCompression.CandidateRow
