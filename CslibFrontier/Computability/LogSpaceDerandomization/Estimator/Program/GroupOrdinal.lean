/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupReads

/-!
# The old entries of a group, read by ordinal

A group of the clamped row (`ClampedRowDigits.iterate`) reads, at the representative of each of
its candidates, the entry of the list before the group (`ClampedRowDigits.lookup`). This file
names that read (`encodedOldEntry`) and the candidates behind it (`encodedCand`), with the
representatives of `ClampedRowDigits.representatives` (made public here, so that the old entries
share the representative selection of `iterate`).

**The ordinal lemma** (`encodedOldEntry_eq`): the candidates are the list before the group,
of length `n`, followed by the new terms. At a representative `c' < n` no smaller candidate has
the position of `c'`, so the lookup finds `c'` itself, and the old entry is the updated entry of
the previous group at the ordinal `c'`. A representative `c' ≥ n` has no old position, so its old
entry is the default of the previous group for the signal `0` (zero before the first group), and
zero for the signal `1`. So the old entries are read by ordinal, and a procedure computing them
need not hold an endpoint.

The candidates are not exposed; `encodedCand_oldLen_add` unfolds them at the new terms: the
candidate `n + e` is the endpoint of the descriptor `e`, so it is a candidate `y` exactly when the
descriptor `e` ends at the value of `y` (`encodedCand_oldLen_add_eq_some_iff`, for endpoints
below `P`).

## Main definitions

* `encodedCand`, `encodedOldEntry`, `encodedDefault`: the candidates, the old entries and the
  default digits of a group.

## Main results

* `encodedOldEntry_eq`: the ordinal lemma.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- The candidates of the group `j`: the list before the group, followed by the new terms. -/
noncomputable def encodedCand (j : ℕ) : ℕ → Option (ZMod P) :=
  candPos (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).position
    ((encodedCandidateRow read p N τ M σ x).term j)

/-- **The old entry** at the representative of the candidate `c'` of the group `j`: the entry of
the list before the group, or the default; zero without a representative. -/
noncomputable def encodedOldEntry (j c' : ℕ) (ν : Fin 2) : ℕ → Dig :=
  ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
    (encodedCandidateRow read p N τ M σ x) concreteParams.K M j c').elim (fun _ => zeroDig) fun y =>
    (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).lookup
      (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) y ν

/-- The default digits after the group `j`. -/
noncomputable def encodedDefault (j : ℕ) : ℕ → Dig :=
  (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (j + 1)).defaultDigit

/-- The new term `e` of the group `j` is the candidate after the list before the group (the
interface of `encodedCand`). -/
theorem encodedCand_oldLen_add (j e : ℕ) :
    encodedCand read p N ζBits ηBits c margin τ M σ x j
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e) =
      (encodedCandidateRow read p N τ M σ x).term j e := by
  simp only [encodedCand, candPos, Nat.not_lt.mpr (Nat.le_add_right _ e), ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- **The endpoint test as a comparison of candidates.** The new term `n + e` of the group `j`,
for the length `n` of the list before the group, is the candidate `y` exactly when the descriptor
`e` ends at the value of `y`, if its endpoints are below `P`. -/
theorem encodedCand_oldLen_add_eq_some_iff (j e : ℕ) (y : ZMod P)
    (hlt : ∀ v, (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint
      read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
      read.position x.val = some v → v < P) :
    encodedCand read p N ζBits ηBits c margin τ M σ x j
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j + e) = some y ↔
      (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint
        read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
        read.position x.val = some y.val := by
  simp only [encodedCand_oldLen_add, encodedCandidateRow, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hv, ZMod.val_natCast_of_lt (hlt v hv)]
  · intro h
    exact ⟨y.val, h, ZMod.natCast_zmod_val y⟩

open Classical in
/-- **The ordinal lemma.** The old entry at a representative `c'` below the length of the list
before the group is the updated entry of the previous group at the ordinal `c'`: no smaller old
candidate has its position. A later representative has no old position: its entry is the
default of the previous group for the signal `0`, and zero otherwise (zero also before the first
group). So the old entries are read by ordinal, never by endpoint. -/
theorem encodedOldEntry_eq (j c' : ℕ) (ν : Fin 2) :
    encodedOldEntry read p N ζBits ηBits c margin τ M σ x j c' ν =
      if IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c' then
        if c' < CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j then
          encodedUpdatedEntry read p N ζBits ηBits c margin τ M σ x (j - 1) c' ν
        else if ν = 0 ∧ 0 < j then encodedDefault read p N ζBits ηBits c margin τ M σ x (j - 1)
        else fun _ => zeroDig
      else fun _ => zeroDig := by
  have hrep : (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
      (encodedCandidateRow read p N τ M σ x) concreteParams.K M j = fun c' =>
        if IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c' then
          encodedCand read p N ζBits ηBits c margin τ M σ x j c' else none := rfl
  unfold encodedOldEntry
  rw [hrep]
  beta_reduce
  by_cases hr : IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c'
  swap
  · simp only [hr, ↓reduceIte, Option.elim_none]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hr.1
  simp only [hr, ↓reduceIte, hy, Option.elim_some]
  have hpos : ∀ i < CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j,
      (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).position i =
        encodedCand read p N ζBits ηBits c margin τ M σ x j i := fun i hi => by
    simp only [encodedCand, candPos, hi, ↓reduceIte]
  by_cases hc : c' < CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j
  · have hj : 0 < j := Nat.pos_of_ne_zero fun h => by
      simp [h, CandidateRow.oldLen] at hc
    simp only [hc, ↓reduceIte, ClampedRowDigits.lookup, encodedUpdatedEntry,
      Nat.sub_add_cancel hj, hpos c' hc, hy, Option.elim_some]
    generalize h : List.find? _ (List.range _) = o
    rcases o with _ | k
    · have := List.find?_eq_none.mp h c' (List.mem_range.2 hc)
      simp [hpos c' hc, hy] at this
    · rfl
  · simp only [hc, ↓reduceIte, ClampedRowDigits.lookup]
    generalize h : List.find? _ (List.range _) = o
    rcases o with _ | k
    · rcases j with _ | j
      · fin_cases ν <;> simp [encodedGroupDigits, ClampedRowDigits.iterate_zero]
      · fin_cases ν <;> simp [encodedDefault]
    · have hk := List.mem_range.1 (List.mem_of_find?_eq_some h)
      have := List.find?_some h
      simp only [decide_eq_true_eq, hpos k hk, ← hy] at this
      exact absurd this (hr.2 k (by omega))

end Task

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
