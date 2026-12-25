/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedUpdateDigits

/-!
# Signed-digit states of the compressed row

Starting from an empty list, each group computes its representatives, the retention bits from
finite prefixes of the sizes and the cutoff, and the digits of the next default and entries.
The old entry at an endpoint omitted from the list is read from the default digits. This file
specifies these digits group by group; no procedure computes them here.

## Main definitions

* `ClampedRowDigits.iterate`: the retained positions and the digits of the clamped row before a
  group, from the digits of the increments.
* `ClampedRowDigits.candidateRow`: a candidate row with the retention bits of `iterate`.
* `ClampedRowDigits.representatives`: the representatives of the candidates of a group.

## Main results

* `ClampedRowDigits.iterate_spec`: every generated retention bit passes the group's test, and the
  digits represent the clamped row and its default.
* `ClampedRowDigits.iterate_congr`: the digits and the retention bits read only the enumeration of
  the candidate row.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream NormalizedMoments

/-- A compressed row's retained positions, explicit coordinate digits and default digits.
The coordinates are indexed by endpoint and are read only at retained positions. -/
structure ClampedRowDigits (ι : Type*) where
  /-- The endpoint at a retained ordinal, with holes. -/
  position : ℕ → Option ι
  /-- The digits of the entries. -/
  coordinate : ι → Fin 2 → ℕ → Dig
  /-- The digits of the default. -/
  defaultDigit : ℕ → Dig

namespace ClampedRowDigits

variable {ι : Type*}

open Classical in
/-- Read the coordinates of the first of the `count` retained positions at the endpoint `y`, or
the default entry, with second signal zero, if no such position exists. -/
@[expose] noncomputable def lookup (x : ClampedRowDigits ι) (count : ℕ) (y : ι) :
    Fin 2 → ℕ → Dig :=
  match (List.range count).find? fun i => decide (x.position i = some y) with
  | none => fun signal => if signal = 0 then x.defaultDigit else fun _ => zeroDig
  | some _ => x.coordinate y

/-- **A lookup reads the row.** If the first `count` retained positions list the row, with the
default entry `z` elsewhere, and the coordinate and default digits represent the listed entries
and `z` in the unit `R`, then the looked-up digits represent the row. -/
theorem lookup_value (x : ClampedRowDigits ι) {mask : Finset ι}
    {row : ι → Fin 2 → ℝ} {z R : ℝ} {count : ℕ}
    (hlist : PosList mask z row count x.position)
    (hentry : ∀ i < count, ∀ {y}, x.position i = some y → ∀ ν,
      R * streamVal (fun t => (x.coordinate y ν t).val) = row y ν)
    (hdefault : R * streamVal (fun t => (x.defaultDigit t).val) = z)
    (y : ι) (ν : Fin 2) :
    R * streamVal (fun t => (x.lookup count y ν t).val) = row y ν := by
  classical
  unfold lookup
  cases h : (List.range count).find? (fun i => decide (x.position i = some y)) with
  | none =>
    have hy : row y = defaultEntry z := hlist.cover y fun i hi he =>
      (List.find?_eq_none.mp h i (List.mem_range.mpr hi)) (decide_eq_true he)
    rw [hy]
    by_cases hν : ν = 0
    · simpa only [defaultEntry, hν, ↓reduceIte] using hdefault
    · simp [defaultEntry, hν, streamVal, zeroDig]
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    exact hentry i hi (by simpa only [decide_eq_true_eq] using List.find?_some h) ν

variable {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
  (K b ηBits M : ℕ) (increment : ℕ → ι → Fin 2 → ℕ → Dig)

open Classical in
/-- The representatives of the group `j`: the candidates (the retained positions of `x`, followed
by the new terms of `X`) at the candidates that are representatives (`IsRep`), and none
elsewhere. -/
@[expose] noncomputable def representatives (x : ClampedRowDigits ι) (j : ℕ) : ℕ → Option ι :=
  let cand := candPos (CandidateRow.oldLen (compatibleCapacity K (groups M)) j) x.position
    (X.term j)
  fun c => if IsRep cand c then cand c else none

/-- The input digits of a group from the preceding clamped row and the increment digits. -/
@[expose] noncomputable def input (x : ClampedRowDigits ι) (K M j : ℕ)
    (increment : ι → Fin 2 → ℕ → Dig) : RetentionInputDigits ι :=
  RetentionInputDigits.ofClamped j (dyadicSlack (groups M) j)
    (x.lookup (CandidateRow.oldLen (compatibleCapacity K (groups M)) j))
    increment x.defaultDigit

private noncomputable def keep (x : ClampedRowDigits ι) (j c : ℕ) : Bool :=
  let n := compatibleCapacity K (groups M)
  let d := dyadicSlack (groups M) j
  let r := x.representatives X K M j
  let v := x.input K M j (increment j)
  v.retains r (n j) (X.count n j) b ηBits d c

/-- **The digits of the clamped row before group `j`**, from the digits of the increments, with
capacities `compatibleCapacity K (groups M)` and clamp exponent `b`. Only the enumeration of `X`
is read; the retention bits are computed by `RetentionInputDigits.retains`. -/
noncomputable def iterate : ℕ → ClampedRowDigits ι
  | 0 => ⟨fun _ => none, fun _ _ _ => zeroDig, fun _ => zeroDig⟩
  | j + 1 =>
    let x := iterate j
    let n := compatibleCapacity K (groups M)
    let d := dyadicSlack (groups M) j
    let r := x.representatives X K M j
    let v := x.input K M j (increment j)
    let floor := retentionFloorDigit b ηBits d
    ⟨nthPos (X.count n j) (fun c => x.keep X K b ηBits M increment j c = true) r,
      v.clampedEntryDigits floor r (n j) K (X.count n j) d,
      v.clampedDefaultDigits floor r (n j) K (X.count n j) d⟩

/-- Before the first group, the clamped row has no retained position and zero digits. -/
theorem iterate_zero : iterate X K b ηBits M increment 0 =
    ⟨fun _ => none, fun _ _ _ => zeroDig, fun _ => zeroDig⟩ := by
  rw [iterate]

/-- The candidate row `X` with the retention bits computed by `iterate`. -/
noncomputable def candidateRow : CandidateRow mask Δ :=
  { X with keep := fun j c =>
      (iterate X K b ηBits M increment j).keep X K b ηBits M increment j c }

/-- The generated candidate row keeps the enumeration of `X`. -/
theorem candidateRow_eq :
    let Y := candidateRow X K b ηBits M increment
    Y = { X with keep := Y.keep } := by
  unfold candidateRow
  rfl

private theorem representatives_eq {x : ClampedRowDigits ι} {Y : CandidateRow mask Δ}
    {j : ℕ} (ht : X.term = Y.term)
    (h : x.position = Y.pos (compatibleCapacity K (groups M)) j) :
    x.representatives X K M j = Y.repPos (compatibleCapacity K (groups M)) j := by
  have hc : candPos (CandidateRow.oldLen (compatibleCapacity K (groups M)) j) x.position
      (X.term j) = Y.cand (compatibleCapacity K (groups M)) j := by
    rw [h, ht]
    rfl
  unfold representatives CandidateRow.repPos
  rw [hc]

/-- Every list of `iterate` is the retained list of the generated candidate row, with the same
ordinals and holes. -/
theorem iterate_position (j : ℕ) :
    (iterate X K b ηBits M increment j).position =
      (candidateRow X K b ηBits M increment).pos (compatibleCapacity K (groups M)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let Y := candidateRow X K b ηBits M increment
    let n := compatibleCapacity K (groups M)
    have hrep := representatives_eq X K M (Y := Y) (j := j) rfl ih
    funext o
    rw [CandidateRow.pos_succ]
    change nthPos (X.count n j) (fun c => Y.keep j c = true)
      ((iterate X K b ηBits M increment j).representatives X K M j) o = _
    rw [hrep]
    rfl

/-- The generated retention bits are those of `RetentionInputDigits.retains` on the
representatives of the generated candidate row. -/
theorem candidateRow_keep (j c : ℕ) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    let x := iterate X K b ηBits M increment j
    let v := x.input K M j (increment j)
    Y.keep j c = v.retains (Y.repPos n j) (n j) (Y.count n j) b ηBits (dyadicSlack (groups M) j)
      c := by
  intro n Y x v
  have hrep := representatives_eq X K M (Y := Y) (j := j) rfl
    (iterate_position X K b ηBits M increment j)
  change x.keep X K b ηBits M increment j c = _
  rw [keep, hrep]
  rfl

/-- **The digits of the clamped row represent it.** If the increment digits represent the
increments in the groups' clamp units, every generated retention bit passes the group's test,
and after `j` groups the coordinate digits of every endpoint, listed or not, the looked-up
entries and the default digits represent the clamped state in the previous clamp unit. -/
theorem iterate_spec (hK : 0 < K)
    (hΔ : ∀ j < groups M, ∀ y i, |Δ j y i| ≤ clampRange b M j)
    (hinc : ∀ j < groups M, ∀ y i,
      clampRange b M j * streamVal (fun t => (increment j y i t).val) = Δ j y i) :
    let n := compatibleCapacity K (groups M)
    let ρ := dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) (groups M)
    let R := clampRange b M
    let Y := candidateRow X K b ηBits M increment
    ∀ j ≤ groups M,
      let a := CandidateRow.state mask n (fun _ => K) ρ R Δ j
      let x := iterate X K b ηBits M increment j
      (∀ i < j, Y.Tests n (fun _ => K) ρ R i) ∧
        (∀ y i, R (j - 1) * streamVal (fun t =>
          (x.lookup (CandidateRow.oldLen n j) y i t).val) = a.row y i) ∧
        R (j - 1) * streamVal (fun t => (x.defaultDigit t).val) = a.defaultValue ∧
        ∀ y i, R (j - 1) * streamVal (fun t => (x.coordinate y i t).val) = a.row y i := by
  classical
  intro n ρ R Y j hj
  have hn (i : ℕ) : 0 < n i := hK.trans_le (compatibleCapacity_bounds K (groups M) i).1
  have hR (i : ℕ) : 0 ≤ R i := pow_nonneg zero_le_two _
  induction j with
  | zero =>
    simp [iterate, CandidateRow.oldLen, lookup, streamVal, zeroDig, clampedIterate]
  | succ j ih =>
    have hj' : j < groups M := hj
    obtain ⟨ht, hw, hz, -⟩ := ih hj'.le
    let x := iterate X K b ηBits M increment j
    let v := x.input K M j (increment j)
    let floor := retentionFloorDigit b ηBits (dyadicSlack (groups M) j)
    have hρ : |ρ j| ≤ 1 := by
      rw [abs_of_nonneg (dyadicFloor_nonneg (by positivity) ..)]
      linarith [dyadicFloor_le_scale_div (by positivity : (0 : ℝ) ≤ (2 ^ ηBits)⁻¹) (groups M) j,
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := ηBits))]
    obtain ⟨hv, hvz⟩ := RetentionInputDigits.ofClamped_values
      (mask := mask) (n := n) (K := fun _ => K) (ρ := ρ) (b := b) hj'
      (x.lookup (CandidateRow.oldLen n j)) (increment j) x.defaultDigit (hΔ j hj')
      (fun _ => hw) (fun _ => hz) (hinc j hj')
    have hfloor := retentionFloorDigit_value b ηBits (groups M) j
    have htest : Y.Tests n (fun _ => K) ρ R j := v.tests_of_retains Y b ηBits hn (hΔ j hj') ht hv
      hvz fun c _ => candidateRow_keep X K b ηBits M increment j c
    have htests (i : ℕ) (hi : i < j + 1) : Y.Tests n (fun _ => K) ρ R i :=
      (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (ht i) fun h => h ▸ htest
    have hrep := representatives_eq X K M (Y := Y) (j := j) rfl
      (iterate_position X K b ηBits M increment j)
    let next := iterate X K b ηBits M increment (j + 1)
    have hnext (y : ι) (i : Fin 2) :
        R j * streamVal (fun t => (next.coordinate y i t).val) =
          (CandidateRow.state mask n (fun _ => K) ρ R Δ (j + 1)).row y i := by
      simp only [next, iterate, hrep]
      exact v.clampedEntryDigits_value floor Y b hn hK ht (hΔ j hj') hρ y i hv hvz hfloor
    have hd : R j * streamVal (fun t => (next.defaultDigit t).val) =
        (CandidateRow.state mask n (fun _ => K) ρ R Δ (j + 1)).defaultValue := by
      change R j * streamVal (fun t => (v.clampedDefaultDigits floor (x.representatives X K M j)
        (n j) K (X.count n j) (dyadicSlack (groups M) j) t).val) = _
      have h := v.clampedDefaultDigits_value floor Y b hn hK ht (hΔ j hj') hρ hv hvz hfloor
      rwa [hrep]
    have hl := Y.posList hn hR (j + 1) htests
    rw [← (iterate_position X K b ηBits M increment (j + 1) : next.position = _)] at hl
    exact ⟨htests, next.lookup_value hl (fun _ _ _ _ => hnext _) hd, hd, hnext⟩

/-- `iterate` reads only the enumeration of its candidate row. -/
theorem iterate_congr {s s' : Finset ι} {Δ Δ' : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow s Δ) (Y : CandidateRow s' Δ')
    (hc : X.terms = Y.terms) (ht : X.term = Y.term) (K b ηBits M : ℕ)
    (increment : ℕ → ι → Fin 2 → ℕ → Dig) :
    iterate X K b ηBits M increment = iterate Y K b ηBits M increment := by
  revert hc ht
  obtain ⟨terms, term, keep, -, -⟩ := X
  obtain ⟨terms', term', keep', -, -⟩ := Y
  rintro ⟨⟩ ⟨⟩
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate, iterate, ih]
    rfl

end ClampedRowDigits

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
