/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.Sylvester
public import CslibFrontier.Algorithms.Lean.BinPacking.Online
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Sylvester LP-Dual Lower-Bound Engine and `OnlinePacker` Bounds

Defines the reusable `SylvesterProfile` LP-dual abstraction unifying minimal-capacity
(`sylvesterCap k`) and arbitrary large-capacity (`C ≥ k * sylvesterPred k`) Sylvester streams,
proves the master LP-dual linear inequality (`SylvesterProfile.sum_weight_le_run`), exposes the
minimal-capacity stream API, and derives all parametric and concrete deterministic `OnlinePacker`
lower bounds (Yao `3/2`, Brown–Liang `217/141 > 1.536`, van Vliet `56029/36379 > 1.5401`, and
six-phase `386569703/250995257 > 1.5401474`).

## Main definitions

- `Cslib.Algorithms.Lean.BinPacking.SylvesterProfile`,
  `Cslib.Algorithms.Lean.BinPacking.SylvesterProfile.prefix`,
  `Cslib.Algorithms.Lean.BinPacking.SylvesterProfile.optBin`: generic `k`-phase Sylvester profile,
  prefix streams, and optimal bin templates.
- `Cslib.Algorithms.Lean.BinPacking.sylvesterPhase`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterPrefix`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterSuffix`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterOptBin`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterOptPacking`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterHasGe`: minimal-capacity stream API.

## Main results

- `Cslib.Algorithms.Lean.BinPacking.SylvesterProfile.sum_weight_le_run`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.exists_optimal_sylvester_lower_bound`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.exists_ratio_violation_of_lt_sylvester`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.exists_optimal_sylvester_of_ge_cap`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.exists_ratio_violation_sylvester_of_ge_cap`:
  parametric `k`-phase Sylvester LP-dual lower bounds.
- `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.yao_lower_bound_from_sylvester`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.brown_liang_lower_bound`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.van_vliet_lower_bound`,
  `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.van_vliet_six_phase_lower_bound`: concrete
  deterministic lower bounds and asymptotic ratio violations.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinPacking

public section

/-! ### 1. Generic Sylvester LP-Dual Profile Engine -/

/-- Generic item-size profile for the `k`-phase Sylvester LP-dual engine at capacity `C`. -/
structure SylvesterProfile (k C : ℕ) (sz : ℕ → ℕ) : Prop where
  /-- `sylvester i` copies of `sz i` exceed capacity `C`. -/
  cap_lt : ∀ i, i < k → C < sylvester i * sz i
  /-- Optimal phase-`p` bin feasibility. -/
  opt_le : ∀ p, p < k → sylvesterPred p * (∑ i ∈ Finset.Ico p k, sz i) ≤ C

/-- Smallest-first prefix of the `k`-phase stream for size profile `sz`, from phase `k - 1` down to
phase `p`. -/
@[expose] def SylvesterProfile.prefix (k : ℕ) (sz : ℕ → ℕ) (r p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t => List.replicate (sylvesterPred (k - 1) * r) (sz (k - 1 - t))

/-- Optimal bin template for `SylvesterProfile.prefix k sz r p`: `sylvesterPred p` copies of each
item size `sz i` (`p ≤ i < k`). -/
@[expose] def SylvesterProfile.optBin (k : ℕ) (sz : ℕ → ℕ) (p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t => List.replicate (sylvesterPred p) (sz (k - 1 - t))

private theorem profile_step_lt {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i + 1 < k) : sz (i + 1) * sylvesterPred i < sz i := by
  have hsingle : sz (i + 1) ≤ ∑ m ∈ Finset.Ico (i + 1) k, sz m :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.left_mem_Ico.mpr hi)
  have hle : sylvesterPred (i + 1) * sz (i + 1) ≤ C :=
    le_trans (Nat.mul_le_mul_left _ hsingle) (P.opt_le (i + 1) hi)
  have hlt : sylvester i * (sz (i + 1) * sylvesterPred i) < sylvester i * sz i := by
    have heq : sylvester i * (sz (i + 1) * sylvesterPred i) =
        sylvesterPred (i + 1) * sz (i + 1) := by
      rw [sylvesterPred_succ]
      ring
    exact heq ▸ lt_of_le_of_lt hle (P.cap_lt i (by omega))
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Adjacent size ratio inequality `sz (i + 1) * sylvesterPred i ≤ sz i`, derived from `cap_lt`
and `opt_le`. -/
theorem SylvesterProfile.step_le {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i + 1 < k) : sz (i + 1) * sylvesterPred i ≤ sz i :=
  Nat.le_of_lt (profile_step_lt P hi)

/-- Item sizes in a `SylvesterProfile` strictly decrease with phase index `i < k`, derived from
`cap_lt` and `opt_le`. -/
theorem SylvesterProfile.strictAnti {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i j : ℕ} (hij : i < j) (hjk : j < k) : sz j < sz i := by
  have hstep : ∀ m, m + 1 < k → sz (m + 1) < sz m := fun m hm =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (sylvesterPred_pos m)) (profile_step_lt P hm)
  induction j, hij using Nat.le_induction with
  | base => exact hstep i hjk
  | succ m _ ih => exact lt_trans (hstep m hjk) (ih (by omega))

private def profileWeight (k : ℕ) (sz : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if a = sz i then sylvesterIdxWeight k i else 0

private def profileSuffix (k : ℕ) (sz : ℕ → ℕ) (r p : ℕ) : List ℕ :=
  (List.range p).flatMap fun t => List.replicate (sylvesterPred (k - 1) * r) (sz (p - 1 - t))

private def profileHasGe (k : ℕ) (sz : ℕ → ℕ) (p a : ℕ) : Bool :=
  (List.range (k - p)).any fun t => decide (a = sz (p + t))

private theorem profile_sz_pos {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i < k) : 0 < sz i :=
  Nat.pos_of_mul_pos_left (a := sylvester i) (Nat.lt_of_le_of_lt (Nat.zero_le C) (P.cap_lt i hi))

private theorem profile_sz_le_cap {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i < k) : sz i ≤ C :=
  le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.left_mem_Ico.mpr hi))
    (le_trans (Nat.le_mul_of_pos_left _ (sylvesterPred_pos i)) (P.opt_le i hi))

private theorem profile_sz_inj {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i j : ℕ} (hi : i < k) (hj : j < k) (h : sz i = sz j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_gt (P.strictAnti hlt hj))
  · exact heq
  · exact absurd h (Nat.ne_of_lt (P.strictAnti hgt hi))

private theorem profile_sz_mul_weight_le {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {j i : ℕ} (hji : j ≤ i) (hik : i < k) :
    sz i * sylvesterIdxWeight k j ≤ sz j * sylvesterIdxWeight k i := by
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (sylvesterPred_pos m)
    have := P.step_le hik
    have := sylvesterIdxWeight_succ hik
    have := ih (by omega)
    nlinarith

private theorem profileWeight_sz {k C : ℕ} {sz : ℕ → ℕ} (P : SylvesterProfile k C sz)
    {i : ℕ} (hi : i < k) : profileWeight k sz (sz i) = sylvesterIdxWeight k i := by
  unfold profileWeight
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    have hneq : sz i ≠ sz j := fun h => hne (profile_sz_inj P hi (Finset.mem_range.mp hj) h).symm
    simp [hneq]
  · exact fun hi' => absurd (Finset.mem_range.mpr hi) hi'

private theorem profileWeight_eq_zero {k a : ℕ} {sz : ℕ → ℕ} (h : ∀ j < k, a ≠ sz j) :
    profileWeight k sz a = 0 :=
  Finset.sum_eq_zero fun j hj => by simp [h j (Finset.mem_range.mp hj)]

private theorem profileWeight_dvd_and_mul_le {k C p a : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) (hno : ∀ j, p < j → j < k → a ≠ sz j) :
    sylvesterIdxWeight k p ∣ profileWeight k sz a ∧
      sz p * profileWeight k sz a ≤ a * sylvesterIdxWeight k p := by
  by_cases hex : ∃ j, j < k ∧ a = sz j
  · rcases hex with ⟨j, hjk, rfl⟩
    have hjp : j ≤ p := Nat.le_of_not_lt fun hgt => hno j hgt hjk rfl
    rw [profileWeight_sz P hjk]
    exact ⟨sylvesterIdxWeight_dvd hjp hp, profile_sz_mul_weight_le P hjp hp⟩
  · rw [profileWeight_eq_zero fun j hj heq => hex ⟨j, hj, heq⟩]
    exact ⟨dvd_zero _, by simp⟩

private theorem sum_map_profileWeight_le {k C p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) {b : List ℕ} (hb : b.sum ≤ C)
    (hno : ∀ j, p < j → j < k → sz j ∉ b) :
    (b.map (profileWeight k sz)).sum ≤ sylvesterPred p * sylvesterIdxWeight k p := by
  have haux : ∀ l : List ℕ, (∀ j, p < j → j < k → sz j ∉ l) →
      sylvesterIdxWeight k p ∣ (l.map (profileWeight k sz)).sum ∧
        sz p * (l.map (profileWeight k sz)).sum ≤ l.sum * sylvesterIdxWeight k p := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨dvd_zero _, by simp⟩
    | cons a t ih =>
      intro hnot
      have ha := profileWeight_dvd_and_mul_le (a := a) P hp
        (fun j h1 h2 heq => hnot j h1 h2 (heq ▸ List.mem_cons_self))
      have ht := ih (fun j h1 h2 hm => hnot j h1 h2 (List.mem_cons_of_mem a hm))
      refine ⟨dvd_add ha.1 ht.1, ?_⟩
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add ha.2 ht.2
  rcases haux b hno with ⟨⟨q, hq⟩, hmul⟩
  have hw_pos := sylvesterIdxWeight_pos k p
  have hsz_pos := profile_sz_pos P hp
  have hcap := P.cap_lt p hp
  have hq_lt : q < sylvester p :=
    Nat.lt_of_mul_lt_mul_left (a := sz p * sylvesterIdxWeight k p) (by
      rw [hq] at hmul
      have := Nat.mul_le_mul_right (sylvesterIdxWeight k p) hb
      have := Nat.mul_lt_mul_of_pos_right hcap hw_pos
      linarith)
  have : q ≤ sylvesterPred p := by grind
  rw [hq, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ this

private theorem profileHasGe_eq_true_iff {k p a : ℕ} {sz : ℕ → ℕ} :
    profileHasGe k sz p a = true ↔ ∃ j, p ≤ j ∧ j < k ∧ a = sz j := by
  simp only [profileHasGe, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨t, ht, heq⟩ => ⟨p + t, Nat.le_add_right _ _, by omega, heq⟩,
    fun ⟨j, h1, h2, heq⟩ => ⟨j - p, by omega, ?_⟩⟩
  rw [show p + (j - p) = j by omega]
  exact heq

private theorem profilePrefix_zero_eq_append {k r p : ℕ} {sz : ℕ → ℕ} (hp : p ≤ k) :
    SylvesterProfile.prefix k sz r 0 =
      SylvesterProfile.prefix k sz r p ++ profileSuffix k sz r p := by
  unfold SylvesterProfile.prefix profileSuffix
  rw [show k - 0 = (k - p) + p by omega, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun t ht => ?_
  have := List.mem_range.mp ht
  congr 2
  omega

private theorem profileHasGe_eq_false_of_mem_suffix {k C r p a : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (ha : a ∈ profileSuffix k sz r p) :
    profileHasGe k sz p a = false := by
  simp only [profileSuffix, List.mem_flatMap, List.mem_range, List.mem_replicate] at ha
  rcases ha with ⟨t, ht, _, rfl⟩
  refine Bool.eq_false_iff.mpr fun htrue => ?_
  rcases profileHasGe_eq_true_iff.mp htrue with ⟨j, h1, h2, heq⟩
  have := profile_sz_inj P (by omega) h2 heq
  omega

/-- Every item in `SylvesterProfile.prefix k sz r p` fits in capacity `C`. -/
theorem SylvesterProfile.le_cap_of_mem_prefix {k C r p a : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (ha : a ∈ SylvesterProfile.prefix k sz r p) : a ≤ C := by
  simp only [SylvesterProfile.prefix, List.mem_flatMap, List.mem_range, List.mem_replicate] at ha
  rcases ha with ⟨t, ht, _, rfl⟩
  exact profile_sz_le_cap P (by omega)

private theorem sum_range_sub_eq_sum_Ico {k p : ℕ} (hp : p ≤ k) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.range (k - p), f (k - 1 - t) = ∑ i ∈ Finset.Ico p k, f i := by
  refine Finset.sum_bij (fun t _ => k - 1 - t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    have := Finset.mem_range.mp ht
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro t₁ ht₁ t₂ ht₂ h
    have := Finset.mem_range.mp ht₁
    have := Finset.mem_range.mp ht₂
    omega
  · intro i hi
    have := Finset.mem_Ico.mp hi
    exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩

private theorem count_flatMap_replicate (l : List ℕ) (m : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (l.flatMap fun t => List.replicate m (f t)).count x =
      m * (l.countP fun t => f t == x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.count_append, List.countP_cons, List.count_replicate, ih]
    by_cases h : f a = x <;> simp [h, Nat.mul_add, Nat.add_comm]

private theorem sum_profileOptBin_le {k C p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) :
    (SylvesterProfile.optBin k sz p).sum ≤ C := by
  have hsum : (SylvesterProfile.optBin k sz p).sum =
      sylvesterPred p * ∑ i ∈ Finset.Ico p k, sz i := by
    simp only [SylvesterProfile.optBin, List.flatMap_def, List.sum_flatten, List.map_map,
      Function.comp_def, List.sum_replicate, nsmul_eq_mul, Nat.cast_id,
      List.sum_map_range_eq_sum_range, ← Finset.mul_sum]
    rw [sum_range_sub_eq_sum_Ico (Nat.le_of_lt hp)]
  exact hsum ▸ P.opt_le p hp

/-- The replicated optimal bin template is a valid packing of `SylvesterProfile.prefix k sz r p`. -/
theorem SylvesterProfile.isPacking_optPacking {k C r p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) :
    IsPacking C (SylvesterProfile.prefix k sz r p)
      (List.replicate (sylvesterOptCount k r p) (SylvesterProfile.optBin k sz p)) := by
  refine IsPacking.of_replicate (sum_profileOptBin_le P hp) fun x => ?_
  simp only [SylvesterProfile.prefix, SylvesterProfile.optBin, sylvesterOptCount,
    count_flatMap_replicate]
  have hdvd := sylvesterPred_dvd_sylvesterPred (show p ≤ k - 1 by omega)
  have hmul : (sylvesterPred (k - 1) / sylvesterPred p) * r * sylvesterPred p =
      sylvesterPred (k - 1) * r := by
    rw [Nat.mul_right_comm, Nat.div_mul_cancel hdvd]
  rw [← Nat.mul_assoc, hmul]

private theorem profile_optCount_le_length {k C r p : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (hp : p < k) {Q : List (List ℕ)}
    (hQ : IsPacking C (SylvesterProfile.prefix k sz r p) Q) :
    sylvesterOptCount k r p ≤ Q.length := by
  have hcount_bin : ∀ b : List ℕ, b.sum ≤ C → b.count (sz p) ≤ sylvesterPred p := by
    intro b hsum
    have hle : b.count (sz p) * sz p ≤ b.sum := by
      clear hsum hQ
      induction b with
      | nil => simp
      | cons a t ih =>
        simp only [List.count_cons, List.sum_cons, beq_iff_eq]
        split_ifs with h
        · subst h
          linarith
        · linarith
    have := P.cap_lt p hp
    have := sylvesterPred_add_one p
    have := profile_sz_pos P hp
    nlinarith
  have htot := hQ.count_le_mul_length (sz p) hcount_bin
  have hpref : (SylvesterProfile.prefix k sz r p).count (sz p) = sylvesterPred (k - 1) * r := by
    rw [SylvesterProfile.prefix, count_flatMap_replicate]
    have h0 : (List.range (k - 1 - p)).countP (fun t => sz (k - 1 - t) == sz p) = 0 :=
      List.countP_eq_zero.mpr fun t ht heq => by
        have := List.mem_range.mp ht
        have := profile_sz_inj P (by omega) hp (beq_iff_eq.mp heq)
        omega
    rw [show k - p = (k - 1 - p) + 1 by omega, List.range_succ, List.countP_append, h0]
    simp [show k - 1 - (k - 1 - p) = p by omega]
  have hmul : sylvesterPred p * sylvesterOptCount k r p = sylvesterPred (k - 1) * r := by
    unfold sylvesterOptCount
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (sylvesterPred_dvd_sylvesterPred (by omega))]
  have := sylvesterPred_pos p
  nlinarith

private theorem sum_map_profileWeight_prefix_zero {k C : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) (r : ℕ) :
    ((SylvesterProfile.prefix k sz r 0).map (profileWeight k sz)).sum =
      sylvesterPred (k - 1) * r * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i := by
  simp only [SylvesterProfile.prefix, List.sum_map_flatMap, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id, List.sum_map_range_eq_sum_range, ← Finset.mul_sum]
  congr 1
  rw [sum_range_sub_eq_sum_Ico (Nat.zero_le k) (fun i => profileWeight k sz (sz i)),
    Nat.Ico_zero_eq_range]
  exact Finset.sum_congr rfl fun i hi => profileWeight_sz P (Finset.mem_range.mp hi)

private theorem sum_map_profileWeight_le_indicator {k C : ℕ} {sz : ℕ → ℕ}
    (P : SylvesterProfile k C sz) {b : List ℕ} (hb : b.sum ≤ C) :
    (b.map (profileWeight k sz)).sum ≤
      sylvesterPhaseMult k 0 +
        ∑ j ∈ Finset.Ico 1 k,
          if b.any (profileHasGe k sz j) then sylvesterPhaseMult k j else 0 := by
  let S : Finset ℕ := (Finset.range k).filter fun j => sz j ∈ b
  by_cases hS : S.Nonempty
  · let p₀ := S.max' hS
    have hp₀ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hp₀_lt : p₀ < k := Finset.mem_range.mp hp₀.1
    have hbin := sum_map_profileWeight_le P hp₀_lt hb fun j hgt hjk hmem => by
      have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hmem⟩)
      omega
    rw [← sum_sylvesterPhaseMult hp₀_lt, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p₀)] at hbin
    refine le_trans hbin (Nat.add_le_add_left ?_ _)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
      (Finset.sum_le_sum_of_subset fun j hj => by
        have := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hj' := Finset.mem_Ico.mp hj
    have hany : b.any (profileHasGe k sz j) = true :=
      List.any_eq_true.mpr ⟨sz p₀, hp₀.2,
        profileHasGe_eq_true_iff.mpr ⟨p₀, by omega, hp₀_lt, rfl⟩⟩
    simp [hany]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hzero : (b.map (profileWeight k sz)).sum = 0 :=
      List.sum_eq_zero_iff.mpr fun w hw => by
        rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
        exact profileWeight_eq_zero fun j hj heq =>
          Finset.notMem_empty j (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, heq ▸ ha⟩)
    rw [hzero]
    exact Nat.zero_le _

private theorem sum_map_indicator_eq_sum_countP {α : Type*} (bins : List α) (s : Finset ℕ)
    (c : ℕ) (w : ℕ → ℕ) (p : ℕ → α → Bool) :
    (bins.map fun b => c + ∑ j ∈ s, if p j b then w j else 0).sum =
      c * bins.length + ∑ j ∈ s, w j * bins.countP (p j) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, ih]
    have hcomm :
        ∑ j ∈ s, w j * (bs.countP (p j) + if p j b then 1 else 0) =
          (∑ j ∈ s, w j * bs.countP (p j)) + ∑ j ∈ s, if p j b then w j else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by cases p j b <;> simp [Nat.mul_add]
    rw [hcomm]
    ring

/-- Master LP-dual linear inequality for any `SylvesterProfile` and deterministic online packer. -/
theorem SylvesterProfile.sum_weight_le_run {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ) :
    sylvesterPred (k - 1) * r * (∑ i ∈ Finset.range k, sylvesterIdxWeight k i) ≤
      ∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (A.run (SylvesterProfile.prefix k sz r p)).length := by
  have hpack := A.isPacking_run fun _ ha => P.le_cap_of_mem_prefix (r := r) (p := 0) ha
  rw [← sum_map_profileWeight_prefix_zero P, hpack.sum_map_eq (profileWeight k sz)]
  refine le_trans (List.sum_le_sum fun b hb =>
    sum_map_profileWeight_le_indicator P (hpack.sum_le b hb)) ?_
  rw [sum_map_indicator_eq_sum_countP, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hk]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_) _
  rw [profilePrefix_zero_eq_append (Nat.le_of_lt (Finset.mem_Ico.mp hj).2), A.run_append,
    A.countP_any_runFrom fun _ ha => profileHasGe_eq_false_of_mem_suffix P ha]
  exact List.countP_le_length

private theorem profile_exists_phase_lb {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ) :
    ∃ p < k,
      sylvesterNum k * sylvesterOptCount k r p ≤
        sylvesterDen k * (A.run (SylvesterProfile.prefix k sz r p)).length := by
  by_contra h
  push Not at h
  have hlt := Finset.sum_lt_sum
    (f := fun p => sylvesterPhaseMult k p *
      (sylvesterDen k * (A.run (SylvesterProfile.prefix k sz r p)).length))
    (g := fun p => sylvesterPhaseMult k p * (sylvesterNum k * sylvesterOptCount k r p))
    (fun p hp => Nat.mul_le_mul_left _ (Nat.le_of_lt (h p (Finset.mem_range.mp hp))))
    ⟨0, Finset.mem_range.mpr hk, Nat.mul_lt_mul_of_pos_left (h 0 hk) (sylvesterIdxWeight_pos k 0)⟩
  have hlhs :
      (∑ p ∈ Finset.range k, sylvesterPhaseMult k p *
        (sylvesterDen k * (A.run (SylvesterProfile.prefix k sz r p)).length)) =
      sylvesterDen k * ∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (A.run (SylvesterProfile.prefix k sz r p)).length := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs :
      (∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (sylvesterNum k * sylvesterOptCount k r p)) =
      sylvesterDen k * (sylvesterNum k * r) := by
    have h1 : (∑ p ∈ Finset.range k,
        sylvesterPhaseMult k p * (sylvesterNum k * sylvesterOptCount k r p)) =
      sylvesterNum k * ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * sylvesterOptCount k r p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, sum_sylvesterPhaseMult_mul_optCount]
    ring
  have hge := Nat.mul_le_mul_left (sylvesterDen k)
    (show sylvesterNum k * r ≤ ∑ p ∈ Finset.range k,
      sylvesterPhaseMult k p * (A.run (SylvesterProfile.prefix k sz r p)).length by
      have := P.sum_weight_le_run hk A r
      unfold sylvesterNum
      linarith)
  omega

private theorem profile_exists_optimal {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length := by
  rcases profile_exists_phase_lb hk P A r with ⟨p, hpk, hratio⟩
  refine ⟨SylvesterProfile.prefix k sz r p,
    List.replicate (sylvesterOptCount k r p) (SylvesterProfile.optBin k sz p),
    P.isPacking_optPacking hpk, fun _ hx => P.le_cap_of_mem_prefix hx,
    fun _ hQ' => by simpa only [List.length_replicate] using profile_optCount_le_length P hpk hQ',
    ?_, by simpa only [List.length_replicate] using hratio⟩
  simp only [List.length_replicate, sylvesterOptCount]
  have hpos := Nat.div_pos (Nat.le_of_dvd (sylvesterPred_pos (k - 1))
    (sylvesterPred_dvd_sylvesterPred (show p ≤ k - 1 by omega))) (sylvesterPred_pos p)
  nlinarith

private theorem profile_exists_ratio_violation {k C : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  rcases profile_exists_optimal hk P A (sylvesterDen k * c + 1) with
    ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  refine ⟨l, Q, hQ, hle, hopt, Nat.lt_of_mul_lt_mul_left (a := sylvesterDen k) ?_⟩
  have := Nat.mul_le_mul_right Q.length (show sylvesterDen k * a + 1 ≤ sylvesterNum k * b from hab)
  have := Nat.mul_le_mul_left b hratio
  linarith

/-- Minimal-capacity Sylvester profile at capacity `sylvesterCap k`. -/
theorem SylvesterProfile.minimal {k : ℕ} :
    SylvesterProfile k (sylvesterCap k) (sylvesterSize k) where
  cap_lt i hi := by
    have := sylvester_mul_sylvesterSize hi
    have := sylvesterCap_add_one (by omega : 1 ≤ k)
    omega
  opt_le _ hp := sylvesterPred_mul_sum_sylvesterSize_le hp

/-- Arbitrary large-capacity Sylvester profile for every `C ≥ k * sylvesterPred k`. -/
theorem SylvesterProfile.largeCap {k C : ℕ} (hC : k * sylvesterPred k ≤ C) :
    SylvesterProfile k C (sylvesterCapSize C) where
  cap_lt i _ := lt_sylvester_mul_sylvesterCapSize C i
  opt_le _ hp := sylvesterPred_mul_sum_sylvesterCapSize_le hC hp

/-! ### 2. Minimal-Capacity Stream API and General `OnlinePacker` Theorems -/

/-- Phase `i` of the minimal-capacity `k`-phase Sylvester stream:
`sylvesterPred (k - 1) * r` items of size `sylvesterSize k i`. -/
@[expose] def sylvesterPhase (k r i : ℕ) : List ℕ :=
  List.replicate (sylvesterPred (k - 1) * r) (sylvesterSize k i)

/-- Smallest-first prefix of the minimal-capacity `k`-phase Sylvester stream,
from phase `k - 1` down to phase `p` (`p ≤ k`). -/
@[expose] def sylvesterPrefix (k r p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t => sylvesterPhase k r (k - 1 - t)

/-- Remaining phases strictly larger than phase `p`, arriving after `sylvesterPrefix k r p`. -/
@[expose] def sylvesterSuffix (k r p : ℕ) : List ℕ :=
  (List.range p).flatMap fun t => sylvesterPhase k r (p - 1 - t)

/-- Optimal bin template for `sylvesterPrefix k r p`: `sylvesterPred p` copies of each item size
`sylvesterSize k i` (`p ≤ i < k`). -/
@[expose] def sylvesterOptBin (k p : ℕ) : List ℕ :=
  (List.range (k - p)).flatMap fun t =>
    List.replicate (sylvesterPred p) (sylvesterSize k (k - 1 - t))

/-- Explicit optimal offline packing for `sylvesterPrefix k r p`. -/
@[expose] def sylvesterOptPacking (k r p : ℕ) : List (List ℕ) :=
  List.replicate (sylvesterOptCount k r p) (sylvesterOptBin k p)

/-- Boolean predicate indicating that item `a` belongs to some phase `j` with `p ≤ j < k`. -/
@[expose] def sylvesterHasGe (k p a : ℕ) : Bool :=
  (List.range (k - p)).any fun t => decide (a = sylvesterSize k (p + t))

/-- Per-bin dual weight upper bound: a feasible bin containing no item smaller than phase `p`
has total dual weight at most `sylvesterPred p * sylvesterIdxWeight k p`. -/
theorem sum_map_sylvesterWeight_le {k p : ℕ} (_hk : 1 ≤ k) (hp : p < k) {b : List ℕ}
    (hb : b.sum ≤ sylvesterCap k) (hno : ∀ j, p < j → j < k → sylvesterSize k j ∉ b) :
    (b.map (sylvesterWeight k)).sum ≤ sylvesterPred p * sylvesterIdxWeight k p :=
  sum_map_profileWeight_le SylvesterProfile.minimal hp hb hno

/-- The full stream `sylvesterPrefix k r 0` splits at any phase `p ≤ k` into
`sylvesterPrefix k r p ++ sylvesterSuffix k r p`. -/
theorem sylvesterPrefix_zero_eq_append {k r p : ℕ} (hp : p ≤ k) :
    sylvesterPrefix k r 0 = sylvesterPrefix k r p ++ sylvesterSuffix k r p :=
  profilePrefix_zero_eq_append hp

/-- Every item in `sylvesterSuffix k r p` fails `sylvesterHasGe k p`. -/
theorem sylvesterHasGe_eq_false_of_mem_suffix {k r p a : ℕ} (_hk : 1 ≤ k)
    (ha : a ∈ sylvesterSuffix k r p) : sylvesterHasGe k p a = false :=
  profileHasGe_eq_false_of_mem_suffix SylvesterProfile.minimal ha

/-- Every item in `sylvesterPrefix k r p` fits in `sylvesterCap k`. -/
theorem le_cap_of_mem_sylvesterPrefix {k r p a : ℕ} (_hk : 1 ≤ k)
    (ha : a ∈ sylvesterPrefix k r p) : a ≤ sylvesterCap k :=
  SylvesterProfile.minimal.le_cap_of_mem_prefix ha

/-- `sylvesterOptPacking k r p` is a valid bin packing of `sylvesterPrefix k r p` with capacity
`sylvesterCap k`. -/
theorem isPacking_sylvesterOptPacking {k r p : ℕ} (hp : p < k) :
    IsPacking (sylvesterCap k) (sylvesterPrefix k r p) (sylvesterOptPacking k r p) :=
  SylvesterProfile.minimal.isPacking_optPacking hp

/-- Exact offline optimality: every valid packing of `sylvesterPrefix k r p` uses at least
`sylvesterOptCount k r p` bins. -/
theorem sylvesterOptCount_le_length {k r p : ℕ} (hp : p < k) {Q : List (List ℕ)}
    (hQ : IsPacking (sylvesterCap k) (sylvesterPrefix k r p) Q) :
    sylvesterOptCount k r p ≤ Q.length :=
  profile_optCount_le_length SylvesterProfile.minimal hp hQ

/-- Master Sylvester linear inequality for any deterministic online bin packer `A` with capacity
`sylvesterCap k` (`k ≥ 1`). -/
theorem OnlinePacker.sum_sylvesterWeight_le_run {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) (r : ℕ) :
    sylvesterPred (k - 1) * r * (∑ i ∈ Finset.range k, sylvesterIdxWeight k i) ≤
      ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (A.run (sylvesterPrefix k r p)).length :=
  SylvesterProfile.minimal.sum_weight_le_run hk A r

/-- Pigeonhole extraction: for every `k ≥ 1`, every online packer `A` of capacity
`sylvesterCap k`, and every scale `r`, some prefix `p < k` achieves ratio at least
`sylvesterNum k / sylvesterDen k`. -/
theorem OnlinePacker.exists_sylvester_phase_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) (r : ℕ) :
    ∃ p < k,
      sylvesterNum k * sylvesterOptCount k r p ≤
        sylvesterDen k * (A.run (sylvesterPrefix k r p)).length :=
  profile_exists_phase_lb hk SylvesterProfile.minimal A r

/-- General `k`-phase Sylvester lower bound at minimal capacity `sylvesterCap k` with an explicit
optimal offline packing `Q` satisfying `r ≤ Q.length` and `∀ x ∈ l, x ≤ sylvesterCap k`. -/
theorem OnlinePacker.exists_optimal_sylvester_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) (r : ℕ) :
    ∃ l Q,
      IsPacking (sylvesterCap k) l Q ∧
      (∀ x ∈ l, x ≤ sylvesterCap k) ∧
      (∀ Q' : List (List ℕ), IsPacking (sylvesterCap k) l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length :=
  profile_exists_optimal hk SylvesterProfile.minimal A r

/-- General `k`-phase asymptotic ratio violation at minimal capacity `sylvesterCap k`. -/
theorem OnlinePacker.exists_ratio_violation_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (A : OnlinePacker (sylvesterCap k)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking (sylvesterCap k) l Q ∧
      (∀ x ∈ l, x ≤ sylvesterCap k) ∧
      (∀ Q' : List (List ℕ), IsPacking (sylvesterCap k) l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  profile_exists_ratio_violation hk SylvesterProfile.minimal A hab c

/-- General `k`-phase Sylvester lower bound for every integer capacity `C ≥ k * sylvesterPred k`.
-/
theorem OnlinePacker.exists_optimal_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      sylvesterNum k * Q.length ≤ sylvesterDen k * (A.run l).length :=
  profile_exists_optimal hk (SylvesterProfile.largeCap hC) A r

/-- General `k`-phase asymptotic ratio violation for every integer capacity
`C ≥ k * sylvesterPred k`. -/
theorem OnlinePacker.exists_ratio_violation_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (A : OnlinePacker C) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  profile_exists_ratio_violation hk (SylvesterProfile.largeCap hC) A hab c

/-! ### 3. Concrete Deterministic `OnlinePacker` Lower Bounds (`k = 3, 4, 5, 6`) -/

private theorem exists_optimal_of_scaled {C k num den : ℕ} {sz : ℕ → ℕ}
    (hk : 1 ≤ k) (P : SylvesterProfile k C sz) (A : OnlinePacker C) (r : ℕ)
    (hscale : num * sylvesterDen k ≤ den * sylvesterNum k) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      num * Q.length ≤ den * (A.run l).length := by
  rcases profile_exists_optimal hk P A r with ⟨l, Q, hQ, hle, hopt, hlen, hratio⟩
  refine ⟨l, Q, hQ, hle, hopt, hlen, Nat.le_of_mul_le_mul_left ?_ (sylvesterDen_pos hk)⟩
  have := Nat.mul_le_mul_right Q.length hscale
  have := Nat.mul_le_mul_left den hratio
  linarith

/-- Yao's `3 / 2` online bin-packing lower bound recovered at `k = 3` (`C = 41`). -/
theorem OnlinePacker.yao_lower_bound_from_sylvester (A : OnlinePacker 41) (r : ℕ) :
    ∃ l Q,
      IsPacking 41 l Q ∧
      (∀ x ∈ l, x ≤ 41) ∧
      (∀ Q' : List (List ℕ), IsPacking 41 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      3 * Q.length ≤ 2 * (A.run l).length :=
  exists_optimal_of_scaled (by decide) (SylvesterProfile.minimal (k := 3)) A r
    (by rw [sylvesterNum_three, sylvesterDen_three])

/-- Brown (1979) / Liang (1980) `217 / 141 ≈ 1.539007 > 1.536` online bin-packing lower bound
at minimal integer capacity `C = 1805`. -/
theorem OnlinePacker.brown_liang_lower_bound (A : OnlinePacker 1805) (r : ℕ) :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      217 * Q.length ≤ 141 * (A.run l).length :=
  exists_optimal_of_scaled (by decide) (SylvesterProfile.minimal (k := 4)) A r
    (by rw [sylvesterNum_four, sylvesterDen_four])

/-- No deterministic online bin packer of capacity `1805` achieves competitive ratio
`a / b < 217 / 141`. -/
theorem OnlinePacker.exists_ratio_violation_brown_liang (A : OnlinePacker 1805) {a b : ℕ}
    (hab : 141 * a < 217 * b) (c : ℕ) :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine A.exists_ratio_violation_of_lt_sylvester (k := 4) (by decide) ?_ c
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- No deterministic online bin packer of capacity `1805` achieves competitive ratio `≤ 1.536`. -/
theorem OnlinePacker.exists_ratio_violation_gt_1536 (A : OnlinePacker 1805) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  A.exists_ratio_violation_brown_liang (by omega) c

/-- van Vliet (1992) `56029 / 36379 ≈ 1.54014678 > 1.5401` online bin-packing lower bound at
minimal integer capacity `C = 3263441`. -/
theorem OnlinePacker.van_vliet_lower_bound (A : OnlinePacker 3263441) (r : ℕ) :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      56029 * Q.length ≤ 36379 * (A.run l).length :=
  exists_optimal_of_scaled (by decide) (SylvesterProfile.minimal (k := 5)) A r
    (by rw [sylvesterNum_five, sylvesterDen_five])

/-- No deterministic online bin packer of capacity `3263441` achieves competitive ratio
`a / b < 56029 / 36379`. -/
theorem OnlinePacker.exists_ratio_violation_van_vliet (A : OnlinePacker 3263441) {a b : ℕ}
    (hab : 36379 * a < 56029 * b) (c : ℕ) :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine A.exists_ratio_violation_of_lt_sylvester (k := 5) (by decide) ?_ c
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

/-- No deterministic online bin packer of capacity `3263441` achieves competitive ratio
`a / b ≤ 1.5401`. -/
theorem OnlinePacker.exists_ratio_violation_gt_15401 (A : OnlinePacker 3263441) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  A.exists_ratio_violation_van_vliet (by omega) c

/-- Six-phase van Vliet (1992) `386569703 / 250995257 ≈ 1.5401474419 > 1.5401474` online
bin-packing lower bound at minimal integer capacity `C = 10650056950805`. -/
theorem OnlinePacker.van_vliet_six_phase_lower_bound (A : OnlinePacker 10650056950805) (r : ℕ) :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      386569703 * Q.length ≤ 250995257 * (A.run l).length :=
  exists_optimal_of_scaled (by decide)
    (sylvesterCap_six ▸ SylvesterProfile.minimal (k := 6)) A r
    (by rw [sylvesterNum_six, sylvesterDen_six])

/-- No deterministic online bin packer of capacity `10650056950805` achieves competitive ratio
`a / b < 386569703 / 250995257` (in particular, `a / b ≤ 1.5401474`). -/
theorem OnlinePacker.exists_ratio_violation_van_vliet_six_phase
    (A : OnlinePacker 10650056950805) {a b : ℕ}
    (hab : 250995257 * a < 386569703 * b) (c : ℕ) :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine profile_exists_ratio_violation (by decide)
    (sylvesterCap_six ▸ SylvesterProfile.minimal (k := 6)) A ?_ c
  rw [sylvesterNum_six, sylvesterDen_six]
  omega

/-- No deterministic online bin packer of capacity `10650056950805` achieves competitive ratio
`a / b ≤ 1.5401474` with any additive constant `c`. -/
theorem OnlinePacker.exists_ratio_violation_gt_15401474
    (A : OnlinePacker 10650056950805) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length :=
  A.exists_ratio_violation_van_vliet_six_phase (by omega) c

/-- Arbitrary-capacity Brown–Liang `217 / 141 > 1.536` lower bound for every `C ≥ 7224`. -/
theorem OnlinePacker.brown_liang_lower_bound_of_ge {C : ℕ} (hC : 7224 ≤ C)
    (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      217 * Q.length ≤ 141 * (A.run l).length :=
  exists_optimal_of_scaled (by decide : 1 ≤ 4) (SylvesterProfile.largeCap hC) A r
    (by rw [sylvesterNum_four, sylvesterDen_four])

/-- Arbitrary-capacity Brown–Liang ratio violation (`a / b ≤ 1.536`) for every `C ≥ 7224`. -/
theorem OnlinePacker.exists_ratio_violation_gt_1536_of_ge {C : ℕ} (hC : 7224 ≤ C)
    (A : OnlinePacker C) {a b : ℕ} (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine A.exists_ratio_violation_sylvester_of_ge_cap (by decide : 1 ≤ 4) hC ?_ c
  rw [sylvesterNum_four, sylvesterDen_four]
  omega

/-- Arbitrary-capacity van Vliet `56029 / 36379 > 1.5401` lower bound for every
`C ≥ 16317210`. -/
theorem OnlinePacker.van_vliet_lower_bound_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (A : OnlinePacker C) (r : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      r ≤ Q.length ∧
      56029 * Q.length ≤ 36379 * (A.run l).length :=
  exists_optimal_of_scaled (by decide : 1 ≤ 5) (SylvesterProfile.largeCap hC) A r
    (by rw [sylvesterNum_five, sylvesterDen_five])

/-- Arbitrary-capacity van Vliet ratio violation (`a / b ≤ 1.5401`) for every `C ≥ 16317210`. -/
theorem OnlinePacker.exists_ratio_violation_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (A : OnlinePacker C) {a b : ℕ} (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * (A.run l).length := by
  refine A.exists_ratio_violation_sylvester_of_ge_cap (by decide : 1 ≤ 5) hC ?_ c
  rw [sylvesterNum_five, sylvesterDen_five]
  omega

end

end Cslib.Algorithms.Lean.BinPacking
