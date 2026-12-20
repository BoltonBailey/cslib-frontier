/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BergeRedei
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring.RingNF

/-!
# Landau's Score-Sequence Characterization for Finite Tournaments

Zero-`Real` formalization of Landau's (1953) complete majorization characterization of tournament
out-degree sequences, together with the computable-to-`Set.ncard` out-score bridge
`tourOutScore_eq_ncard`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore`: computable `Finset`-card out-degree
  score of a vertex in a finite directed relation.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore_eq_ncard`: equality between
  `tourOutScore T v` and `Set.ncard {w : V | T v w}`.
* `Cslib.Combinatorics.HamiltonianAndGallai.landau_score_sequence_iff`: Landau's theorem that a
  nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament iff its prefix
  sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at `k = n`.

## Implementation notes

The proof of Landau's theorem operates on Boolean-valued tournaments `Fin n → Fin n → Bool`
(`IsBoolTournament`, `boolTourOutScore`) to avoid repeated `DecidableRel` transport during arc
reversals. Sufficiency proceeds by double strong induction on `(n, s 0)`: if some proper prefix
`1 ≤ k < n` is tight, the sequence splits into two smaller Landau sequences glued with all cross
arcs oriented from `≥ k` to `< k`; otherwise all proper prefixes have positive slack, so we adjust
`(s 0, s (n - 1)) ↦ (s 0 - 1, s (n - 1) + 1)`, apply the inner induction hypothesis, and restore
scores by reversing either the single arc `v_{n-1} → v_0` or a length-2 directed path
`v_{n-1} → w → v_0` via `flipBoolArc_spec`.

## References

* H. G. Landau, *On dominance relations and the structure of animal societies: III. The condition
  for a score structure*, Bull. Math. Biophys. **15** (1953), 143–148.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Computable out-degree score and `Set.ncard` bridge -/

/-- Out-degree score of vertex `v` in a finite directed relation `T`. -/
@[expose] def tourOutScore {V : Type u} [Fintype V]
    (T : V → V → Prop) [DecidableRel T] (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => T v w).card

/-- `tourOutScore T v` equals `Set.ncard {w : V | T v w}`. -/
theorem tourOutScore_eq_ncard {V : Type u} [Fintype V]
    (T : V → V → Prop) [DecidableRel T] (v : V) :
    tourOutScore T v = Set.ncard {w : V | T v w} := by
  rw [tourOutScore, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-! ### Boolean tournaments, arc flips, and Landau's theorem -/

section LandauScore

private def IsBoolTournament {n : ℕ} (T : Fin n → Fin n → Bool) : Prop :=
  (∀ v : Fin n, T v v = false) ∧ ∀ u v : Fin n, u ≠ v → T u v = !T v u

private def boolTourOutScore {n : ℕ} (T : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => T i j = true)).card

private def flipBoolArc {n : ℕ} (T : Fin n → Fin n → Bool) (a b u v : Fin n) : Bool :=
  if u = a ∧ v = b then false else if u = b ∧ v = a then true else T u v

private lemma flipBoolArc_spec {n : ℕ} (T0 : Fin n → Fin n → Bool) (hT0 : IsBoolTournament T0)
    (a b : Fin n) (hab : T0 a b = true) :
    IsBoolTournament (flipBoolArc T0 a b) ∧
      ∀ i : Fin n, boolTourOutScore (flipBoolArc T0 a b) i =
        if i = a then boolTourOutScore T0 a - 1
        else if i = b then boolTourOutScore T0 b + 1
        else boolTourOutScore T0 i := by
  have hab_ne : a ≠ b := fun h => by simp [h, hT0.1] at hab
  have hba_false : T0 b a = false := by simp [hT0.2 b a hab_ne.symm, hab]
  refine ⟨⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
  · have := hT0.1 v
    unfold flipBoolArc
    split_ifs <;> grind
  · have := hT0.2 u v huv
    unfold flipBoolArc
    split_ifs <;> grind
  · unfold boolTourOutScore
    by_cases hia : i = a
    · subst hia
      have hEq : (Finset.univ.filter fun j : Fin n => flipBoolArc T0 i b i j = true) =
          (Finset.univ.filter fun j : Fin n => T0 i j = true).erase b := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipBoolArc]
        by_cases hjb : j = b <;> simp [hjb, hab_ne]
      have hmem : b ∈ Finset.univ.filter fun j : Fin n => T0 i j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
      simp only [↓reduceIte, hEq, Finset.card_erase_of_mem hmem]
    · by_cases hib : i = b
      · subst hib
        have hEq : (Finset.univ.filter fun j : Fin n => flipBoolArc T0 a i i j = true) =
            insert a (Finset.univ.filter fun j : Fin n => T0 i j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBoolArc]
          by_cases hja : j = a <;> simp [hja, hia]
        have hnot : a ∉ Finset.univ.filter fun j : Fin n => T0 i j = true := by
          simp [hba_false]
        simp only [hia, ↓reduceIte, hEq, Finset.card_insert_of_notMem hnot]
      · simp only [hia, hib, ↓reduceIte]
        congr 1
        ext j
        simp [flipBoolArc, hia, hib]

private lemma bool_tour_subsum {n : ℕ} {T : Fin n → Fin n → Bool} (hT : IsBoolTournament T)
    (k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = k * (k - 1) / 2 := by
  let f (i j : Fin k) : ℕ := if T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true then 1 else 0
  simp_rw [Finset.card_filter]
  have hpair (i j : Fin k) : f i j + f j i = if i ≠ j then 1 else 0 := by
    dsimp only [f]
    by_cases hij : i = j
    · subst hij
      simp [hT.1]
    · have hcomp := hT.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [Fin.ext_iff] using hij)
      cases h : T ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ <;> simp [hij, h, hcomp]
  have h2 : 2 * ∑ i : Fin k, ∑ j : Fin k, f i j = k * (k - 1) := by
    calc
      2 * ∑ i : Fin k, ∑ j : Fin k, f i j
          = (∑ i : Fin k, ∑ j : Fin k, f i j) + ∑ i : Fin k, ∑ j : Fin k, f j i := by
            rw [two_mul, Finset.sum_comm (f := f)]
      _ = ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then 1 else 0) := by
            simp only [← Finset.sum_add_distrib, hpair]
      _ = ∑ i : Fin k, (Finset.univ.erase i : Finset (Fin k)).card :=
            Finset.sum_congr rfl fun i _ => by
              rw [← Finset.card_filter]
              congr 1
              ext j
              simp [ne_comm]
      _ = k * (k - 1) := by
            simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
  change ∑ i : Fin k, ∑ j : Fin k, f i j = k * (k - 1) / 2
  omega

private lemma tri_add (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨qa, hqa⟩ := (Nat.even_mul_pred_self a).two_dvd
  obtain ⟨qb, hqb⟩ := (Nat.even_mul_pred_self b).two_dvd
  have hsum2 : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        simp only [Nat.add_succ_sub_one, Nat.add_zero]
        ring
  omega

/-- Glue two smaller Boolean tournaments `T1` (on `Fin k`) and `T2` (on `Fin (n - k)`) with all
cross-arcs oriented from `≥ k` to `< k`, adding `k` to every vertex's score in the upper block. -/
private lemma glue_bool_tournaments {n k : ℕ} (hk : k ≤ n)
    {T1 : Fin k → Fin k → Bool} {T2 : Fin (n - k) → Fin (n - k) → Bool}
    (hT1 : IsBoolTournament T1) (hT2 : IsBoolTournament T2) :
    ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧
      ∀ i : Fin n, boolTourOutScore T i =
        if hi : i.val < k then boolTourOutScore T1 ⟨i.val, hi⟩
        else k + boolTourOutScore T2 ⟨i.val - k, by omega⟩ := by
  let T : Fin n → Fin n → Bool := fun u v =>
    if hu : u.val < k then
      if hv : v.val < k then T1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else
      if hv : v.val < k then true else T2 ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩
  refine ⟨T, ⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
  · dsimp only [T]
    split_ifs
    · exact hT1.1 _
    · exact hT2.1 _
  · dsimp only [T]
    split_ifs <;> first
      | rfl
      | exact hT1.2 _ _ fun h => huv (Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
      | exact hT2.2 _ _ fun h => huv (Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
  · unfold boolTourOutScore
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_equiv (finCongr (by omega : k + (n - k) = n)) _ _ (fun _ => rfl),
      Fin.sum_univ_add]
    split_ifs with hi
    · have h1 : ∑ j : Fin k, (if T i (finCongr (by omega) (Fin.castAdd (n - k) j)) = true
          then 1 else 0) = ∑ j : Fin k, (if T1 ⟨i.val, hi⟩ j = true then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => by simp [T, hi, j.isLt]
      have h2 : ∑ j : Fin (n - k), (if T i (finCongr (by omega) (Fin.natAdd k j)) = true
          then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [T, hi]
      rw [h1, h2, add_zero]
    · have h1 : ∑ j : Fin k, (if T i (finCongr (by omega) (Fin.castAdd (n - k) j)) = true
          then 1 else 0) = k := by
        simp [T, hi]
      have h2 : ∑ j : Fin (n - k), (if T i (finCongr (by omega) (Fin.natAdd k j)) = true
          then 1 else 0) =
          ∑ j : Fin (n - k), (if T2 ⟨i.val - k, by omega⟩ j = true then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => by simp [T, hi]
      rw [h1, h2]

/-- Reverse either the direct arc `vn → v0` or a length-2 directed path `vn → w → v0` in `T'` to
transfer one unit of out-score from `vn` to `v0`, keeping all other out-scores fixed. -/
private lemma transfer_bool_score {n : ℕ} (hn2 : 2 ≤ n) {s : Fin n → ℕ}
    (hs0_pos : 1 ≤ s ⟨0, by omega⟩) (hle_s : s ⟨0, by omega⟩ ≤ s ⟨n - 1, by omega⟩)
    {T' : Fin n → Fin n → Bool} (hT' : IsBoolTournament T')
    (hsc' : ∀ i : Fin n, boolTourOutScore T' i =
      if i.val = 0 then s i - 1 else if i.val = n - 1 then s i + 1 else s i) :
    ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i := by
  let v0 : Fin n := ⟨0, by omega⟩
  let vn : Fin n := ⟨n - 1, by omega⟩
  have hv0n : v0 ≠ vn := fun h => by have := congrArg Fin.val h; dsimp [v0, vn] at this; omega
  have hsc'_vn : boolTourOutScore T' vn = s vn + 1 := by
    simpa only [vn, show n - 1 ≠ 0 by omega, ↓reduceIte] using hsc' vn
  have hsc'_v0 : boolTourOutScore T' v0 = s v0 - 1 := by
    simpa only [v0, ↓reduceIte] using hsc' v0
  by_cases hdir : T' vn v0 = true
  · obtain ⟨hT1, hsc1⟩ := flipBoolArc_spec T' hT' vn v0 hdir
    refine ⟨_, hT1, fun i => ?_⟩
    have := hsc1 i
    have := hsc' i
    have : i = v0 ↔ i.val = 0 := Fin.ext_iff
    have : i = vn ↔ i.val = n - 1 := Fin.ext_iff
    grind
  · have hdiff_ne : ((Finset.univ.filter fun w : Fin n => T' vn w = true) \
        (Finset.univ.filter fun w : Fin n => T' v0 w = true)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle : boolTourOutScore T' vn ≤ boolTourOutScore T' v0 := Finset.card_le_card hempty
      have : s v0 ≤ s vn := hle_s
      omega
    obtain ⟨w, hw⟩ := hdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hw
    have hvnw : T' vn w = true := hw.1.2
    have hv0w_false : T' v0 w = false :=
      Bool.eq_false_iff.mpr fun h => hw.2 ⟨Finset.mem_univ _, h⟩
    have hw_ne_v0 : w ≠ v0 := fun h => hdir (h ▸ hvnw)
    have hw_ne_vn : w ≠ vn := fun h => by simp [h, hT'.1] at hvnw
    have hwv0 : T' w v0 = true := by simp [hT'.2 w v0 hw_ne_v0, hv0w_false]
    obtain ⟨hT1, hsc1⟩ := flipBoolArc_spec T' hT' vn w hvnw
    have hT1_wv0 : flipBoolArc T' vn w w v0 = true := by
      simp [flipBoolArc, hw_ne_vn, hv0n, hwv0]
    obtain ⟨hT2, hsc2⟩ := flipBoolArc_spec _ hT1 w v0 hT1_wv0
    refine ⟨_, hT2, fun i => ?_⟩
    have := hsc2 i
    have := hsc1 i
    have := hsc1 w
    have := hsc1 v0
    have := hsc' i
    have := hsc' w
    have : i = v0 ↔ i.val = 0 := Fin.ext_iff
    have : i = vn ↔ i.val = n - 1 := Fin.ext_iff
    have : w = v0 ↔ w.val = 0 := Fin.ext_iff
    have : w = vn ↔ w.val = n - 1 := Fin.ext_iff
    grind

private lemma landau_score_sequence_iff_bool {n : ℕ} (s : Fin n → ℕ) (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← bool_tour_subsum hT k hk]
      exact Finset.sum_le_sum fun i _ => hscore ⟨i.val, by omega⟩ ▸
        Finset.card_le_card_of_injOn (fun j : Fin k => (⟨j.val, by omega⟩ : Fin n))
          (fun _ hj => by simpa using hj) (fun _ _ _ _ h => Fin.ext (by simpa using h))
    · rw [← bool_tour_subsum hT n le_rfl]
      exact Finset.sum_congr rfl fun i _ => (hscore i).symm
  · rintro ⟨hpre, htot⟩
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hn2 : n < 2
      · refine ⟨fun _ _ => false, ⟨fun _ => rfl, fun u v huv => (huv (Fin.ext (by omega))).elim⟩,
          fun i => ?_⟩
        have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have : n * (n - 1) / 2 = 0 := by cases n <;> simp_all
        simp [boolTourOutScore, show s i = 0 by omega]
      generalize hm : s ⟨0, by omega⟩ = m
      induction m using Nat.strong_induction_on generalizing s with
      | ind m ihm =>
        by_cases htight : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            ∃ hk : k ≤ n, ∑ i : Fin k, s ⟨i.val, by omega⟩ = k * (k - 1) / 2
        · -- Case 1: tight prefix `k` splits `s` into `s1` (size `k`) and `s2` (size `n - k`).
          obtain ⟨k, hk1, hkn, _, heq⟩ := htight
          have hsk_ge : k ≤ s ⟨k, hkn⟩ := by
            have h := hpre (k + 1) (by omega)
            simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, heq, tri_add k 1] at h
            omega
          let s2 : Fin (n - k) → ℕ := fun j => s ⟨k + j.val, by omega⟩ - k
          have hs2_ge (j : Fin (n - k)) : k ≤ s ⟨k + j.val, by omega⟩ :=
            hsk_ge.trans (hmono (Fin.le_def.mpr (by dsimp only; omega)))
          have hs2_shift (r : ℕ) (hr : r ≤ n - k) :
              (∑ i : Fin (k + r), s ⟨i.val, by omega⟩) =
                k * (k - 1) / 2 + ((∑ j : Fin r, s2 ⟨j.val, by omega⟩) + k * r) := by
            simp only [Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, heq]
            have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun (j : Fin r) _ =>
              Nat.sub_add_cancel (hs2_ge ⟨j.val, by omega⟩)
            simpa [s2, Finset.sum_add_distrib, Nat.mul_comm r k] using
              congrArg (k * (k - 1) / 2 + ·) h1.symm
          have hs2_tot : ∑ j : Fin (n - k), s2 j = (n - k) * (n - k - 1) / 2 := by
            have htot' := (Fintype.sum_equiv (finCongr (by omega : k + (n - k) = n))
              (fun i => s ⟨i.val, by omega⟩) s fun _ => rfl).trans htot
            have htri := tri_add k (n - k)
            simp only [hs2_shift (n - k) le_rfl, Fin.eta,
              Nat.add_sub_of_le (by omega : k ≤ n)] at htot' htri
            omega
          obtain ⟨T1, hT1, hsc1⟩ := ihn k hkn (fun i => s ⟨i.val, by omega⟩)
            (fun _ _ hab => hmono hab) (fun r hr => hpre r (by omega)) heq
          obtain ⟨T2, hT2, hsc2⟩ := ihn (n - k) (by omega) s2
            (fun _ _ hab => Nat.sub_le_sub_right (hmono (Fin.le_def.mpr (by dsimp only; omega))) k)
            (fun r hr => Nat.le_of_add_le_add_left <| Nat.le_of_add_le_add_right <| by
              simpa only [hs2_shift r hr, tri_add k r, Nat.add_assoc] using
                hpre (k + r) (by omega)) hs2_tot
          obtain ⟨T, hT, hsc⟩ := glue_bool_tournaments (by omega : k ≤ n) hT1 hT2
          refine ⟨T, hT, fun i => (hsc i).trans ?_⟩
          split_ifs with hi
          · exact hsc1 ⟨i.val, hi⟩
          · have heq_i : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            simpa only [hsc2 ⟨i.val - k, by omega⟩, s2, heq_i] using
              Nat.add_sub_of_le (heq_i ▸ hs2_ge ⟨i.val - k, by omega⟩)
        · -- Case 2: every proper prefix has positive slack; adjust `(s 0, s (n - 1))` and reverse.
          push Not at htight
          have hslack (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
              k * (k - 1) / 2 + 1 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩ :=
            Nat.succ_le_of_lt <| (hpre k (by omega)).lt_of_ne' (htight k hk1 hkn (by omega))
          have hs0_pos : 1 ≤ s ⟨0, by omega⟩ := by simpa using hslack 1 le_rfl (by omega)
          let s' : Fin n → ℕ := fun i =>
            if i.val = 0 then s i - 1 else if i.val = n - 1 then s i + 1 else s i
          have hsum_k (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
              (∑ i : Fin k, s' ⟨i.val, by omega⟩) + 1 =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) + if k = n then 1 else 0 := by
            have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : Fin k) _ => show
                s' ⟨i.val, by omega⟩ + (if i = ⟨0, by omega⟩ then 1 else 0) =
                  s ⟨i.val, by omega⟩ + if k = n ∧ i = ⟨k - 1, by omega⟩ then 1 else 0 by
              have h0 : 1 ≤ s ⟨i.val, by omega⟩ := hs0_pos.trans (hmono (Nat.zero_le _))
              simp only [s', Fin.ext_iff]
              split_ifs <;> omega
            by_cases h : k = n <;>
              simpa [h, Finset.sum_add_distrib, Finset.sum_ite_eq'] using hsum
          have hs'_pre (k : ℕ) (hk : k ≤ n) :
              k * (k - 1) / 2 ≤ ∑ i : Fin k, s' ⟨i.val, by omega⟩ := by
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · exact Nat.zero_le _
            · have hsk := hsum_k k hk0 hk
              split_ifs at hsk with hkn
              · exact (hpre k hk).trans_eq (by omega)
              · exact Nat.le_of_add_le_add_right <|
                  (hslack k hk0 (lt_of_le_of_ne hk hkn)).trans_eq (by omega)
          have hsn := hsum_k n (by omega) le_rfl
          simp only [↓reduceIte, htot, Fin.eta] at hsn
          obtain ⟨T', hT', hsc'⟩ := ihm (m - 1) (by omega) s'
            (fun a b hab => by
              have hle := hmono hab
              have : a.val ≤ b.val := hab
              simp only [s']
              split_ifs <;> omega)
            hs'_pre (by omega) (by simp only [s', ↓reduceIte, hm])
          exact transfer_bool_score (by omega) hs0_pos (hmono (Nat.zero_le _)) hT' hsc'

/-- **Landau's score-sequence theorem** (Landau 1953; exact locators not verified offline): a
nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament (`IsTournament`)
iff its prefix sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at
`k = n`. -/
theorem landau_score_sequence_iff {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Prop, IsTournament T ∧
        ∀ i : Fin n, Set.ncard {j : Fin n | T i j} = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  classical
  rw [← landau_score_sequence_iff_bool s hmono]
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun u v => decide (T u v), ⟨fun v => decide_eq_false (hT.irrefl v), fun u v huv => ?_⟩,
      fun i => ?_⟩
    · have := hT.complete u v huv
      by_cases h : T u v <;> simp_all
    · rw [← hscore i, ← tourOutScore_eq_ncard T i]
      simp [boolTourOutScore, tourOutScore]
  · rintro ⟨Tb, hTb, hscore⟩
    refine ⟨fun u v => Tb u v = true, ⟨fun v => by simp [hTb.1], fun u v huv => ?_⟩, fun i => ?_⟩
    · have := hTb.2 u v huv
      cases hvu : Tb v u <;> simp [hvu, this]
    · rw [← tourOutScore_eq_ncard (fun u v => Tb u v = true) i, ← hscore i]
      simp [tourOutScore, boolTourOutScore]

end LandauScore

end Cslib.Combinatorics.HamiltonianAndGallai
