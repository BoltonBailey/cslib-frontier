/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Basic

import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Internal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Martin–Ford Lex-Smallest Cyclic De Bruijn Sequence

Defines the computable rotor-walk construction `martinFordDeBruijn` of M. H. Martin (1934) and
L. R. Ford Jr. (1957), and proves `martinFordDeBruijn_is_lex_smallest`: `martinFordDeBruijn k n`
is zero-anchored and strictly lexicographically smallest among all cyclic `k`-ary order-`n` de
Bruijn sequences for all `1 ≤ k, 1 ≤ n`.

## Main definitions

* `Cslib.Combinatorics.DeBruijnUniversalCycles.martinFordDeBruijn`: computable Martin–Ford
  lexicographically smallest cyclic de Bruijn sequence.

## Main results

* `Cslib.Combinatorics.DeBruijnUniversalCycles.martinFordDeBruijn_is_lex_smallest`:
  zero-anchoring and strict lexicographic minimality of `martinFordDeBruijn`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.DeBruijnUniversalCycles

open scoped BigOperators
open Internal

/-- Computable M. H. Martin (1934) / L. R. Ford Jr. (1957) lex-smallest cyclic de Bruijn
sequence. -/
@[expose] def martinFordDeBruijn (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : Fin (k ^ n) → Fin k :=
  fun i =>
    let N := k ^ (n - 1)
    let hN : 0 < N := Nat.pow_pos hk
    let step : Fin N × (Fin N → ℕ) → Fin N × (Fin N → ℕ) := fun st =>
      match st with
      | (v, used) =>
        let c := used v
        let e : Fin (k ^ n) :=
          ⟨v.val * k + c % k, by
            have hc : c % k < k := Nat.mod_lt _ hk
            have hv : v.val < k ^ (n - 1) := v.is_lt
            have hmul : k ^ (n - 1) * k = k ^ n := by
              conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
            calc
              v.val * k + c % k < v.val * k + k := Nat.add_lt_add_left hc _
              _ = (v.val + 1) * k := by ring
              _ ≤ k ^ (n - 1) * k := Nat.mul_le_mul_right k hv
              _ = k ^ n := hmul⟩
        ((deBruijnDigraph k n hk hn).head e, fun u => if u = v then c + 1 else used u)
    let init : Fin N × (Fin N → ℕ) := (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩, fun _ => 0)
    match step^[i.val] init with
    | (v, used) => ⟨used v % k, Nat.mod_lt _ hk⟩

/-! ### Private rotor-walk invariants -/

private def mfStep (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fin (k ^ (n - 1)) × (Fin (k ^ (n - 1)) → ℕ) →
      Fin (k ^ (n - 1)) × (Fin (k ^ (n - 1)) → ℕ) := fun st =>
  match st with
  | (v, used) =>
    let c := used v
    let e : Fin (k ^ n) := deBruijnAppendArc k n hn v ⟨c % k, Nat.mod_lt _ hk⟩
    ((deBruijnDigraph k n hk hn).head e, fun u => if u = v then c + 1 else used u)

private def mfInit (k n : ℕ) (hk : 1 ≤ k) : Fin (k ^ (n - 1)) × (Fin (k ^ (n - 1)) → ℕ) :=
  (⟨k ^ (n - 1) - 1, Nat.sub_lt (Nat.pow_pos hk) Nat.zero_lt_one⟩, fun _ => 0)

private def mfVert (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : Fin (k ^ (n - 1)) :=
  ((mfStep k n hk hn)^[t] (mfInit k n hk)).fst

private def mfUsed (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : Fin (k ^ (n - 1)) → ℕ :=
  ((mfStep k n hk hn)^[t] (mfInit k n hk)).snd

private def mfArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : Fin (k ^ n) :=
  deBruijnAppendArc k n hn (mfVert k n hk hn t)
    ⟨mfUsed k n hk hn t (mfVert k n hk hn t) % k, Nat.mod_lt _ hk⟩

private theorem martinFordDeBruijn_eq_mfUsed (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (i : Fin (k ^ n)) :
    martinFordDeBruijn k n hk hn i =
      ⟨mfUsed k n hk hn i.val (mfVert k n hk hn i.val) % k, Nat.mod_lt _ hk⟩ := rfl

private theorem mfVert_zero (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    mfVert k n hk hn 0 = ⟨k ^ (n - 1) - 1, Nat.sub_lt (Nat.pow_pos hk) Nat.zero_lt_one⟩ := rfl

private theorem mfUsed_zero (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn 0 u = 0 := rfl

private theorem mfVert_succ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) :
    mfVert k n hk hn (t + 1) = (deBruijnDigraph k n hk hn).head (mfArc k n hk hn t) := by
  simp only [mfVert, mfUsed, mfArc, Function.iterate_succ_apply', mfStep]

private theorem mfUsed_succ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn (t + 1) u =
      if u = mfVert k n hk hn t then mfUsed k n hk hn t u + 1 else mfUsed k n hk hn t u := by
  by_cases h : u = mfVert k n hk hn t
  · subst h
    simp only [mfUsed, mfVert, Function.iterate_succ_apply', mfStep, ↓reduceIte]
  · simp only [mfUsed, mfVert, Function.iterate_succ_apply', mfStep] at h ⊢
    simp only [h, ↓reduceIte]

private theorem mfUsed_mono (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {s t : ℕ} (hst : s ≤ t)
    (u : Fin (k ^ (n - 1))) : mfUsed k n hk hn s u ≤ mfUsed k n hk hn t u := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih => rw [mfUsed_succ]; split_ifs <;> omega

private theorem mfUsed_eq_card_visits (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn t u = ((Finset.range t).filter fun s => mfVert k n hk hn s = u).card := by
  induction t with
  | zero => simp [mfUsed_zero]
  | succ t ih =>
    rw [mfUsed_succ, Finset.range_add_one, Finset.filter_insert, ih]
    by_cases h : u = mfVert k n hk hn t
    · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem
        (fun hm => (Finset.mem_range.mp (Finset.mem_filter.mp hm).left).ne rfl)]
    · simp only [h, Ne.symm h, ↓reduceIte]

private theorem mfUsed_exists_visit (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {r : ℕ} {u : Fin (k ^ (n - 1))} {c : ℕ} (hc : c < mfUsed k n hk hn r u) :
    ∃ s < r, mfVert k n hk hn s = u ∧ mfUsed k n hk hn s u = c := by
  induction r with
  | zero => rw [mfUsed_zero] at hc; omega
  | succ r ih =>
    rw [mfUsed_succ] at hc
    split_ifs at hc with hu
    · by_cases hce : c = mfUsed k n hk hn r u
      · exact ⟨r, Nat.lt_succ_self r, hu.symm, hce.symm⟩
      · obtain ⟨s, hsr, hsv, hsu⟩ := ih (by omega)
        exact ⟨s, by omega, hsv, hsu⟩
    · obtain ⟨s, hsr, hsv, hsu⟩ := ih hc
      exact ⟨s, by omega, hsv, hsu⟩

private theorem mfSum_used (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) :
    (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn t u) = t := by
  induction t with
  | zero => simp [mfUsed_zero]
  | succ t ih =>
    have h1 : (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn (t + 1) u) =
        ∑ u : Fin (k ^ (n - 1)),
          (mfUsed k n hk hn t u + if u = mfVert k n hk hn t then 1 else 0) :=
      Finset.sum_congr rfl fun u _ => by rw [mfUsed_succ]; split_ifs <;> omega
    rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih]

private theorem mfFlow_balance (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn t u + (if mfVert k n hk hn t = u then 1 else 0) =
      ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card +
        (if mfVert k n hk hn 0 = u then 1 else 0) := by
  induction t with
  | zero => simp [mfUsed_zero]
  | succ t ih =>
    rw [mfUsed_succ, Finset.range_add_one, Finset.filter_insert]
    have hnot : t ∉ (Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u :=
      fun hm => (Finset.mem_range.mp (Finset.mem_filter.mp hm).left).ne rfl
    by_cases hcur : mfVert k n hk hn t = u <;> by_cases hnext : mfVert k n hk hn (t + 1) = u <;>
      simp only [hcur, eq_comm (a := u), hnext, ↓reduceIte,
        Finset.card_insert_of_notMem hnot] at ih ⊢ <;> omega

private theorem mfArc_eq_appendArc_iff {k n : ℕ} {hk : 1 ≤ k} {hn : 1 ≤ n}
    {p : ℕ} (hp : mfUsed k n hk hn p (mfVert k n hk hn p) < k)
    {v : Fin (k ^ (n - 1))} {c : Fin k} :
    mfArc k n hk hn p = deBruijnAppendArc k n hn v c ↔
      mfVert k n hk hn p = v ∧ mfUsed k n hk hn p v = c.val := by
  constructor
  · intro harc
    have htv : mfVert k n hk hn p = v := by
      have h1 := congrArg (deBruijnDigraph k n hk hn).tail harc
      simpa only [mfArc, deBruijn_tail_appendArc] using h1
    have hval := congrArg Fin.val harc
    simp only [mfArc, deBruijnAppendArc, htv] at hval
    rw [htv] at hp
    rw [Nat.mod_eq_of_lt hp] at hval
    exact ⟨htv, Nat.add_left_cancel hval⟩
  · rintro ⟨htv, hu⟩
    simp only [mfArc, htv, hu, Nat.mod_eq_of_lt c.is_lt]

private theorem mfUsed_full_of_mfArc_eq_max {k n : ℕ} {hk : 1 ≤ k} {hn : 1 ≤ n}
    {p t : ℕ} (hpt : p < t) (hp : mfUsed k n hk hn p (mfVert k n hk hn p) < k)
    {v : Fin (k ^ (n - 1))} (hle : mfUsed k n hk hn t v ≤ k)
    (harc : mfArc k n hk hn p =
      deBruijnAppendArc k n hn v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    mfUsed k n hk hn t v = k := by
  obtain ⟨htv, hu⟩ := (mfArc_eq_appendArc_iff hp).mp harc
  have hmono := mfUsed_mono k n hk hn (Nat.succ_le_of_lt hpt) v
  rw [mfUsed_succ, ite_eq_left htv.symm] at hmono
  dsimp only at hu
  omega

private theorem mfArc_injOn_of_used_le (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k) :
    Set.InjOn (mfArc k n hk hn) (Finset.range t) := by
  intro s₁ hs₁ s₂ hs₂ harc
  rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hs₂ hs₁ harc.symm (Ne.symm hne) (by omega)
  obtain ⟨htail, hu⟩ := (mfArc_eq_appendArc_iff (hbound s₁ hs₁)).mp harc
  dsimp only at hu
  rw [Nat.mod_eq_of_lt (hbound s₂ hs₂)] at hu
  have hmono := mfUsed_mono k n hk hn (Nat.succ_le_of_lt hlt) (mfVert k n hk hn s₁)
  rw [mfUsed_succ, ite_eq_left rfl, htail] at hmono
  omega

private def mfInArcs (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) : Finset (Fin (k ^ n)) :=
  ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).image (mfArc k n hk hn)

private theorem mfInArcs_subset (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfInArcs k n hk hn t u ⊆
      (Finset.univ : Finset (Fin (k ^ n))).filter
        fun e => (deBruijnDigraph k n hk hn).head e = u := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← mfVert_succ]; exact (Finset.mem_filter.mp hs).right⟩

private theorem mfInArcs_card (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    (u : Fin (k ^ (n - 1))) :
    (mfInArcs k n hk hn t u).card =
      ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card :=
  Finset.card_image_of_injOn ((mfArc_injOn_of_used_le k n hk hn hbound).mono fun _ hs =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp hs).left)

private theorem mfInCount_le_k (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    (u : Fin (k ^ (n - 1))) :
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card ≤ k :=
  calc
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card
        = (mfInArcs k n hk hn t u).card := (mfInArcs_card k n hk hn hbound u).symm
    _ ≤ wordInDeg (deBruijnDigraph k n hk hn) u :=
        Finset.card_le_card (mfInArcs_subset k n hk hn t u)
    _ = k := deBruijn_inDeg_eq k n hk hn u

private theorem mfInCount_lt_k_of_unused_max (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    {v : Fin (k ^ (n - 1))} (hv : mfUsed k n hk hn t v < k) :
    ((Finset.range t).filter fun s =>
        mfVert k n hk hn (s + 1) =
          (deBruijnDigraph k n hk hn).head
            (deBruijnAppendArc k n hn v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)).card < k := by
  set eMax := deBruijnAppendArc k n hn v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  set w := (deBruijnDigraph k n hk hn).head eMax
  calc
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = w).card
        = (mfInArcs k n hk hn t w).card := (mfInArcs_card k n hk hn hbound w).symm
    _ < wordInDeg (deBruijnDigraph k n hk hn) w := by
        refine Finset.card_lt_card ⟨mfInArcs_subset k n hk hn t w, fun hsub => ?_⟩
        have hmem : eMax ∈ mfInArcs k n hk hn t w :=
          hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hmem
        have hst : s < t := Finset.mem_range.mp (Finset.mem_filter.mp hs).left
        have hfull := mfUsed_full_of_mfArc_eq_max hst (hbound s hst) (le_of_lt hv) hs_eq
        omega
    _ = k := deBruijn_inDeg_eq k n hk hn w

private theorem mfInArcs_exists_of_full (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    {u : Fin (k ^ (n - 1))} (hfull : mfUsed k n hk hn t u = k) (hne : u ≠ mfVert k n hk hn 0)
    {e : Fin (k ^ n)} (he : (deBruijnDigraph k n hk hn).head e = u) :
    ∃ p < t, mfArc k n hk hn p = e := by
  have hbal := mfFlow_balance k n hk hn t u
  have hin_le := mfInCount_le_k k n hk hn hbound u
  simp only [hfull, Ne.symm hne, ↓reduceIte] at hbal
  have heq := Finset.eq_of_subset_of_card_le (mfInArcs_subset k n hk hn t u) (by
    rw [mfInArcs_card k n hk hn hbound u]
    have hdeg : ((Finset.univ : Finset (Fin (k ^ n))).filter
        fun e' => (deBruijnDigraph k n hk hn).head e' = u).card = k := deBruijn_inDeg_eq k n hk hn u
    omega)
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp
    (show e ∈ mfInArcs k n hk hn t u from heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  exact ⟨p, Finset.mem_range.mp (Finset.mem_filter.mp hp).left, hpeq⟩

/-! ### Initial words, rotor termination, and cyclic-window alignment -/

private theorem mfVert_zero_word (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn 0) =
      fun _ => ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  apply (finWordBaseEquiv k (n - 1) hk).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [mfVert_zero]
  simp only [finWordBaseEquiv, Equiv.coe_fn_mk]
  have hgeo : ∀ d : ℕ, (∑ j : Fin d, (k - 1) * k ^ (d - 1 - j.val)) = k ^ d - 1 := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      have hpre : (∑ j : Fin d, (k - 1) * k ^ (d + 1 - 1 - j.castSucc.val)) =
          (∑ j : Fin d, (k - 1) * k ^ (d - 1 - j.val)) * k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := j.is_lt
        rw [show d + 1 - 1 - j.castSucc.val = (d - 1 - j.val) + 1 by
            simp only [Fin.val_castSucc]; omega, pow_succ, mul_assoc]
      rw [hpre, ih, Nat.sub_mul, one_mul, ← pow_succ]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hge : k ≤ k ^ (d + 1) := by
        calc k = 1 * k := (one_mul k).symm
          _ ≤ k ^ d * k := Nat.mul_le_mul_right k (Nat.pow_pos hk)
          _ = k ^ (d + 1) := (pow_succ k d).symm
      omega
  exact (hgeo (n - 1)).symm

private theorem mfShiftMax_iter_eq_root (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    (fun u : Fin (k ^ (n - 1)) =>
      (deBruijnDigraph k n hk hn).head
        (deBruijnAppendArc k n hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))^[n - 1] v =
      mfVert k n hk hn 0 := by
  let f : Fin (k ^ (n - 1)) → Fin (k ^ (n - 1)) := fun u =>
    (deBruijnDigraph k n hk hn).head
      (deBruijnAppendArc k n hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
  have hiter : ∀ (t : ℕ) (j : Fin (n - 1)), n - 1 - t ≤ j.val →
      ((finWordBaseEquiv k (n - 1) hk).symm (f^[t] v) j).val = k - 1 := by
    intro t
    induction t with
    | zero => intro j hj; have := j.is_lt; omega
    | succ t ih =>
      intro j hj
      rw [Function.iterate_succ_apply', wordOf_head, deBruijn_word_appendArc]
      split_ifs with hlt
      · exact ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega)
      · rfl
  apply (finWordBaseEquiv k (n - 1) hk).symm.injective
  funext j
  rw [mfVert_zero_word k n hk hn]
  exact Fin.ext (hiter (n - 1) j (by omega))

private theorem mfUsed_bound_all (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ t ≤ k ^ n, (∀ u, mfUsed k n hk hn t u ≤ k) ∧
      (t < k ^ n → mfUsed k n hk hn t (mfVert k n hk hn t) < k) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    cases t with
    | zero => exact ⟨fun _ => Nat.zero_le k, fun _ => hk⟩
    | succ t =>
      have hprev := ih t (Nat.lt_succ_self t) (Nat.le_of_succ_le ht)
      have hbound : ∀ s < t + 1, mfUsed k n hk hn s (mfVert k n hk hn s) < k :=
        fun s hs => (ih s hs (by omega)).right (by omega)
      have hle : ∀ u, mfUsed k n hk hn (t + 1) u ≤ k := fun u => by
        rw [mfUsed_succ]
        split_ifs with hu
        · subst hu; exact hprev.right (by omega)
        · exact hprev.left u
      refine ⟨hle, fun hlt => ?_⟩
      by_contra hge
      have hfull_cur : mfUsed k n hk hn (t + 1) (mfVert k n hk hn (t + 1)) = k :=
        le_antisymm (hle _) (not_lt.mp hge)
      have hroot : mfVert k n hk hn (t + 1) = mfVert k n hk hn 0 := by
        by_contra hne
        have hbal := mfFlow_balance k n hk hn (t + 1) (mfVert k n hk hn (t + 1))
        have hin := mfInCount_le_k k n hk hn hbound (mfVert k n hk hn (t + 1))
        simp only [hfull_cur, ↓reduceIte, Ne.symm hne] at hbal
        omega
      let f : Fin (k ^ (n - 1)) → Fin (k ^ (n - 1)) := fun u =>
        (deBruijnDigraph k n hk hn).head
          (deBruijnAppendArc k n hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
      have hall_full : ∀ v, mfUsed k n hk hn (t + 1) v = k := fun v => by
        by_contra hne
        have hiter : ∀ m, mfUsed k n hk hn (t + 1) (f^[m] v) < k := fun m => by
          induction m with
          | zero => exact lt_of_le_of_ne (hle v) hne
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            have hin : ((Finset.range (t + 1)).filter
                fun s => mfVert k n hk hn (s + 1) = f (f^[m] v)).card < k :=
              mfInCount_lt_k_of_unused_max k n hk hn hbound ihm
            have hbal := mfFlow_balance k n hk hn (t + 1) (f (f^[m] v))
            rw [hroot] at hbal
            omega
        have hroot_lt := hiter (n - 1)
        rw [mfShiftMax_iter_eq_root k n hk hn v, ← hroot, hfull_cur] at hroot_lt
        exact lt_irrefl k hroot_lt
      have hsum := mfSum_used k n hk hn (t + 1)
      simp only [hall_full, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_sub_one_mul (Nat.ne_of_gt hn) k] at hsum
      omega

private theorem mfVert_end_eq_root (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    mfVert k n hk hn (k ^ n) = mfVert k n hk hn 0 := by
  have hbound : ∀ s < k ^ n, mfUsed k n hk hn s (mfVert k n hk hn s) < k :=
    fun s hs => (mfUsed_bound_all k n hk hn s (le_of_lt hs)).right hs
  have hall_le := (mfUsed_bound_all k n hk hn (k ^ n) le_rfl).left
  have hsum := mfSum_used k n hk hn (k ^ n)
  have hall_full : ∀ u, mfUsed k n hk hn (k ^ n) u = k := fun u => by
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun v _ => hall_le v)
      ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hall_le u) hne⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      pow_sub_one_mul (Nat.ne_of_gt hn) k] at hsum_lt
    omega
  by_contra hne
  have hbal := mfFlow_balance k n hk hn (k ^ n) (mfVert k n hk hn (k ^ n))
  have hin := mfInCount_le_k k n hk hn hbound (mfVert k n hk hn (k ^ n))
  simp only [hall_full, ↓reduceIte, Ne.symm hne] at hbal
  omega

private theorem mfWord_arc_eq_cyclicWindow (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (i : Fin (k ^ n)) (j : Fin n) :
    cyclicWindow k n hk (martinFordDeBruijn k n hk hn) i j =
      (finWordBaseEquiv k n hk).symm
        (mfArc k n hk hn ((i.val + (n - 1)) % k ^ n)) j := by
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have : NeZero (k ^ n) := ⟨hkn_pos.ne'⟩
  let toFin : ℕ → Fin (k ^ n) := fun m => ⟨m % k ^ n, Nat.mod_lt m hkn_pos⟩
  have htoFin_add : ∀ a b, toFin (a + b) = toFin a + toFin b := fun a b =>
    Fin.ext (by simp [toFin, Fin.val_add])
  have hprev_step : ∀ (t : Fin (k ^ n)),
      (deBruijnDigraph k n hk hn).tail (mfArc k n hk hn t.val) =
        (deBruijnDigraph k n hk hn).head (mfArc k n hk hn (t - toFin 1).val) := fun t => by
    rw [mfArc, deBruijn_tail_appendArc, ← mfVert_succ]
    have hval : (t - toFin 1).val + 1 = if t.val = 0 then k ^ n else t.val := by
      have hadd := congrArg Fin.val (sub_add_cancel t (toFin 1))
      rw [Fin.val_add] at hadd
      have h1 : (toFin 1).val = 1 % k ^ n := rfl
      by_cases hkn1 : k ^ n = 1
      · have ht0 : t.val = 0 := by omega
        have hp0 : (t - toFin 1).val = 0 := by omega
        simp [ht0, hp0, hkn1]
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        rw [h1] at hadd
        have hlt := (t - toFin 1).is_lt
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte]
          by_contra hne
          rw [Nat.mod_eq_of_lt (by omega)] at hadd
          omega
        · simp only [ht0, ↓reduceIte]
          by_cases hwrap : (t - toFin 1).val + 1 = k ^ n
          · rw [hwrap, Nat.mod_self] at hadd; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hadd; exact hadd
    rw [hval]
    split_ifs with ht0
    · rw [mfVert_end_eq_root, ht0]
    · rfl
  have hback : ∀ (d : ℕ) (_hd : d < n) (t : Fin (k ^ n)),
      (finWordBaseEquiv k n hk).symm (mfArc k n hk hn t.val) ⟨n - 1 - d, by omega⟩ =
        martinFordDeBruijn k n hk hn (t - toFin d) := by
    intro d
    induction d with
    | zero =>
      intro _ t
      rw [mfArc, deBruijn_word_appendArc]
      simp only [Nat.sub_zero, lt_irrefl, ↓reduceDIte,
        show toFin 0 = 0 from Fin.ext (by simp [toFin]), sub_zero, martinFordDeBruijn_eq_mfUsed]
    | succ d ih =>
      intro hd t
      have hcoord := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm (hprev_step t))
        ⟨n - 1 - (d + 1), by omega⟩
      simp only [wordOf_tail, wordOf_head] at hcoord
      have hsub : t - toFin 1 - toFin d = t - toFin (d + 1) := by
        rw [sub_sub, ← htoFin_add, add_comm 1 d]
      rw [hcoord, show (⟨n - 1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ from
          Fin.ext (by dsimp only; omega), ih (by omega), hsub]
  let t : Fin (k ^ n) := i + toFin (n - 1)
  have ht_val : t.val = (i.val + (n - 1)) % k ^ n := by simp [t, toFin, Fin.val_add]
  have hsub_eq : t - toFin (n - 1 - j.val) = i + toFin j.val := by
    have hsplit : toFin (n - 1) = toFin j.val + toFin (n - 1 - j.val) := by
      rw [← htoFin_add, Nat.add_sub_of_le (by omega)]
    dsimp only [t]
    rw [hsplit, ← add_assoc, add_sub_cancel_right]
  have hj_eq : j = ⟨n - 1 - (n - 1 - j.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  conv_rhs => rw [hj_eq, ← ht_val]
  rw [hback (n - 1 - j.val) (by omega) t, hsub_eq]
  simp only [cyclicWindow]
  exact congrArg (martinFordDeBruijn k n hk hn) (Fin.ext (by simp [toFin, Fin.val_add]))

private theorem mfVert_initial_word (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n) :
    ∀ s < n,
      (∀ j : Fin (n - 1),
        (finWordBaseEquiv k (n - 1) (by omega)).symm (mfVert k n (by omega) (by omega) s) j =
          if j.val < n - 1 - s then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩) ∧
      mfUsed k n (by omega) (by omega) s (mfVert k n (by omega) (by omega) s) = 0 := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    have hword : ∀ j : Fin (n - 1),
        (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn s) j =
          if j.val < n - 1 - s then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩ := by
      cases s with
      | zero =>
        intro j
        rw [mfVert_zero_word k n hk hn]
        simp only [Nat.sub_zero, j.is_lt, ↓reduceIte]
      | succ s' =>
        intro j
        have hprev := ih s' (Nat.lt_succ_self s') (by omega)
        rw [mfVert_succ, wordOf_head, mfArc, deBruijn_word_appendArc]
        have hj_lt := j.is_lt
        split_ifs with hj hlt1 hlt2
        · dsimp only at hj
          rw [hprev.left ⟨j.val + 1, hj⟩]
          simp only [show j.val + 1 < n - 1 - s' by omega, ↓reduceIte]
        · dsimp only at hj
          rw [hprev.left ⟨j.val + 1, hj⟩]
          simp only [show ¬ (j.val + 1 < n - 1 - s') by omega, ↓reduceIte]
        · dsimp only at hj; omega
        · exact Fin.ext (by simp only [hprev.right, Nat.zero_mod])
    refine ⟨hword, ?_⟩
    rw [mfUsed_eq_card_visits, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hEq
    rw [Finset.mem_range] at hr
    have h1 := hword ⟨n - 1 - s, by omega⟩
    have h2 := (ih r hr (by omega)).left ⟨n - 1 - s, by omega⟩
    rw [hEq] at h2
    have hval := congrArg Fin.val (h1.symm.trans h2)
    simp only [lt_irrefl, ↓reduceIte, show n - 1 - s < n - 1 - r by omega] at hval
    omega

private theorem mfVert_initial_injOn (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {a b : ℕ} (ha : a < n) (hb : b < n)
    (hEq : mfVert k n (by omega) (by omega) a = mfVert k n (by omega) (by omega) b) : a = b := by
  by_contra hab
  wlog hlt : a < b generalizing a b
  · exact this hb ha hEq.symm (Ne.symm hab) (by omega)
  have h1 := (mfVert_initial_word k n hk2 hn2 a ha).left ⟨n - 1 - b, by omega⟩
  have h2 := (mfVert_initial_word k n hk2 hn2 b hb).left ⟨n - 1 - b, by omega⟩
  rw [hEq] at h1
  have hval := congrArg Fin.val (h1.symm.trans h2)
  simp only [show n - 1 - b < n - 1 - a by omega, lt_irrefl, ↓reduceIte] at hval
  omega

private theorem mfArc_initial_word (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {p : ℕ} (hp : p < n) (j : Fin n) :
    (finWordBaseEquiv k n (by omega)).symm (mfArc k n (by omega) (by omega) p) j =
      if j.val < n - 1 - p then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩ := by
  have hinit := mfVert_initial_word k n hk2 hn2 p hp
  rw [mfArc, deBruijn_word_appendArc]
  split_ifs with hj hlt
  · rw [hinit.left ⟨j.val, hj⟩]; simp only [hlt, ↓reduceIte]
  · rw [hinit.left ⟨j.val, hj⟩]; simp only [hlt, ↓reduceIte]
  · omega
  · exact Fin.ext (by simp only [hinit.right, Nat.zero_mod])

/-! ### Cut Lemma and strict lexicographic minimality -/

private theorem exists_first_diff {M : ℕ} {α : Type*} {f g : Fin M → α} (hne : f ≠ g) :
    ∃ t : Fin M, (∀ r < t, f r = g r) ∧ f t ≠ g t := by
  classical
  have hex : ∃ i : Fin M, f i ≠ g i := Function.ne_iff.mp hne
  exact ⟨Fin.find _ hex, fun _ hr => not_not.mp (Fin.find_min hex hr), Fin.find_spec hex⟩

private def mfShiftPrepend (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) : Fin (k ^ (n - 1)) :=
  (deBruijnDigraph k n hk hn).tail
    (deBruijnPrependArc k n hn ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ v)

private theorem wordOf_mfShiftPrepend_iter (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    ∀ (r : ℕ) (j : Fin (n - 1)),
      (finWordBaseEquiv k (n - 1) hk).symm ((mfShiftPrepend k n hk hn)^[r] v) j =
        if hj : j.val < r then ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        else (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val - r, by omega⟩
  | 0, j => by simp
  | r + 1, j => by
    rw [Function.iterate_succ_apply', mfShiftPrepend, wordOf_tail, deBruijn_word_prependArc]
    split_ifs with hj0 hlt
    · rfl
    · dsimp only at hj0; omega
    · dsimp only at hj0
      rw [wordOf_mfShiftPrepend_iter k n hk hn v r ⟨j.val - 1, by omega⟩,
        dite_eq_left (by dsimp only; omega)]
    · dsimp only at hj0
      rw [wordOf_mfShiftPrepend_iter k n hk hn v r ⟨j.val - 1, by omega⟩,
        dite_eq_right (by dsimp only; omega)]
      exact congrArg _ (Fin.ext (by dsimp only; omega))

private theorem mfPrependMax_eq_appendMax (k n : ℕ) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (v : Fin (k ^ (n - 1)))
    (hlast : ((finWordBaseEquiv k (n - 1) hk).symm v ⟨n - 2, by omega⟩).val = k - 1) :
    deBruijnPrependArc k n (by omega) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ v =
      deBruijnAppendArc k n (by omega) (mfShiftPrepend k n hk (by omega) v)
        ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  apply (finWordBaseEquiv k n hk).symm.injective
  funext j
  rw [deBruijn_word_prependArc, deBruijn_word_appendArc]
  split_ifs with hj0 hjl
  · rw [mfShiftPrepend, wordOf_tail, deBruijn_word_prependArc]; simp [hj0]
  · omega
  · rw [mfShiftPrepend, wordOf_tail, deBruijn_word_prependArc]; simp [hj0]
  · exact Fin.ext (by
      have hidx : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, hlast])

private def HasMaxRun (k n m : ℕ) (hk : 1 ≤ k) (hm : m ≤ n) (e : Fin (k ^ n)) : Prop :=
  ∃ pos : Fin (n - m + 1), ∀ q : Fin m,
    ((finWordBaseEquiv k n hk).symm e ⟨pos.val + q.val, by omega⟩).val = k - 1

private theorem mfShiftPrepend_word_mfArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (Q r : ℕ) (j : Fin (n - 1)) :
    (finWordBaseEquiv k (n - 1) hk).symm ((mfShiftPrepend k n hk hn)^[r] (mfVert k n hk hn Q)) j =
      if j.val < r then ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      else (finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨j.val - r, by omega⟩ := by
  rw [wordOf_mfShiftPrepend_iter, mfArc, deBruijn_word_appendArc]
  split_ifs <;> simp_all [Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.is_lt]

private theorem hasMaxRun_of_visit_initial (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {s t : ℕ} (hs : s < n - 1) (ht : 1 ≤ t)
    (hvisit : mfVert k n (by omega) (by omega) t = mfVert k n (by omega) (by omega) s) :
    HasMaxRun k n (n - 1 - s) (by omega) (by omega)
      (mfArc k n (by omega) (by omega) (t - 1)) := by
  refine ⟨⟨1, by omega⟩, fun q => ?_⟩
  have hhead : (deBruijnDigraph k n (by omega) (by omega)).head
      (mfArc k n (by omega) (by omega) (t - 1)) = mfVert k n (by omega) (by omega) s := by
    rw [← mfVert_succ, Nat.sub_add_cancel ht, hvisit]
  have hc := congrFun
    (congrArg (finWordBaseEquiv k (n - 1) (by omega)).symm hhead) ⟨q.val, by omega⟩
  rw [wordOf_head, (mfVert_initial_word k n hk2 hn2 s (by omega)).left] at hc
  simpa only [show q.val < n - 1 - s by omega, ↓reduceIte, show 1 + q.val = q.val + 1 by omega]
    using congrArg Fin.val hc

private theorem not_hasMaxRun_initial_succ (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {s : ℕ} (hs : s < n - 1) :
    ¬ HasMaxRun k n (n - 1 - s) (by omega) (by omega)
        (mfArc k n (by omega) (by omega) (s + 1)) := by
  rintro ⟨pos, hrun⟩
  have hq := hrun ⟨n - 1 - s - 1, by omega⟩
  have hinit := congrArg Fin.val
    (mfArc_initial_word k n hk2 hn2 (p := s + 1) (by omega) ⟨pos.val + (n - 1 - s - 1), by omega⟩)
  simp only [show ¬ (pos.val + (n - 1 - s - 1) < n - 1 - (s + 1)) by omega, ↓reduceIte] at hinit
  dsimp only at hq
  omega

private theorem hasMaxRun_prev_of_prefix_run (k n m : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {Q pos : ℕ} (hQ : 1 ≤ Q) (hpos : pos + m ≤ n - 1)
    (hrun : ∀ q : Fin m,
      ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨pos + q.val, by omega⟩).val = k - 1) :
    HasMaxRun k n m hk (by omega) (mfArc k n hk hn (Q - 1)) := by
  refine ⟨⟨pos + 1, by omega⟩, fun q => ?_⟩
  have hhead : (deBruijnDigraph k n hk hn).head (mfArc k n hk hn (Q - 1)) =
      (deBruijnDigraph k n hk hn).tail (mfArc k n hk hn Q) := by
    rw [← mfVert_succ, Nat.sub_add_cancel hQ, mfArc, deBruijn_tail_appendArc]
  have hc := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hhead) ⟨pos + q.val, by omega⟩
  simp only [wordOf_head, wordOf_tail] at hc
  simpa only [show pos + 1 + q.val = pos + q.val + 1 by omega] using
    (congrArg Fin.val hc).trans (hrun q)

private theorem mfUsed_full_of_last_max {k n : ℕ} {hk : 1 ≤ k} {hn : 1 ≤ n} {Q : ℕ}
    (hlt : mfUsed k n hk hn Q (mfVert k n hk hn Q) < k)
    (hlast : ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q)
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val = k - 1) :
    mfUsed k n hk hn (Q + 1) (mfVert k n hk hn Q) = k := by
  have h1 := congrArg Fin.val (deBruijn_word_appendArc k n hk hn (mfVert k n hk hn Q)
    ⟨mfUsed k n hk hn Q (mfVert k n hk hn Q) % k, Nat.mod_lt _ hk⟩
    ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
  simp only [lt_irrefl, ↓reduceDIte] at h1
  have hmod := Nat.mod_eq_of_lt hlt
  change ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) _).val =
    mfUsed k n hk hn Q (mfVert k n hk hn Q) % k at h1
  rw [mfUsed_succ, ite_eq_left rfl]
  omega

private theorem mfPrepend_shiftPrepend_word (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (Q r : ℕ) (j : Fin n) :
    ((finWordBaseEquiv k n hk).symm (deBruijnPrependArc k n hn
      ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
      ((mfShiftPrepend k n hk hn)^[r] (mfVert k n hk hn Q))) j).val =
      if j.val < r + 1 then k - 1
      else ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q)
        ⟨j.val - (r + 1), by omega⟩).val := by
  rw [deBruijn_word_prependArc]
  by_cases h0 : j.val = 0
  · simp [h0]
  · rw [dite_eq_right h0, mfShiftPrepend_word_mfArc]
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · exact congrArg (fun x => ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) x).val)
        (Fin.ext (by dsimp only; omega))

private theorem mfCut_step (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {s t : ℕ} (hs : s < n - 1) (ht_lo : n ≤ t) (ht_hi : t < k ^ n)
    (hvisit : mfVert k n (by omega) (by omega) t = mfVert k n (by omega) (by omega) s) :
    mfUsed k n (by omega) (by omega) t (mfVert k n (by omega) (by omega) (s + 1)) = k := by
  classical
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  set m := n - 1 - s
  have hm : m ≤ n := by omega
  have hbound : ∀ r < k ^ n, mfUsed k n hk hn r (mfVert k n hk hn r) < k :=
    fun r hr => (mfUsed_bound_all k n hk hn r (le_of_lt hr)).right hr
  have htm1_run := hasMaxRun_of_visit_initial k n hk2 hn2 hs (by omega) hvisit
  have hexQ : ∃ q, s < q ∧ HasMaxRun k n m hk hm (mfArc k n hk hn q) := ⟨t - 1, by omega, htm1_run⟩
  set Q := Nat.find hexQ
  obtain ⟨hQ_gt, posQ, hposQ_run⟩ := Nat.find_spec hexQ
  have hQ_lt : Q < t := lt_of_le_of_lt (Nat.find_min' hexQ ⟨by omega, htm1_run⟩) (by omega)
  have hQ_min : ∀ q, s < q → q < Q → ¬ HasMaxRun k n m hk hm (mfArc k n hk hn q) :=
    fun q hqs hqQ hrun => Nat.find_min hexQ hqQ ⟨hqs, hrun⟩
  have hQ_gt2 : s + 1 < Q := lt_of_le_of_ne hQ_gt fun hEq =>
    not_hasMaxRun_initial_succ k n hk2 hn2 hs (hEq.symm ▸ ⟨posQ, hposQ_run⟩)
  have hvQ_no : ∀ pos, (hpos : pos + m ≤ n - 1) → ¬ (∀ q : Fin m,
      ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q)
        ⟨pos + q.val, by have := q.is_lt; omega⟩).val = k - 1) :=
    fun pos hpos hrun => hQ_min (Q - 1) (by omega) (by omega)
      (hasMaxRun_prev_of_prefix_run k n m hk hn (by omega) hpos hrun)
  have hposQ_eq : posQ.val = s + 1 :=
    by_contra fun hne => hvQ_no posQ.val (by have := posQ.is_lt; omega) hposQ_run
  have hQ_tail : ∀ q (hq : q < m),
      ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨s + 1 + q, by omega⟩).val = k - 1 :=
    fun q hq => by simpa only [hposQ_eq] using hposQ_run ⟨q, hq⟩
  have hQ_s_ne : ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨s, by omega⟩).val ≠ k - 1 :=
    fun heq => hvQ_no s (by omega) fun q => by
      by_cases hq0 : q.val = 0
      · simpa only [hq0, add_zero] using heq
      · simpa only [show s + q.val = s + 1 + (q.val - 1) by omega] using
          hQ_tail (q.val - 1) (by omega)
  obtain ⟨i0, hi0_pref, hi0_ne'⟩ := exists_first_diff
    (f := (finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q)) (g := fun _ => ⟨k - 1, by omega⟩)
    fun h => hQ_s_ne (congrArg Fin.val (congrFun h ⟨s, by omega⟩))
  have hi0_ne : ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) i0).val ≠ k - 1 :=
    fun h => hi0_ne' (Fin.ext h)
  have hi0_lt_m : i0.val < m := by_contra fun hge => hvQ_no 0 (by omega) fun q => by
    simpa only [zero_add] using
      congrArg Fin.val (hi0_pref ⟨q.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
  let uVert : ℕ → Fin (k ^ (n - 1)) :=
    fun r => (mfShiftPrepend k n hk hn)^[r] (mfVert k n hk hn Q)
  have hstep_in : ∀ r ≤ m - 1 - i0.val, mfUsed k n hk hn (Q + 1) (uVert r) = k →
      ∃ p < Q, mfArc k n hk hn p = deBruijnPrependArc k n hn ⟨k - 1, by omega⟩ (uVert r) := by
    intro r hr hfull
    have hu_ne0 : uVert r ≠ mfVert k n hk hn 0 := fun hEq => hi0_ne (by
      have h0 := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hEq) ⟨i0.val + r, by omega⟩
      rw [mfShiftPrepend_word_mfArc, mfVert_zero_word] at h0
      simp only [show ¬ (i0.val + r < r) by omega, Nat.add_sub_cancel, ↓reduceIte] at h0
      exact congrArg Fin.val h0)
    obtain ⟨p, hp, hpeq⟩ := mfInArcs_exists_of_full k n hk hn (fun q hq => hbound q (by omega))
      hfull hu_ne0 (deBruijn_head_prependArc k n hk hn ⟨k - 1, by omega⟩ (uVert r))
    refine ⟨p, lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun hEq => hi0_ne (by
      have hc := congrArg Fin.val
        (congrFun (congrArg (finWordBaseEquiv k n hk).symm (hEq ▸ hpeq)) i0)
      rw [mfPrepend_shiftPrepend_word] at hc
      split_ifs at hc with hlt
      · exact hc
      · exact hc.trans (congrArg Fin.val (hi0_pref ⟨i0.val - (r + 1), by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))))), hpeq⟩
  have hu_full : ∀ r ≤ m - 1 - i0.val, mfUsed k n hk hn (Q + 1) (uVert r) = k := by
    intro r
    induction r with
    | zero =>
      intro _
      refine mfUsed_full_of_last_max (hbound Q (by omega)) ?_
      simpa only [show s + 1 + (m - 1) = n - 1 by omega] using hQ_tail (m - 1) (by omega)
    | succ r ih =>
      intro hr
      obtain ⟨p, hpQ, hpeq⟩ := hstep_in r (by omega) (ih (by omega))
      have hlast : ((finWordBaseEquiv k (n - 1) hk).symm (uVert r) ⟨n - 2, by omega⟩).val =
          k - 1 := by
        rw [mfShiftPrepend_word_mfArc, ite_eq_right (by dsimp only; omega)]
        simpa only [show s + 1 + (n - 2 - r - (s + 1)) = n - 2 - r by omega] using
          hQ_tail (n - 2 - r - (s + 1)) (by omega)
      rw [mfPrependMax_eq_appendMax k n hk hn2 (uVert r) hlast,
        show mfShiftPrepend k n hk hn (uVert r) = uVert (r + 1) from
          (Function.iterate_succ_apply' (mfShiftPrepend k n hk hn) r _).symm] at hpeq
      exact mfUsed_full_of_mfArc_eq_max (by omega) (hbound p (by omega))
        ((mfUsed_bound_all k n hk hn (Q + 1) (by omega)).left _) hpeq
  obtain ⟨p, hpQ, hpeq⟩ := hstep_in (m - 1 - i0.val) le_rfl (hu_full (m - 1 - i0.val) le_rfl)
  have hp_le_s : p ≤ s := by
    by_contra hgt
    refine hQ_min p (by omega) hpQ ⟨⟨0, by omega⟩, fun q => ?_⟩
    rw [hpeq, mfPrepend_shiftPrepend_word]
    split_ifs with hlt
    · rfl
    · dsimp only at hlt
      exact congrArg Fin.val (hi0_pref ⟨0 + q.val - (m - 1 - i0.val + 1), by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)))
  have hi0_zero : i0.val = 0 := by
    by_contra hi0_pos
    have hlast := congrArg Fin.val
      (congrFun (congrArg (finWordBaseEquiv k n hk).symm hpeq) ⟨n - 1, by omega⟩)
    rw [mfArc_initial_word k n hk2 hn2 (by omega), mfPrepend_shiftPrepend_word] at hlast
    simp only [show ¬ (n - 1 < n - 1 - p) by omega,
      show ¬ (n - 1 < m - 1 - i0.val + 1) by omega, ↓reduceIte] at hlast
    have hidx : (⟨n - 1 - (m - 1 - i0.val + 1), by omega⟩ : Fin n) =
        ⟨s + 1 + (i0.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, hQ_tail (i0.val - 1) (by omega)] at hlast
    omega
  have hp_eq_s : p = s := by
    by_contra hne
    have hm_e := congrArg Fin.val
      (congrFun (congrArg (finWordBaseEquiv k n hk).symm hpeq) ⟨m, by omega⟩)
    rw [mfArc_initial_word k n hk2 hn2 (by omega), mfPrepend_shiftPrepend_word] at hm_e
    simp only [show m < n - 1 - p by omega, show ¬ (m < m - 1 - i0.val + 1) by omega,
      ↓reduceIte] at hm_e
    exact hi0_ne (by
      simpa only [show (⟨m - (m - 1 - i0.val + 1), by omega⟩ : Fin n) = i0 from
        Fin.ext (by dsimp only; omega)] using hm_e.symm)
  have hu_final : uVert (m - 1 - i0.val) = mfVert k n hk hn (s + 1) := by
    rw [← deBruijn_head_prependArc k n hk hn ⟨k - 1, by omega⟩ (uVert (m - 1 - i0.val)), ← hpeq,
      hp_eq_s, ← mfVert_succ]
  exact le_antisymm ((mfUsed_bound_all k n hk hn t (le_of_lt ht_hi)).left _)
    (le_trans (hu_final ▸ hu_full (m - 1 - i0.val) le_rfl).ge
      (mfUsed_mono k n hk hn (show Q + 1 ≤ t by omega) (mfVert k n hk hn (s + 1))))

private theorem mfCut_all (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {s t : ℕ} (hs : s < n - 1) (ht_lo : n ≤ t) (ht_hi : t < k ^ n)
    (hvisit : mfVert k n (by omega) (by omega) t = mfVert k n (by omega) (by omega) s) :
    ∀ j, s + 1 ≤ j → j ≤ n - 1 →
      mfUsed k n (by omega) (by omega) t (mfVert k n (by omega) (by omega) j) = k := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  intro j hj1 hj2
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hjs : j = s
    · subst hjs; exact mfCut_step k n hk2 hn2 hs ht_lo ht_hi hvisit
    · have hj_full := ih (by omega) (by omega)
      rw [mfUsed_eq_card_visits] at hj_full
      have hcard_gt : 1 < ((Finset.range t).filter
          fun q => mfVert k n hk hn q = mfVert k n hk hn j).card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hcard_gt
      have hex_ge : ∃ t', n ≤ t' ∧ t' < t ∧ mfVert k n hk hn t' = mfVert k n hk hn j := by
        by_cases h1 : n ≤ q₁
        · exact ⟨q₁, h1, Finset.mem_range.mp (Finset.mem_filter.mp hq₁).left,
            (Finset.mem_filter.mp hq₁).right⟩
        · by_cases h2 : n ≤ q₂
          · exact ⟨q₂, h2, Finset.mem_range.mp (Finset.mem_filter.mp hq₂).left,
              (Finset.mem_filter.mp hq₂).right⟩
          · exact absurd ((mfVert_initial_injOn k n hk2 hn2 (by omega) (by omega)
              (Finset.mem_filter.mp hq₁).right).trans
              (mfVert_initial_injOn k n hk2 hn2 (by omega) (by omega)
                (Finset.mem_filter.mp hq₂).right).symm) hne
      obtain ⟨t', ht'_lo, ht'_hi, ht'_eq⟩ := hex_ge
      have hstep := mfCut_step k n hk2 hn2 (by omega) ht'_lo (by omega) ht'_eq
      have hmono := mfUsed_mono k n hk hn (le_of_lt ht'_hi) (mfVert k n hk hn (j + 1))
      have hle := (mfUsed_bound_all k n hk hn t (le_of_lt ht_hi)).left (mfVert k n hk hn (j + 1))
      omega

private theorem cyclicWindow_eq_wordOf_appendArc {k n : ℕ} {hk : 1 ≤ k} {hn : 1 ≤ n}
    {w : Fin (k ^ n) → Fin k} {idx : Fin (k ^ n)} {v : Fin (k ^ (n - 1))} {c : Fin k}
    (hpref : ∀ q : Fin (n - 1),
      cyclicWindow k n hk w idx ⟨q.val, by omega⟩ = (finWordBaseEquiv k (n - 1) hk).symm v q)
    (hlast : cyclicWindow k n hk w idx ⟨n - 1, by omega⟩ = c) :
    cyclicWindow k n hk w idx =
      (finWordBaseEquiv k n hk).symm (deBruijnAppendArc k n hn v c) := by
  funext l
  rw [deBruijn_word_appendArc]
  split_ifs with hl
  · exact hpref ⟨l.val, hl⟩
  · exact (congrArg (cyclicWindow k n hk w idx) (Fin.ext (by dsimp only; omega))).trans hlast

private theorem cyclicWindow_shift_prefix {k n : ℕ} {hk : 1 ≤ k} {hn : 1 ≤ n}
    {w : Fin (k ^ n) → Fin k} {idx : Fin (k ^ n)} {e : Fin (k ^ n)}
    (hwin : cyclicWindow k n hk w idx = (finWordBaseEquiv k n hk).symm e) (q : Fin (n - 1)) :
    cyclicWindow k n hk w ⟨(idx.val + 1) % k ^ n, Nat.mod_lt _ (Nat.pow_pos hk)⟩
        ⟨q.val, by omega⟩ =
      (finWordBaseEquiv k (n - 1) hk).symm ((deBruijnDigraph k n hk hn).head e) q := by
  rw [wordOf_head, ← congrFun hwin ⟨q.val + 1, by omega⟩]
  simp only [cyclicWindow, Nat.mod_add_mod]
  exact congrArg w (Fin.ext (by
    dsimp only; rw [show idx.val + 1 + q.val = idx.val + (q.val + 1) by omega]))

private theorem martinFordDeBruijn_isCyclic (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsCyclicDeBruijnSeq k n hk (martinFordDeBruijn k n hk hn) := by
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have hbound : ∀ s < k ^ n, mfUsed k n hk hn s (mfVert k n hk hn s) < k :=
    fun s hs => (mfUsed_bound_all k n hk hn s (le_of_lt hs)).right hs
  intro i₁ i₂ hwin
  have harc_eq : mfArc k n hk hn ((i₁.val + (n - 1)) % k ^ n) =
      mfArc k n hk hn ((i₂.val + (n - 1)) % k ^ n) :=
    (finWordBaseEquiv k n hk).symm.injective (funext fun j => by
      rw [← mfWord_arc_eq_cyclicWindow k n hk hn i₁ j,
        ← mfWord_arc_eq_cyclicWindow k n hk hn i₂ j, hwin])
  have : NeZero (k ^ n) := ⟨hkn_pos.ne'⟩
  have hmod : (i₁.val + (n - 1)) % k ^ n = (i₂.val + (n - 1)) % k ^ n :=
    mfArc_injOn_of_used_le k n hk hn hbound
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hkn_pos)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hkn_pos))) harc_eq
  exact add_right_cancel (b := ⟨(n - 1) % k ^ n, Nat.mod_lt _ hkn_pos⟩)
    (Fin.ext (by simpa only [Fin.val_add, Nat.add_mod_mod] using hmod))

private theorem martinFordDeBruijn_val_n_one (k : ℕ) (hk : 1 ≤ k) (i : Fin (k ^ 1)) :
    (martinFordDeBruijn k 1 hk (le_refl 1) i).val = i.val := by
  let v0 : Fin (k ^ (1 - 1)) := ⟨0, by simp⟩
  have hfin1 : ∀ u : Fin (k ^ (1 - 1)), u = v0 := fun u =>
    Fin.ext (by have := u.is_lt; simp at this; dsimp only [v0]; omega)
  have hval : ∀ t, mfUsed k 1 hk (le_refl 1) t v0 = t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [mfUsed_succ, hfin1 (mfVert k 1 hk (le_refl 1) t), ite_eq_left rfl, ih]
  rw [martinFordDeBruijn_eq_mfUsed, hfin1 (mfVert k 1 hk (le_refl 1) i.val), hval]
  exact Nat.mod_eq_of_lt (by simpa only [pow_one] using i.is_lt)

private theorem martinFordDeBruijn_init_zero (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    (r : Fin (k ^ n)) (hr : r.val < n) :
    martinFordDeBruijn k n (by omega) (by omega) r = ⟨0, by omega⟩ :=
  Fin.ext (by
    rw [martinFordDeBruijn_eq_mfUsed]
    simp only [(mfVert_initial_word k n hk2 hn2 r.val hr).right, Nat.zero_mod])

private theorem cyclicWindow_agree_mfArc {k n : ℕ} {hk : 1 ≤ k} {hn : 1 ≤ n}
    {w : Fin (k ^ n) → Fin k} {t : Fin (k ^ n)}
    (hpre : ∀ r < t, w r = martinFordDeBruijn k n hk hn r)
    {q : ℕ} (hq_lo : n - 1 ≤ q) (hq_hi : q ≤ t.val) {l : Fin n}
    (hl : q - (n - 1) + l.val < t.val) :
    cyclicWindow k n hk w ⟨q - (n - 1), by have := t.is_lt; omega⟩ l =
      (finWordBaseEquiv k n hk).symm (mfArc k n hk hn q) l := by
  have ht_lt := t.is_lt
  have hmf := mfWord_arc_eq_cyclicWindow k n hk hn ⟨q - (n - 1), by omega⟩ l
  rw [show (q - (n - 1) + (n - 1)) % k ^ n = q by
      rw [Nat.sub_add_cancel hq_lo, Nat.mod_eq_of_lt (by omega)]] at hmf
  simp only [cyclicWindow, Nat.mod_eq_of_lt (show q - (n - 1) + l.val < k ^ n by omega)] at hmf ⊢
  rw [hpre ⟨q - (n - 1) + l.val, by omega⟩ (Fin.mk_lt_mk.mpr hl), hmf]

private theorem martinFordDeBruijn_isZeroAnchored (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsZeroAnchoredDeBruijnSeq k n hk (martinFordDeBruijn k n hk hn) := by
  refine ⟨martinFordDeBruijn_isCyclic k n hk hn, funext fun j => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1; exact Fin.ext (by omega)
  by_cases hn1 : n = 1
  · subst hn1; exact Fin.ext (by simp [cyclicWindow, martinFordDeBruijn_val_n_one k hk])
  have hn_lt_kn : n < k ^ n := calc
    n ≤ k ^ (n - 1) := deBruijn_n_le_pow k n (by omega)
    _ < k ^ (n - 1) * k := lt_mul_of_one_lt_right (Nat.pow_pos hk) (by omega)
    _ = k ^ n := pow_sub_one_mul (Nat.ne_of_gt hn) k
  simp only [cyclicWindow, zero_add, Nat.mod_eq_of_lt (lt_trans j.is_lt hn_lt_kn)]
  exact martinFordDeBruijn_init_zero k n (by omega) (by omega)
    ⟨j.val, lt_trans j.is_lt hn_lt_kn⟩ j.is_lt

private theorem martinFordDeBruijn_lex_n_one (k : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ 1) → Fin k) (hw : IsCyclicDeBruijnSeq k 1 hk w)
    (hne : w ≠ martinFordDeBruijn k 1 hk (le_refl 1)) :
    ∃ t : Fin (k ^ 1),
      (∀ r : Fin (k ^ 1), r < t → w r = martinFordDeBruijn k 1 hk (le_refl 1) r) ∧
      martinFordDeBruijn k 1 hk (le_refl 1) t < w t := by
  have hmf_id := martinFordDeBruijn_val_n_one k hk
  obtain ⟨t, hpre, ht_ne⟩ := exists_first_diff hne
  refine ⟨t, hpre, by_contra fun hge => ?_⟩
  have hlt : (w t).val < t.val := by
    have h1 : (w t).val ≠ t.val := hmf_id t ▸ fun h => ht_ne (Fin.ext h)
    have h2 : ¬ t.val < (w t).val := hmf_id t ▸ hge
    omega
  let r : Fin (k ^ 1) := ⟨(w t).val, by simpa only [pow_one] using (w t).is_lt⟩
  have hwin_eq : cyclicWindow k 1 hk w r = cyclicWindow k 1 hk w t := funext fun j => by
    simp only [cyclicWindow, show j.val = 0 by omega, add_zero, Nat.mod_eq_of_lt r.is_lt,
      Nat.mod_eq_of_lt t.is_lt, hpre r hlt]
    exact Fin.ext (hmf_id r)
  exact (ne_of_lt hlt) (congrArg Fin.val (hw hwin_eq))

/-- **M. H. Martin (1934) and L. R. Ford Jr.'s (1957) Strict Lex-Minimality Theorem (`1 ≤ k,
n`).** -/
theorem martinFordDeBruijn_is_lex_smallest (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsZeroAnchoredDeBruijnSeq k n hk (martinFordDeBruijn k n hk hn) ∧
      ∀ w : Fin (k ^ n) → Fin k,
        IsCyclicDeBruijnSeq k n hk w → w ≠ martinFordDeBruijn k n hk hn →
        ∃ t : Fin (k ^ n),
          (∀ r : Fin (k ^ n), r < t → w r = martinFordDeBruijn k n hk hn r) ∧
          martinFordDeBruijn k n hk hn t < w t := by
  refine ⟨martinFordDeBruijn_isZeroAnchored k n hk hn, fun w hw hne => ?_⟩
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have hbound : ∀ s < k ^ n, mfUsed k n hk hn s (mfVert k n hk hn s) < k :=
    fun s hs => (mfUsed_bound_all k n hk hn s (le_of_lt hs)).right hs
  by_cases hk1 : k = 1
  · subst hk1
    exact absurd (funext fun _ => Fin.ext (by omega)) hne
  by_cases hn1 : n = 1
  · subst hn1
    exact martinFordDeBruijn_lex_n_one k hk w hw hne
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨t, hpre, ht_ne⟩ := exists_first_diff hne
  refine ⟨t, hpre, by_contra fun hnotlt => ?_⟩
  have hwt_lt : (w t).val < (martinFordDeBruijn k n hk hn t).val :=
    lt_of_le_of_ne (not_lt.mp hnotlt) (fun h => ht_ne (Fin.ext h))
  have ht_ge_n : n ≤ t.val := by_contra fun hlt =>
    Nat.not_lt_zero _ (congrArg Fin.val (martinFordDeBruijn_init_zero k n hk2 hn2 t (by omega)) ▸
      hwt_lt)
  have hwt_lt_used : (w t).val < mfUsed k n hk hn t.val (mfVert k n hk hn t.val) :=
    Nat.mod_eq_of_lt (hbound t.val t.is_lt) ▸ hwt_lt
  obtain ⟨s, hst, hs_vert, hs_used⟩ := mfUsed_exists_visit k n hk hn hwt_lt_used
  have ht_lt := t.is_lt
  have hwin_pre : ∀ (q : ℕ), n - 1 ≤ q → (_hq : q < t.val) →
      cyclicWindow k n hk w ⟨q - (n - 1), by omega⟩ =
        (finWordBaseEquiv k n hk).symm (mfArc k n hk hn q) := fun q hq_lo hq_hi =>
    funext fun l => cyclicWindow_agree_mfArc hpre hq_lo (le_of_lt hq_hi) (by have := l.is_lt; omega)
  have hwin_w_t : cyclicWindow k n hk w ⟨t.val - (n - 1), by omega⟩ =
      (finWordBaseEquiv k n hk).symm (mfArc k n hk hn s) := by
    rw [(mfArc_eq_appendArc_iff (hbound s (by omega))).mpr ⟨rfl, hs_vert ▸ hs_used⟩]
    refine cyclicWindow_eq_wordOf_appendArc (hn := hn) (fun q => ?_) (by
      simp only [cyclicWindow]
      exact congrArg w (Fin.ext (by
        dsimp only
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ht_lt])))
    rw [cyclicWindow_agree_mfArc hpre (by omega) le_rfl (by dsimp only; have := q.is_lt; omega),
      mfArc, deBruijn_word_appendArc, dite_eq_left q.is_lt, hs_vert]
  by_cases hs_ge : n - 1 ≤ s
  · have hval : s - (n - 1) = t.val - (n - 1) :=
      congrArg Fin.val (hw ((hwin_pre s hs_ge hst).trans hwin_w_t.symm))
    omega
  have hcut := mfCut_all k n hk2 hn2 (by omega) ht_ge_n ht_lt hs_vert.symm
  have hwin_init : ∀ (j : ℕ) (idx : Fin (k ^ n)), s + 1 ≤ j → j ≤ n - 1 →
      t.val - (n - 1) < idx.val →
      (∀ q : Fin (n - 1), cyclicWindow k n hk w idx ⟨q.val, by omega⟩ =
        (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn j) q) →
      cyclicWindow k n hk w idx =
        (finWordBaseEquiv k n hk).symm (mfArc k n hk hn j) := fun j idx hj1 hj2 hidx_gt hpref => by
    set c := cyclicWindow k n hk w idx ⟨n - 1, by omega⟩
    have hc0 : c = ⟨0, hk⟩ := by
      by_contra hcne
      obtain ⟨p, hpt, hpv, hpu⟩ := mfUsed_exists_visit k n hk hn
        (show c.val < mfUsed k n hk hn t.val (mfVert k n hk hn j) by
          rw [hcut j hj1 hj2]; exact c.is_lt)
      have hp_ge_n : n ≤ p := by_contra fun hlt =>
        hcne (Fin.ext (hpu.symm.trans (hpv ▸ (mfVert_initial_word k n hk2 hn2 p (by omega)).right)))
      have hwin_idx := cyclicWindow_eq_wordOf_appendArc (hn := hn) (c := c) hpref rfl
      rw [← (mfArc_eq_appendArc_iff (hbound p (by omega))).mpr ⟨hpv, hpu⟩] at hwin_idx
      have hval : p - (n - 1) = idx.val :=
        congrArg Fin.val (hw ((hwin_pre p (by omega) hpt).trans hwin_idx.symm))
      omega
    rw [cyclicWindow_eq_wordOf_appendArc (hn := hn) hpref hc0]
    congr 1
    exact ((mfArc_eq_appendArc_iff (hbound j (by omega)) (c := ⟨0, hk⟩)).mpr
      ⟨rfl, (mfVert_initial_word k n hk2 hn2 j (by omega)).right⟩).symm
  have hchain : ∀ (d : ℕ) (_hd : s + 1 + d ≤ n - 1) (q : Fin (n - 1)),
      cyclicWindow k n hk w ⟨t.val - (n - 1) + 1 + d, by omega⟩ ⟨q.val, by omega⟩ =
        (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn (s + 1 + d)) q := by
    intro d
    induction d with
    | zero =>
      intro _ q
      simpa only [Nat.mod_eq_of_lt (show t.val - (n - 1) + 1 < k ^ n by omega), add_zero,
        ← mfVert_succ] using cyclicWindow_shift_prefix (hn := hn) hwin_w_t q
    | succ d ih =>
      intro hd q
      let idx : Fin (k ^ n) := ⟨t.val - (n - 1) + 1 + d, by omega⟩
      have hshift := cyclicWindow_shift_prefix (hn := hn)
        (hwin_init (s + 1 + d) idx (by omega) (by omega) (by dsimp only [idx]; omega)
          (ih (by omega))) q
      have hidx_eq : (⟨(idx.val + 1) % k ^ n, Nat.mod_lt _ hkn_pos⟩ : Fin (k ^ n)) =
          ⟨t.val - (n - 1) + 1 + (d + 1), by omega⟩ := Fin.ext (by
        dsimp only [idx]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [hidx_eq, ← mfVert_succ, show s + 1 + d + 1 = s + 1 + (d + 1) by omega] at hshift
      exact hshift
  let idxEnd : Fin (k ^ n) := ⟨t.val - s, by omega⟩
  have hwin_end := hwin_init (n - 1) idxEnd (by omega) le_rfl (by dsimp only [idxEnd]; omega)
    fun q => by
      simpa only [idxEnd, show t.val - (n - 1) + 1 + (n - 1 - (s + 1)) = t.val - s by omega,
        show s + 1 + (n - 1 - (s + 1)) = n - 1 by omega] using hchain (n - 1 - (s + 1)) (by omega) q
  have hval : (n - 1) - (n - 1) = t.val - s :=
    congrArg Fin.val (hw ((hwin_pre (n - 1) le_rfl (by omega)).trans hwin_end.symm))
  omega

end Cslib.Combinatorics.DeBruijnUniversalCycles
