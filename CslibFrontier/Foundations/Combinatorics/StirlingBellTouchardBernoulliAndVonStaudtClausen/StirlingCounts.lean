/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Combinatorial interpretations of Stirling numbers of both kinds

Establishes the three fundamental combinatorial counting theorems for Mathlib's
`Nat.stirlingFirst` and `Nat.stirlingSecond` without `Real` or `Complex`:

* `stirlingCycleCount` and `card_perm_cycleCount_eq_stirlingFirst`: exact count of permutations of
  `Fin n` with `k` disjoint cycles (including fixed points).
* `card_surjective_eq_factorial_mul_stirlingSecond`: exact count of surjections `Fin n → Fin k`.
* `card_finpartition_eq_stirlingSecond`: exact count of `k`-block `Finpartition`s of `Fin n`,
  proved by fiberwise double counting against `card_surjective_eq_factorial_mul_stirlingSecond`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

private theorem card_univ_product_fin {α : Type*} (m : ℕ) (s : Finset α) :
    ((Finset.univ : Finset (Fin m)) ×ˢ s).card = m * s.card := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-! ### Cycle counts of permutations (`Nat.stirlingFirst`) -/

/-- Computable total cycle count of `σ : Equiv.Perm (Fin n)` (including fixed points / 1-cycles),
counting unique orbit minima `v` with `∀ t : Fin n, v ≤ (σ ^ t.val) v`. Unlike Mathlib's
`Equiv.Perm.cycleType` (which excludes 1-cycles), this counts every disjoint cycle. -/
@[expose] def stirlingCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin n => ∀ t : Fin n, v ≤ (σ ^ t.val) v).card

private theorem perm_orbit_min_iff_forall_nat {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (∀ t : Fin n, v ≤ (σ ^ t.val) v) ↔ ∀ r : ℕ, v ≤ (σ ^ r) v := by
  refine ⟨fun h r => ?_, fun h t => h t.val⟩
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => (σ ^ i.val) v) (by simp)
  have hper : ∃ L : ℕ, 0 < L ∧ L ≤ n ∧ (σ ^ L) v = v := by
    wlog hlt : a.val < b.val generalizing a b with H
    · exact H b a hab.symm heq.symm (by omega)
    refine ⟨b.val - a.val, by omega, by omega, (σ ^ a.val).injective ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
  obtain ⟨L, hL_pos, hL_le, hL_fix⟩ := hper
  have hmul : ∀ q : ℕ, (σ ^ (L * q)) v = v := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hL_fix, ih]
  have hmod : (σ ^ r) v = (σ ^ (r % L)) v := by
    conv_lhs => rw [← Nat.div_add_mod r L, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  rw [hmod]
  exact h ⟨r % L, lt_of_lt_of_le (Nat.mod_lt r hL_pos) hL_le⟩

private def liftPermFin {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) fun i => (σ i).castSucc
  invFun := Fin.lastCases (Fin.last n) fun i => (σ.symm i).castSucc
  left_inv := Fin.lastCases (by simp) fun i => by simp
  right_inv := Fin.lastCases (by simp) fun i => by simp

@[local simp]
private theorem liftPermFin_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermFin σ i.castSucc = (σ i).castSucc := by
  simp [liftPermFin]

@[local simp]
private theorem liftPermFin_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermFin σ (Fin.last n) = Fin.last n := by
  simp [liftPermFin]

private theorem liftPermFin_pow_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (liftPermFin σ ^ r) i.castSucc = ((σ ^ r) i).castSucc := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, liftPermFin_castSucc]

private theorem liftPermFin_pow_last {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (liftPermFin σ ^ r) (Fin.last n) = Fin.last n := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, liftPermFin_last]

private theorem stirlingCycleCount_eq_of_castSucc_iff {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n + 1)))
    (hiff : ∀ v : Fin n,
      (∀ r : ℕ, v ≤ (σ ^ r) v) ↔ ∀ r : ℕ, v.castSucc ≤ (τ ^ r) v.castSucc) :
    stirlingCycleCount τ =
      stirlingCycleCount σ +
        if ∀ t : Fin (n + 1), Fin.last n ≤ (τ ^ t.val) (Fin.last n) then 1 else 0 := by
  unfold stirlingCycleCount
  set S := Finset.univ.filter fun w : Fin (n + 1) => ∀ t : Fin (n + 1), w ≤ (τ ^ t.val) w
  have herase : (S.erase (Fin.last n)).card =
      (Finset.univ.filter fun v : Fin n => ∀ t : Fin n, v ≤ (σ ^ t.val) v).card := by
    symm
    refine Finset.card_bij (fun i _ => i.castSucc) ?_
      (fun _ _ _ _ h => Fin.castSucc_injective n h) ?_
    · intro i hi
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨Fin.castSucc_ne_last i, (perm_orbit_min_iff_forall_nat τ _).mpr
        ((hiff i).mp ((perm_orbit_min_iff_forall_nat σ i).mp hi))⟩
    · intro w hw
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      set i : Fin n := ⟨w.val, Fin.val_lt_last hw.left⟩
      have hw_eq : i.castSucc = w := Fin.ext rfl
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (perm_orbit_min_iff_forall_nat σ i).mpr
        ((hiff i).mpr (hw_eq ▸ (perm_orbit_min_iff_forall_nat τ w).mp hw.right))⟩, hw_eq⟩
  have hmem : Fin.last n ∈ S ↔ ∀ t : Fin (n + 1), Fin.last n ≤ (τ ^ t.val) (Fin.last n) := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hlast
  · rw [← Finset.card_erase_add_one (hmem.mpr hlast), herase]
  · rw [← Finset.erase_eq_of_notMem (mt hmem.mp hlast), herase, add_zero]

private theorem stirlingCycleCount_liftPermFin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stirlingCycleCount (liftPermFin σ) = stirlingCycleCount σ + 1 := by
  rw [stirlingCycleCount_eq_of_castSucc_iff σ (liftPermFin σ) fun v => by
    simp only [liftPermFin_pow_castSucc, Fin.castSucc_le_castSucc_iff]]
  simp [liftPermFin_pow_last]

private def splicePermFin {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (σ i).castSucc (Fin.last n) * liftPermFin σ

private theorem splicePermFin_last {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    splicePermFin i σ (Fin.last n) = (σ i).castSucc := by
  simp [splicePermFin]

private theorem splicePermFin_castSucc_self {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    splicePermFin i σ i.castSucc = Fin.last n := by
  simp [splicePermFin]

private theorem splicePermFin_castSucc_ne {n : ℕ} (i j : Fin n) (hji : j ≠ i)
    (σ : Equiv.Perm (Fin n)) :
    splicePermFin i σ j.castSucc = (σ j).castSucc := by
  simp only [splicePermFin, Equiv.Perm.mul_apply, liftPermFin_castSucc]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h => hji (σ.injective (Fin.castSucc_injective n h))) (Fin.castSucc_ne_last _)

private theorem splicePermFin_orbit_forward {n : ℕ} (i v : Fin n) (σ : Equiv.Perm (Fin n))
    (r : ℕ) :
    ((splicePermFin i σ ^ r) v.castSucc = Fin.last n ∧ ∃ s : ℕ, (σ ^ s) v = i) ∨
      ∃ s : ℕ, (splicePermFin i σ ^ r) v.castSucc = ((σ ^ s) v).castSucc := by
  induction r with
  | zero => exact Or.inr ⟨0, rfl⟩
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with ⟨hlast, s, hs⟩ | ⟨s, hcur⟩
    · exact Or.inr ⟨s + 1, by
        rw [hlast, splicePermFin_last, ← hs, pow_succ', Equiv.Perm.mul_apply]⟩
    · by_cases hsi : (σ ^ s) v = i
      · exact Or.inl ⟨by rw [hcur, hsi, splicePermFin_castSucc_self], s, hsi⟩
      · exact Or.inr ⟨s + 1, by
          rw [hcur, splicePermFin_castSucc_ne i _ hsi σ, pow_succ', Equiv.Perm.mul_apply]⟩

private theorem splicePermFin_orbit_backward {n : ℕ} (i v : Fin n) (σ : Equiv.Perm (Fin n))
    (s : ℕ) :
    ∃ r : ℕ, (splicePermFin i σ ^ r) v.castSucc = ((σ ^ s) v).castSucc := by
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨r, hr⟩ := ih
    by_cases hsi : (σ ^ s) v = i
    · refine ⟨r + 2, ?_⟩
      rw [show r + 2 = (r + 1) + 1 by rfl, pow_succ', pow_succ', Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hr, hsi, splicePermFin_castSucc_self, splicePermFin_last, ← hsi,
        pow_succ', Equiv.Perm.mul_apply]
    · exact ⟨r + 1, by
        rw [pow_succ', Equiv.Perm.mul_apply, hr, splicePermFin_castSucc_ne i _ hsi σ,
          pow_succ', Equiv.Perm.mul_apply]⟩

private theorem stirlingCycleCount_splicePermFin {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    stirlingCycleCount (splicePermFin i σ) = stirlingCycleCount σ := by
  rw [stirlingCycleCount_eq_of_castSucc_iff σ (splicePermFin i σ)
      fun v => ⟨fun hv r => ?_, fun hw s => ?_⟩,
    ite_eq_right fun hlast => absurd
      (by simpa [splicePermFin_last] using (perm_orbit_min_iff_forall_nat _ _).mp hlast 1)
      (not_le_of_gt (Fin.castSucc_lt_last (σ i))), add_zero]
  · rcases splicePermFin_orbit_forward i v σ r with ⟨hlast, _⟩ | ⟨s, hcur⟩
    · exact hlast ▸ Fin.le_last _
    · exact hcur ▸ Fin.castSucc_le_castSucc_iff.mpr (hv s)
  · obtain ⟨r, hr⟩ := splicePermFin_orbit_backward i v σ s
    exact Fin.castSucc_le_castSucc_iff.mp (hr ▸ hw r)

private def restrictPermFin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) :=
  have hfix_inv : τ.symm (Fin.last n) = Fin.last n :=
    τ.injective (by rw [τ.apply_symm_apply, hfix])
  have hlt : ∀ x : Fin n, (τ x.castSucc).val < n := fun x =>
    Fin.val_lt_last fun h => Fin.castSucc_ne_last x (τ.injective (h.trans hfix.symm))
  have hlt_inv : ∀ x : Fin n, (τ.symm x.castSucc).val < n := fun x =>
    Fin.val_lt_last fun h => Fin.castSucc_ne_last x (τ.symm.injective (h.trans hfix_inv.symm))
  { toFun := fun x => ⟨(τ x.castSucc).val, hlt x⟩
    invFun := fun x => ⟨(τ.symm x.castSucc).val, hlt_inv x⟩
    left_inv := fun x => Fin.ext (by
      change (τ.symm (τ x.castSucc)).val = x.val
      exact congrArg Fin.val (τ.symm_apply_apply x.castSucc))
    right_inv := fun x => Fin.ext (by
      change (τ (τ.symm x.castSucc)).val = x.val
      exact congrArg Fin.val (τ.apply_symm_apply x.castSucc)) }

private theorem liftPermFin_restrictPermFin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) :
    liftPermFin (restrictPermFin τ hfix) = τ := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [liftPermFin_last, hfix]
  · rw [liftPermFin_castSucc]
    rfl

private theorem card_perm_cycleCount_fix (n k : ℕ) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) =>
      stirlingCycleCount τ = k + 1).filter fun τ => τ (Fin.last n) = Fin.last n).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => stirlingCycleCount σ = k).card := by
  symm
  refine Finset.card_bij (fun σ _ => liftPermFin σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨by rw [stirlingCycleCount_liftPermFin, hσ], liftPermFin_last σ⟩
  · intro σ₁ _ σ₂ _ h
    refine Equiv.ext fun i => Fin.castSucc_injective n ?_
    have hi := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ i.castSucc) h
    simpa only [liftPermFin_castSucc] using hi
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    obtain ⟨hcnt, hfix⟩ := hτ
    set σ := restrictPermFin τ hfix
    have hlift : liftPermFin σ = τ := liftPermFin_restrictPermFin τ hfix
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlift⟩
    rw [← hlift, stirlingCycleCount_liftPermFin] at hcnt
    omega

private theorem card_perm_cycleCount_mov (n k : ℕ) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) =>
      stirlingCycleCount τ = k + 1).filter fun τ => τ (Fin.last n) ≠ Fin.last n).card =
      n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        stirlingCycleCount σ = k + 1).card := by
  rw [← card_univ_product_fin]
  symm
  refine Finset.card_bij (fun p _ => splicePermFin p.fst p.snd) ?_ ?_ ?_
  · intro p hp
    have hcnt := (Finset.mem_filter.mp (Finset.mem_product.mp hp).right).right
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [stirlingCycleCount_splicePermFin, hcnt], by
      rw [splicePermFin_last]
      exact Fin.castSucc_ne_last _⟩
  · intro p₁ _ p₂ _ heq
    have hi : p₁.fst = p₂.fst :=
      Fin.castSucc_injective n <| (splicePermFin p₂.fst p₂.snd).injective <| by
        rw [splicePermFin_castSucc_self, ← heq, splicePermFin_castSucc_self]
    refine Prod.ext hi (Equiv.ext fun x => Fin.castSucc_injective n ?_)
    by_cases hx : x = p₁.fst
    · subst hx
      simpa only [splicePermFin_last, ← hi] using
        congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ (Fin.last n)) heq
    · simpa only [splicePermFin_castSucc_ne _ _ hx, splicePermFin_castSucc_ne _ _ (hi ▸ hx)] using
        congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ x.castSucc) heq
  · intro τ hτ
    obtain ⟨hcnt, hmov⟩ := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hτ
    have hinv_ne : τ.symm (Fin.last n) ≠ Fin.last n := fun h =>
      hmov ((congrArg τ h.symm).trans (τ.apply_symm_apply _))
    set i : Fin n := ⟨(τ.symm (Fin.last n)).val, Fin.val_lt_last hinv_ne⟩
    set τ₀ := Equiv.swap (τ (Fin.last n)) (Fin.last n) * τ
    have hτ₀_fix : τ₀ (Fin.last n) = Fin.last n := by simp [τ₀]
    set σ := restrictPermFin τ₀ hτ₀_fix
    have hσi : (σ i).castSucc = τ (Fin.last n) := Fin.ext <| congrArg Fin.val <|
      show τ₀ i.castSucc = τ (Fin.last n) by
        simp only [τ₀, Equiv.Perm.mul_apply, show i.castSucc = τ.symm (Fin.last n) from Fin.ext rfl,
          τ.apply_symm_apply, Equiv.swap_apply_right]
    have hsplice : splicePermFin i σ = τ := by
      have hlift : liftPermFin σ = τ₀ := liftPermFin_restrictPermFin τ₀ hτ₀_fix
      simp only [splicePermFin, hσi, hlift, τ₀, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    refine ⟨(i, σ), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hsplice⟩
    rwa [← hsplice, stirlingCycleCount_splicePermFin] at hcnt

/-- Exact permutation interpretation of unsigned Stirling numbers of the first kind:
`#{σ ∈ S_n | stirlingCycleCount σ = k} = Nat.stirlingFirst n k`. -/
theorem card_perm_cycleCount_eq_stirlingFirst (n k : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => stirlingCycleCount σ = k).card =
      Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [stirlingCycleCount]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingFirst_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ _
      exact (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ => Fin.zero_le _⟩⟩).ne'
    | succ k =>
      rw [← Finset.card_filter_add_card_filter_not
          (p := fun τ : Equiv.Perm (Fin (n + 1)) => τ (Fin.last n) = Fin.last n),
        card_perm_cycleCount_fix n k, card_perm_cycleCount_mov n k, ih k, ih (k + 1),
        Nat.stirlingFirst_succ_succ, add_comm]

/-! ### Surjections and `Finpartition` counts (`Nat.stirlingSecond`) -/

private theorem card_surjective_full (n k : ℕ) :
    ((Finset.univ.filter fun f : Fin (n + 1) → Fin (k + 1) => Function.Surjective f).filter
      fun f => Function.Surjective (Fin.init f)).card =
      (k + 1) * (Finset.univ.filter fun g : Fin n → Fin (k + 1) => Function.Surjective g).card := by
  rw [← card_univ_product_fin]
  symm
  refine Finset.card_bij (fun p _ => Fin.snoc p.snd p.fst) ?_ ?_ ?_
  · intro p hp
    have hsurj := (Finset.mem_filter.mp (Finset.mem_product.mp hp).right).right
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.init_snoc]
    refine ⟨fun y => ?_, hsurj⟩
    obtain ⟨i, hi⟩ := hsurj y
    exact ⟨i.castSucc, by simpa using hi⟩
  · intro p₁ _ p₂ _ heq
    refine Prod.ext (by simpa using congrFun heq (Fin.last n)) (funext fun i => ?_)
    simpa using congrFun heq i.castSucc
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨(f (Fin.last n), Fin.init f), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.right⟩⟩, Fin.snoc_init_self f⟩

private theorem card_surjective_drop (n k : ℕ) :
    ((Finset.univ.filter fun f : Fin (n + 1) → Fin (k + 1) => Function.Surjective f).filter
      fun f => ¬ Function.Surjective (Fin.init f)).card =
      (k + 1) * (Finset.univ.filter fun g : Fin n → Fin k => Function.Surjective g).card := by
  rw [← card_univ_product_fin]
  symm
  refine Finset.card_bij (fun p _ => Fin.snoc (p.fst.succAbove ∘ p.snd) p.fst) ?_ ?_ ?_
  · intro p hp
    have hsurj := (Finset.mem_filter.mp (Finset.mem_product.mp hp).right).right
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.init_snoc]
    refine ⟨fun y => ?_, fun hbad => ?_⟩
    · by_cases hy : y = p.fst
      · exact ⟨Fin.last n, by simp [hy]⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i.castSucc, by simp⟩
    · obtain ⟨i, hi⟩ := hbad p.fst
      exact Fin.succAbove_ne p.fst (p.snd i) hi
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.fst = p₂.fst := by simpa using congrFun heq (Fin.last n)
    refine Prod.ext h1 (funext fun i => Fin.succAbove_right_injective (p := p₁.fst) ?_)
    have hi := congrFun heq i.castSucc
    simpa only [Fin.snoc_castSucc, Function.comp_apply, h1] using hi
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hf_surj, hg_not⟩ := hf
    set y₀ := f (Fin.last n)
    have hmiss : ∀ i : Fin n, Fin.init f i ≠ y₀ := fun i hi => hg_not fun z => by
      obtain ⟨x, hx⟩ := hf_surj z
      refine Fin.lastCases (fun hx => ⟨i, hi.trans hx⟩) (fun j hj => ⟨j, hj⟩) x hx
    choose g hg_eq using fun i : Fin n => Fin.exists_succAbove_eq (hmiss i)
    have hg_surj : Function.Surjective g := fun j => by
      obtain ⟨x, hx⟩ := hf_surj (y₀.succAbove j)
      refine Fin.lastCases (fun h => absurd h (Fin.succAbove_ne y₀ j).symm)
        (fun i hi => ⟨i, Fin.succAbove_right_injective ((hg_eq i).trans hi)⟩) x hx
    refine ⟨(y₀, g), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_surj⟩⟩, ?_⟩
    have hcomp : y₀.succAbove ∘ g = Fin.init f := funext hg_eq
    rw [hcomp]
    exact Fin.snoc_init_self f

/-- Exact surjection count: `#{surjective f : Fin n → Fin k} = k! · Nat.stirlingSecond n k`. -/
theorem card_surjective_eq_factorial_mul_stirlingSecond (n k : ℕ) :
    (Finset.univ.filter fun f : Fin n → Fin k => Function.Surjective f).card =
      k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [Finset.filter_true_of_mem fun _ _ y => y.elim0, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      rfl
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h => (h 0).choose.elim0
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun f _ => (f 0).elim0
    | succ k =>
      rw [← Finset.card_filter_add_card_filter_not (p := fun f => Function.Surjective (Fin.init f)),
        card_surjective_full, card_surjective_drop, ih (k + 1), ih k,
        Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

private def fiberPartition {n k : ℕ} (f : Fin n → Fin k) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  letI : DecidableRel (Setoid.ker f).r := fun a b => inferInstanceAs (Decidable (f a = f b))
  Finpartition.ofSetoid (Setoid.ker f)

private theorem fiber_injective_of_surjective {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Surjective f) :
    Function.Injective fun y : Fin k => Finset.univ.filter fun x => f x = y := by
  intro y₁ y₂ h
  dsimp only at h
  obtain ⟨x, hx⟩ := hf y₁
  have hx' : x ∈ Finset.univ.filter fun x => f x = y₂ :=
    h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact hx.symm.trans (Finset.mem_filter.mp hx').right

private theorem fiberPartition_parts_eq_image {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Surjective f) :
    (fiberPartition f).parts =
      Finset.univ.image fun y : Fin k => Finset.univ.filter fun x => f x = y := by
  ext B
  change B ∈ Finset.univ.image (fun a : Fin n => Finset.univ.filter fun b => f a = f b) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨f a, ?_⟩
    ext x
    simp [eq_comm]
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := hf y
    refine ⟨a, ?_⟩
    ext x
    simp [eq_comm]

private theorem fiberPartition_parts_card {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Surjective f) : (fiberPartition f).parts.card = k := by
  rw [fiberPartition_parts_eq_image hf,
    Finset.card_image_of_injective _ (fiber_injective_of_surjective hf), Finset.card_univ,
    Fintype.card_fin]

private theorem card_surjective_fiberPartition {n k : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : P.parts.card = k) :
    ((Finset.univ.filter fun f : Fin n → Fin k => Function.Surjective f).filter
      fun f => fiberPartition f = P).card = k.factorial := by
  let partOf (x : Fin n) : P.parts := ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have hpartOf (B : P.parts) {x : Fin n} (hx : x ∈ B.val) : partOf x = B :=
    Subtype.ext (P.part_eq_of_mem B.property hx)
  have hcard : (Finset.univ : Finset (P.parts ≃ Fin k)).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [hP])),
      Fintype.card_coe, hP]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun (e : P.parts ≃ Fin k) _ x => e (partOf x)) ?_ ?_ ?_
  · intro e _
    have hsurj : Function.Surjective fun x : Fin n => e (partOf x) := fun y => by
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (e.symm y).property
      exact ⟨x, by simpa only [hpartOf (e.symm y) hx] using Equiv.apply_symm_apply e y⟩
    have hfib (y : Fin k) : (Finset.univ.filter fun x => e (partOf x) = y) = (e.symm y).val := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Equiv.eq_symm_apply, partOf,
        Subtype.ext_iff, P.part_eq_iff_mem (e.symm y).property]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurj⟩, ?_⟩
    apply Finpartition.ext
    rw [fiberPartition_parts_eq_image hsurj]
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hfib]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (e.symm y).property, fun hB => ⟨e ⟨B, hB⟩, by simp⟩⟩
  · intro e₁ _ e₂ _ heq
    refine Equiv.ext fun B => ?_
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts B.property
    simpa only [hpartOf B hx] using congrFun heq x
  · intro f hf
    obtain ⟨hsurj, hPf⟩ := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have hparts := hPf ▸ fiberPartition_parts_eq_image hsurj
    let g : Fin k → P.parts := fun y =>
      ⟨Finset.univ.filter fun x => f x = y, hparts ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨fun _ _ h => fiber_injective_of_surjective hsurj (congrArg Subtype.val h), by simp [hP]⟩
    refine ⟨(Equiv.ofBijective g hg_bij).symm, Finset.mem_univ _, funext fun x => ?_⟩
    rw [hpartOf (g (f x)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
    exact (Equiv.ofBijective g hg_bij).symm_apply_apply (f x)

/-- Exact `k`-block set-partition count using Mathlib's `Finpartition`:
`#{P : Finpartition univ | P.parts.card = k} = Nat.stirlingSecond n k`. -/
theorem card_finpartition_eq_stirlingSecond (n k : ℕ) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
      P.parts.card = k).card = Nat.stirlingSecond n k := by
  have hmaps : ∀ f ∈ Finset.univ.filter fun f : Fin n → Fin k => Function.Surjective f,
      fiberPartition f ∈ Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
        P.parts.card = k := fun f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fiberPartition_parts_card (Finset.mem_filter.mp hf).2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [card_surjective_eq_factorial_mul_stirlingSecond,
    Finset.sum_congr rfl fun P hP => card_surjective_fiberPartition P (Finset.mem_filter.mp hP).2,
    Finset.sum_const, smul_eq_mul, mul_comm _ k.factorial] at hfib
  exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hfib).symm

end Cslib.Combinatorics.StirlingBellBernoulli
