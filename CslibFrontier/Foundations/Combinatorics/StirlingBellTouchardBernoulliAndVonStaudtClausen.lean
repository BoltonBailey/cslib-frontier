/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer

import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Stirling Numbers, Bell & Touchard Congruences, Bernoulli Numbers, von Staudt–Clausen, and Kummer

Strictly zero-`Real`, zero-`Complex`, and zero-`p`-adic (`assert_not_exists Real`,
`assert_not_exists Complex`) pure-Mathlib formalization building directly on zero-`Real` Mathlib
`Nat.stirlingFirst`, `Nat.stirlingSecond`, `Nat.bell`, `ascPochhammer`, `descPochhammer`, and
`Finpartition`:

1. **Stirling numbers of both kinds (`signedStirlingFirst`, `stirling_pos_and_rowSum`,
   `stirlingCycleCount`, `card_perm_cycleCount_eq_stirlingFirst`,
   `card_surjective_eq_factorial_mul_stirlingSecond`, `card_finpartition_eq_stirlingSecond`,
   `factorial_mul_stirlingSecond_eq_alternating_sum`, `stirling_pochhammer_expansions`,
   `stirling_matrix_inversion`, `stirling_strict_logConcave`):**
   Positivity and factorial row sum, exact `k`-cycle permutation count, exact surjection and
   `k`-block `Finpartition` counts, explicit alternating formula, all-`CommRing` Pochhammer
   basis expansions, exact two-sided inverse-matrix duality, and Lieb's (1968) strict
   log-concavity of both rows (Stirling 1730; Lieb 1968).
2. **Bell numbers and Touchard–Williams congruences
   (`bell_eq_sum_stirlingSecond_and_card_finpartition`, `touchard_congruence`,
   `touchard_prime_pow_congruence`, `touchard_period_congruence`):**
   Connects Mathlib's `Nat.bell` to `∑ Nat.stirlingSecond n k` and `Fintype.card (Finpartition _)`,
   and proves Touchard's (1933) `B_{n+p} ≡ B_n + B_{n+1} (mod p)`, all-prime-power
   `B_{n + p^m} ≡ m B_n + B_{n+1} (mod p)`, and Williams's (1945) `(p^p - 1) / (p - 1)` modular
   periodicity via Artin–Schreier polynomial arithmetic over `(ZMod p)[X]`.
3. **Bernoulli numbers, Faulhaber, von Staudt–Clausen, Adams, Voronoi (`mod p`), and Kummer
   (`bernoulliQ`, `bernoulliQ_zero_one_and_recurrence`, `bernoulliPolyQ`,
   `bernoulliPolyQ_appell_diff_and_refl`, `bernoulliQ_odd_eq_zero`, `faulhaber_sum_pow`,
   `bernoulliQ_eq_sum_stirlingSecond`, `vonStaudtPrimes`, `von_staudt_clausen`,
   `bernoulliQ_small_and_ramanujan_691`, `adams_and_voronoi_mod_prime_bernoulli_congruence`,
   `kummer_bernoulli_congruence`):**
   `Mathlib.NumberTheory.Bernoulli` transitively imports `Mathlib.NumberTheory.Padics.PadicNumbers`
   and `Mathlib.Analysis.Normed.Field.Lemmas` (hence `Real`), and omits Voronoi–Adams–Kummer. We
   provide a computable zero-`Real` / zero-`p`-adic `bernoulliQ` via the Pascal–Bernoulli
   recurrence and prove Appell identities, odd vanishing, Faulhaber's (1631) power-sum formula, the
   Stirling–Bernoulli identity, von Staudt–Clausen (1840) with Ramanujan's `B_{12} = -691 / 2730`,
   Adams (1878), prime-modulus `mod p` Voronoi (1889) for `¬ (p - 1) ∣ 2 * k`, and Kummer's (1851)
   unconditional `mod p` congruence.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

universe u

/-! ### 1. Stirling numbers of both kinds, cycle/partition counts, inversion, and log-concavity -/

/-- Signed Stirling numbers of the first kind `s(n, k) = (-1)^{n - k} Nat.stirlingFirst n k`. -/
@[expose] def signedStirlingFirst (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

/-- Positivity of `Nat.stirlingFirst` and `Nat.stirlingSecond` on `1 ≤ k ≤ n`, and the factorial
row sum `∑_{k ≤ n} Nat.stirlingFirst n k = n!`. -/
theorem stirling_pos_and_rowSum :
    (∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      1 ≤ Nat.stirlingFirst n k ∧ 1 ≤ Nat.stirlingSecond n k) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k = n.factorial) := by
  constructor
  · intro n
    induction n with
    | zero => intro k hk1 hkn; omega
    | succ n ih =>
      intro k hk1 hkn
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.stirlingFirst_succ_succ, Nat.stirlingSecond_succ_succ]
      rcases eq_or_lt_of_le hkn with heq | hlt
      · have hk'n : k' = n := by omega
        subst hk'n
        rw [Nat.stirlingFirst_self, Nat.stirlingSecond_self]
        omega
      · have hle : k' + 1 ≤ n := by omega
        obtain ⟨h1, h2⟩ := ih hk1 hle
        exact ⟨by nlinarith, by nlinarith⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, add_zero]
      simp_rw [Nat.stirlingFirst_succ_succ]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      have hshift : ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n (k + 1) =
          if n = 0 then 0 else n.factorial := by
        cases n with
        | zero => simp
        | succ m =>
          have h1 := Finset.sum_range_succ' (fun k => Nat.stirlingFirst (m + 1) k) (m + 2)
          have h2 := Finset.sum_range_succ (fun k => Nat.stirlingFirst (m + 1) k) (m + 2)
          rw [Nat.stirlingFirst_succ_zero, add_zero] at h1
          rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (m + 1)), add_zero] at h2
          rw [← h1, h2, ih]
          simp
      rw [hshift]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.factorial_succ]
        ring

/-- Computable total cycle count of `σ : Equiv.Perm (Fin n)` (including fixed points / 1-cycles),
counting unique orbit minima `v` with `∀ t : Fin n, v ≤ (σ ^ t.val) v`. Unlike Mathlib's
`Equiv.Perm.cycleType` (which excludes 1-cycles), this counts every disjoint cycle. -/
@[expose] def stirlingCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin n => ∀ t : Fin n, v ≤ (σ ^ t.val) v).card

private theorem perm_orbit_min_iff_forall_nat {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (∀ t : Fin n, v ≤ (σ ^ t.val) v) ↔ ∀ r : ℕ, v ≤ (σ ^ r) v := by
  constructor
  · intro h r
    have hex : ∃ a b : Fin (n + 1), a ≠ b ∧ (σ ^ a.val) v = (σ ^ b.val) v := by
      by_contra hne
      push Not at hne
      have hinj : Function.Injective (fun a : Fin (n + 1) => (σ ^ a.val) v) := by
        intro a b hab
        by_contra hne'
        exact hne a b hne' hab
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨a, b, hab, heq⟩ := hex
    have hper : ∃ L : ℕ, 0 < L ∧ L ≤ n ∧ (σ ^ L) v = v := by
      have hlt_aux : ∀ x y : Fin (n + 1), x.val < y.val →
          (σ ^ x.val) v = (σ ^ y.val) v → ∃ L : ℕ, 0 < L ∧ L ≤ n ∧ (σ ^ L) v = v := by
        intro x y hxy hxy_eq
        refine ⟨y.val - x.val, by omega, by omega, ?_⟩
        have h1 : (σ ^ x.val) ((σ ^ (y.val - x.val)) v) = (σ ^ x.val) v := by
          change ((σ ^ x.val) * (σ ^ (y.val - x.val))) v = _
          rw [← pow_add, Nat.add_sub_cancel' hxy.le]
          exact hxy_eq.symm
        exact (σ ^ x.val).injective h1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hlt_aux a b hlt heq
      · exact hlt_aux b a hgt heq.symm
    obtain ⟨L, hL_pos, hL_le, hL_fix⟩ := hper
    have hmod : ∀ m : ℕ, (σ ^ m) v = (σ ^ (m % L)) v := by
      intro m
      have hdiv := Nat.div_add_mod m L
      conv_lhs => rw [← hdiv, pow_add]
      change (σ ^ (L * (m / L))) ((σ ^ (m % L)) v) = (σ ^ (m % L)) v
      have hmul : ∀ q : ℕ, (σ ^ (L * q)) v = v := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add]
          change (σ ^ (L * q)) ((σ ^ L) v) = v
          rw [hL_fix, ih]
      have hcomm : (σ ^ (L * (m / L))) ((σ ^ (m % L)) v) =
          (σ ^ (m % L)) ((σ ^ (L * (m / L))) v) := by
        change ((σ ^ (L * (m / L))) * (σ ^ (m % L))) v = ((σ ^ (m % L)) * (σ ^ (L * (m / L)))) v
        rw [← pow_add, ← pow_add, add_comm]
      rw [hcomm, hmul]
    rw [hmod r]
    exact h ⟨r % L, lt_of_lt_of_le (Nat.mod_lt r hL_pos) hL_le⟩
  · intro h t
    exact h t.val

private def liftPermFin {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if h : x.val < n then (σ ⟨x.val, h⟩).castSucc else Fin.last n
  invFun x := if h : x.val < n then (σ.symm ⟨x.val, h⟩).castSucc else Fin.last n
  left_inv x := by
    by_cases h : x.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      have h1 : (⟨(σ ⟨x.val, h⟩).val, (σ ⟨x.val, h⟩).isLt⟩ : Fin n) = σ ⟨x.val, h⟩ := Fin.ext rfl
      rw [h1, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      exact Fin.ext (by dsimp only [Fin.last]; omega)
  right_inv x := by
    by_cases h : x.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      have h1 : (⟨(σ.symm ⟨x.val, h⟩).val, (σ.symm ⟨x.val, h⟩).isLt⟩ : Fin n) =
          σ.symm ⟨x.val, h⟩ := Fin.ext rfl
      rw [h1, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      exact Fin.ext (by dsimp only [Fin.last]; omega)

private theorem liftPermFin_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermFin σ i.castSucc = (σ i).castSucc := by
  simp [liftPermFin, i.isLt]

private theorem liftPermFin_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermFin σ (Fin.last n) = Fin.last n := by
  simp [liftPermFin]

private theorem liftPermFin_pow_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (liftPermFin σ ^ r) i.castSucc = ((σ ^ r) i).castSucc := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ']
    change liftPermFin σ ((liftPermFin σ ^ r) i.castSucc) = (σ ((σ ^ r) i)).castSucc
    rw [ih, liftPermFin_castSucc]

private theorem liftPermFin_pow_last {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (liftPermFin σ ^ r) (Fin.last n) = Fin.last n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ']
    change liftPermFin σ ((liftPermFin σ ^ r) (Fin.last n)) = Fin.last n
    rw [ih, liftPermFin_last]

private theorem stirlingCycleCount_liftPermFin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stirlingCycleCount (liftPermFin σ) = stirlingCycleCount σ + 1 := by
  unfold stirlingCycleCount
  have hlast : Fin.last n ∈ Finset.univ.filter
      (fun v : Fin (n + 1) => ∀ t : Fin (n + 1), v ≤ (liftPermFin σ ^ t.val) v) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun t => ?_⟩
    rw [liftPermFin_pow_last]
  rw [← Finset.card_erase_add_one hlast]
  congr 1
  symm
  refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨Fin.castSucc_ne_last i, Finset.mem_univ _, ?_⟩
    rw [perm_orbit_min_iff_forall_nat]
    intro r
    rw [liftPermFin_pow_castSucc]
    exact (perm_orbit_min_iff_forall_nat σ i).mp (Finset.mem_filter.mp hi).right r
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_injective n h
  · intro v hv
    rw [Finset.mem_erase, Finset.mem_filter] at hv
    have hlt : v.val < n := by
      have hne : v.val ≠ n := fun h => hv.left (Fin.ext h)
      omega
    refine ⟨⟨v.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    rw [perm_orbit_min_iff_forall_nat]
    intro r
    have h1 := (perm_orbit_min_iff_forall_nat (liftPermFin σ) v).mp hv.right.right r
    have hv_eq : v = (⟨v.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hv_eq, liftPermFin_pow_castSucc] at h1
    exact h1

private def splicePermFin {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (σ i).castSucc (Fin.last n) * liftPermFin σ

private theorem splicePermFin_last {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    splicePermFin i σ (Fin.last n) = (σ i).castSucc := by
  simp [splicePermFin, liftPermFin_last]

private theorem splicePermFin_castSucc_self {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    splicePermFin i σ i.castSucc = Fin.last n := by
  simp [splicePermFin, liftPermFin_castSucc]

private theorem splicePermFin_castSucc_ne {n : ℕ} (i j : Fin n) (hji : j ≠ i)
    (σ : Equiv.Perm (Fin n)) :
    splicePermFin i σ j.castSucc = (σ j).castSucc := by
  simp only [splicePermFin, Equiv.Perm.mul_apply, liftPermFin_castSucc]
  have h1 : (σ j).castSucc ≠ (σ i).castSucc := fun h =>
    hji (σ.injective (Fin.castSucc_injective n h))
  have h2 : (σ j).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem stirlingCycleCount_splicePermFin {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    stirlingCycleCount (splicePermFin i σ) = stirlingCycleCount σ := by
  set τ := splicePermFin i σ
  unfold stirlingCycleCount
  symm
  refine Finset.card_bij (fun v _ => v.castSucc) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [perm_orbit_min_iff_forall_nat]
    have hv_min : ∀ s : ℕ, v ≤ (σ ^ s) v :=
      (perm_orbit_min_iff_forall_nat σ v).mp (Finset.mem_filter.mp hv).right
    have horb : ∀ r : ℕ,
        ((τ ^ r) v.castSucc = Fin.last n ∧ ∃ s : ℕ, (σ ^ s) v = i) ∨
        ∃ s : ℕ, (τ ^ r) v.castSucc = ((σ ^ s) v).castSucc := by
      intro r
      induction r with
      | zero => exact Or.inr ⟨0, rfl⟩
      | succ r ih =>
        rw [pow_succ']
        rcases ih with ⟨hlast, s, hs⟩ | ⟨s, hcur⟩
        · refine Or.inr ⟨s + 1, ?_⟩
          change τ ((τ ^ r) v.castSucc) = _
          rw [hlast, splicePermFin_last, ← hs, pow_succ']
          rfl
        · by_cases hsi : (σ ^ s) v = i
          · refine Or.inl ⟨?_, s, hsi⟩
            change τ ((τ ^ r) v.castSucc) = Fin.last n
            rw [hcur, hsi, splicePermFin_castSucc_self]
          · refine Or.inr ⟨s + 1, ?_⟩
            change τ ((τ ^ r) v.castSucc) = _
            rw [hcur, splicePermFin_castSucc_ne i _ hsi σ, pow_succ']
            rfl
    intro r
    rcases horb r with ⟨hlast, _⟩ | ⟨s, hcur⟩
    · rw [hlast]; exact Fin.le_last _
    · rw [hcur]; exact hv_min s
  · intro v₁ _ v₂ _ h
    exact Fin.castSucc_injective n h
  · intro w hw
    have hw_min : ∀ r : ℕ, w ≤ (τ ^ r) w :=
      (perm_orbit_min_iff_forall_nat τ w).mp (Finset.mem_filter.mp hw).right
    have hw_ne_last : w ≠ Fin.last n := by
      intro hlast
      have h1 := hw_min 1
      rw [hlast, pow_one, splicePermFin_last] at h1
      exact not_le_of_gt (Fin.castSucc_lt_last (σ i)) h1
    have hlt : w.val < n := by
      have hne : w.val ≠ n := fun h => hw_ne_last (Fin.ext h)
      omega
    set v : Fin n := ⟨w.val, hlt⟩
    have hw_eq : w = v.castSucc := Fin.ext rfl
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hw_eq.symm⟩
    rw [perm_orbit_min_iff_forall_nat]
    have hreach : ∀ s : ℕ, ∃ r : ℕ, (τ ^ r) v.castSucc = ((σ ^ s) v).castSucc := by
      intro s
      induction s with
      | zero => exact ⟨0, rfl⟩
      | succ s ih =>
        obtain ⟨r, hr⟩ := ih
        by_cases hsi : (σ ^ s) v = i
        · refine ⟨r + 2, ?_⟩
          rw [show r + 2 = (r + 1) + 1 by rfl, pow_succ', pow_succ']
          change τ (τ ((τ ^ r) v.castSucc)) = _
          rw [hr, hsi, splicePermFin_castSucc_self, splicePermFin_last, ← hsi, pow_succ']
          rfl
        · refine ⟨r + 1, ?_⟩
          rw [pow_succ']
          change τ ((τ ^ r) v.castSucc) = _
          rw [hr, splicePermFin_castSucc_ne i _ hsi σ, pow_succ']
          rfl
    intro s
    obtain ⟨r, hr⟩ := hreach s
    have hle := hw_min r
    rw [hw_eq, hr] at hle
    exact hle

private def restrictPermFin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) :=
  have hlt_map : ∀ x : Fin n, (τ x.castSucc).val < n := fun x => by
    have hne : τ x.castSucc ≠ Fin.last n := fun h =>
      Fin.castSucc_ne_last x (τ.injective (h.trans hfix.symm))
    have hnv : (τ x.castSucc).val ≠ n := fun h => hne (Fin.ext h)
    omega
  have hlt_inv : ∀ x : Fin n, (τ.symm x.castSucc).val < n := fun x => by
    have hfix_inv : τ.symm (Fin.last n) = Fin.last n :=
      τ.injective (by rw [τ.apply_symm_apply, hfix])
    have hne : τ.symm x.castSucc ≠ Fin.last n := fun h =>
      Fin.castSucc_ne_last x (τ.symm.injective (h.trans hfix_inv.symm))
    have hnv : (τ.symm x.castSucc).val ≠ n := fun h => hne (Fin.ext h)
    omega
  { toFun := fun x => ⟨(τ x.castSucc).val, hlt_map x⟩
    invFun := fun x => ⟨(τ.symm x.castSucc).val, hlt_inv x⟩
    left_inv := fun x => Fin.ext (by
      have hcast : (⟨(τ x.castSucc).val, hlt_map x⟩ : Fin n).castSucc = τ x.castSucc :=
        Fin.ext rfl
      dsimp only; rw [hcast, τ.symm_apply_apply]; rfl)
    right_inv := fun x => Fin.ext (by
      have hcast : (⟨(τ.symm x.castSucc).val, hlt_inv x⟩ : Fin n).castSucc =
          τ.symm x.castSucc := Fin.ext rfl
      dsimp only; rw [hcast, τ.apply_symm_apply]; rfl) }

private theorem liftPermFin_restrictPermFin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hfix : τ (Fin.last n) = Fin.last n) :
    liftPermFin (restrictPermFin τ hfix) = τ := by
  ext x
  by_cases hx : x.val < n
  · have hx_eq : x = (⟨x.val, hx⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hx_eq, liftPermFin_castSucc]; rfl
  · have hx_eq : x = Fin.last n := Fin.ext (by dsimp only [Fin.last]; omega)
    rw [hx_eq, liftPermFin_last, hfix]

/-- Exact permutation interpretation of unsigned Stirling numbers of the first kind:
`#{σ ∈ S_n | stirlingCycleCount σ = k} = Nat.stirlingFirst n k`. -/
theorem card_perm_cycleCount_eq_stirlingFirst (n k : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => stirlingCycleCount σ = k).card =
      Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    have hunique : ∀ σ : Equiv.Perm (Fin 0), σ = 1 := fun σ => by ext x; exact x.elim0
    have hcount1 : stirlingCycleCount (1 : Equiv.Perm (Fin 0)) = 0 := by
      simp [stirlingCycleCount]
    cases k with
    | zero =>
      have hall : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) =>
          stirlingCycleCount σ = 0) = Finset.univ := by
        ext σ; simp [hunique σ, hcount1]
      rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    | succ k =>
      have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) =>
          stirlingCycleCount σ = k + 1) = ∅ := by
        ext σ; simp [hunique σ, hcount1]
      rw [hemp, Finset.card_empty, Nat.stirlingFirst_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingFirst_succ_zero]
      have hemp : (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) =>
          stirlingCycleCount τ = 0) = ∅ := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter
            (fun v : Fin (n + 1) => ∀ t : Fin (n + 1), v ≤ (τ ^ t.val) v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Fin.zero_le _⟩
        exact (Finset.card_pos.mpr ⟨0, h0⟩).ne'
      rw [hemp, Finset.card_empty]
    | succ k =>
      rw [Nat.stirlingFirst_succ_succ]
      set A := Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) =>
        stirlingCycleCount τ = k + 1
      set Afix := A.filter fun τ => τ (Fin.last n) = Fin.last n
      set Amov := A.filter fun τ => τ (Fin.last n) ≠ Fin.last n
      have hsplit : A.card = Amov.card + Afix.card :=
        ((Finset.card_filter_add_card_filter_not (s := A)
          (p := fun τ => τ (Fin.last n) = Fin.last n)).symm).trans (add_comm _ _)
      have hfix_card : Afix.card = Nat.stirlingFirst n k := by
        rw [← ih k]
        symm
        refine Finset.card_bij (fun σ _ => liftPermFin σ) ?_ ?_ ?_
        · intro σ hσ
          simp only [Afix, A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          exact ⟨by rw [stirlingCycleCount_liftPermFin, hσ], liftPermFin_last σ⟩
        · intro σ₁ _ σ₂ _ h
          refine Equiv.ext fun i => ?_
          have hi := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ i.castSucc) h
          rw [liftPermFin_castSucc, liftPermFin_castSucc] at hi
          exact Fin.castSucc_injective n hi
        · intro τ hτ
          simp only [Afix, A, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          obtain ⟨hcnt, hfix⟩ := hτ
          set σ := restrictPermFin τ hfix
          have hlift : liftPermFin σ = τ := liftPermFin_restrictPermFin τ hfix
          refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlift⟩
          rw [← hlift, stirlingCycleCount_liftPermFin] at hcnt
          omega
      have hmov_card : Amov.card = n * Nat.stirlingFirst n (k + 1) := by
        have hprod : ((Finset.univ : Finset (Fin n)) ×ˢ
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => stirlingCycleCount σ = k + 1)).card =
            n * Nat.stirlingFirst n (k + 1) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ih (k + 1)]
        rw [← hprod]
        symm
        refine Finset.card_bij (fun p _ => splicePermFin p.fst p.snd) ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, hσ⟩ := Finset.mem_product.mp hp
          have hcnt := (Finset.mem_filter.mp hσ).right
          simp only [Amov, A, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [stirlingCycleCount_splicePermFin, hcnt], ?_⟩
          rw [splicePermFin_last]
          exact Fin.castSucc_ne_last _
        · intro p₁ _ p₂ _ heq
          have hi : p₁.fst = p₂.fst := by
            have h1 : (splicePermFin p₁.fst p₁.snd).symm (Fin.last n) = p₁.fst.castSucc :=
              (splicePermFin p₁.fst p₁.snd).injective
                (by rw [Equiv.apply_symm_apply, splicePermFin_castSucc_self])
            have h2 : (splicePermFin p₂.fst p₂.snd).symm (Fin.last n) = p₂.fst.castSucc :=
              (splicePermFin p₂.fst p₂.snd).injective
                (by rw [Equiv.apply_symm_apply, splicePermFin_castSucc_self])
            rw [heq] at h1
            exact Fin.castSucc_injective n (h1.symm.trans h2)
          have hσ : p₁.snd = p₂.snd := by
            refine Equiv.ext fun x => ?_
            by_cases hx : x = p₁.fst
            · subst hx
              have h1 := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ (Fin.last n)) heq
              rw [splicePermFin_last, splicePermFin_last, ← hi] at h1
              exact Fin.castSucc_injective n h1
            · have hx2 : x ≠ p₂.fst := hi ▸ hx
              have h1 := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ x.castSucc) heq
              rw [splicePermFin_castSucc_ne _ _ hx, splicePermFin_castSucc_ne _ _ hx2] at h1
              exact Fin.castSucc_injective n h1
          exact Prod.ext hi hσ
        · intro τ hτ
          simp only [Amov, A, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          obtain ⟨hcnt, hmov⟩ := hτ
          have hinv_ne : τ.symm (Fin.last n) ≠ Fin.last n := fun h => by
            apply hmov
            calc τ (Fin.last n) = τ (τ.symm (Fin.last n)) := by rw [h]
              _ = Fin.last n := τ.apply_symm_apply _
          have hi_lt : (τ.symm (Fin.last n)).val < n := by
            have hnv : (τ.symm (Fin.last n)).val ≠ n := fun h => hinv_ne (Fin.ext h)
            omega
          set i : Fin n := ⟨(τ.symm (Fin.last n)).val, hi_lt⟩
          have hi_cast : i.castSucc = τ.symm (Fin.last n) := Fin.ext rfl
          set τ₀ := Equiv.swap (τ (Fin.last n)) (Fin.last n) * τ
          have hτ₀_fix : τ₀ (Fin.last n) = Fin.last n := by
            simp [τ₀]
          set σ := restrictPermFin τ₀ hτ₀_fix
          have hσi : (σ i).castSucc = τ (Fin.last n) := by
            have h1 : τ₀ i.castSucc = τ (Fin.last n) := by
              simp only [τ₀, Equiv.Perm.mul_apply, hi_cast, τ.apply_symm_apply,
                Equiv.swap_apply_right]
            exact Fin.ext (congrArg Fin.val h1)
          have hsplice : splicePermFin i σ = τ := by
            have hlift : liftPermFin σ = τ₀ := liftPermFin_restrictPermFin τ₀ hτ₀_fix
            simp only [splicePermFin, hσi, hlift, τ₀, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          refine ⟨(i, σ), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hsplice⟩
          rw [← hsplice, stirlingCycleCount_splicePermFin] at hcnt
          exact hcnt
      rw [hsplit, hmov_card, hfix_card]

/-- Exact surjection count: `#{surjective f : Fin n → Fin k} = k! · Nat.stirlingSecond n k`. -/
theorem card_surjective_eq_factorial_mul_stirlingSecond (n k : ℕ) :
    (Finset.univ.filter fun f : Fin n → Fin k => Function.Surjective f).card =
      k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hall : (Finset.univ.filter fun f : Fin 0 → Fin 0 => Function.Surjective f) =
          Finset.univ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro y; exact y.elim0
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rfl
    | succ k =>
      have hemp :
          (Finset.univ.filter fun f : Fin 0 → Fin (k + 1) => Function.Surjective f) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hsurj
        obtain ⟨x, _⟩ := hsurj 0
        exact x.elim0
      rw [hemp, Finset.card_empty, Nat.stirlingSecond_zero_succ, mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have hemp :
          (Finset.univ.filter fun f : Fin (n + 1) → Fin 0 => Function.Surjective f) = ∅ := by
        ext f; exact (f 0).elim0
      rw [hemp, Finset.card_empty, Nat.stirlingSecond_succ_zero, mul_zero]
    | succ k =>
      set S := Finset.univ.filter fun f : Fin (n + 1) → Fin (k + 1) => Function.Surjective f
      set Sfull := S.filter fun f => Function.Surjective (fun i : Fin n => f i.castSucc)
      set Sdrop := S.filter fun f => ¬ Function.Surjective (fun i : Fin n => f i.castSucc)
      have hsplit : S.card = Sfull.card + Sdrop.card :=
        (Finset.card_filter_add_card_filter_not (s := S)
          (p := fun f => Function.Surjective (fun i : Fin n => f i.castSucc))).symm
      have hfull_card :
          Sfull.card = (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1)) := by
        have hprod : ((Finset.univ : Finset (Fin (k + 1))) ×ˢ
            (Finset.univ.filter fun g : Fin n → Fin (k + 1) => Function.Surjective g)).card =
            (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1)) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ih (k + 1)]
        rw [← hprod]
        symm
        refine Finset.card_bij
          (fun p _ => fun x : Fin (n + 1) => if h : x.val < n then p.snd ⟨x.val, h⟩ else p.fst)
          ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, hg⟩ := Finset.mem_product.mp hp
          have hsurj : Function.Surjective p.snd := (Finset.mem_filter.mp hg).right
          simp only [Sfull, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun y => ?_, fun y => ?_⟩
          · obtain ⟨i, rfl⟩ := hsurj y
            exact ⟨i.castSucc, by simp [i.isLt]⟩
          · obtain ⟨i, rfl⟩ := hsurj y
            exact ⟨i, by simp [i.isLt]⟩
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.fst = p₂.fst := by
            have := congrFun heq (Fin.last n)
            simpa using this
          have h2 : p₁.snd = p₂.snd := by
            funext i
            have := congrFun heq i.castSucc
            simpa [i.isLt] using this
          exact Prod.ext h1 h2
        · intro f hf
          simp only [Sfull, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          refine ⟨(f (Fin.last n), fun i : Fin n => f i.castSucc),
            Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.right⟩⟩, ?_⟩
          funext x
          by_cases hx : x.val < n
          · simp only [hx, ↓reduceDIte]
            exact congrArg f (Fin.ext rfl)
          · simp only [hx, ↓reduceDIte]
            exact congrArg f (Fin.ext (by dsimp only [Fin.last]; omega))
      have hdrop_card : Sdrop.card = (k + 1) * (k.factorial * Nat.stirlingSecond n k) := by
        have hprod : ((Finset.univ : Finset (Fin (k + 1))) ×ˢ
            (Finset.univ.filter fun g : Fin n → Fin k => Function.Surjective g)).card =
            (k + 1) * (k.factorial * Nat.stirlingSecond n k) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ih k]
        rw [← hprod]
        symm
        refine Finset.card_bij
          (fun p _ => fun x : Fin (n + 1) =>
            if h : x.val < n then p.fst.succAbove (p.snd ⟨x.val, h⟩) else p.fst)
          ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, hg⟩ := Finset.mem_product.mp hp
          have hsurj : Function.Surjective p.snd := (Finset.mem_filter.mp hg).right
          simp only [Sdrop, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun y => ?_, fun hbad => ?_⟩
          · by_cases hy : y = p.fst
            · exact ⟨Fin.last n, by simp [hy]⟩
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
              obtain ⟨i, rfl⟩ := hsurj j
              exact ⟨i.castSucc, by simp [i.isLt]⟩
          · obtain ⟨i, hi⟩ := hbad p.fst
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte] at hi
            exact Fin.succAbove_ne p.fst (p.snd i) hi
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.fst = p₂.fst := by
            have := congrFun heq (Fin.last n)
            simpa using this
          have h2 : p₁.snd = p₂.snd := by
            funext i
            have := congrFun heq i.castSucc
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, h1] at this
            exact Fin.succAbove_right_injective this
          exact Prod.ext h1 h2
        · intro f hf
          simp only [Sdrop, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          obtain ⟨hf_surj, hg_not⟩ := hf
          set y₀ := f (Fin.last n)
          have hmiss : ∀ i : Fin n, f i.castSucc ≠ y₀ := by
            intro i hi
            apply hg_not
            intro z
            obtain ⟨x, hx⟩ := hf_surj z
            by_cases hxn : x.val < n
            · refine ⟨⟨x.val, hxn⟩, ?_⟩
              dsimp only
              rwa [show (⟨x.val, hxn⟩ : Fin n).castSucc = x from Fin.ext rfl]
            · have hx_last : x = Fin.last n := Fin.ext (by dsimp only [Fin.last]; omega)
              rw [hx_last] at hx
              exact ⟨i, hi.trans hx⟩
          choose g hg_eq using fun i : Fin n => Fin.exists_succAbove_eq (hmiss i)
          have hg_surj : Function.Surjective g := by
            intro j
            obtain ⟨x, hx⟩ := hf_surj (y₀.succAbove j)
            have hx_ne : x ≠ Fin.last n := fun h =>
              Fin.succAbove_ne y₀ j (by rw [← hx, h])
            have hxn : x.val < n := by
              have hnv : x.val ≠ n := fun h => hx_ne (Fin.ext h)
              omega
            refine ⟨⟨x.val, hxn⟩, Fin.succAbove_right_injective (p := y₀) ?_⟩
            rw [hg_eq]
            rwa [show (⟨x.val, hxn⟩ : Fin n).castSucc = x from Fin.ext rfl]
          refine ⟨(y₀, g), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_surj⟩⟩, ?_⟩
          funext x
          by_cases hx : x.val < n
          · simp only [hx, ↓reduceDIte, hg_eq]
            exact congrArg f (Fin.ext rfl)
          · simp only [hx, ↓reduceDIte, y₀]
            exact congrArg f (Fin.ext (by dsimp only [Fin.last]; omega))
      rw [hsplit, hfull_card, hdrop_card, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

private theorem finpartition_lift_parts_card {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (Q.parts.image (Finset.image Fin.castSucc)).card = Q.parts.card :=
  Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective n))

private def liftFinpartitionSingle {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.ofExistsUnique
    (insert {Fin.last n} (Q.parts.image (Finset.image Fin.castSucc)))
    (fun _ _ => Finset.subset_univ _)
    (fun x _ => by
      by_cases hx : x = Fin.last n
      · subst hx
        refine ⟨{Fin.last n}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩, ?_⟩
        rintro B ⟨hB, hmem⟩
        rcases Finset.mem_insert.mp hB with rfl | hB'
        · rfl
        · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB'
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
          exact absurd hy (Fin.castSucc_ne_last y)
      · have hlt : x.val < n := by
          have hnv : x.val ≠ n := fun h => hx (Fin.ext h)
          omega
        set x' : Fin n := ⟨x.val, hlt⟩
        have hx_eq : x = x'.castSucc := Fin.ext rfl
        obtain ⟨C, hC, hxC⟩ := Q.exists_mem (Finset.mem_univ x')
        refine ⟨C.image Fin.castSucc,
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC),
            Finset.mem_image.mpr ⟨x', hxC, hx_eq.symm⟩⟩, ?_⟩
        rintro B ⟨hB, hmem⟩
        rcases Finset.mem_insert.mp hB with rfl | hB'
        · exact absurd (Finset.mem_singleton.mp hmem) hx
        · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB'
          obtain ⟨y, hyD, hyx⟩ := Finset.mem_image.mp hmem
          have hy_eq : y = x' := Fin.castSucc_injective n (hyx.trans hx_eq)
          subst hy_eq
          exact congrArg (Finset.image Fin.castSucc) (Q.eq_of_mem_parts hD hC hyD hxC))
    (by
      rw [Finset.mem_insert, not_or]
      refine ⟨(Finset.ne_empty_iff_nonempty.mpr (Finset.singleton_nonempty _)).symm, fun h => ?_⟩
      obtain ⟨C, hC, hCe⟩ := Finset.mem_image.mp h
      obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hC
      have : y.castSucc ∈ (∅ : Finset (Fin (n + 1))) := hCe ▸ Finset.mem_image_of_mem _ hy
      exact Finset.notMem_empty _ this)

private def liftFinpartitionInsert {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (C₀ : Finset (Fin n))
    (hC₀ : C₀ ∈ Q.parts) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.ofExistsUnique
    (insert (insert (Fin.last n) (C₀.image Fin.castSucc))
      ((Q.parts.erase C₀).image (Finset.image Fin.castSucc)))
    (fun _ _ => Finset.subset_univ _)
    (fun x _ => by
      by_cases hx : x = Fin.last n
      · subst hx
        refine ⟨insert (Fin.last n) (C₀.image Fin.castSucc),
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro B ⟨hB, hmem⟩
        rcases Finset.mem_insert.mp hB with rfl | hB'
        · rfl
        · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB'
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
          exact absurd hy (Fin.castSucc_ne_last y)
      · have hlt : x.val < n := by
          have hnv : x.val ≠ n := fun h => hx (Fin.ext h)
          omega
        set x' : Fin n := ⟨x.val, hlt⟩
        have hx_eq : x = x'.castSucc := Fin.ext rfl
        obtain ⟨C, hC, hxC⟩ := Q.exists_mem (Finset.mem_univ x')
        by_cases hCC₀ : C = C₀
        · subst hCC₀
          refine ⟨insert (Fin.last n) (C.image Fin.castSucc),
            ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x', hxC, hx_eq.symm⟩)⟩, ?_⟩
          rintro B ⟨hB, hmem⟩
          rcases Finset.mem_insert.mp hB with rfl | hB'
          · rfl
          · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB'
            obtain ⟨hDne, hDp⟩ := Finset.mem_erase.mp hD
            obtain ⟨y, hyD, hyx⟩ := Finset.mem_image.mp hmem
            have hy_eq : y = x' := Fin.castSucc_injective n (hyx.trans hx_eq)
            subst hy_eq
            exact absurd (Q.eq_of_mem_parts hDp hC hyD hxC) hDne
        · refine ⟨C.image Fin.castSucc,
            ⟨Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hCC₀, hC⟩)),
              Finset.mem_image.mpr ⟨x', hxC, hx_eq.symm⟩⟩, ?_⟩
          rintro B ⟨hB, hmem⟩
          rcases Finset.mem_insert.mp hB with rfl | hB'
          · rcases Finset.mem_insert.mp hmem with hlast | hmem'
            · exact absurd hlast hx
            · obtain ⟨y, hyC₀, hyx⟩ := Finset.mem_image.mp hmem'
              have hy_eq : y = x' := Fin.castSucc_injective n (hyx.trans hx_eq)
              subst hy_eq
              exact absurd (Q.eq_of_mem_parts hC hC₀ hxC hyC₀) hCC₀
          · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB'
            obtain ⟨_, hDp⟩ := Finset.mem_erase.mp hD
            obtain ⟨y, hyD, hyx⟩ := Finset.mem_image.mp hmem
            have hy_eq : y = x' := Fin.castSucc_injective n (hyx.trans hx_eq)
            subst hy_eq
            exact congrArg (Finset.image Fin.castSucc) (Q.eq_of_mem_parts hDp hC hyD hxC))
    (by
      rw [Finset.mem_insert, not_or]
      refine ⟨(Finset.ne_empty_iff_nonempty.mpr (Finset.insert_nonempty _ _)).symm, fun h => ?_⟩
      obtain ⟨C, hC, hCe⟩ := Finset.mem_image.mp h
      obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts (Finset.mem_erase.mp hC).right
      have : y.castSucc ∈ (∅ : Finset (Fin (n + 1))) := hCe ▸ Finset.mem_image_of_mem _ hy
      exact Finset.notMem_empty _ this)

private def restrictFinpartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique
    ((P.parts.image fun B => Finset.univ.filter fun i : Fin n => i.castSucc ∈ B).erase ∅)
    (fun _ _ => Finset.subset_univ _)
    (fun i _ => by
      obtain ⟨B, hB, hiB⟩ := P.exists_mem (Finset.mem_univ i.castSucc)
      set C := Finset.univ.filter fun j : Fin n => j.castSucc ∈ B
      have hiC : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB⟩
      have hCne : C ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨i, hiC⟩
      refine ⟨C, ⟨Finset.mem_erase.mpr ⟨hCne, Finset.mem_image_of_mem _ hB⟩, hiC⟩, ?_⟩
      rintro D ⟨hD, hiD⟩
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hD).right
      have hiB' : i.castSucc ∈ B' := (Finset.mem_filter.mp hiD).right
      have hBB' : B' = B := P.eq_of_mem_parts hB' hB hiB' hiB
      rw [hBB'])
    (Finset.notMem_erase _ _)

private theorem finset_castSucc_pullback_image {n : ℕ} {B : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ B) :
    (Finset.univ.filter fun i : Fin n => i.castSucc ∈ B).image Fin.castSucc = B := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    have hxl : x ≠ Fin.last n := fun h => hlast (h ▸ hx)
    have hlt : x.val < n := by
      have hnv : x.val ≠ n := fun h => hxl (Fin.ext h)
      omega
    exact ⟨⟨x.val, hlt⟩,
      by rwa [show (⟨x.val, hlt⟩ : Fin n).castSucc = x from Fin.ext rfl], Fin.ext rfl⟩

private theorem finpartition_lift_mem_back {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) {B : Finset (Fin (n + 1))}
    (hB : B ∈ P.parts) (hlast : Fin.last n ∉ B) :
    let C := Finset.univ.filter fun i : Fin n => i.castSucc ∈ B
    C ≠ ∅ ∧ C.image Fin.castSucc = B := by
  intro C
  have hCeq : C.image Fin.castSucc = B := finset_castSucc_pullback_image hlast
  refine ⟨fun hCe => P.ne_empty hB ?_, hCeq⟩
  rw [hCe, Finset.image_empty] at hCeq
  exact hCeq.symm

private theorem fin_last_not_mem_image_castSucc {n : ℕ} (C : Finset (Fin n)) :
    Fin.last n ∉ C.image Fin.castSucc := fun h => by
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
  exact Fin.castSucc_ne_last y hy

private theorem not_mem_image_castSucc_of_last_mem {n : ℕ} {B : Finset (Fin (n + 1))}
    {S : Finset (Finset (Fin n))} (hB : Fin.last n ∈ B) :
    B ∉ S.image (Finset.image Fin.castSucc) := fun h => by
  obtain ⟨C, _, hCe⟩ := Finset.mem_image.mp h
  exact fin_last_not_mem_image_castSucc C (hCe ▸ hB)

private theorem liftFinpartitionSingle_parts_card {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (liftFinpartitionSingle Q).parts.card = Q.parts.card + 1 := by
  change (insert {Fin.last n} (Q.parts.image (Finset.image Fin.castSucc))).card = _
  rw [Finset.card_insert_of_notMem
      (not_mem_image_castSucc_of_last_mem (Finset.mem_singleton_self _)),
    finpartition_lift_parts_card]

private theorem liftFinpartitionInsert_parts_card {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) {C₀ : Finset (Fin n)}
    (hC₀ : C₀ ∈ Q.parts) :
    (liftFinpartitionInsert Q C₀ hC₀).parts.card = Q.parts.card := by
  change (insert (insert (Fin.last n) (C₀.image Fin.castSucc))
    ((Q.parts.erase C₀).image (Finset.image Fin.castSucc))).card = Q.parts.card
  rw [Finset.card_insert_of_notMem
      (not_mem_image_castSucc_of_last_mem (Finset.mem_insert_self _ _)),
    Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective n)),
    Finset.card_erase_add_one hC₀]

/-- Exact `k`-block set-partition count using Mathlib's `Finpartition`:
`#{P : Finpartition univ | P.parts.card = k} = Nat.stirlingSecond n k`. -/
theorem card_finpartition_eq_stirlingSecond (n k : ℕ) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
      P.parts.card = k).card = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    have hunique : ∀ P : Finpartition (Finset.univ : Finset (Fin 0)), P.parts = ∅ := fun P =>
      Finset.eq_empty_of_forall_notMem fun B hB => (P.nonempty_of_mem_parts hB).choose.elim0
    cases k with
    | zero =>
      have hall : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 0)) =>
          P.parts.card = 0) = Finset.univ := by
        ext P
        simp
      rw [hall, Finset.card_univ]
      exact Fintype.card_eq_one_iff.mpr
        ⟨Finpartition.empty _, fun P => Finpartition.ext (by rw [hunique P]; rfl)⟩
    | succ k =>
      have hemp : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 0)) =>
          P.parts.card = k + 1) = ∅ := by
        ext P
        simp [hunique P]
      rw [hemp, Finset.card_empty, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero]
      have hemp : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin (n + 1))) =>
          P.parts.card = 0) = ∅ := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        obtain ⟨B, hB, _⟩ := P.exists_mem (Finset.mem_univ (Fin.last n))
        exact (Finset.card_pos.mpr ⟨B, hB⟩).ne'
      rw [hemp, Finset.card_empty]
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      set A := Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin (n + 1))) =>
        P.parts.card = k + 1
      set Asing := A.filter fun P => {Fin.last n} ∈ P.parts
      set Anon := A.filter fun P => {Fin.last n} ∉ P.parts
      have hsplit : A.card = Anon.card + Asing.card :=
        ((Finset.card_filter_add_card_filter_not (s := A)
          (p := fun P => {Fin.last n} ∈ P.parts)).symm).trans (add_comm _ _)
      have hsing_card : Asing.card = Nat.stirlingSecond n k := by
        rw [← ih k]
        symm
        refine Finset.card_bij (fun Q _ => liftFinpartitionSingle Q) ?_ ?_ ?_
        · intro Q hQ
          simp only [Asing, A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(liftFinpartitionSingle_parts_card Q).trans
            (congrArg (· + 1) (Finset.mem_filter.mp hQ).right), Finset.mem_insert_self _ _⟩
        · intro Q₁ _ Q₂ _ heq
          apply Finpartition.ext
          have herase := congrArg (fun P => P.parts.erase {Fin.last n}) heq
          simp only [liftFinpartitionSingle, Finpartition.ofExistsUnique_parts,
            Finset.erase_insert
              (not_mem_image_castSucc_of_last_mem (Finset.mem_singleton_self _))] at herase
          exact Finset.image_injective (Finset.image_injective (Fin.castSucc_injective n)) herase
        · intro P hP
          simp only [Asing, A, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          obtain ⟨hPcard, hsing⟩ := hP
          set Q := restrictFinpartition P
          have hPeq : liftFinpartitionSingle Q = P := by
            apply Finpartition.ext
            ext B
            simp only [liftFinpartitionSingle, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
              Finset.mem_image, Q, restrictFinpartition, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨C, ⟨hCne, ⟨B', hB', rfl⟩⟩, rfl⟩)
              · exact hsing
              · have hlast_not : Fin.last n ∉ B' := fun hx => by
                  have hB's : B' = {Fin.last n} :=
                    P.eq_of_mem_parts hB' hsing hx (Finset.mem_singleton_self _)
                  apply hCne
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, hB's, Finset.mem_singleton]
                  exact Fin.castSucc_ne_last i
                rwa [finset_castSucc_pullback_image hlast_not]
            · intro hB
              by_cases hBs : B = {Fin.last n}
              · exact Or.inl hBs
              · right
                have hlast_not : Fin.last n ∉ B := fun hmem =>
                  hBs (P.eq_of_mem_parts hB hsing hmem (Finset.mem_singleton_self _))
                obtain ⟨hCne, hCeq⟩ := finpartition_lift_mem_back P hB hlast_not
                exact ⟨_, ⟨hCne, ⟨B, hB, rfl⟩⟩, hCeq⟩
          have hcard_eq := liftFinpartitionSingle_parts_card Q
          rw [hPeq] at hcard_eq
          exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hPeq⟩
      have hnon_card : Anon.card = (k + 1) * Nat.stirlingSecond n (k + 1) := by
        set Qs := Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset (Fin n)) =>
          Q.parts.card = k + 1
        have hsigma_card : (Qs.sigma fun Q => Q.parts).card =
            (k + 1) * Nat.stirlingSecond n (k + 1) := by
          rw [Finset.card_sigma,
            Finset.sum_congr rfl fun Q hQ => (Finset.mem_filter.mp hQ).right,
            Finset.sum_const, smul_eq_mul, ih (k + 1), mul_comm]
        rw [← hsigma_card]
        symm
        refine Finset.card_bij
          (fun p hp => liftFinpartitionInsert p.fst p.snd (Finset.mem_sigma.mp hp).right) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hQ, hC₀⟩ := Finset.mem_sigma.mp hp
          simp only [Anon, A, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(liftFinpartitionInsert_parts_card p.fst hC₀).trans
            (Finset.mem_filter.mp hQ).right, fun hsing => ?_⟩
          rcases Finset.mem_insert.mp hsing with heq | hmem
          · obtain ⟨y, hy⟩ := p.fst.nonempty_of_mem_parts hC₀
            have hyin : y.castSucc ∈ ({Fin.last n} : Finset (Fin (n + 1))) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
            exact Fin.castSucc_ne_last y (Finset.mem_singleton.mp hyin)
          · exact not_mem_image_castSucc_of_last_mem (Finset.mem_singleton_self _) hmem
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨_, hC1⟩ := Finset.mem_sigma.mp hp₁
          obtain ⟨_, hC2⟩ := Finset.mem_sigma.mp hp₂
          have hparts : (liftFinpartitionInsert p₁.fst p₁.snd hC1).parts =
              (liftFinpartitionInsert p₂.fst p₂.snd hC2).parts := congrArg Finpartition.parts heq
          have hBeq : insert (Fin.last n) (p₁.snd.image Fin.castSucc) =
              insert (Fin.last n) (p₂.snd.image Fin.castSucc) :=
            (liftFinpartitionInsert p₂.fst p₂.snd hC2).eq_of_mem_parts
              (hparts ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
              (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          have hsnd : p₁.snd = p₂.snd := by
            have her := congrArg (fun s => s.erase (Fin.last n)) hBeq
            rw [Finset.erase_insert (fin_last_not_mem_image_castSucc _),
              Finset.erase_insert (fin_last_not_mem_image_castSucc _)] at her
            exact Finset.image_injective (Fin.castSucc_injective n) her
          have hfst : p₁.fst = p₂.fst := by
            apply Finpartition.ext
            have her := congrArg
              (fun s => s.erase (insert (Fin.last n) (p₁.snd.image Fin.castSucc))) hparts
            simp only [liftFinpartitionInsert, Finpartition.ofExistsUnique_parts] at her
            rw [Finset.erase_insert
                (not_mem_image_castSucc_of_last_mem (Finset.mem_insert_self _ _)),
              hsnd, Finset.erase_insert
                (not_mem_image_castSucc_of_last_mem (Finset.mem_insert_self _ _))] at her
            have her_eq : p₁.fst.parts.erase p₂.snd = p₂.fst.parts.erase p₂.snd :=
              Finset.image_injective
                (Finset.image_injective (Fin.castSucc_injective n)) her
            rw [← Finset.insert_erase (s := p₁.fst.parts) (hsnd ▸ hC1),
              ← Finset.insert_erase (s := p₂.fst.parts) hC2, her_eq]
          exact Sigma.ext hfst (heq_of_eq hsnd)
        · intro P hP
          simp only [Anon, A, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          obtain ⟨hPcard, hnsing⟩ := hP
          obtain ⟨B₀, hB₀, hlast_B₀⟩ := P.exists_mem (Finset.mem_univ (Fin.last n))
          set C₀ := Finset.univ.filter fun i : Fin n => i.castSucc ∈ B₀
          have hB₀_eq : insert (Fin.last n) (C₀.image Fin.castSucc) = B₀ := by
            ext x
            simp only [C₀, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨i, hi, rfl⟩)
              · exact hlast_B₀
              · exact hi
            · intro hx
              by_cases hxl : x = Fin.last n
              · exact Or.inl hxl
              · have hlt : x.val < n := by
                  have hnv : x.val ≠ n := fun h => hxl (Fin.ext h)
                  omega
                exact Or.inr ⟨⟨x.val, hlt⟩,
                  by rwa [show (⟨x.val, hlt⟩ : Fin n).castSucc = x from Fin.ext rfl], Fin.ext rfl⟩
          have hC₀_ne : C₀ ≠ ∅ := fun hCe => by
            rw [hCe, Finset.image_empty] at hB₀_eq
            have hsing_eq : ({Fin.last n} : Finset (Fin (n + 1))) = B₀ := hB₀_eq
            exact hnsing (hsing_eq ▸ hB₀)
          set Q := restrictFinpartition P
          have hC₀_mem : C₀ ∈ Q.parts :=
            Finset.mem_erase.mpr ⟨hC₀_ne, Finset.mem_image_of_mem _ hB₀⟩
          have hPeq : liftFinpartitionInsert Q C₀ hC₀_mem = P := by
            apply Finpartition.ext
            ext B
            simp only [liftFinpartitionInsert, Finpartition.ofExistsUnique_parts, Finset.mem_insert,
              Finset.mem_image, Finset.mem_erase, hB₀_eq]
            constructor
            · rintro (rfl | ⟨C, ⟨hCne₀, hCQ⟩, rfl⟩)
              · exact hB₀
              · obtain ⟨_, hCimg⟩ := Finset.mem_erase.mp hCQ
                obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hCimg
                have hlast_not : Fin.last n ∉ B' := fun h =>
                  hCne₀ ((P.eq_of_mem_parts hB' hB₀ h hlast_B₀) ▸ rfl)
                rwa [finset_castSucc_pullback_image hlast_not]
            · intro hB
              by_cases hBB₀ : B = B₀
              · exact Or.inl hBB₀
              · right
                have hlast_not : Fin.last n ∉ B := fun h =>
                  hBB₀ (P.eq_of_mem_parts hB hB₀ h hlast_B₀)
                obtain ⟨hCne, hCeq⟩ := finpartition_lift_mem_back P hB hlast_not
                have hCne₀ : (Finset.univ.filter fun i : Fin n => i.castSucc ∈ B) ≠ C₀ :=
                  fun heq => by
                    obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hCne
                    have hy' : y ∈ C₀ := heq ▸ hy
                    exact hBB₀ (P.eq_of_mem_parts hB hB₀ (Finset.mem_filter.mp hy).right
                      (Finset.mem_filter.mp hy').right)
                exact ⟨_, ⟨hCne₀, Finset.mem_erase.mpr ⟨hCne, Finset.mem_image_of_mem _ hB⟩⟩, hCeq⟩
          have hQcard : Q.parts.card = k + 1 := by
            have hc := liftFinpartitionInsert_parts_card Q hC₀_mem
            rw [hPeq, hPcard] at hc
            exact hc.symm
          exact ⟨⟨Q, C₀⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQcard⟩, hC₀_mem⟩, hPeq⟩
      rw [hsplit, hnon_card, hsing_card]

/-- Explicit alternating inclusion–exclusion formula for `k! · Nat.stirlingSecond n k`. -/
theorem factorial_mul_stirlingSecond_eq_alternating_sum (n k : ℕ) :
    ((k.factorial * Nat.stirlingSecond n k : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ, mul_zero, Nat.cast_zero]
      have hbin := add_pow (1 : ℤ) (-1 : ℤ) (k + 1)
      simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero k), one_pow, one_mul] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_zero, mul_one, mul_comm]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hrec : ((k + 1).factorial * Nat.stirlingSecond (n + 1) (k + 1) : ℕ) =
          (k + 1) * (k.factorial * Nat.stirlingSecond n k) +
          (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1)) := by
        rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]; ring
      have hcast1 : (((k + 1) * (k.factorial * Nat.stirlingSecond n k) : ℕ) : ℤ) =
          ((k : ℤ) + 1) * ((k.factorial * Nat.stirlingSecond n k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hcast2 : (((k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1)) : ℕ) : ℤ) =
          ((k : ℤ) + 1) * (((k + 1).factorial * Nat.stirlingSecond n (k + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hrec, Nat.cast_add, hcast1, hcast2, ih k, ih (k + 1), Finset.mul_sum, Finset.mul_sum]
      have hpad : ∑ j ∈ Finset.range (k + 1),
            ((k : ℤ) + 1) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n) =
          ∑ j ∈ Finset.range (k + 2),
            ((k : ℤ) + 1) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n) := by
        conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp
      rw [hpad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.choose_self, Nat.sub_self,
          pow_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, zero_add, one_mul, pow_succ]
        push_cast
        ring
      · have hjk : j ≤ k := Nat.lt_succ_iff.mp hjlt
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        have hch : (k + 1) * k.choose j = (k + 1 - j) * (k + 1).choose j := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hjk
          have h2 := Nat.choose_mul_factorial_mul_factorial hjle
          have h3 : (k + 1 - j).factorial = (k + 1 - j) * (k - j).factorial := by
            rw [hsub, Nat.factorial_succ]
          have h4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
          have hmul : (k + 1) * k.choose j * (j.factorial * (k - j).factorial) =
              (k + 1 - j) * (k + 1).choose j * (j.factorial * (k - j).factorial) := by
            calc (k + 1) * k.choose j * (j.factorial * (k - j).factorial)
                = (k + 1) * (k.choose j * j.factorial * (k - j).factorial) := by ring
              _ = (k + 1) * k.factorial := by rw [h1]
              _ = (k + 1).factorial := h4.symm
              _ = (k + 1).choose j * j.factorial * (k + 1 - j).factorial := h2.symm
              _ = (k + 1).choose j * j.factorial * ((k + 1 - j) * (k - j).factorial) := by rw [h3]
              _ = (k + 1 - j) * (k + 1).choose j * (j.factorial * (k - j).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right
            (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos _)) hmul
        have hchZ : ((k : ℤ) + 1) * (k.choose j : ℤ) =
            ((k : ℤ) + 1 - j) * ((k + 1).choose j : ℤ) := by
          have h := congrArg (Nat.cast (R := ℤ)) hch
          push_cast [Nat.cast_sub hjle] at h
          exact h
        rw [hsub, pow_succ]
        have : ((k : ℤ) + 1) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n) +
            ((k : ℤ) + 1) * ((-1 : ℤ) ^ (k - j) * -1 * ((k + 1).choose j : ℤ) * (j : ℤ) ^ n) =
            (-1 : ℤ) ^ (k - j) * (((k : ℤ) + 1) * (k.choose j : ℤ) -
              ((k : ℤ) + 1) * ((k + 1).choose j : ℤ)) * (j : ℤ) ^ n := by ring
        rw [this, hchZ, pow_succ]
        ring

private theorem sum_range_shift_of_zero_endpoints {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) (h0 : f 0 = 0) (hn : f (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range (n + 1), f (k + 1) := by
  have ha := Finset.sum_range_succ' f (n + 1)
  have hb := Finset.sum_range_succ f (n + 1)
  rw [h0, add_zero] at ha
  rw [hn, add_zero] at hb
  rw [← ha, hb]

private theorem pochhammer_monomial_expansion {R : Type u} [CommRing R]
    (P : ℕ → Polynomial R) (c : ℕ → ℕ → R) (s : R)
    (hP0 : P 0 = 1) (hPsucc : ∀ m, P (m + 1) = P m * (Polynomial.X + Polynomial.C (s * m)))
    (hc00 : c 0 0 = 1) (hc_zero : ∀ m, c (m + 1) 0 = 0)
    (hc_lt : ∀ m k, m < k → c m k = 0)
    (hc_succ : ∀ m k, k ≤ m → c (m + 1) (k + 1) = c m k + s * (m : R) * c m (k + 1)) (n : ℕ) :
    P n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c n k) * Polynomial.X ^ k := by
  induction n with
  | zero => simp [hP0, hc00]
  | succ m ih =>
    rw [hPsucc, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (c m k) * Polynomial.X ^ k * Polynomial.X =
        ∑ k ∈ Finset.range (m + 1), Polynomial.C (c m k) * Polynomial.X ^ (k + 1) :=
      Finset.sum_congr rfl fun _ _ => by rw [pow_succ, mul_assoc]
    have h2 : ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (c m k) * Polynomial.X ^ k * Polynomial.C (s * m) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (s * m) * Polynomial.C (c m (k + 1)) * Polynomial.X ^ (k + 1) := by
      cases m with
      | zero => simp
      | succ r =>
        calc ∑ k ∈ Finset.range (r + 2),
              Polynomial.C (c (r + 1) k) * Polynomial.X ^ k *
                Polynomial.C (s * ((r + 1 : ℕ) : R))
            = ∑ k ∈ Finset.range (r + 2),
                Polynomial.C (s * ((r + 1 : ℕ) : R)) *
                  Polynomial.C (c (r + 1) k) * Polynomial.X ^ k :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := sum_range_shift_of_zero_endpoints _ (r + 1)
              (by rw [hc_zero, map_zero, mul_zero, zero_mul])
              (by rw [hc_lt _ _ (Nat.lt_succ_self (r + 1)), map_zero, mul_zero, zero_mul])
    rw [h1, h2]
    conv_rhs => rw [Finset.sum_range_succ', hc_zero, map_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hc_succ m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), map_add, map_mul]
    ring

/-- All-`CommRing` Stirling polynomial basis identities directly on Mathlib's `ascPochhammer` and
`descPochhammer`: rising factorial in the monomial basis, falling factorial in the monomial basis,
and `X ^ n` in the falling factorial basis. -/
theorem stirling_pochhammer_expansions (R : Type u) [CommRing R] (n : ℕ) :
    ascPochhammer R n =
      (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingFirst n k : R) * Polynomial.X ^ k) ∧
    descPochhammer R n =
      (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (signedStirlingFirst n k : R) * Polynomial.X ^ k) ∧
    (Polynomial.X : Polynomial R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n k : R) * descPochhammer R k := by
  have hasc : ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingFirst n k : R) * Polynomial.X ^ k :=
    pochhammer_monomial_expansion (ascPochhammer R) (fun m k => (Nat.stirlingFirst m k : R)) 1
      (by simp)
      (fun m => by rw [ascPochhammer_succ_right, one_mul, Polynomial.C_eq_natCast])
      (by simp) (fun m => by simp [Nat.stirlingFirst_succ_zero])
      (fun m k hlt => by simp [Nat.stirlingFirst_eq_zero_of_lt hlt])
      (fun m k _ => by rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]; ring) n
  have hdesc : descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (signedStirlingFirst n k : R) * Polynomial.X ^ k :=
    pochhammer_monomial_expansion (descPochhammer R) (fun m k => (signedStirlingFirst m k : R))
      (-1) (by simp)
      (fun m => by
        rw [descPochhammer_succ_right, neg_one_mul, map_neg, Polynomial.C_eq_natCast,
          sub_eq_add_neg])
      (by simp [signedStirlingFirst]) (fun m => by simp [signedStirlingFirst])
      (fun m k hlt => by simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt hlt])
      (fun m k hkm => by
        have hterm : signedStirlingFirst (m + 1) (k + 1) =
            signedStirlingFirst m k - (m : ℤ) * signedStirlingFirst m (k + 1) := by
          unfold signedStirlingFirst
          rw [Nat.stirlingFirst_succ_succ, Nat.succ_sub_succ]
          rcases eq_or_lt_of_le hkm with rfl | hlt
          · rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self k)]
            simp
          · rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
            push_cast
            ring
        rw [hterm, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        ring) n
  have hpow : ∀ m : ℕ, (Polynomial.X : Polynomial R) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (Nat.stirlingSecond m k : R) * descPochhammer R k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      have hrew : ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.stirlingSecond m k : R) * descPochhammer R k * Polynomial.X =
          (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.stirlingSecond m k : R) * descPochhammer R (k + 1)) +
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C ((k * Nat.stirlingSecond m k : ℕ) : R) * descPochhammer R k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hX_desc : descPochhammer R k * Polynomial.X =
            descPochhammer R (k + 1) + Polynomial.C (k : R) * descPochhammer R k := by
          rw [descPochhammer_succ_right, mul_sub, ← Polynomial.C_eq_natCast]
          ring
        rw [mul_assoc, hX_desc, mul_add, Nat.cast_mul, map_mul]
        ring
      have hshift : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((k * Nat.stirlingSecond m k : ℕ) : R) * descPochhammer R k =
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (((k + 1) * Nat.stirlingSecond m (k + 1) : ℕ) : R) *
              descPochhammer R (k + 1) := by
        cases m with
        | zero => simp
        | succ r =>
          exact sum_range_shift_of_zero_endpoints _ (r + 1)
            (by simp)
            (by simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (r + 1))])
      rw [hrew, hshift, ← Finset.sum_add_distrib]
      conv_rhs =>
        rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, map_zero,
          zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, map_add]
      ring
  exact ⟨hasc, hdesc, hpow n⟩

private theorem descPochhammer_linear_indep_int :
    ∀ (N : ℕ) (c : ℕ → ℤ),
      (∑ m ∈ Finset.range (N + 1), Polynomial.C (c m) * descPochhammer ℤ m = 0) →
      ∀ m ≤ N, c m = 0 := by
  intro N
  induction N with
  | zero =>
    intro c hc m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simpa using congrArg (fun p : Polynomial ℤ => p.coeff 0) hc
  | succ N ih =>
    intro c hc m hm
    have htop : c (N + 1) = 0 := by
      have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (N + 1)) hc
      rw [Polynomial.coeff_zero] at hcoeff
      have hsum_coeff : (∑ x ∈ Finset.range (N + 2),
          Polynomial.C (c x) * descPochhammer ℤ x).coeff (N + 1) =
          ∑ x ∈ Finset.range (N + 2),
            (Polynomial.C (c x) * descPochhammer ℤ x).coeff (N + 1) := by
        simp
      rw [hsum_coeff, Finset.sum_range_succ] at hcoeff
      have hrest : ∑ x ∈ Finset.range (N + 1),
          (Polynomial.C (c x) * descPochhammer ℤ x).coeff (N + 1) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hlt : x < N + 1 := Finset.mem_range.mp hx
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [descPochhammer_natDegree]; exact hlt), mul_zero]
      rw [hrest, zero_add, Polynomial.coeff_C_mul] at hcoeff
      have hlead : (descPochhammer ℤ (N + 1)).coeff (N + 1) = 1 := by
        have hm := monic_descPochhammer ℤ (N + 1)
        rw [Polynomial.Monic.def, Polynomial.leadingCoeff, descPochhammer_natDegree] at hm
        exact hm
      rw [hlead, mul_one] at hcoeff
      exact hcoeff
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact htop
    · rw [Finset.sum_range_succ, htop, map_zero, zero_mul, add_zero] at hc
      exact ih c hc m (Nat.lt_succ_iff.mp hlt)

private theorem descPochhammer_eq_sum_range_le {k N : ℕ} (hk : k ≤ N) :
    descPochhammer ℤ k =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (signedStirlingFirst k j) * Polynomial.X ^ j := by
  rw [(stirling_pochhammer_expansions ℤ k).right.left]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  have hlt : k < j := by rw [Finset.mem_range] at hj; omega
  simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt hlt]

private theorem X_pow_eq_sum_range_le {k N : ℕ} (hk : k ≤ N) :
    (Polynomial.X : Polynomial ℤ) ^ k =
      ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (Nat.stirlingSecond k j : ℤ) * descPochhammer ℤ j := by
  rw [(stirling_pochhammer_expansions ℤ k).right.right]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  rw [Nat.stirlingSecond_eq_zero_of_lt (by rw [Finset.mem_range] at hj; omega),
    Nat.cast_zero, map_zero, zero_mul]

/-- Exact two-sided inverse-matrix duality between `signedStirlingFirst` and
`Nat.stirlingSecond`. -/
theorem stirling_matrix_inversion {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    (∑ k ∈ Finset.range (N + 1), signedStirlingFirst n k * (Nat.stirlingSecond k m : ℤ) =
      if n = m then 1 else 0) ∧
    (∑ k ∈ Finset.range (N + 1), (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k m =
      if n = m then 1 else 0) := by
  have h1 : ∑ k ∈ Finset.range (N + 1), signedStirlingFirst n k * (Nat.stirlingSecond k m : ℤ) =
      if n = m then 1 else 0 := by
    have hsub : descPochhammer ℤ n =
        ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (∑ k ∈ Finset.range (N + 1),
            signedStirlingFirst n k * (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j := by
      rw [descPochhammer_eq_sum_range_le hn, Finset.sum_congr rfl fun k hk => by
        rw [X_pow_eq_sum_range_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
      sum_ring [map_sum, map_mul]
    have hdelta : descPochhammer ℤ n =
        ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (if n = j then (1 : ℤ) else 0) * descPochhammer ℤ j := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [Ne.symm hjn]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hdiff : ∑ j ∈ Finset.range (N + 1),
        Polynomial.C ((∑ k ∈ Finset.range (N + 1),
            signedStirlingFirst n k * (Nat.stirlingSecond k j : ℤ)) -
          (if n = j then (1 : ℤ) else 0)) * descPochhammer ℤ j = 0 := by
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hsub, ← hdelta, sub_self]
    exact sub_eq_zero.mp (descPochhammer_linear_indep_int N _ hdiff m hm)
  have h2 : ∑ k ∈ Finset.range (N + 1), (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k m =
      if n = m then 1 else 0 := by
    have hsub : (Polynomial.X : Polynomial ℤ) ^ n =
        ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (∑ k ∈ Finset.range (N + 1),
            (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k j) * Polynomial.X ^ j := by
      rw [X_pow_eq_sum_range_le hn, Finset.sum_congr rfl fun k hk => by
        rw [descPochhammer_eq_sum_range_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
      sum_ring [map_sum, map_mul]
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff m) hsub
    have hsum_coeff : (∑ j ∈ Finset.range (N + 1),
        Polynomial.C (∑ k ∈ Finset.range (N + 1),
          (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k j) * Polynomial.X ^ j).coeff m =
        ∑ j ∈ Finset.range (N + 1),
          (Polynomial.C (∑ k ∈ Finset.range (N + 1),
            (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k j) *
              Polynomial.X ^ j).coeff m := by
      simp
    rw [Polynomial.coeff_X_pow, hsum_coeff] at hcoeff
    rw [Finset.sum_eq_single m] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
      rw [← hcoeff]
      by_cases hnm : n = m <;> simp [hnm, eq_comm]
    · intro j _ hjm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hjm.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  exact ⟨h1, h2⟩

private theorem logConcave_cross_le {a : ℕ → ℕ} {n : ℕ}
    (h0 : a 0 = 0) (hgt : ∀ j, n < j → a j = 0)
    (hpos : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hlc : ∀ j, 1 ≤ j → j ≤ n → a (j - 1) * a (j + 1) < a j ^ 2)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    a (k - 2) * a (k + 1) ≤ a (k - 1) * a k := by
  by_cases hk2 : k ≤ 1
  · have : k = 1 := by omega
    subst this; simp [h0]
  · by_cases hkn1 : k = n + 1
    · subst hkn1
      rw [hgt (n + 2) (by omega), mul_zero]
      exact Nat.zero_le _
    · have hk_ge2 : 2 ≤ k := by omega
      have hk_le_n : k ≤ n := by omega
      have h1 := hlc (k - 1) (by omega) (by omega)
      have h2 := hlc k (by omega) hk_le_n
      rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] at h1
      have hp1 : 0 < a (k - 1) := hpos (k - 1) (by omega) (by omega)
      have hp2 : 0 < a k := hpos k (by omega) hk_le_n
      have hmul : a (k - 2) * a (k + 1) * (a (k - 1) * a k) <
          (a (k - 1) * a k) * (a (k - 1) * a k) := by
        calc a (k - 2) * a (k + 1) * (a (k - 1) * a k)
            = (a (k - 2) * a k) * (a (k - 1) * a (k + 1)) := by ring
          _ < a (k - 1) ^ 2 * a k ^ 2 :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = (a (k - 1) * a k) * (a (k - 1) * a k) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)

private theorem logConcave_bounds {a : ℕ → ℕ} {N k : ℕ}
    (h0 : a 0 = 0) (hgt : ∀ j, N < j → a j = 0)
    (hlc : ∀ j, 1 ≤ j → j ≤ N → a (j - 1) * a (j + 1) < a j ^ 2)
    (hN1 : 1 ≤ N) (hk1 : 1 ≤ k) (hkn : k ≤ N + 1) :
    a (k - 2) * a k ≤ a (k - 1) ^ 2 ∧
    a (k - 1) * a (k + 1) ≤ a k ^ 2 ∧
    (a (k - 2) * a k < a (k - 1) ^ 2 ∨ a (k - 1) * a (k + 1) < a k ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk : k = 1
    · subst hk; simp [h0]
    · have h := hlc (k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] at h
      exact h.le
  · by_cases hkn1 : k = N + 1
    · subst hkn1; rw [hgt (N + 2) (by omega), mul_zero]; exact Nat.zero_le _
    · exact (hlc k hk1 (by omega)).le
  · by_cases hkn1 : k = N + 1
    · left
      subst hkn1
      have h := hlc N hN1 le_rfl
      simpa [show N + 1 - 2 = N - 1 by omega, show N + 1 - 1 = N by omega] using h
    · right; exact hlc k hk1 (by omega)

private theorem logConcave_step_pos {a0 a1 a2 a3 c2 c3 extra lhs rhs : ℤ}
    (hprev : a0 * a2 ≤ a1 ^ 2) (hcur : a1 * a3 ≤ a2 ^ 2) (hcross : a0 * a3 ≤ a1 * a2)
    (hs : a0 * a2 < a1 ^ 2 ∨ a1 * a3 < a2 ^ 2) (hc2 : 0 < c2) (hc3 : 0 ≤ c3) (he : 0 ≤ extra)
    (hdiff : rhs - lhs = (a1 ^ 2 - a0 * a2) + c2 * (a2 ^ 2 - a1 * a3) + extra +
      c3 * (a1 * a2 - a0 * a3)) : lhs < rhs := by
  have hmul3 : 0 ≤ c3 * (a1 * a2 - a0 * a3) := mul_nonneg hc3 (by linarith)
  rcases hs with h | h
  · have hmul2 : 0 ≤ c2 * (a2 ^ 2 - a1 * a3) := mul_nonneg hc2.le (by linarith)
    linarith
  · have hmul2 : 0 < c2 * (a2 ^ 2 - a1 * a3) := mul_pos hc2 (by linarith)
    linarith

/-- **Lieb's strict log-concavity theorem (1968):** both `Nat.stirlingFirst n` and
`Nat.stirlingSecond n` are strictly log-concave across all `1 ≤ k ≤ n` (elementary `ℕ`/`ℤ` proof,
zero `Real` and zero Rolle's theorem). -/
theorem stirling_strict_logConcave {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Nat.stirlingFirst n (k - 1) * Nat.stirlingFirst n (k + 1) < Nat.stirlingFirst n k ^ 2 ∧
    Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) < Nat.stirlingSecond n k ^ 2 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = 1 := by omega
      subst hk
      decide
    | succ m =>
      set N := m + 1
      have hpos1 : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ Nat.stirlingFirst N j := fun j hj1 hjN =>
        (stirling_pos_and_rowSum.left hj1 hjN).left
      have hpos2 : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ Nat.stirlingSecond N j := fun j hj1 hjN =>
        (stirling_pos_and_rowSum.left hj1 hjN).right
      have hlc1 : ∀ j, 1 ≤ j → j ≤ N →
          Nat.stirlingFirst N (j - 1) * Nat.stirlingFirst N (j + 1) <
            Nat.stirlingFirst N j ^ 2 := fun j hj1 hjN => (ih hj1 hjN).left
      have hlc2 : ∀ j, 1 ≤ j → j ≤ N →
          Nat.stirlingSecond N (j - 1) * Nat.stirlingSecond N (j + 1) <
            Nat.stirlingSecond N j ^ 2 := fun j hj1 hjN => (ih hj1 hjN).right
      have hcross1 : Nat.stirlingFirst N (k - 2) * Nat.stirlingFirst N (k + 1) ≤
          Nat.stirlingFirst N (k - 1) * Nat.stirlingFirst N k :=
        logConcave_cross_le (Nat.stirlingFirst_succ_zero m)
          (fun _ hj => Nat.stirlingFirst_eq_zero_of_lt hj) hpos1 hlc1 k hk1 hkn
      have hcross2 : Nat.stirlingSecond N (k - 2) * Nat.stirlingSecond N (k + 1) ≤
          Nat.stirlingSecond N (k - 1) * Nat.stirlingSecond N k :=
        logConcave_cross_le (Nat.stirlingSecond_succ_zero m)
          (fun _ hj => Nat.stirlingSecond_eq_zero_of_lt hj) hpos2 hlc2 k hk1 hkn
      obtain ⟨hprev_le1, hcur_le1, hstrict1⟩ := logConcave_bounds (a := Nat.stirlingFirst N)
        (Nat.stirlingFirst_succ_zero m) (fun _ hj => Nat.stirlingFirst_eq_zero_of_lt hj)
        hlc1 (by omega) hk1 hkn
      obtain ⟨hprev_le2, hcur_le2, hstrict2⟩ := logConcave_bounds (a := Nat.stirlingSecond N)
        (Nat.stirlingSecond_succ_zero m) (fun _ hj => Nat.stirlingSecond_eq_zero_of_lt hj)
        hlc2 (by omega) hk1 hkn
      have hrec1 : ∀ j : ℕ, 1 ≤ j →
          Nat.stirlingFirst (N + 1) j =
            Nat.stirlingFirst N (j - 1) + N * Nat.stirlingFirst N j := fun j hj => by
        rw [Nat.stirlingFirst_succ_left N j (by omega), add_comm]
      have hrec2 : ∀ j : ℕ, 1 ≤ j →
          Nat.stirlingSecond (N + 1) j =
            Nat.stirlingSecond N (j - 1) + j * Nat.stirlingSecond N j := fun j hj => by
        rw [Nat.stirlingSecond_succ_left N j (by omega), add_comm]
      have hrec1_prev : Nat.stirlingFirst (N + 1) (k - 1) =
          Nat.stirlingFirst N (k - 2) + N * Nat.stirlingFirst N (k - 1) := by
        by_cases hk : k = 1
        · subst hk; simp [N]
        · rw [hrec1 (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega]
      have hrec2_prev : Nat.stirlingSecond (N + 1) (k - 1) =
          Nat.stirlingSecond N (k - 2) + (k - 1) * Nat.stirlingSecond N (k - 1) := by
        by_cases hk : k = 1
        · subst hk; simp [N]
        · rw [hrec2 (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega]
      constructor
      · rw [hrec1_prev, hrec1 k hk1, hrec1 (k + 1) (by omega), Nat.succ_sub_one]
        zify at hprev_le1 hcur_le1 hcross1 hstrict1 ⊢
        exact logConcave_step_pos (c2 := (N : ℤ) ^ 2) (c3 := (N : ℤ)) (extra := 0)
          hprev_le1 hcur_le1 hcross1 hstrict1
          (by positivity) (by omega) le_rfl (by ring)
      · rw [hrec2_prev, hrec2 k hk1, hrec2 (k + 1) (by omega), Nat.succ_sub_one]
        zify [hk1] at hprev_le2 hcur_le2 hcross2 hstrict2 ⊢
        exact logConcave_step_pos (c2 := (k : ℤ) ^ 2) (c3 := (k : ℤ) + 1)
          (extra := (Nat.stirlingSecond N (k - 1) : ℤ) * (Nat.stirlingSecond N (k + 1) : ℤ))
          hprev_le2 hcur_le2 hcross2 hstrict2
          (by positivity) (by omega)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by ring)

/-! ### 2. Bell numbers (`Nat.bell`) and Touchard–Williams congruences (1933/1945) -/

private theorem stirlingSecond_succ_eq_sum_choose (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond j k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right, one_mul]
    simp_rw [Nat.choose_succ_succ, add_mul]
    rw [Finset.sum_add_distrib]
    have hfirst : ∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * Nat.stirlingSecond (j + 1) k +
        Nat.stirlingSecond 0 k = Nat.stirlingSecond (n + 1) (k + 1) := by
      rw [ih k]
      have ha := Finset.sum_range_succ' (fun j => n.choose j * Nat.stirlingSecond j k) (n + 1)
      have hb := Finset.sum_range_succ (fun j => n.choose j * Nat.stirlingSecond j k) (n + 1)
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero] at hb
      rw [Nat.choose_zero_right, one_mul] at ha
      rw [← hb, ha]
    conv_rhs => rw [add_assoc, hfirst]
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_succ_zero, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
    | succ k =>
      conv_lhs => rw [Nat.stirlingSecond_succ_succ]
      rw [ih (k + 1), ih k]
      sum_ring [Nat.stirlingSecond_succ_succ, mul_add]

/-- Connects Mathlib's `Nat.bell` to both `∑_{k ≤ n} Nat.stirlingSecond n k` and the exact
cardinality `Fintype.card (Finpartition (Finset.univ : Finset (Fin n)))`. -/
theorem bell_eq_sum_stirlingSecond_and_card_finpartition (n : ℕ) :
    Nat.bell n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k ∧
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = Nat.bell n := by
  have hsum : ∀ m : ℕ, Nat.bell m = ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond m k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [Nat.bell_succ]
        have hbell_range : ∑ i ≤ m, m.choose i * (m - i).bell =
            ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.bell j := by
          rw [← Nat.range_succ_eq_Iic]
          refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ heq
            rw [Finset.mem_range] at hi₁ hi₂; omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi
            rw [Finset.mem_range] at hi
            rw [Nat.choose_symm (by omega : i ≤ m)]
        rw [hbell_range]
        have hrew : ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.bell j =
            ∑ j ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (m + 1), m.choose j * Nat.stirlingSecond j k := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ih j (by omega), Finset.mul_sum]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
          rw [Nat.stirlingSecond_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega), mul_zero]
        rw [hrew, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => (stirlingSecond_succ_eq_sum_choose m k).symm
  refine ⟨hsum n, ?_⟩
  rw [hsum n, ← Finset.card_univ]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))),
      P.parts.card ∈ Finset.range (n + 1) := by
    intro P _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h1 : P.parts.card = ∑ _ ∈ P.parts, 1 := by simp
    have h2 : ∑ _ ∈ P.parts, 1 ≤ ∑ B ∈ P.parts, B.card :=
      Finset.sum_le_sum fun B hB => Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB)
    have h3 : ∑ B ∈ P.parts, B.card = n := by
      have hbi_card := Finset.card_biUnion (s := P.parts) (t := id)
        (fun B₁ hB₁ B₂ hB₂ hne => P.disjoint hB₁ hB₂ hne)
      rw [P.biUnion_parts, Finset.card_univ, Fintype.card_fin] at hbi_card
      exact hbi_card.symm
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k _ => card_finpartition_eq_stirlingSecond n k

private def bellEval (p : ℕ) (f : Polynomial (ZMod p)) : ZMod p :=
  ∑ d ∈ f.support, f.coeff d * (Nat.bell d : ZMod p)

private theorem bellEval_eq_sum_range (p : ℕ) (f : Polynomial (ZMod p)) (N : ℕ)
    (hN : ∀ d ∈ f.support, d < N) :
    bellEval p f = ∑ d ∈ Finset.range N, f.coeff d * (Nat.bell d : ZMod p) := by
  unfold bellEval
  refine Finset.sum_subset (fun d hd => Finset.mem_range.mpr (hN d hd)) fun d _ hd => ?_
  rw [Polynomial.notMem_support_iff.mp hd, zero_mul]

private theorem bellEval_zero (p : ℕ) : bellEval p 0 = 0 := by
  simp [bellEval]

private theorem bellEval_add (p : ℕ) (f g : Polynomial (ZMod p)) :
    bellEval p (f + g) = bellEval p f + bellEval p g := by
  set N := max f.natDegree g.natDegree + 2
  have hf : ∀ d ∈ f.support, d < N := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hg : ∀ d ∈ g.support, d < N := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hfg : ∀ d ∈ (f + g).support, d < N := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd
    have hdeg := Polynomial.natDegree_add_le f g
    omega
  sum_ring [bellEval_eq_sum_range p (f + g) N hfg, bellEval_eq_sum_range p f N hf,
    bellEval_eq_sum_range p g N hg, Polynomial.coeff_add]

private theorem bellEval_sub (p : ℕ) (f g : Polynomial (ZMod p)) :
    bellEval p (f - g) = bellEval p f - bellEval p g := by
  have h := bellEval_add p (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem bellEval_C_mul (p : ℕ) (c : ZMod p) (f : Polynomial (ZMod p)) :
    bellEval p (Polynomial.C c * f) = c * bellEval p f := by
  set N := f.natDegree + 2
  have hf : ∀ d ∈ f.support, d < N := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hcf : ∀ d ∈ (Polynomial.C c * f).support, d < N := fun d hd => by
    have h1 := Polynomial.mem_support_iff.mp hd
    rw [Polynomial.coeff_C_mul] at h1
    have h2 : f.coeff d ≠ 0 := right_ne_zero_of_mul h1
    exact hf d (Polynomial.mem_support_iff.mpr h2)
  sum_ring [bellEval_eq_sum_range p (Polynomial.C c * f) N hcf, bellEval_eq_sum_range p f N hf,
    Polynomial.coeff_C_mul]

private theorem bellEval_monomial (p : ℕ) (n : ℕ) (c : ZMod p) :
    bellEval p (Polynomial.monomial n c) = c * (Nat.bell n : ZMod p) := by
  rw [bellEval_eq_sum_range p _ (n + 1) (fun d hd => by
    have hmem : d ∈ ({n} : Finset ℕ) := Polynomial.support_monomial_subset n c hd
    rw [Finset.mem_singleton.mp hmem]; omega)]
  rw [Finset.sum_eq_single n]
  · simp
  · intro d _ hdn; simp [Polynomial.coeff_monomial, hdn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private theorem bellEval_X_pow (p n : ℕ) :
    bellEval p (Polynomial.X ^ n) = (Nat.bell n : ZMod p) := by
  have h : (Polynomial.X : Polynomial (ZMod p)) ^ n = Polynomial.monomial n 1 := by
    rw [Polynomial.X_pow_eq_monomial]
  rw [h, bellEval_monomial, one_mul]

private theorem bellEval_X_mul (p : ℕ) (g : Polynomial (ZMod p)) :
    bellEval p (Polynomial.X * g) = bellEval p (g.comp (Polynomial.X + 1)) := by
  refine Polynomial.induction_on' g ?_ ?_
  · intro f₁ f₂ ih₁ ih₂
    rw [mul_add, Polynomial.add_comp, bellEval_add, bellEval_add, ih₁, ih₂]
  · intro n c
    have h1 : Polynomial.X * Polynomial.monomial n c = Polynomial.monomial (n + 1) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    have h2 : (Polynomial.monomial n c).comp (Polynomial.X + 1) =
        Polynomial.C c * (Polynomial.X + 1) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    rw [h1, h2, bellEval_monomial, bellEval_C_mul, add_pow]
    have hsum_eval : bellEval p (∑ k ∈ Finset.range (n + 1),
          Polynomial.X ^ k * 1 ^ (n - k) * (n.choose k : Polynomial (ZMod p))) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod p) * (Nat.bell k : ZMod p) := by
      have hlin : ∀ (s : Finset ℕ) (F : ℕ → Polynomial (ZMod p)),
          bellEval p (∑ k ∈ s, F k) = ∑ k ∈ s, bellEval p (F k) := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp [bellEval_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, bellEval_add, ih, Finset.sum_insert ha]
      rw [hlin]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, bellEval_C_mul, bellEval_X_pow]
    rw [hsum_eval]
    congr 1
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    push_cast
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi
      rw [Nat.choose_symm (by omega : i ≤ n)]

private theorem bellEval_descPochhammer_mul (p : ℕ) (k : ℕ) (g : Polynomial (ZMod p)) :
    bellEval p (descPochhammer (ZMod p) k * g) =
      bellEval p (g.comp (Polynomial.X + Polynomial.C (k : ZMod p))) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_left, mul_assoc, bellEval_X_mul, Polynomial.mul_comp,
      Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      add_sub_cancel_right, Polynomial.comp_X, ih, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp, Nat.cast_succ, map_add, map_one, add_assoc]

private theorem eq_X_pow_sub_X_of_monic_deg_p_roots {p : ℕ} [hp : Fact p.Prime]
    (f : Polynomial (ZMod p)) (hf_monic : f.Monic) (hf_deg : f.natDegree = p)
    (hf_roots : ∀ a : ZMod p, f.eval a = 0) :
    f = Polynomial.X ^ p - Polynomial.X := by
  set h := f - (Polynomial.X ^ p - Polynomial.X)
  by_contra hne
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : h.natDegree < p := by
    have hlead1 : f.coeff p = 1 := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hf_deg] at hf_monic
      exact hf_monic
    have hcoeffX : (Polynomial.X : Polynomial (ZMod p)).coeff p = 0 := by
      rw [Polynomial.coeff_X]
      have hne1 : (1 : ℕ) ≠ p := hp.out.ne_one.symm
      simp [hne1.symm]
    have hlead2 : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).coeff p = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, hcoeffX, sub_zero]
    have hdeg1 : f.natDegree ≤ p := hf_deg.le
    have hdeg2 : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).natDegree ≤ p := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      have := hp.out.one_lt; simp; omega
    have hle : h.natDegree ≤ p := (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hlc : h.coeff p = 0 := by
      rw [show h.coeff p = f.coeff p -
          ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).coeff p from
        Polynomial.coeff_sub _ _ p, hlead1, hlead2, sub_self]
    have hnz := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
    rw [Polynomial.leadingCoeff, heq] at hnz
    exact hnz hlc
  have hroots : ∀ a : ZMod p, Polynomial.IsRoot h a := by
    intro a
    rw [Polynomial.IsRoot.def]
    simp only [h, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ZMod.pow_card,
      sub_self, hf_roots a]
  have hcard : Fintype.card (ZMod p) ≤ h.roots.card := by
    rw [← Finset.card_univ]
    have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ h.roots := fun a _ =>
      (Polynomial.mem_roots hh_ne).mpr (hroots a)
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset (ZMod p)).nodup).mpr
      hsub)
  have hle_deg := Polynomial.card_roots' h
  rw [ZMod.card p] at hcard
  omega

private theorem descPochhammer_zmod_prime {p : ℕ} [hp : Fact p.Prime] :
    descPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  refine eq_X_pow_sub_X_of_monic_deg_p_roots _ (monic_descPochhammer (ZMod p) p)
    (descPochhammer_natDegree (ZMod p) p) fun a => ?_
  have ha_eq : a = ((a.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val a).symm
  rw [ha_eq, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_zero_iff_lt.mpr a.val_lt, Nat.cast_zero]

private theorem ascPochhammer_zmod_prime {p : ℕ} [hp : Fact p.Prime] :
    ascPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  refine eq_X_pow_sub_X_of_monic_deg_p_roots _ (monic_ascPochhammer (ZMod p) p)
    (ascPochhammer_natDegree (ZMod p) p) fun a => ?_
  have hneg : (-a).val < p := (-a).val_lt
  have heq : a = -(((-a).val : ℕ) : ZMod p) := by rw [ZMod.natCast_zmod_val, neg_neg]
  rw [heq]
  exact ascPochhammer_eval_neg_natCast_of_lt hneg

private theorem bellEval_artinSchreier_mul {p : ℕ} [Fact p.Prime] (g : Polynomial (ZMod p)) :
    bellEval p ((Polynomial.X ^ p - Polynomial.X - 1) * g) = 0 := by
  have h := bellEval_descPochhammer_mul p p g
  rw [descPochhammer_zmod_prime, ZMod.natCast_self, map_zero, add_zero, Polynomial.comp_X] at h
  rw [sub_mul, one_mul, bellEval_sub, h, sub_self]

private theorem artinSchreier_dvd_X_pow_prime_pow {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
      (Polynomial.X ^ (p ^ m) - (Polynomial.X + Polynomial.C (m : ZMod p))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hpow : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ m) =
        (Polynomial.X + Polynomial.C (m : ZMod p)) +
          (Polynomial.X ^ p - Polynomial.X - 1) * q := eq_add_of_sub_eq' hq
    have hpow' : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (m + 1)) =
        (Polynomial.X ^ (p ^ m)) ^ p := by rw [pow_succ, pow_mul]
    rw [hpow', hpow, add_pow_char, add_pow_char, ← map_pow, ZMod.pow_card, mul_pow]
    have hpow_split : ∀ (f : Polynomial (ZMod p)) (r : ℕ), 1 ≤ r → f ^ r = f * f ^ (r - 1) := by
      intro f r hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Nat.succ_sub_one, pow_succ']
    refine ⟨1 + (Polynomial.X ^ p - Polynomial.X - 1) ^ (p - 1) * q ^ p, ?_⟩
    rw [hpow_split (Polynomial.X ^ p - Polynomial.X - 1) p hp.out.one_le, Nat.cast_succ,
      map_add, map_one]
    ring

/-- **Generalized all-prime-power Touchard congruence:**
`Nat.bell (n + p ^ m) ≡ m * Nat.bell n + Nat.bell (n + 1) (mod p)` for every prime `p` and all
`n, m : ℕ` (including `m = 0`). -/
theorem touchard_prime_pow_congruence {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    (Nat.bell (n + p ^ m) : ZMod p) =
      (m : ZMod p) * (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := artinSchreier_dvd_X_pow_prime_pow (p := p) m
  have hmul : Polynomial.X ^ (n + p ^ m) -
      (Polynomial.X ^ (n + 1) + Polynomial.C (m : ZMod p) * Polynomial.X ^ n) =
      (Polynomial.X ^ p - Polynomial.X - 1) * (q * Polynomial.X ^ n) := by
    calc Polynomial.X ^ (n + p ^ m) -
          (Polynomial.X ^ (n + 1) + Polynomial.C (m : ZMod p) * Polynomial.X ^ n)
        = (Polynomial.X ^ (p ^ m) - (Polynomial.X + Polynomial.C (m : ZMod p))) *
            Polynomial.X ^ n := by rw [pow_add, pow_succ]; ring
      _ = (Polynomial.X ^ p - Polynomial.X - 1) * (q * Polynomial.X ^ n) := by
            rw [hq]; ring
  have hev := congrArg (bellEval p) hmul
  rw [bellEval_artinSchreier_mul, bellEval_sub, bellEval_add, bellEval_X_pow, bellEval_X_pow,
    bellEval_C_mul, bellEval_X_pow] at hev
  rw [sub_eq_zero] at hev
  rw [hev, add_comm]

/-- **J. Touchard's congruence (1933):**
`Nat.bell (n + p) ≡ Nat.bell n + Nat.bell (n + 1) (mod p)` for every prime `p`. -/
theorem touchard_congruence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.bell (n + p) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p) := by
  simpa using touchard_prime_pow_congruence hp n 1

/-- **Touchard–Williams modular periodicity (1933/1945):** `(Nat.bell n : ZMod p)` is periodic of
period `(p ^ p - 1) / (p - 1)` for every prime `p`. -/
theorem touchard_period_congruence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.bell (n + (p ^ p - 1) / (p - 1)) : ZMod p) = (Nat.bell n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set E := ∑ r ∈ Finset.range p, p ^ r
  have hE_eq : E = (p ^ p - 1) / (p - 1) := by
    have hmul : (p - 1) * E + 1 = p ^ p := by
      have hp1 : 1 ≤ p := hp.one_le
      have htele : ∀ k : ℕ, (p - 1) * (∑ r ∈ Finset.range k, p ^ r) + 1 = p ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k), ← add_assoc,
            ih, pow_succ]
          zify [hp1]; ring
      exact htele p
    have hsub : (p - 1) * E = p ^ p - 1 := by omega
    rw [← hsub, Nat.mul_div_cancel_left E (by have := hp.two_le; omega)]
  rw [← hE_eq]
  have hprod_dvd : ∀ k : ℕ,
      (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
        (∏ r ∈ Finset.range k, Polynomial.X ^ (p ^ r) -
          ∏ r ∈ Finset.range k, (Polynomial.X + Polynomial.C (r : ZMod p))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      set A := ∏ r ∈ Finset.range k, (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ r)
      set B := ∏ r ∈ Finset.range k, (Polynomial.X + Polynomial.C (r : ZMod p))
      have hstep := artinSchreier_dvd_X_pow_prime_pow (p := p) k
      have hdecomp : A * Polynomial.X ^ (p ^ k) - B * (Polynomial.X + Polynomial.C (k : ZMod p)) =
          (A - B) * Polynomial.X ^ (p ^ k) +
            B * (Polynomial.X ^ (p ^ k) - (Polynomial.X + Polynomial.C (k : ZMod p))) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hstep _)
  have hasc_prod : ∀ k : ℕ,
      ∏ r ∈ Finset.range k, (Polynomial.X + Polynomial.C (r : ZMod p)) =
        ascPochhammer (ZMod p) k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right, Polynomial.C_eq_natCast]
  have hE_pow : (Polynomial.X : Polynomial (ZMod p)) ^ E =
      ∏ r ∈ Finset.range p, Polynomial.X ^ (p ^ r) := by
    dsimp only [E]
    rw [Finset.prod_pow_eq_pow_sum]
  have hdvd1 : (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
      (Polynomial.X ^ E - 1) := by
    have h1 := hprod_dvd p
    rw [← hE_pow, hasc_prod p, ascPochhammer_zmod_prime] at h1
    have h2 : (Polynomial.X ^ E - 1 : Polynomial (ZMod p)) =
        (Polynomial.X ^ E - (Polynomial.X ^ p - Polynomial.X)) +
          (Polynomial.X ^ p - Polynomial.X - 1) := by ring
    rw [h2]
    exact dvd_add h1 (dvd_refl _)
  obtain ⟨q, hq⟩ := hdvd1
  have hmul : Polynomial.X ^ (n + E) - Polynomial.X ^ n =
      (Polynomial.X ^ p - Polynomial.X - 1) * (q * Polynomial.X ^ n) := by
    calc (Polynomial.X : Polynomial (ZMod p)) ^ (n + E) - Polynomial.X ^ n
        = (Polynomial.X ^ E - 1) * Polynomial.X ^ n := by rw [pow_add]; ring
      _ = (Polynomial.X ^ p - Polynomial.X - 1) * (q * Polynomial.X ^ n) := by rw [hq]; ring
  have hev := congrArg (bellEval p) hmul
  rw [bellEval_artinSchreier_mul, bellEval_sub, bellEval_X_pow, bellEval_X_pow, sub_eq_zero] at hev
  exact hev

/-! ### 3. Zero-`Real` Bernoulli numbers, Faulhaber, von Staudt–Clausen, Voronoi–Adams, & Kummer -/

/-- Computable zero-`Real` / zero-`p`-adic Jakob Bernoulli numbers `B_n : ℚ` via the
Pascal–Bernoulli recurrence (`B_0 = 1`, `B_1 = -1 / 2`, `B_2 = 1 / 6`, …). -/
@[expose] def bernoulliQ (n : ℕ) : ℚ :=
  ((List.range n).foldl (fun (bs : List ℚ) _ =>
    let m := bs.length
    let next : ℚ :=
      -(((List.range m).map fun j => ((m + 1).choose j : ℚ) * bs.getD j 0).sum) /
        ((m + 1 : ℕ) : ℚ)
    bs ++ [next]) [1]).getD n 0

private def bernoulliStep (bs : List ℚ) : List ℚ :=
  let m := bs.length
  let next : ℚ :=
    -(((List.range m).map fun j => ((m + 1).choose j : ℚ) * bs.getD j 0).sum) /
      ((m + 1 : ℕ) : ℚ)
  bs ++ [next]

private def bernoulliPref (n : ℕ) : List ℚ :=
  (List.range n).foldl (fun bs _ => bernoulliStep bs) [1]

private theorem bernoulliQ_eq_getD_pref (n : ℕ) :
    bernoulliQ n = (bernoulliPref n).getD n 0 := rfl

private theorem bernoulliPref_succ (n : ℕ) :
    bernoulliPref (n + 1) = bernoulliStep (bernoulliPref n) := by
  simp [bernoulliPref, List.range_succ, List.foldl_append]

private theorem bernoulliPref_length (n : ℕ) : (bernoulliPref n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bernoulliPref_succ]
    simp [bernoulliStep, ih]

private theorem bernoulliPref_getD_eq {j n : ℕ} (hjn : j ≤ n) :
    (bernoulliPref n).getD j 0 = bernoulliQ j := by
  induction n with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · rfl
    · have hle : j ≤ n := Nat.lt_succ_iff.mp hlt
      rw [bernoulliPref_succ]
      unfold bernoulliStep
      have hlen : j < (bernoulliPref n).length := by rw [bernoulliPref_length]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hle

/-- Defining Pascal–Bernoulli recurrence `∑_{j=0}^n C(n + 1, j) B_j = 0` (`∀ n ≥ 1`) together
with initial values `B_0 = 1` and `B_1 = -1 / 2`. -/
theorem bernoulliQ_zero_one_and_recurrence :
    bernoulliQ 0 = 1 ∧
    bernoulliQ 1 = -1 / 2 ∧
    ∀ {n : ℕ}, 1 ≤ n →
      ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℚ) * bernoulliQ j = 0 := by
  have hb0 : bernoulliQ 0 = 1 := rfl
  have hb1 : bernoulliQ 1 = -1 / 2 := by
    unfold bernoulliQ
    norm_num [List.range_succ]
  refine ⟨hb0, hb1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right]
  have hbm : bernoulliQ (m + 1) =
      -(∑ j ∈ Finset.range (m + 1), ((m + 2).choose j : ℚ) * bernoulliQ j) /
        ((m + 2 : ℕ) : ℚ) := by
    rw [bernoulliQ_eq_getD_pref, bernoulliPref_succ]
    unfold bernoulliStep
    have hlen : (bernoulliPref m).length = m + 1 := bernoulliPref_length m
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : (bernoulliPref m).length ≤ m + 1),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [List.sum_map_range_eq_sum_range]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← List.getD_eq_getElem?_getD,
      bernoulliPref_getD_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hbm]
  have hne : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

/-- Bernoulli polynomial `B_n(X) = ∑_{j=0}^n C(n, j) B_j X^{n - j} ∈ ℚ[X]`. -/
@[expose] noncomputable def bernoulliPolyQ (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℚ) * bernoulliQ j) * Polynomial.X ^ (n - j)

private theorem poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem choose_succ_mul_sub_rat (n j : ℕ) :
    ((n + 1).choose j : ℚ) * ((n + 1 - j : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.choose j : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq n j).symm
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (n.choose j : ℚ)] at h
  exact h

/-- Evaluation at `0` and `1`, Appell derivative `B_{n+1}' = (n + 1) B_n`, forward difference
`B_{n+1}(X + 1) - B_{n+1}(X) = (n + 1) X ^ n`, and reflection `B_n(1 - X) = (-1)^n B_n(X)`. -/
theorem bernoulliPolyQ_appell_diff_and_refl (n : ℕ) :
    (bernoulliPolyQ n).eval 0 = bernoulliQ n ∧
    (bernoulliPolyQ n).eval 1 = (if n = 1 then 1 / 2 else bernoulliQ n) ∧
    Polynomial.derivative (bernoulliPolyQ (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * bernoulliPolyQ n ∧
    (bernoulliPolyQ (n + 1)).comp (Polynomial.X + 1) - bernoulliPolyQ (n + 1) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.X ^ n ∧
    (bernoulliPolyQ n).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℚ) ^ n) * bernoulliPolyQ n := by
  have hev0 : ∀ m : ℕ, (bernoulliPolyQ m).eval 0 = bernoulliQ m := fun m => by
    unfold bernoulliPolyQ
    rw [poly_eval_sum, Finset.sum_eq_single m]
    · simp
    · intro j hj hjm
      have hpos : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hpos]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  have hev1 : ∀ m : ℕ, (bernoulliPolyQ m).eval 1 =
      (if m = 1 then 1 / 2 else bernoulliQ m) := fun m => by
    unfold bernoulliPolyQ
    rw [poly_eval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    match m with
    | 0 =>
      rw [Finset.sum_range_one]
      simp [bernoulliQ_zero_one_and_recurrence.left]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [bernoulliQ_zero_one_and_recurrence.left, bernoulliQ_zero_one_and_recurrence.right.left]
      norm_num
    | k + 2 =>
      have hne1 : k + 2 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte]
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        bernoulliQ_zero_one_and_recurrence.right.right (by omega : 1 ≤ k + 1), zero_add]
  have hderiv : ∀ m : ℕ, Polynomial.derivative (bernoulliPolyQ (m + 1)) =
      Polynomial.C ((m + 1 : ℕ) : ℚ) * bernoulliPolyQ m := fun m => by
    unfold bernoulliPolyQ
    rw [map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      show m + 1 - j - 1 = m - j by omega, ← mul_assoc, ← Polynomial.C_mul,
      ← mul_assoc (Polynomial.C ((m + 1 : ℕ) : ℚ)), ← Polynomial.C_mul]
    congr 2
    linear_combination bernoulliQ j * choose_succ_mul_sub_rat m j
  have hdiff : ∀ m : ℕ, (bernoulliPolyQ (m + 1)).comp (Polynomial.X + 1) -
      bernoulliPolyQ (m + 1) = Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X ^ m := by
    intro m
    induction m with
    | zero =>
      unfold bernoulliPolyQ
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [bernoulliQ_zero_one_and_recurrence.left, bernoulliQ_zero_one_and_recurrence.right.left]
    | succ m ih =>
      set D := (bernoulliPolyQ (m + 2)).comp (Polynomial.X + 1) - bernoulliPolyQ (m + 2) -
        Polynomial.C ((m + 2 : ℕ) : ℚ) * Polynomial.X ^ (m + 1)
      have hdD : Polynomial.derivative D = 0 := by
        dsimp only [D]
        rw [map_sub, map_sub, Polynomial.derivative_comp, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_one, add_zero, one_mul,
          hderiv (m + 1), Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
        have h1 : Polynomial.C ((m + 2 : ℕ) : ℚ) *
              (bernoulliPolyQ (m + 1)).comp (Polynomial.X + 1) -
            Polynomial.C ((m + 2 : ℕ) : ℚ) * bernoulliPolyQ (m + 1) =
            Polynomial.C ((m + 2 : ℕ) : ℚ) *
              ((bernoulliPolyQ (m + 1)).comp (Polynomial.X + 1) - bernoulliPolyQ (m + 1)) := by
          ring
        rw [h1, ih]
        ring
      have hD_const := Polynomial.eq_C_of_derivative_eq_zero hdD
      have hD0 : D.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        dsimp only [D]
        rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add,
          hev1 (m + 2), hev0 (m + 2)]
        simp
      rw [hD0, map_zero] at hD_const
      exact sub_eq_zero.mp hD_const
  have hrefl : ∀ m : ℕ, (bernoulliPolyQ m).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℚ) ^ m) * bernoulliPolyQ m := by
    intro m
    induction m with
    | zero =>
      unfold bernoulliPolyQ
      simp [bernoulliQ_zero_one_and_recurrence.left]
    | succ m ih =>
      set G := (bernoulliPolyQ (m + 1)).comp (1 - Polynomial.X) -
        Polynomial.C ((-1 : ℚ) ^ (m + 1)) * bernoulliPolyQ (m + 1)
      have hdG : Polynomial.derivative G = 0 := by
        dsimp only [G]
        rw [map_sub, Polynomial.derivative_comp_one_sub_X, hderiv m, Polynomial.mul_comp,
          Polynomial.C_comp, ih, Polynomial.derivative_C_mul, hderiv m, pow_succ]
        rw [map_mul, map_neg, map_one]
        ring
      have hGc := Polynomial.eq_C_of_derivative_eq_zero hdG
      set c := G.coeff 0
      set H := (bernoulliPolyQ (m + 2)).comp (1 - Polynomial.X) -
        Polynomial.C ((-1 : ℚ) ^ (m + 2)) * bernoulliPolyQ (m + 2) +
        Polynomial.C (((m + 2 : ℕ) : ℚ) * c) * Polynomial.X
      have hdH : Polynomial.derivative H = 0 := by
        dsimp only [H]
        rw [map_add, map_sub, Polynomial.derivative_comp_one_sub_X, hderiv (m + 1),
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.derivative_C_mul, hderiv (m + 1),
          Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
        have hG_eq : (bernoulliPolyQ (m + 1)).comp (1 - Polynomial.X) =
            Polynomial.C ((-1 : ℚ) ^ (m + 1)) * bernoulliPolyQ (m + 1) + Polynomial.C c :=
          eq_add_of_sub_eq' hGc
        have hneg_pow : (-1 : ℚ) ^ (m + 2) = -((-1 : ℚ) ^ (m + 1)) := by
          rw [pow_succ]; ring
        rw [hG_eq, hneg_pow, map_neg, Polynomial.C_mul]
        ring
      have hHc := Polynomial.eq_C_of_derivative_eq_zero hdH
      have hH01 : H.eval 1 = H.eval 0 := by
        rw [hHc, Polynomial.eval_C, Polynomial.eval_C]
      have hH0 : H.eval 0 = bernoulliQ (m + 2) - (-1 : ℚ) ^ (m + 2) * bernoulliQ (m + 2) := by
        dsimp only [H]
        rw [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, sub_zero, hev1 (m + 2), Polynomial.eval_mul,
          Polynomial.eval_C, hev0 (m + 2), Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_zero, add_zero]
        simp
      have hH1 : H.eval 1 = bernoulliQ (m + 2) - (-1 : ℚ) ^ (m + 2) * bernoulliQ (m + 2) +
          ((m + 2 : ℕ) : ℚ) * c := by
        dsimp only [H]
        rw [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, sub_self, hev0 (m + 2), Polynomial.eval_mul,
          Polynomial.eval_C, hev1 (m + 2), Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_one]
        simp
      rw [hH1, hH0] at hH01
      have hc0 : c = 0 := by
        have hmul0 : ((m + 2 : ℕ) : ℚ) * c = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
      rw [hc0, map_zero] at hGc
      exact sub_eq_zero.mp hGc
  exact ⟨hev0 n, hev1 n, hderiv n, hdiff n, hrefl n⟩

/-- Odd vanishing of Bernoulli numbers: `bernoulliQ (2 * k + 1) = 0` for all `k ≥ 1`. -/
theorem bernoulliQ_odd_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    bernoulliQ (2 * k + 1) = 0 := by
  have h := bernoulliPolyQ_appell_diff_and_refl (2 * k + 1)
  have hev := congrArg (Polynomial.eval (0 : ℚ)) h.right.right.right.right
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, h.right.left, Polynomial.eval_mul, Polynomial.eval_C, h.left,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hev
  have hne : 2 * k + 1 ≠ 1 := by omega
  simp only [hne, ↓reduceIte] at hev
  linarith

/-- **J. Faulhaber's power-sum formula (1631):** for all `m, N : ℕ` (with `0 ^ 0 = 1`),
`(m + 1) * ∑_{k < N} k ^ m = ∑_{j ≤ m} C(m + 1, j) * B_j * N ^ (m + 1 - j)`. -/
theorem faulhaber_sum_pow (m N : ℕ) :
    ((m + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.range N, (k : ℚ) ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose j : ℚ) * bernoulliQ j * (N : ℚ) ^ (m + 1 - j) := by
  have htele : ((m + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.range N, (k : ℚ) ^ m) =
      (bernoulliPolyQ (m + 1)).eval (N : ℚ) - (bernoulliPolyQ (m + 1)).eval 0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hd := congrArg (Polynomial.eval (N : ℚ))
        (bernoulliPolyQ_appell_diff_and_refl m).right.right.right.left
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at hd
      rw [Nat.cast_succ]
      push_cast at hd ⊢
      linarith
  rw [htele, (bernoulliPolyQ_appell_diff_and_refl (m + 1)).left]
  unfold bernoulliPolyQ
  rw [poly_eval_sum, Finset.sum_range_succ]
  simp

private theorem poly_eq_of_eval_nat_eq {P Q : Polynomial ℚ}
    (h : ∀ N : ℕ, P.eval (N : ℚ) = Q.eval (N : ℚ)) : P = Q := by
  by_contra hne
  set D := P - Q
  have hD : D ≠ 0 := sub_ne_zero.mpr hne
  set M := D.natDegree + 1
  have hroots : ∀ N ∈ Finset.range M, ((N : ℕ) : ℚ) ∈ D.roots := fun N _ =>
    (Polynomial.mem_roots hD).mpr (by simp [D, Polynomial.IsRoot.def, h N])
  have hinj : Function.Injective (Nat.cast : ℕ → ℚ) := Nat.cast_injective
  have hsub : ((Finset.range M).image (Nat.cast : ℕ → ℚ)).val ⊆ D.roots := by
    intro x hx
    have hx' : x ∈ (Finset.range M).image (Nat.cast : ℕ → ℚ) := hx
    obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hx'
    exact hroots N hN
  have hle : M ≤ D.roots.card := by
    have hc : ((Finset.range M).image (Nat.cast : ℕ → ℚ)).card = M := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [← hc]
    exact Multiset.card_le_card
      ((Multiset.le_iff_subset ((Finset.range M).image (Nat.cast : ℕ → ℚ)).nodup).mpr hsub)
  have hdeg := Polynomial.card_roots' D
  omega

private theorem descPochhammer_coeff_one (k : ℕ) :
    (descPochhammer ℚ (k + 1)).coeff 1 = (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X]
    have hc0 : (descPochhammer ℚ (k + 1)).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero,
        descPochhammer_ne_zero_eval_zero (R := ℚ) (Nat.succ_ne_zero k)]
    rw [hc0, zero_sub, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, ih,
      pow_succ, Nat.factorial_succ]
    push_cast
    ring

/-- Explicit Stirling-of-the-second-kind formula for `bernoulliQ n` (`∀ n : ℕ`). -/
theorem bernoulliQ_eq_sum_stirlingSecond (n : ℕ) :
    bernoulliQ n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) /
          ((k + 1 : ℕ) : ℚ) := by
  set P : Polynomial ℚ := bernoulliPolyQ (n + 1) - Polynomial.C (bernoulliQ (n + 1))
  set Q : Polynomial ℚ := Polynomial.C ((n + 1 : ℕ) : ℚ) *
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.stirlingSecond n k : ℚ) / ((k + 1 : ℕ) : ℚ)) *
        descPochhammer ℚ (k + 1)
  have hPQ : P = Q := by
    refine poly_eq_of_eval_nat_eq fun N => ?_
    have hP : P.eval (N : ℚ) = ((n + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range N, (m : ℚ) ^ n := by
      dsimp only [P]
      rw [Polynomial.eval_sub, Polynomial.eval_C, faulhaber_sum_pow]
      unfold bernoulliPolyQ
      rw [poly_eval_sum, Finset.sum_range_succ]
      simp
    have hdesc_tele : ∀ (k M : ℕ), (descPochhammer ℚ (k + 1)).eval (M : ℚ) =
        ((k + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range M, (descPochhammer ℚ k).eval (m : ℚ) := by
      intro k M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ← ih, Nat.cast_succ]
        have hstep : (descPochhammer ℚ (k + 1)).eval ((M : ℚ) + 1) -
            (descPochhammer ℚ (k + 1)).eval (M : ℚ) =
            ((k + 1 : ℕ) : ℚ) * (descPochhammer ℚ k).eval (M : ℚ) := by
          have hL := congrArg (Polynomial.eval ((M : ℚ) + 1)) (descPochhammer_succ_left ℚ k)
          rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_right] at hL
          have hR := descPochhammer_succ_eval k (M : ℚ)
          rw [hL, hR]
          push_cast
          ring
        linarith
    have hQ : Q.eval (N : ℚ) = ((n + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range N, (m : ℚ) ^ n := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
      congr 1
      have hterm (k : ℕ) :
          (Polynomial.C ((Nat.stirlingSecond n k : ℚ) / ((k + 1 : ℕ) : ℚ)) *
            descPochhammer ℚ (k + 1)).eval (N : ℚ) =
          ∑ m ∈ Finset.range N,
            (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ k).eval (m : ℚ) := by
        rw [Polynomial.eval_mul, Polynomial.eval_C, hdesc_tele k N, ← mul_assoc,
          div_mul_cancel₀ _ (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0), Finset.mul_sum]
      have hexp (m : ℕ) : (m : ℚ) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ k).eval (m : ℚ) := by
        simpa [poly_eval_sum] using
          congrArg (Polynomial.eval (m : ℚ)) (stirling_pochhammer_expansions ℚ n).right.right
      sum_ring [hterm, hexp]
    rw [hP, hQ]
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 1) hPQ
  have hP1 : P.coeff 1 = ((n + 1 : ℕ) : ℚ) * bernoulliQ n := by
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (fun h => by omega), sub_zero]
    unfold bernoulliPolyQ
    have hsum : (∑ j ∈ Finset.range (n + 2),
        Polynomial.C (((n + 1).choose j : ℚ) * bernoulliQ j) *
          Polynomial.X ^ (n + 1 - j)).coeff 1 =
        ∑ j ∈ Finset.range (n + 2),
          (Polynomial.C (((n + 1).choose j : ℚ) * bernoulliQ j) *
            Polynomial.X ^ (n + 1 - j)).coeff 1 := by simp
    rw [hsum, Finset.sum_eq_single n]
    · rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    · intro j hj hjn
      have hne : n + 1 - j ≠ 1 := by have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hQ1 : Q.coeff 1 = ((n + 1 : ℕ) : ℚ) *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) /
          ((k + 1 : ℕ) : ℚ) := by
    dsimp only [Q]
    rw [Polynomial.coeff_C_mul]
    congr 1
    have hsum : (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((Nat.stirlingSecond n k : ℚ) / ((k + 1 : ℕ) : ℚ)) *
          descPochhammer ℚ (k + 1)).coeff 1 =
        ∑ k ∈ Finset.range (n + 1),
          (Polynomial.C ((Nat.stirlingSecond n k : ℚ) / ((k + 1 : ℕ) : ℚ)) *
            descPochhammer ℚ (k + 1)).coeff 1 := by simp
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, descPochhammer_coeff_one]
    ring
  rw [hP1, hQ1] at hcoeff
  exact mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0) hcoeff

/-- The von Staudt–Clausen prime set `{p ∈ [2, m + 1] | p prime ∧ (p - 1) ∣ m}`. -/
@[expose] def vonStaudtPrimes (m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (m + 1)).filter fun p => p.Prime ∧ (p - 1) ∣ m

private theorem composite_dvd_factorial_pred {m : ℕ} (hm2 : 2 ≤ m) (hcomp : ¬ m.Prime)
    (hm4 : m ≠ 4) : m ∣ (m - 1).factorial := by
  have hm_ne1 : m ≠ 1 := by omega
  set a := m.minFac
  have ha_prime : a.Prime := Nat.minFac_prime hm_ne1
  have ha_dvd : a ∣ m := Nat.minFac_dvd m
  set b := m / a
  have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
  have ha_ge2 : 2 ≤ a := ha_prime.two_le
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b = 1 := by
      have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_prime.pos
      omega
    rw [hb1, mul_one] at hab
    exact hcomp (hab ▸ ha_prime)
  have ha_le_b : a ≤ b := by
    have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
    rw [sq] at hsq
    nlinarith
  have hdvd_pair : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ m - 1 → x * y ∣ (m - 1).factorial := by
    intro x y hx hxy hy
    have hfact : ∀ N : ℕ, y ≤ N → x * y ∣ N.factorial := by
      intro N
      induction N with
      | zero => omega
      | succ N ih =>
        intro hyN
        rcases eq_or_lt_of_le hyN with rfl | hlt
        · rw [Nat.factorial_succ, mul_comm]
          exact mul_dvd_mul_left (N + 1) (Nat.dvd_factorial hx (by omega))
        · rw [Nat.factorial_succ]
          exact dvd_mul_of_dvd_right (ih (Nat.lt_succ_iff.mp hlt)) _
    exact hfact (m - 1) hy
  rcases eq_or_lt_of_le ha_le_b with heq | hlt
  · have ha3 : 3 ≤ a := by
      by_contra hlt3
      have ha2 : a = 2 := by omega
      have hb2 : b = 2 := by omega
      rw [ha2, hb2] at hab
      omega
    have hm_eq : m = a * a := by rw [← hab, ← heq]
    have h2a_le : 2 * a ≤ m - 1 := by
      have : 2 * a + 1 ≤ a * a := by nlinarith
      omega
    have hdiv := hdvd_pair a (2 * a) (by omega) (by omega) h2a_le
    have hdiv2 : a * a ∣ a * (2 * a) := ⟨2, by ring⟩
    rw [hm_eq]
    exact dvd_trans hdiv2 (hm_eq ▸ hdiv)
  · have hb_lt : b < m := by nlinarith
    have hb_le : b ≤ m - 1 := by omega
    have hdiv := hdvd_pair a b (by omega) hlt hb_le
    exact hab ▸ hdiv

private theorem choose_prime_sub_one_zmod {p : ℕ} [hp : Fact p.Prime] (j : ℕ) (hj : j ≤ p - 1) :
    ((p - 1).choose j : ZMod p) = (-1 : ZMod p) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : j ≤ p - 1 := by omega
    have hch : (j + 1) * (p - 1).choose (j + 1) = (p - 1 - j) * (p - 1).choose j := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hle
      have h2 := Nat.choose_mul_factorial_mul_factorial hj
      have hsub : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
      have h3 : (p - 1 - j).factorial = (p - 1 - j) * (p - 1 - (j + 1)).factorial := by
        rw [hsub, Nat.factorial_succ]
      have h4 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
      have hmul : (j + 1) * (p - 1).choose (j + 1) * (j.factorial * (p - 1 - (j + 1)).factorial) =
          (p - 1 - j) * (p - 1).choose j * (j.factorial * (p - 1 - (j + 1)).factorial) := by
        calc (j + 1) * (p - 1).choose (j + 1) * (j.factorial * (p - 1 - (j + 1)).factorial)
            = (p - 1).choose (j + 1) * ((j + 1) * j.factorial) * (p - 1 - (j + 1)).factorial := by
              ring
          _ = (p - 1).choose (j + 1) * (j + 1).factorial * (p - 1 - (j + 1)).factorial := by
              rw [← h4]
          _ = (p - 1).factorial := h2
          _ = (p - 1).choose j * j.factorial * (p - 1 - j).factorial := h1.symm
          _ = (p - 1).choose j * j.factorial * ((p - 1 - j) * (p - 1 - (j + 1)).factorial) := by
              rw [h3]
          _ = (p - 1 - j) * (p - 1).choose j * (j.factorial * (p - 1 - (j + 1)).factorial) := by
              ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos _))
        hmul
    have hZ := congrArg (Nat.cast (R := ZMod p)) hch
    push_cast at hZ
    rw [ih hle] at hZ
    have hsubZ : ((p - 1 - j : ℕ) : ZMod p) = -((j : ZMod p) + 1) := by
      have hadd : (p - 1 - j) + (j + 1) = p := by omega
      have hcast := congrArg (Nat.cast (R := ZMod p)) hadd
      push_cast at hcast
      rw [ZMod.natCast_self] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    rw [hsubZ] at hZ
    have hne : ((j : ZMod p) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      intro h0
      have hdvd : p ∣ j + 1 := (ZMod.natCast_eq_zero_iff (j + 1) p).mp h0
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    have hZ' : ((j : ZMod p) + 1) * (((p - 1).choose (j + 1) : ℕ) : ZMod p) =
        ((j : ZMod p) + 1) * ((-1 : ZMod p) ^ (j + 1)) := by
      rw [hZ, pow_succ]; ring
    exact mul_left_cancel₀ hne hZ'

private theorem rat_num_mul_eq_mul_den {q : ℚ} {n : ℤ} {d : ℕ} (hd : 0 < d)
    (heq : q = (n : ℚ) / (d : ℚ)) : q.num.natAbs * d = n.natAbs * q.den := by
  have hdne : (d : ℚ) ≠ 0 := by positivity
  have hqdne : (q.den : ℚ) ≠ 0 := by positivity
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := by rw [Rat.num_div_den, heq]
  have hcross : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
    field_simp [hdne, hqdne] at h1; linarith
  have hcrossZ : q.num * (d : ℤ) = n * (q.den : ℤ) := by exact_mod_cast hcross
  have h := congrArg Int.natAbs hcrossZ
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h

private theorem rat_den_eq_of_eq_div_coprime {q : ℚ} {n : ℤ} {d : ℕ} (hd : 0 < d)
    (heq : q = (n : ℚ) / (d : ℚ)) (hcop : Nat.Coprime n.natAbs d) : q.den = d := by
  have habs := rat_num_mul_eq_mul_den hd heq
  have hdvd1 : d ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← habs, mul_comm]⟩
  have hdvd2 : q.den ∣ d := q.reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by rw [habs, mul_comm]⟩
  exact Nat.dvd_antisymm hdvd2 hdvd1

private theorem prime_dvd_prod_primes_mem {q : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime) (h : q ∣ ∏ p ∈ S, p) : q ∈ S := by
  obtain ⟨p, hpS, hp⟩ := hq.prime.exists_mem_finset_dvd h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hp]

/-- **C. von Staudt and T. Clausen's theorem (1840):** for every `k ≥ 1`,
`bernoulliQ (2 * k) + ∑_{p prime, (p - 1) ∣ 2 k} 1 / p ∈ ℤ`, and `(bernoulliQ (2 * k)).den`
equals `∏ p ∈ vonStaudtPrimes (2 * k), p` (squarefree and divisible by `6`). -/
theorem von_staudt_clausen {k : ℕ} (hk : 1 ≤ k) :
    (∃ z : ℤ,
      bernoulliQ (2 * k) + (∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹) = (z : ℚ)) ∧
    (bernoulliQ (2 * k)).den = ∏ p ∈ vonStaudtPrimes (2 * k), p ∧
    Squarefree (bernoulliQ (2 * k)).den ∧
    6 ∣ (bernoulliQ (2 * k)).den := by
  have hterm_int : ∀ r ∈ Finset.range (2 * k + 1),
      ∃ z : ℤ,
        (-1 : ℚ) ^ r * (r.factorial : ℚ) * (Nat.stirlingSecond (2 * k) r : ℚ) /
            ((r + 1 : ℕ) : ℚ) +
          (if r + 1 ∈ vonStaudtPrimes (2 * k) then ((r + 1 : ℕ) : ℚ)⁻¹ else 0) = (z : ℚ) := by
    intro r hr
    have hr_le : r ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hr0 : r = 0
    · subst hr0
      have hnot : (1 : ℕ) ∉ vonStaudtPrimes (2 * k) := by simp [vonStaudtPrimes]
      have hs0 : Nat.stirlingSecond (2 * k) 0 = 0 := by
        rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.stirlingSecond_succ_zero]
      exact ⟨0, by simp [hnot, hs0]⟩
    · by_cases hp : (r + 1).Prime
      · have : Fact (r + 1).Prime := ⟨hp⟩
        set p := r + 1
        have hr_eq : r = p - 1 := by omega
        have hmem_iff : p ∈ vonStaudtPrimes (2 * k) ↔ (p - 1) ∣ 2 * k := by
          simp only [vonStaudtPrimes, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun h => h.right.right, fun hd => ⟨⟨hp.two_le, by omega⟩, hp, hd⟩⟩
        have hval_mod :
            (((-1 : ℤ) ^ r * ((r.factorial * Nat.stirlingSecond (2 * k) r : ℕ) : ℤ) : ℤ) :
              ZMod p) = if (p - 1) ∣ 2 * k then (-1 : ZMod p) else 0 := by
          rw [factorial_mul_stirlingSecond_eq_alternating_sum (2 * k) r]
          push_cast
          rw [Finset.mul_sum]
          have hcongr : ∑ j ∈ Finset.range p,
              (-1 : ZMod p) ^ r *
                ((-1 : ZMod p) ^ (r - j) * (r.choose j : ZMod p) * (j : ZMod p) ^ (2 * k)) =
              ∑ j ∈ Finset.range p, (j : ZMod p) ^ (2 * k) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjr : j ≤ p - 1 := by
              have := Finset.mem_range.mp hj
              omega
            rw [hr_eq, choose_prime_sub_one_zmod j hjr]
            have hpow : (-1 : ZMod p) ^ (p - 1) * (-1 : ZMod p) ^ (p - 1 - j) *
                (-1 : ZMod p) ^ j = 1 := by
              rw [← pow_add, ← pow_add, show p - 1 + (p - 1 - j) + j = 2 * (p - 1) by omega,
                pow_mul, neg_one_sq, one_pow]
            linear_combination (j : ZMod p) ^ (2 * k) * hpow
          have hsum_units : (∑ j ∈ Finset.range p, (j : ZMod p) ^ (2 * k)) =
              ∑ u : (ZMod p)ˣ, ((u ^ (2 * k) : (ZMod p)ˣ) : ZMod p) := by
            have hrange : Finset.range p = Finset.range ((p - 1) + 1) :=
              congrArg Finset.range (Nat.sub_add_cancel hp.one_le).symm
            rw [hrange, Finset.sum_range_succ', Nat.cast_zero, zero_pow (by omega), add_zero]
            refine Finset.sum_bij (fun j hj => Units.mk0 ((j + 1 : ℕ) : ZMod p) (fun h0 => by
              have := Nat.le_of_dvd (Nat.succ_pos j) ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)
              have := Finset.mem_range.mp hj
              omega)) (fun _ _ => Finset.mem_univ _)
              (fun j₁ hj₁ j₂ hj₂ heq => by
                have h2 := congrArg (fun u : (ZMod p)ˣ => u.val.val) heq
                dsimp only [Units.val_mk0] at h2
                rw [ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hj₁; omega),
                  ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hj₂; omega)] at h2
                omega)
              (fun u _ => by
                have hu_pos : 0 < u.val.val := by
                  by_contra h0
                  exact u.ne_zero
                    (by rw [← ZMod.natCast_zmod_val u.val, show u.val.val = 0 by omega,
                      Nat.cast_zero])
                refine ⟨u.val.val - 1, Finset.mem_range.mpr (by have := u.val.val_lt; omega), ?_⟩
                ext
                simp only [Units.val_mk0, Nat.sub_add_cancel hu_pos, ZMod.natCast_zmod_val])
              (fun _ _ => by simp)
          rw [show r + 1 = p from rfl, hcongr, hsum_units]
          simpa [ZMod.card] using FiniteField.sum_pow_units (K := ZMod p) (2 * k)
        have hdiv_int : ∀ m : ℤ, (m : ZMod p) = 0 → ∃ z : ℤ, (m : ℚ) / (p : ℚ) = (z : ℚ) := by
          intro m hm
          obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
          have hpne : (p : ℚ) ≠ 0 := by positivity
          have hzQ := congrArg (Int.cast (R := ℚ)) hz
          push_cast at hzQ
          exact ⟨z, by field_simp [hpne]; linarith⟩
        by_cases hdvd : (p - 1) ∣ 2 * k
        · have hmem : p ∈ vonStaudtPrimes (2 * k) := hmem_iff.mpr hdvd
          simp only [hmem, ↓reduceIte]
          simp only [hdvd, ↓reduceIte] at hval_mod
          obtain ⟨z, hz⟩ := hdiv_int
            ((-1 : ℤ) ^ r * ((r.factorial * Nat.stirlingSecond (2 * k) r : ℕ) : ℤ) + 1)
            (by rw [Int.cast_add, Int.cast_one, hval_mod, neg_add_cancel])
          exact ⟨z, by push_cast at hz; rw [← hz]; ring⟩
        · have hnmem : p ∉ vonStaudtPrimes (2 * k) := fun h => hdvd (hmem_iff.mp h)
          simp only [hnmem, ↓reduceIte, add_zero]
          simp only [hdvd, ↓reduceIte] at hval_mod
          obtain ⟨z, hz⟩ := hdiv_int _ hval_mod
          exact ⟨z, by push_cast at hz; rw [← hz]; ring⟩
      · have hnot : r + 1 ∉ vonStaudtPrimes (2 * k) := fun h =>
          hp (Finset.mem_filter.mp h).right.left
        simp only [hnot, ↓reduceIte, add_zero]
        by_cases hr3 : r = 3
        · subst hr3
          have h4dvd : (4 : ℤ) ∣ ((Nat.factorial 3 * Nat.stirlingSecond (2 * k) 3 : ℕ) : ℤ) := by
            rw [factorial_mul_stirlingSecond_eq_alternating_sum (2 * k) 3,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_one]
            have h9mod : (4 : ℤ) ∣ (9 : ℤ) ^ k - 1 :=
              dvd_trans (by decide : (4 : ℤ) ∣ 9 - 1)
                (by have h1 := sub_dvd_pow_sub_pow (9 : ℤ) 1 k; rwa [one_pow] at h1)
            have hval : (-1 : ℤ) ^ (3 - 0) * (Nat.choose 3 0 : ℤ) * ((0 : ℕ) : ℤ) ^ (2 * k) +
                (-1 : ℤ) ^ (3 - 1) * (Nat.choose 3 1 : ℤ) * ((1 : ℕ) : ℤ) ^ (2 * k) +
                (-1 : ℤ) ^ (3 - 2) * (Nat.choose 3 2 : ℤ) * ((2 : ℕ) : ℤ) ^ (2 * k) +
                (-1 : ℤ) ^ (3 - 3) * (Nat.choose 3 3 : ℤ) * ((3 : ℕ) : ℤ) ^ (2 * k) =
                ((9 : ℤ) ^ k - 1) - 3 * (4 : ℤ) ^ k + 4 := by
              push_cast
              rw [zero_pow (by omega), one_pow, pow_mul, pow_mul]
              norm_num
              ring
            rw [hval]
            exact dvd_add
              (dvd_sub h9mod (dvd_mul_of_dvd_right (dvd_pow_self (4 : ℤ) (by omega)) 3))
              (dvd_refl 4)
          obtain ⟨q, hq⟩ := h4dvd
          have hqQ := congrArg (Int.cast (R := ℚ)) hq
          push_cast at hqQ
          exact ⟨-q, by norm_num; linarith⟩
        · obtain ⟨q, hq⟩ := composite_dvd_factorial_pred (by omega) hp (by omega)
          have hqQ := congrArg (Nat.cast (R := ℚ)) hq
          push_cast at hqQ
          have hne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          exact ⟨(-1 : ℤ) ^ r * (q : ℤ) * (Nat.stirlingSecond (2 * k) r : ℤ), by
            rw [hqQ]
            push_cast
            field_simp [hne]⟩
  choose zf hzf using hterm_int
  set Z : ℤ := ∑ r ∈ (Finset.range (2 * k + 1)).attach, zf r.val r.property
  have hsum_vsc : bernoulliQ (2 * k) + (∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹) = (Z : ℚ) := by
    have hsum_eq : ∑ r ∈ Finset.range (2 * k + 1),
        (if r + 1 ∈ vonStaudtPrimes (2 * k) then ((r + 1 : ℕ) : ℚ)⁻¹ else 0) =
        ∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ => r + 1) (fun _ hr => (Finset.mem_filter.mp hr).right)
        (fun _ _ _ _ h => by omega) (fun p hp => ?_) (fun _ _ => rfl)
      have hp_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).left
      refine ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [Nat.sub_add_cancel (by omega)]
    rw [bernoulliQ_eq_sum_stirlingSecond (2 * k), ← hsum_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_attach (s := Finset.range (2 * k + 1))]
    dsimp only [Z]
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ => hzf r.val r.property
  set S := vonStaudtPrimes (2 * k)
  set P := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).right.left
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hP_sqf : Squarefree P := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp hqq
    have hq_mem : q ∈ S :=
      prime_dvd_prod_primes_mem hqp hS_prime (dvd_trans (dvd_mul_right q q) hqq)
    rw [show P = q * ∏ p ∈ S.erase q, p from (Finset.mul_prod_erase S id hq_mem).symm] at hqq
    have hq_er := prime_dvd_prod_primes_mem hqp
      (fun p hp => hS_prime p (Finset.mem_erase.mp hp).right)
      ((Nat.mul_dvd_mul_iff_left hqp.pos).mp hqq)
    exact (Finset.notMem_erase q S) hq_er
  have h6_dvd : 6 ∣ P := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          Nat.prime_two, one_dvd _⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Nat.prime_three, ⟨k, rfl⟩⟩
    have hprod := Finset.prod_dvd_prod_of_subset ({2, 3} : Finset ℕ) S id hsub
    rwa [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod
  have hden_eq : (bernoulliQ (2 * k)).den = P := by
    set N : ℤ := (P : ℤ) * Z - ∑ p ∈ S, ((P / p : ℕ) : ℤ)
    have hBq : bernoulliQ (2 * k) = (N : ℚ) / (P : ℚ) := by
      have hPne : (P : ℚ) ≠ 0 := by positivity
      have h2 : (P : ℚ) * ∑ p ∈ S, (p : ℚ)⁻¹ = ∑ p ∈ S, ((P / p : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pos : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero
        rw [mul_inv_eq_iff_eq_mul₀ hp_pos, ← Nat.cast_mul,
          Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun x => x) hp)]
      rw [eq_div_iff hPne, show bernoulliQ (2 * k) = (Z : ℚ) - ∑ p ∈ S, (p : ℚ)⁻¹ by
        linarith [hsum_vsc], sub_mul, mul_comm (∑ p ∈ S, (p : ℚ)⁻¹), h2]
      dsimp only [N]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum S,
        Finset.sum_congr rfl fun _ _ => Int.cast_natCast _]
      ring
    have hcop : Nat.Coprime N.natAbs P := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set q := (Nat.gcd N.natAbs P).minFac
      have hq_prime : q.Prime := Nat.minFac_prime hne1
      have hq_dvd_N : (q : ℤ) ∣ N :=
        Int.natCast_dvd.mpr ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
      have hq_dvd_P : q ∣ P := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hqS : q ∈ S := prime_dvd_prod_primes_mem hq_prime hS_prime hq_dvd_P
      have hq_dvd_sum : (q : ℤ) ∣ ∑ p ∈ S, ((P / p : ℕ) : ℤ) := by
        have h := dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_dvd_P) Z) hq_dvd_N
        simpa [N] using h
      rw [← Finset.add_sum_erase S (fun p => ((P / p : ℕ) : ℤ)) hqS] at hq_dvd_sum
      have hq_dvd_rest : (q : ℤ) ∣ ∑ p ∈ S.erase q, ((P / p : ℕ) : ℤ) := by
        refine Finset.dvd_sum fun p hpEr => ?_
        obtain ⟨hp_ne, hpS'⟩ := Finset.mem_erase.mp hpEr
        have hP_eq : P / p = ∏ r ∈ S.erase p, r := Nat.eq_of_mul_eq_mul_left (hS_prime p hpS').pos
          (by rw [Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun x => x) hpS'),
            Finset.mul_prod_erase S (fun x => x) hpS'])
        exact Int.natCast_dvd_natCast.mpr
          (hP_eq ▸ Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hp_ne.symm, hqS⟩))
      have hq_dvd_selfN : q ∣ P / q :=
        Int.natCast_dvd_natCast.mp ((dvd_add_left hq_dvd_rest).mp hq_dvd_sum)
      have hqq : q * q ∣ P := by
        have := mul_dvd_mul_left q hq_dvd_selfN
        rwa [Nat.mul_div_cancel' hq_dvd_P] at this
      exact (Nat.squarefree_iff_prime_squarefree.mp hP_sqf) q hq_prime hqq
    exact rat_den_eq_of_eq_div_coprime hP_pos hBq hcop
  exact ⟨⟨Z, hsum_vsc⟩, hden_eq, hden_eq ▸ hP_sqf, hden_eq ▸ h6_dvd⟩

/-- Exact values `B_2` through `B_{12}`, including Ramanujan's `B_{12} = -691 / 2730`
(`2730 = 2 · 3 · 5 · 7 · 13`, numerator `-691`, with `691` prime). -/
theorem bernoulliQ_small_and_ramanujan_691 :
    bernoulliQ 2 = 1 / 6 ∧
    bernoulliQ 4 = -1 / 30 ∧
    bernoulliQ 6 = 1 / 42 ∧
    bernoulliQ 8 = -1 / 30 ∧
    bernoulliQ 10 = 5 / 66 ∧
    bernoulliQ 12 = -691 / 2730 ∧
    Nat.Prime 691 ∧
    (bernoulliQ 12).num = -691 ∧
    (bernoulliQ 12).den = 2 * 3 * 5 * 7 * 13 := by
  have hb0 : bernoulliQ 0 = 1 := bernoulliQ_zero_one_and_recurrence.left
  have hb1 : bernoulliQ 1 = -1 / 2 := bernoulliQ_zero_one_and_recurrence.right.left
  have hb3 : bernoulliQ 3 = 0 := bernoulliQ_odd_eq_zero (k := 1) (by omega)
  have hb5 : bernoulliQ 5 = 0 := bernoulliQ_odd_eq_zero (k := 2) (by omega)
  have hb7 : bernoulliQ 7 = 0 := bernoulliQ_odd_eq_zero (k := 3) (by omega)
  have hb9 : bernoulliQ 9 = 0 := bernoulliQ_odd_eq_zero (k := 4) (by omega)
  have hb11 : bernoulliQ 11 = 0 := bernoulliQ_odd_eq_zero (k := 5) (by omega)
  have hrec : ∀ {n : ℕ}, 1 ≤ n →
      ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℚ) * bernoulliQ j = 0 :=
    bernoulliQ_zero_one_and_recurrence.right.right
  have hb2 : bernoulliQ 2 = 1 / 6 := by
    have h := hrec (n := 2) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1] at h
    norm_num [Nat.choose] at h
    linarith
  have hb4 : bernoulliQ 4 = -1 / 30 := by
    have h := hrec (n := 4) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3] at h
    norm_num [Nat.choose] at h
    linarith
  have hb6 : bernoulliQ 6 = 1 / 42 := by
    have h := hrec (n := 6) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5] at h
    norm_num [Nat.choose] at h
    linarith
  have hb8 : bernoulliQ 8 = -1 / 30 := by
    have h := hrec (n := 8) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5, hb6, hb7] at h
    norm_num [Nat.choose] at h
    linarith
  have hb10 : bernoulliQ 10 = 5 / 66 := by
    have h := hrec (n := 10) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5, hb6, hb7, hb8, hb9] at h
    norm_num [Nat.choose] at h
    linarith
  have hb12 : bernoulliQ 12 = -691 / 2730 := by
    have h := hrec (n := 12) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5, hb6, hb7, hb8, hb9, hb10, hb11] at h
    norm_num [Nat.choose] at h
    linarith
  refine ⟨hb2, hb4, hb6, hb8, hb10, hb12, by norm_num, ?_, ?_⟩
  · rw [hb12]; norm_num
  · rw [hb12]; norm_num

/-! ### 4. Zero-`p`-adic Voronoi (1889), Adams (1878), and Kummer (1851) congruences -/

private def PDivBy (p e : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den ∧ ((p ^ e : ℕ) : ℤ) ∣ q.num

private theorem pDivBy_of_eq_div {p e : ℕ} (hp : p.Prime) {q : ℚ} {n : ℤ} {d : ℕ}
    (hd : 0 < d) (hnd : ¬ p ∣ d) (hnum : ((p ^ e : ℕ) : ℤ) ∣ n)
    (heq : q = (n : ℚ) / (d : ℚ)) : PDivBy p e q := by
  have habs := rat_num_mul_eq_mul_den hd heq
  have hden_dvd : q.den ∣ d :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by rw [habs, mul_comm]⟩
  have hnden : ¬ p ∣ q.den := fun h => hnd (dvd_trans h hden_dvd)
  have hcop : Nat.Coprime (p ^ e) d := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
  have hpe_dvd_mul : p ^ e ∣ q.num.natAbs * d := by
    rw [habs]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mp hnum) q.den
  have hpe_dvd_num : ((p ^ e : ℕ) : ℤ) ∣ q.num :=
    Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right hpe_dvd_mul)
  exact ⟨hnden, hpe_dvd_num⟩

private theorem pDivBy_zero {p e : ℕ} (hp : p.Prime) : PDivBy p e 0 :=
  ⟨by simpa using hp.not_dvd_one, by simp⟩

private theorem pDivBy_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : PDivBy p 0 (z : ℚ) :=
  pDivBy_of_eq_div (n := z) hp one_pos hp.not_dvd_one (by simp) (by simp)

private theorem pDivBy_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : PDivBy p 0 (n : ℚ) :=
  pDivBy_intCast hp (n : ℤ)

private theorem pDivBy_natCast_of_pow_dvd {p e n : ℕ} (hp : p.Prime) (h : p ^ e ∣ n) :
    PDivBy p e (n : ℚ) :=
  pDivBy_of_eq_div (n := (n : ℤ)) hp one_pos hp.not_dvd_one
    (Int.natCast_dvd_natCast.mpr h) (by simp)

private theorem pDivBy_of_le {p e₁ e₂ : ℕ} {q : ℚ} (hle : e₁ ≤ e₂) (h : PDivBy p e₂ q) :
    PDivBy p e₁ q :=
  ⟨h.left, dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle)) h.right⟩

private theorem pDivBy_add {p e : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : PDivBy p e q₁) (h2 : PDivBy p e q₂) : PDivBy p e (q₁ + q₂) := by
  refine pDivBy_of_eq_div (n := q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ))
    hp (Nat.mul_pos q₁.den_pos q₂.den_pos)
    (fun hd => (hp.dvd_mul.mp hd).elim h1.left h2.left)
    (dvd_add (dvd_mul_of_dvd_left h1.right _) (dvd_mul_of_dvd_left h2.right _)) ?_
  have hd1 : (q₁.den : ℚ) ≠ 0 := by positivity
  have hd2 : (q₂.den : ℚ) ≠ 0 := by positivity
  conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
  push_cast
  field_simp [hd1, hd2]

private theorem pDivBy_neg {p e : ℕ} (hp : p.Prime) {q : ℚ} (h : PDivBy p e q) :
    PDivBy p e (-q) := by
  refine pDivBy_of_eq_div (n := -q.num) hp q.den_pos h.left (dvd_neg.mpr h.right) ?_
  conv_lhs => rw [← Rat.num_div_den q]
  push_cast
  ring

private theorem pDivBy_sub {p e : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : PDivBy p e q₁) (h2 : PDivBy p e q₂) : PDivBy p e (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact pDivBy_add hp h1 (pDivBy_neg hp h2)

private theorem pDivBy_sum {α : Type*} {p e : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℚ) (h : ∀ a ∈ s, PDivBy p e (f a)) :
    PDivBy p e (∑ a ∈ s, f a) := by
  let := Classical.decEq α
  induction s using Finset.induction_on with
  | empty => simpa using pDivBy_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pDivBy_add hp (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem pDivBy_mul {p e₁ e₂ : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : PDivBy p e₁ q₁) (h2 : PDivBy p e₂ q₂) : PDivBy p (e₁ + e₂) (q₁ * q₂) := by
  refine pDivBy_of_eq_div (n := q₁.num * q₂.num) hp (Nat.mul_pos q₁.den_pos q₂.den_pos)
    (fun hd => (hp.dvd_mul.mp hd).elim h1.left h2.left) ?_ ?_
  · rw [pow_add, Nat.cast_mul]
    exact mul_dvd_mul h1.right h2.right
  · conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    ring

private theorem pDivBy_cancel_pow {p e d : ℕ} (hp : p.Prime) {q : ℚ}
    (h : PDivBy p (e + d) ((p : ℚ) ^ d * q)) : PDivBy p e q := by
  set r := (p : ℚ) ^ d * q
  obtain ⟨m, hm⟩ := h.right
  have hppos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpne : ((p : ℚ) ^ d) ≠ 0 := by positivity
  have hq_eq : q = ((m * (p ^ e : ℕ) : ℤ) : ℚ) / (r.den : ℚ) := by
    have h1 : (p : ℚ) ^ d * q = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hm, pow_add, Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast] at h1
    push_cast at h1 ⊢
    have h2 : (p : ℚ) ^ d * q = (p : ℚ) ^ d * ((m : ℚ) * (p : ℚ) ^ e / (r.den : ℚ)) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hpne h2
  exact pDivBy_of_eq_div (n := m * (p ^ e : ℕ)) hp r.den_pos h.left ⟨m, by ring⟩ hq_eq

private theorem pDivBy_cancel_int {p e : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    {q : ℚ} (h : PDivBy p e ((u : ℚ) * q)) : PDivBy p e q := by
  set r := (u : ℚ) * q
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
  have hu_pos : 0 < u.natAbs := Int.natAbs_pos.mpr hu0
  have hnu : ¬ p ∣ u.natAbs := fun hd => hu (Int.natCast_dvd.mpr hd)
  rcases Int.natAbs_eq u with hpos | hneg
  · have hq_eq : q = (r.num : ℚ) / ((u.natAbs * r.den : ℕ) : ℚ) := by
      have h1 : (u : ℚ) * q = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      have huQ : (u : ℚ) = (u.natAbs : ℚ) := by
        have h' := congrArg (Int.cast (R := ℚ)) hpos
        simpa using h'
      have huQne : (u.natAbs : ℚ) ≠ 0 := by positivity
      rw [huQ] at h1
      push_cast
      have h2 : (u.natAbs : ℚ) * q = (u.natAbs : ℚ) * ((r.num : ℚ) / ((u.natAbs : ℚ) * r.den)) := by
        rw [h1]; field_simp [huQne]
      exact mul_left_cancel₀ huQne h2
    exact pDivBy_of_eq_div (n := r.num) hp (Nat.mul_pos hu_pos r.den_pos)
      (fun hd => (hp.dvd_mul.mp hd).elim hnu h.left) h.right hq_eq
  · have hq_eq : q = ((-r.num : ℤ) : ℚ) / ((u.natAbs * r.den : ℕ) : ℚ) := by
      have h1 : (u : ℚ) * q = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      have huQ : (u : ℚ) = -(u.natAbs : ℚ) := by
        have h' := congrArg (Int.cast (R := ℚ)) hneg
        simpa using h'
      have huQne : (u.natAbs : ℚ) ≠ 0 := by positivity
      rw [huQ] at h1
      push_cast
      have h1' : (u.natAbs : ℚ) * q = -(r.num : ℚ) / (r.den : ℚ) := by
        rw [neg_div]; linarith
      have h2 : (u.natAbs : ℚ) * q =
          (u.natAbs : ℚ) * (-(r.num : ℚ) / ((u.natAbs : ℚ) * r.den)) := by
        rw [h1']; field_simp [huQne]
      exact mul_left_cancel₀ huQne h2
    exact pDivBy_of_eq_div (n := -r.num) hp (Nat.mul_pos hu_pos r.den_pos)
      (fun hd => (hp.dvd_mul.mp hd).elim hnu h.left) (dvd_neg.mpr h.right) hq_eq

private theorem pDivBy_one_of_int_dvd {p : ℕ} {q : ℚ} {n : ℤ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ n) (hq : q = (n : ℚ)) : PDivBy p 1 q :=
  pDivBy_of_eq_div (n := n) hp one_pos hp.not_dvd_one (by simpa [pow_one] using hdvd)
    (by simpa [div_one] using hq)

private theorem pDivBy_pow_div_nat {p a t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hle : t.factorization p ≤ a) :
    PDivBy p (a - t.factorization p) ((p : ℚ) ^ a / (t : ℚ)) := by
  set w := t.factorization p
  have hpw_dvd : p ^ w ∣ t := Nat.ordProj_dvd t p
  set t' := t / p ^ w
  have ht_eq : p ^ w * t' = t := Nat.mul_div_cancel' hpw_dvd
  have ht'_pos : 0 < t' := Nat.div_pos (Nat.le_of_dvd ht hpw_dvd) (pow_pos hp.pos w)
  refine pDivBy_of_eq_div (n := ((p ^ (a - w) : ℕ) : ℤ)) hp ht'_pos
    (Nat.not_dvd_ordCompl hp ht.ne') (dvd_refl _) ?_
  have hppos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpne : (p : ℚ) ^ w ≠ 0 := by positivity
  have ht'ne : (t' : ℚ) ≠ 0 := by positivity
  rw [← ht_eq]
  push_cast
  rw [show (p : ℚ) ^ a = (p : ℚ) ^ (a - w) * (p : ℚ) ^ w by
    rw [← pow_add, Nat.sub_add_cancel hle]]
  field_simp [hpne, ht'ne]

private theorem five_pow_ge_add_four {w : ℕ} (hw : 1 ≤ w) : w + 4 ≤ 5 ^ w := by
  induction w with
  | zero => omega
  | succ w ih =>
    cases w with
    | zero => decide
    | succ w' =>
      have h := ih (by omega)
      rw [pow_succ]
      omega

private theorem pow_dvd_ge_add_four {p w n : ℕ} (hp5 : 5 ≤ p) (hw : 1 ≤ w) (hn : 0 < n)
    (hdvd : p ^ w ∣ n) : w + 4 ≤ n :=
  (five_pow_ge_add_four hw).trans
    ((Nat.pow_le_pow_left hp5 w).trans (Nat.le_of_dvd hn hdvd))

private theorem sub_factorization_ge {p t c : ℕ} (hp5 : 5 ≤ p) (hc0 : 1 ≤ c) (hc : c ≤ 4)
    (ht : c ≤ t) : c ≤ t - t.factorization p := by
  by_cases hw : t.factorization p = 0
  · omega
  · have := pow_dvd_ge_add_four hp5 (by omega : 1 ≤ t.factorization p) (by omega)
      (Nat.ordProj_dvd t p)
    omega

private theorem not_dvd_succ_and_ge_of_pow_dvd {p w t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hw : 1 ≤ w) (ht : 2 ≤ t) (hdvd : p ^ w ∣ t - 1) :
    t.factorization p = 0 ∧ w + 4 ≤ t - 1 := by
  have hnt : ¬ p ∣ t := fun hpt => by
    have hp_t1 : p ∣ t - 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
    exact hp.not_dvd_one ((Nat.dvd_add_right hp_t1).mp
      (show p ∣ (t - 1) + 1 by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]))
  exact ⟨Nat.factorization_eq_zero_of_not_dvd hnt,
    pow_dvd_ge_add_four hp5 hw (by omega) hdvd⟩

private theorem nat_choose_rat_eq_mul_pred_div {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    (r.choose j : ℚ) = (r : ℚ) * ((r - 1).choose (j - 1) : ℚ) / (j : ℚ) := by
  have hjne : (j : ℚ) ≠ 0 := by positivity
  have hmc_nat : r * (r - 1).choose (j - 1) = r.choose j * j := by
    simpa [Nat.sub_add_cancel hr, Nat.sub_add_cancel hj] using
      Nat.add_one_mul_choose_eq (r - 1) (j - 1)
  have hmc := congrArg (Nat.cast (R := ℚ)) hmc_nat.symm
  push_cast at hmc
  exact (eq_div_iff hjne).mpr hmc

private theorem exists_primitive_root_not_dvd {p r : ℕ} (hp : p.Prime) (hndvd : ¬ (p - 1) ∣ r) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ Nat.Coprime a p ∧ ¬ (p : ℤ) ∣ ((a : ℤ) ^ r - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set a := g.val.val
  have ha_lt : a < p := g.val.val_lt
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : g.val.val = 0 := by omega
    exact g.ne_zero (by rw [← ZMod.natCast_zmod_val g.val, ha0, Nat.cast_zero])
  have hcop : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd ha_pos hd; omega).symm
  have hna : ¬ (p : ℤ) ∣ ((a : ℤ) ^ r - 1) := by
    intro hd
    have h0 : ((((a : ℤ) ^ r - 1 : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0
    have hga : (a : ZMod p) = g.val := ZMod.natCast_zmod_val g.val
    rw [hga, sub_eq_zero] at h0
    have hgu : g ^ r = 1 := Units.ext (by simpa using h0)
    exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hgu)
  exact ⟨a, ha_pos, ha_lt, hcop, hna⟩

private theorem faulhaber_p_sum_congr {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ k : ℕ, 1 ≤ k → ¬ (p - 1) ∣ 2 * k →
      PDivBy p 0 (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) ∧
      ∀ a : ℕ, Nat.Coprime a p →
        PDivBy p 1
          (((a : ℚ) ^ (2 * k) - 1) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) -
            (a : ℚ) ^ (2 * k - 1) *
              ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (2 * k - 1) * (((a * x) / p : ℕ) : ℚ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hndvd
    set r := 2 * k
    set v := r.factorization p
    have hr_pos : 0 < r := by omega
    have hpv_dvd : p ^ v ∣ r := Nat.ordProj_dvd r p
    have hfaul : ∑ x ∈ Finset.range p, (x : ℚ) ^ r - (p : ℚ) * bernoulliQ r =
        ∑ j ∈ Finset.range r,
          (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ (r + 1 - j) / ((r + 1 - j : ℕ) : ℚ) := by
      have hf := faulhaber_sum_pow r p
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right, show r + 1 - r = 1 by omega,
        pow_one] at hf
      have hr1_ne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hterm : ∑ j ∈ Finset.range r,
            ((r + 1).choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ (r + 1 - j) =
          ((r + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.range r,
            (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ (r + 1 - j) / ((r + 1 - j : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsub_ne : ((r + 1 - j : ℕ) : ℚ) ≠ 0 := by
          have : 0 < r + 1 - j := by
            have := Finset.mem_range.mp hj
            omega
          positivity
        rw [← mul_div_assoc, eq_div_iff hsub_ne]
        linear_combination bernoulliQ j * (p : ℚ) ^ (r + 1 - j) * choose_succ_mul_sub_rat r j
      rw [hterm] at hf
      exact mul_left_cancel₀ hr1_ne (by linarith)
    -- Every summand `j ∈ Finset.range r` is divisible by `p ^ (v + 2)` in `ℤ_(p)`
    have hsum_div :
        PDivBy p (v + 2) (∑ x ∈ Finset.range p, (x : ℚ) ^ r - (p : ℚ) * bernoulliQ r) := by
      rw [hfaul]
      refine pDivBy_sum hp _ _ fun j hj => ?_
      have hj_lt : j < r := Finset.mem_range.mp hj
      set t := r + 1 - j
      have ht_ge2 : 2 ≤ t := by omega
      have ht_pos : 0 < t := by omega
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.choose_zero_right, Nat.cast_one, bernoulliQ_zero_one_and_recurrence.left,
          mul_one, one_mul]
        by_cases hv0 : v = 0
        · rw [hv0, zero_add]
          have h3 := sub_factorization_ge hp5 (by omega) (by omega) (by omega : 3 ≤ t)
          exact pDivBy_of_le (by omega) (pDivBy_pow_div_nat hp ht_pos (by omega))
        · have hnt : ¬ p ∣ t := fun hpt =>
            hp.not_dvd_one ((Nat.dvd_add_right (dvd_trans (dvd_pow_self p hv0) hpv_dvd)).mp
              (show p ∣ r + 1 by rwa [show r + 1 = t by omega]))
          have hwt : t.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnt
          have htv := pow_dvd_ge_add_four hp5 (by omega : 1 ≤ v) hr_pos hpv_dvd
          have hd := pDivBy_pow_div_nat hp ht_pos (by omega : t.factorization p ≤ t)
          rw [hwt, Nat.sub_zero] at hd
          exact pDivBy_of_le (by omega) hd
      · by_cases hj1 : j = 1
        · subst hj1
          rw [show t = r by omega, Nat.choose_one_right,
            bernoulliQ_zero_one_and_recurrence.right.left]
          have hrne : (r : ℚ) ≠ 0 := by positivity
          rw [show (r : ℚ) * (-1 / 2) * (p : ℚ) ^ r / (r : ℚ) = (-1 / 2) * (p : ℚ) ^ r by
            field_simp [hrne]]
          have hhalf : PDivBy p 0 (-1 / 2 : ℚ) :=
            pDivBy_of_eq_div (n := -1) hp (by decide : 0 < 2)
              (fun h => by have := Nat.le_of_dvd (by decide) h; omega) (by simp) (by norm_num)
          have hrv : v + 2 ≤ r := by
            by_cases hv0 : v = 0
            · omega
            · have := pow_dvd_ge_add_four hp5 (by omega : 1 ≤ v) hr_pos hpv_dvd
              omega
          have hpow : PDivBy p (v + 2) ((p : ℚ) ^ r) :=
            pDivBy_of_le hrv (by simpa using pDivBy_natCast_of_pow_dvd hp (dvd_refl (p ^ r)))
          simpa using pDivBy_mul hp hhalf hpow
        · by_cases hodd : j % 2 = 1
          · rw [show j = 2 * (j / 2) + 1 by omega,
              bernoulliQ_odd_eq_zero (by omega : 1 ≤ j / 2), mul_zero, zero_mul, zero_div]
            exact pDivBy_zero hp
          · -- Even `2 ≤ j ≤ r - 2`, so `t = r + 1 - j ≥ 3`
            set k' := j / 2
            have hj_eq : j = 2 * k' := by omega
            have hk'_ge1 : 1 ≤ k' := by omega
            have ht_sub3 := sub_factorization_ge hp5 (by omega) (by omega) (by omega : 3 ≤ t)
            have hchoose_rat :=
              nat_choose_rat_eq_mul_pred_div (by omega : 1 ≤ r) (by omega : 1 ≤ j)
            by_cases hndvd_j : ¬ (p - 1) ∣ j
            · have hih : PDivBy p 0 (bernoulliQ j / (j : ℚ)) := by
                rw [hj_eq]
                exact (ih k' (by omega) hk'_ge1 (hj_eq ▸ hndvd_j)).left
              rw [show (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ t / (t : ℚ) =
                  ((r - 1).choose (j - 1) : ℚ) * (bernoulliQ j / (j : ℚ)) *
                    ((r : ℚ) * ((p : ℚ) ^ t / (t : ℚ))) by rw [hchoose_rat]; ring]
              exact pDivBy_of_le (by omega) (pDivBy_mul hp
                (pDivBy_mul hp (pDivBy_natCast hp ((r - 1).choose (j - 1))) hih)
                (pDivBy_mul hp (pDivBy_natCast_of_pow_dvd hp hpv_dvd)
                  (pDivBy_pow_div_nat hp ht_pos (by omega))))
            · push Not at hndvd_j
              -- `(p - 1) ∣ j`, so by von Staudt–Clausen `(bernoulliQ j).den` is squarefree
              have hpBj : PDivBy p 0 ((p : ℚ) * bernoulliQ j) := by
                have hsqf : Squarefree (bernoulliQ j).den := by
                  rw [hj_eq]
                  exact (von_staudt_clausen hk'_ge1).right.right.left
                by_cases hpd : p ∣ (bernoulliQ j).den
                · set d' := (bernoulliQ j).den / p
                  have hd'_eq : p * d' = (bernoulliQ j).den := Nat.mul_div_cancel' hpd
                  have hd'_pos : 0 < d' :=
                    Nat.div_pos (Nat.le_of_dvd (bernoulliQ j).den_pos hpd) hp.pos
                  have hnd' : ¬ p ∣ d' := fun hd =>
                    (Nat.squarefree_iff_prime_squarefree.mp hsqf) p hp
                      (hd'_eq ▸ mul_dvd_mul_left p hd)
                  refine pDivBy_of_eq_div (n := (bernoulliQ j).num) hp hd'_pos hnd' (by simp) ?_
                  conv_lhs => rw [← Rat.num_div_den (bernoulliQ j)]
                  rw [← hd'_eq]
                  push_cast
                  have hpne : (p : ℚ) ≠ 0 := by positivity
                  field_simp [hpne]
                · exact pDivBy_of_le (by omega)
                    (pDivBy_mul hp (pDivBy_natCast hp p)
                      (⟨hpd, by simp⟩ : PDivBy p 0 (bernoulliQ j)))
              set u := j.factorization p
              have hpu_dvd : p ^ u ∣ j := Nat.ordProj_dvd j p
              have hj_pos : 0 < j := by omega
              have hpt_split : (p : ℚ) ^ t = (p : ℚ) * (p : ℚ) ^ (t - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ']
              have hrew_div : (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ t / (t : ℚ) =
                  ((r - 1).choose (j - 1) : ℚ) * ((p : ℚ) * bernoulliQ j) *
                    ((r : ℚ) / (j : ℚ)) * ((p : ℚ) ^ (t - 1) / (t : ℚ)) := by
                rw [hchoose_rat, hpt_split]
                ring
              by_cases hu0 : u = 0
              · have hnj : ¬ p ∣ j := fun hpj => by
                  have := (hp.pow_dvd_iff_le_factorization hj_pos.ne').mp (pow_one p ▸ hpj)
                  omega
                rw [hrew_div]
                have hrj : PDivBy p v ((r : ℚ) / (j : ℚ)) :=
                  pDivBy_of_eq_div (n := (r : ℤ)) hp hj_pos hnj
                    (Int.natCast_dvd_natCast.mpr hpv_dvd) (by simp)
                exact pDivBy_of_le (by omega) (pDivBy_mul hp
                  (pDivBy_mul hp
                    (pDivBy_mul hp (pDivBy_natCast hp ((r - 1).choose (j - 1))) hpBj) hrj)
                  (pDivBy_pow_div_nat hp ht_pos (by omega)))
              · by_cases huv : u ≤ v
                · have hpu_r : p ^ u ∣ r := dvd_trans (Nat.pow_dvd_pow p huv) hpv_dvd
                  obtain ⟨hwt, ht1_ge⟩ := not_dvd_succ_and_ge_of_pow_dvd hp hp5 (by omega)
                    ht_ge2 ((show t - 1 = r - j by omega) ▸ Nat.dvd_sub hpu_r hpu_dvd)
                  have hrj : PDivBy p (v - u) ((r : ℚ) / (j : ℚ)) := by
                    set j' := j / p ^ u
                    set r' := r / p ^ u
                    have hj'_eq : p ^ u * j' = j := Nat.mul_div_cancel' hpu_dvd
                    have hr'_eq : p ^ u * r' = r := Nat.mul_div_cancel' hpu_r
                    have hj'_pos : 0 < j' :=
                      Nat.div_pos (Nat.le_of_dvd hj_pos hpu_dvd) (pow_pos hp.pos u)
                    have hpvu : p ^ (v - u) ∣ r' := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos u)).mp
                      (by rw [← pow_add, Nat.add_sub_of_le huv, hr'_eq]; exact hpv_dvd)
                    refine pDivBy_of_eq_div (n := (r' : ℤ)) hp hj'_pos
                      (Nat.not_dvd_ordCompl hp hj_pos.ne') (Int.natCast_dvd_natCast.mpr hpvu) ?_
                    rw [← hr'_eq, ← hj'_eq]
                    push_cast
                    have hpune : (p : ℚ) ^ u ≠ 0 := by positivity
                    field_simp [hpune]
                  rw [hrew_div]
                  have hpt := pDivBy_pow_div_nat hp ht_pos (by omega : t.factorization p ≤ t - 1)
                  rw [hwt, Nat.sub_zero] at hpt
                  exact pDivBy_of_le (by omega) (pDivBy_mul hp
                    (pDivBy_mul hp
                      (pDivBy_mul hp (pDivBy_natCast hp ((r - 1).choose (j - 1))) hpBj) hrj) hpt)
                · -- `v < u`: keep `r.choose j` as integer and use `p ^ v ∣ t - 1`
                  rw [show (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ t / (t : ℚ) =
                      (r.choose j : ℚ) * ((p : ℚ) * bernoulliQ j) *
                        ((p : ℚ) ^ (t - 1) / (t : ℚ)) by rw [hpt_split]; ring]
                  have h1 := pDivBy_mul hp (pDivBy_natCast hp (r.choose j)) hpBj
                  by_cases hv0 : v = 0
                  · exact pDivBy_of_le (by omega)
                      (pDivBy_mul hp h1 (pDivBy_pow_div_nat hp ht_pos (by omega)))
                  · have hpv_t1 : p ^ v ∣ t - 1 := (show t - 1 = r - j by omega) ▸
                      Nat.dvd_sub hpv_dvd (dvd_trans (Nat.pow_dvd_pow p (by omega)) hpu_dvd)
                    obtain ⟨hwt, ht1_ge⟩ := not_dvd_succ_and_ge_of_pow_dvd hp hp5 (by omega)
                      ht_ge2 hpv_t1
                    have hpt := pDivBy_pow_div_nat hp ht_pos (by omega : t.factorization p ≤ t - 1)
                    rw [hwt, Nat.sub_zero] at hpt
                    exact pDivBy_of_le (by omega) (pDivBy_mul hp h1 hpt)
    -- Helper: for any `a` coprime to `p`, Voronoi holds mod `p` once we compare `(a * x) ^ r`
    have hvoronoi_of_cop : ∀ a : ℕ, Nat.Coprime a p →
        PDivBy p 1
          (((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) -
            (a : ℚ) ^ (r - 1) *
              ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)) := by
      intro a hcop
      have hsum_icc : ∑ x ∈ Finset.range p, (x : ℚ) ^ r =
          ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ r := by
        have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow hr_pos.ne', zero_add]
      have hreidx : ∑ x ∈ Finset.Icc 1 (p - 1), (((a * x) % p : ℕ) : ℚ) ^ r =
          ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ r := by
        have : Fact p.Prime := ⟨hp⟩
        have ha_ne : (a : ZMod p) ≠ 0 := fun h0 =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸
            Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp h0) (dvd_refl p))
        refine Finset.sum_bij (fun x _ => (a * x) % p) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
          have hnz : (a * x) % p ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (by omega)
              (hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
            omega
          have hlt := Nat.mod_lt (a * x) hp.pos
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have hx1_lt : x₁ < p := by have := (Finset.mem_Icc.mp hx₁).right; omega
          have hx2_lt : x₂ < p := by have := (Finset.mem_Icc.mp hx₂).right; omega
          have hmodZ : ((a : ZMod p) * (x₁ : ZMod p)) = ((a : ZMod p) * (x₂ : ZMod p)) := by
            rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
            exact heq
          have hval := congrArg ZMod.val (mul_left_cancel₀ ha_ne hmodZ)
          rwa [ZMod.val_natCast_of_lt hx1_lt, ZMod.val_natCast_of_lt hx2_lt] at hval
        · intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
          set x0 := ((a : ZMod p)⁻¹ * (y : ZMod p)).val
          have hx0_lt : x0 < p := ZMod.val_lt _
          have hx0_ne : x0 ≠ 0 := fun h0 => by
            dsimp only [x0] at h0
            have hz : (a : ZMod p)⁻¹ * (y : ZMod p) = 0 := by
              rw [← ZMod.natCast_zmod_val ((a : ZMod p)⁻¹ * (y : ZMod p)), h0, Nat.cast_zero]
            rcases mul_eq_zero.mp hz with hinv | hy0
            · exact inv_ne_zero ha_ne hinv
            · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff y p).mp hy0)
              omega
          refine ⟨x0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          have hmulZ : ((a * x0 : ℕ) : ZMod p) = (y : ZMod p) := by
            push_cast
            dsimp only [x0]
            rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
          have hmod := (ZMod.natCast_eq_natCast_iff' (a * x0) y p).mp hmulZ
          rwa [Nat.mod_eq_of_lt (by omega : y < p)] at hmod
      -- Binomial expansion of `(a * x) ^ r = ((a * x) % p + p * ((a * x) / p)) ^ r` mod `p^(v+2)`
      have hterm_bin : ∀ x ∈ Finset.Icc 1 (p - 1),
          PDivBy p (v + 2)
            ((a : ℚ) ^ r * (x : ℚ) ^ r - (((a * x) % p : ℕ) : ℚ) ^ r -
              (r : ℚ) * (p : ℚ) * (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)) := by
        intro x _
        set rem := (a * x) % p
        set quo := (a * x) / p
        have hdiv_eq : (a : ℚ) * (x : ℚ) = (p : ℚ) * (quo : ℚ) + (rem : ℚ) := by
          have hQ := congrArg (Nat.cast (R := ℚ)) (Nat.div_add_mod (a * x) p)
          push_cast at hQ
          linarith
        have hdiff_eq : (a : ℚ) ^ r * (x : ℚ) ^ r - (rem : ℚ) ^ r -
            (r : ℚ) * (p : ℚ) * (rem : ℚ) ^ (r - 1) * (quo : ℚ) =
            ∑ i ∈ Finset.Icc 2 r,
              ((p : ℚ) * (quo : ℚ)) ^ i * (rem : ℚ) ^ (r - i) * (r.choose i : ℚ) := by
          have hset : Finset.range (r + 1) = insert 0 (insert 1 (Finset.Icc 2 r)) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [← mul_pow, hdiv_eq, add_pow, hset, Finset.sum_insert (by simp),
            Finset.sum_insert (by simp)]
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            pow_one, Nat.choose_one_right]
          ring
        rw [hdiff_eq]
        refine pDivBy_sum hp _ _ fun i hi => ?_
        obtain ⟨hi2, hir⟩ := Finset.mem_Icc.mp hi
        rw [show ((p : ℚ) * (quo : ℚ)) ^ i * (rem : ℚ) ^ (r - i) * (r.choose i : ℚ) =
            ((quo : ℚ) ^ i * (rem : ℚ) ^ (r - i) * ((r - 1).choose (i - 1) : ℚ)) *
              ((r : ℚ) * ((p : ℚ) ^ i / (i : ℚ))) by
          rw [mul_pow, nat_choose_rat_eq_mul_pred_div (by omega) (by omega)]
          ring]
        have hi_sub := sub_factorization_ge hp5 (by omega) (by omega) hi2
        have h1 :
            PDivBy p 0 ((quo : ℚ) ^ i * (rem : ℚ) ^ (r - i) * ((r - 1).choose (i - 1) : ℚ)) := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using
            pDivBy_natCast hp (quo ^ i * rem ^ (r - i) * (r - 1).choose (i - 1))
        exact pDivBy_of_le (by omega) (pDivBy_mul hp h1
          (pDivBy_mul hp (pDivBy_natCast_of_pow_dvd hp hpv_dvd)
            (pDivBy_pow_div_nat hp (by omega) (by omega))))
      -- Sum `hterm_bin` over `Icc 1 (p - 1)` and substitute `hreidx` & `hsum_div`
      let Srem : ℚ := ∑ x ∈ Finset.Icc 1 (p - 1),
        (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)
      let Sx : ℚ := ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)
      have hsum_bin := pDivBy_sum hp (Finset.Icc 1 (p - 1)) _ hterm_bin
      have hsum_simp : ∑ x ∈ Finset.Icc 1 (p - 1),
            ((a : ℚ) ^ r * (x : ℚ) ^ r - (((a * x) % p : ℕ) : ℚ) ^ r -
              (r : ℚ) * (p : ℚ) * (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)) =
          ((a : ℚ) ^ r - 1) * (∑ x ∈ Finset.range p, (x : ℚ) ^ r) -
          (r : ℚ) * (p : ℚ) * Srem := by
        sum_ring [Srem, hreidx, hsum_icc]
      rw [hsum_simp] at hsum_bin
      -- Replace `∑ x^r` by `p * B_r` modulo `p ^ (v + 2)`
      have hsub_faul : PDivBy p (v + 2)
          (((a : ℚ) ^ r - 1) * (∑ x ∈ Finset.range p, (x : ℚ) ^ r - (p : ℚ) * bernoulliQ r)) := by
        have ha_int : PDivBy p 0 ((a : ℚ) ^ r - 1) := by
          simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one] using
            pDivBy_intCast hp ((a : ℤ) ^ r - 1)
        simpa using pDivBy_mul hp ha_int hsum_div
      have hcomb := pDivBy_sub hp hsum_bin hsub_faul
      have hcomb_eq : ((a : ℚ) ^ r - 1) * (∑ x ∈ Finset.range p, (x : ℚ) ^ r) -
            (r : ℚ) * (p : ℚ) * Srem -
          ((a : ℚ) ^ r - 1) * (∑ x ∈ Finset.range p, (x : ℚ) ^ r - (p : ℚ) * bernoulliQ r) =
          (r : ℚ) * (p : ℚ) * (((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - Srem) := by
        have hrne : (r : ℚ) ≠ 0 := by positivity
        field_simp [hrne]
        ring
      rw [hcomb_eq] at hcomb
      -- Cancel `r * p = (r / p^v) * p^(v + 1)`
      set r' := r / p ^ v
      have hr'_eq : p ^ v * r' = r := Nat.mul_div_cancel' hpv_dvd
      have hnr' : ¬ (p : ℤ) ∣ (r' : ℤ) := fun hd =>
        Nat.not_dvd_ordCompl hp hr_pos.ne' (Int.natCast_dvd_natCast.mp hd)
      have hrp_eq : (r : ℚ) * (p : ℚ) = (p : ℚ) ^ (v + 1) * ((r' : ℤ) : ℚ) := by
        rw [← hr'_eq]
        push_cast
        rw [pow_succ]
        ring
      rw [hrp_eq, mul_assoc] at hcomb
      have hcancel2 := pDivBy_cancel_int hp hnr' (pDivBy_cancel_pow (e := 1) (d := v + 1) hp
        (by rwa [show 1 + (v + 1) = v + 2 by omega]))
      -- Replace `((a * x) % p) ^ (r - 1)` by `(a * x) ^ (r - 1)` mod `p`
      have hrem_diff : PDivBy p 1 (Srem - (a : ℚ) ^ (r - 1) * Sx) := by
        dsimp only [Srem, Sx]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine pDivBy_sum hp _ _ fun x _ => ?_
        have hmod : (p : ℤ) ∣ (((a * x) % p : ℕ) : ℤ) - ((a * x : ℕ) : ℤ) := by
          refine ⟨-(((a * x) / p : ℕ) : ℤ), ?_⟩
          have hZ := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod (a * x) p)
          rw [Nat.cast_add, Nat.cast_mul] at hZ
          linarith
        refine pDivBy_one_of_int_dvd hp
          (dvd_mul_of_dvd_left (dvd_trans hmod (sub_dvd_pow_sub_pow _ _ (r - 1)))
            (((a * x) / p : ℕ) : ℤ)) ?_
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
          mul_pow]
        ring
      have hfinal := pDivBy_add hp hcancel2 hrem_diff
      rwa [show ((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - Srem +
          (Srem - (a : ℚ) ^ (r - 1) * Sx) =
          ((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - (a : ℚ) ^ (r - 1) * Sx by ring]
        at hfinal
    -- Choose primitive root `a` mod `p` so `¬ p ∣ a ^ r - 1`, giving `PDivBy p 0 (B_r / r)`
    have hint_Br : PDivBy p 0 (bernoulliQ r / (r : ℚ)) := by
      obtain ⟨a, _, _, hcop, hna⟩ := exists_primitive_root_not_dvd hp hndvd
      let Sx : ℚ := ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)
      have hv0 := pDivBy_of_le (by omega : 0 ≤ 1) (hvoronoi_of_cop a hcop)
      have hsum_int : PDivBy p 0 ((a : ℚ) ^ (r - 1) * Sx) :=
        pDivBy_mul hp (by simpa using pDivBy_natCast hp (a ^ (r - 1)))
          (pDivBy_sum hp _ _ fun x _ => by
            simpa only [Nat.cast_mul, Nat.cast_pow] using
              pDivBy_natCast hp (x ^ (r - 1) * ((a * x) / p)))
      have hprod := pDivBy_add hp hv0 hsum_int
      rw [show ((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - (a : ℚ) ^ (r - 1) * Sx +
          (a : ℚ) ^ (r - 1) * Sx = (((a : ℤ) ^ r - 1 : ℤ) : ℚ) * (bernoulliQ r / (r : ℚ)) by
        push_cast; ring] at hprod
      exact pDivBy_cancel_int hp hna hprod
    exact ⟨hint_Br, hvoronoi_of_cop⟩

/-- **J. C. Adams's theorem (1878) and prime-modulus `mod p` G. F. Voronoi congruence (1889):**
for every prime `p`, every `k ≥ 1` with `¬ (p - 1) ∣ 2 * k` (including when `p ∣ 2 * k`), and
every `a` coprime to `p`, `bernoulliQ (2 * k) / (2 * k)` is `p`-integral
(`p ^ v ∣ 2 * k → p ^ v ∣ num(B_{2k})`) and satisfies the prime-modulus Voronoi congruence
`(a^{2k} - 1) B_{2k} / (2k) ≡ a^{2k - 1} ∑_{x=1}^{p-1} x^{2k - 1} ⌊a x / p⌋ (mod p)`. -/
theorem adams_and_voronoi_mod_prime_bernoulli_congruence {p k a : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hndvd : ¬ (p - 1) ∣ 2 * k) (hcop : Nat.Coprime a p) :
    ¬ p ∣ (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)).den ∧
    (∀ v : ℕ, p ^ v ∣ 2 * k → ((p ^ v : ℕ) : ℤ) ∣ (bernoulliQ (2 * k)).num) ∧
    (p : ℤ) ∣
      (((a : ℚ) ^ (2 * k) - 1) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) -
        (a : ℚ) ^ (2 * k - 1) *
          ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (2 * k - 1) * (((a * x) / p : ℕ) : ℚ)).num ∧
    ¬ p ∣
      (((a : ℚ) ^ (2 * k) - 1) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) -
        (a : ℚ) ^ (2 * k - 1) *
          ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (2 * k - 1) * (((a * x) / p : ℕ) : ℚ)).den := by
  have hp5 : 5 ≤ p := by
    have hp_ge2 := hp.two_le
    have hp2 : p ≠ 2 := fun h2 => hndvd (by rw [h2]; exact one_dvd _)
    have hp3 : p ≠ 3 := fun h3 => hndvd (h3 ▸ ⟨k, rfl⟩)
    have hp4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp) (by decide)
    omega
  obtain ⟨hint, hvor⟩ := faulhaber_p_sum_congr hp hp5 k hk hndvd
  have hv := hvor a hcop
  refine ⟨hint.left, ?_, by simpa [pow_one] using hv.right, hv.left⟩
  intro v hpv
  have hmul : bernoulliQ (2 * k) =
      ((2 * k : ℕ) : ℚ) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) := by
    have hne : ((2 * k : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hne]
  have hd : PDivBy p v (bernoulliQ (2 * k)) := by
    rw [hmul]
    simpa using pDivBy_mul hp (pDivBy_natCast_of_pow_dvd hp hpv) hint
  exact hd.right

/-- **E. E. Kummer's `mod p` congruence (1851, zero `p`-adics):** for every prime `p` and all
`k, m ≥ 1` with `¬ (p - 1) ∣ 2 * k` and `2 * k ≡ 2 * m [MOD (p - 1)]`, both
`bernoulliQ (2 * k) / (2 * k)` and `bernoulliQ (2 * m) / (2 * m)` are `p`-integral and their
difference `r` satisfies `(p : ℤ) ∣ r.num ∧ ¬ p ∣ r.den`. -/
theorem kummer_bernoulli_congruence {p k m : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hndvd : ¬ (p - 1) ∣ 2 * k)
    (hmod : 2 * k ≡ 2 * m [MOD (p - 1)]) :
    ¬ p ∣ (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)).den ∧
    ¬ p ∣ (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)).den ∧
    (p : ℤ) ∣
      (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ) -
        bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)).num ∧
    ¬ p ∣
      (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ) -
        bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)).den := by
  have hndvd_m : ¬ (p - 1) ∣ 2 * m := fun hd =>
    hndvd ((Nat.ModEq.dvd_iff hmod (dvd_refl (p - 1))).mpr hd)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_pos, ha_lt, hcop, hna⟩ := exists_primitive_root_not_dvd hp hndvd
  obtain ⟨hk_den, _, hk_num, hk_vden⟩ :=
    adams_and_voronoi_mod_prime_bernoulli_congruence hp hk hndvd hcop
  obtain ⟨hm_den, _, hm_num, hm_vden⟩ :=
    adams_and_voronoi_mod_prime_bernoulli_congruence hp hm hndvd_m hcop
  let Sk : ℚ := (a : ℚ) ^ (2 * k - 1) *
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (2 * k - 1) * (((a * x) / p : ℕ) : ℚ)
  let Sm : ℚ := (a : ℚ) ^ (2 * m - 1) *
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (2 * m - 1) * (((a * x) / p : ℕ) : ℚ)
  have hvk : PDivBy p 1 (((a : ℚ) ^ (2 * k) - 1) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) - Sk) :=
    ⟨hk_vden, by simpa [pow_one] using hk_num⟩
  have hvm : PDivBy p 1 (((a : ℚ) ^ (2 * m) - 1) * (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)) - Sm) :=
    ⟨hm_vden, by simpa [pow_one] using hm_num⟩
  -- Helper: if `e₁ ≡ e₂ [MOD (p - 1)]` and `¬ p ∣ c`, then `p ∣ c ^ e₁ - c ^ e₂`
  have hpow_congr : ∀ {c e₁ e₂ : ℕ}, 0 < c → c < p → e₁ ≡ e₂ [MOD (p - 1)] →
      (p : ℤ) ∣ (c : ℤ) ^ e₁ - (c : ℤ) ^ e₂ := by
    intro c e₁ e₂ hc1 hc2 he
    have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd hc1 ((ZMod.natCast_eq_zero_iff c p).mp h0)
      omega
    have hpow_mod : ∀ e : ℕ, (c : ZMod p) ^ e = (c : ZMod p) ^ (e % (p - 1)) := fun e => by
      conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hc_ne, one_pow, one_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
      push_cast
      rw [hpow_mod e₁, hpow_mod e₂, (he : e₁ % (p - 1) = e₂ % (p - 1)), sub_self])
  have hmod1 : 2 * k - 1 ≡ 2 * m - 1 [MOD (p - 1)] :=
    Nat.ModEq.add_right_cancel' 1 (by
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)])
  -- The Voronoi RHS sums agree mod `p`
  have hrhs_diff : PDivBy p 1 (Sk - Sm) := by
    dsimp only [Sk, Sm]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine pDivBy_sum hp _ _ fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    have hax_d : (p : ℤ) ∣
        ((a : ℤ) ^ (2 * k - 1) * (x : ℤ) ^ (2 * k - 1) -
          (a : ℤ) ^ (2 * m - 1) * (x : ℤ) ^ (2 * m - 1)) * (((a * x) / p : ℕ) : ℤ) := by
      refine dvd_mul_of_dvd_left ?_ _
      rw [show (a : ℤ) ^ (2 * k - 1) * (x : ℤ) ^ (2 * k - 1) -
          (a : ℤ) ^ (2 * m - 1) * (x : ℤ) ^ (2 * m - 1) =
          ((a : ℤ) ^ (2 * k - 1) - (a : ℤ) ^ (2 * m - 1)) * (x : ℤ) ^ (2 * k - 1) +
          (a : ℤ) ^ (2 * m - 1) * ((x : ℤ) ^ (2 * k - 1) - (x : ℤ) ^ (2 * m - 1)) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (hpow_congr ha_pos ha_lt hmod1) _)
        (dvd_mul_of_dvd_right (hpow_congr (by omega) (by omega) hmod1) _)
    exact pDivBy_one_of_int_dvd hp hax_d (by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
      ring)
  -- Also `(a^(2k) - a^(2m)) * (B_{2m} / (2m))` is divisible by `p`
  have ha_pow_diff : PDivBy p 1
      (((a : ℚ) ^ (2 * k) - (a : ℚ) ^ (2 * m)) * (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ))) :=
    pDivBy_mul hp
      (pDivBy_one_of_int_dvd hp (hpow_congr ha_pos ha_lt hmod) (by push_cast; ring))
      (⟨hm_den, by simp⟩ : PDivBy p 0 _)
  have hcomb3 := pDivBy_sub hp (pDivBy_add hp (pDivBy_sub hp hvk hvm) hrhs_diff) ha_pow_diff
  rw [show (((a : ℚ) ^ (2 * k) - 1) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) - Sk) -
        (((a : ℚ) ^ (2 * m) - 1) * (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)) - Sm) +
        (Sk - Sm) -
        ((a : ℚ) ^ (2 * k) - (a : ℚ) ^ (2 * m)) * (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)) =
      (((a : ℤ) ^ (2 * k) - 1 : ℤ) : ℚ) *
        (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ) - bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)) by
    push_cast; ring] at hcomb3
  have hres := pDivBy_cancel_int hp hna hcomb3
  exact ⟨hk_den, hm_den, by simpa [pow_one] using hres.right, hres.left⟩

end Cslib.Combinatorics.StirlingBellBernoulli
