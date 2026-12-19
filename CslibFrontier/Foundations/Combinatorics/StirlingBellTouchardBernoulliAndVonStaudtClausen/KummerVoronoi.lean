/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.Bernoulli
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.VonStaudtClausen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Zero-`p`-adic Voronoi (1889), Adams (1878), and Kummer (1851) congruences

Develops elementary rational `p`-divisibility (`PDivBy`) without `Real`, `Complex`, or `p`-adic
numbers, and establishes:

* `adams_and_voronoi_mod_prime_bernoulli_congruence`: for every prime `p`, `k ≥ 1` with
  `¬ (p - 1) ∣ 2 * k`, and `a` coprime to `p`, `bernoulliQ (2 * k) / (2 * k)` is `p`-integral
  (Adams 1878) and satisfies the prime-modulus Voronoi congruence (1889).
* `kummer_bernoulli_congruence`: Kummer's (1851) unconditional `mod p` congruence for
  `bernoulliQ (2 * k) / (2 * k)` when `2 * k ≡ 2 * m [MOD (p - 1)]` and `¬ (p - 1) ∣ 2 * k`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

/-! ### Elementary rational `p`-divisibility -/

private def PDivBy (p e : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den ∧ ((p ^ e : ℕ) : ℤ) ∣ q.num

private theorem pDivBy_of_eq_div {p e : ℕ} (hp : p.Prime) {q : ℚ} {n : ℤ} {d : ℕ}
    (hd : 0 < d) (hnd : ¬ p ∣ d) (hnum : ((p ^ e : ℕ) : ℤ) ∣ n)
    (heq : q = (n : ℚ) / (d : ℚ)) : PDivBy p e q := by
  have hdne : (d : ℚ) ≠ 0 := by positivity
  have hcross : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) * (d : ℚ)
        = q * (q.den : ℚ) * (d : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (n : ℚ) / (d : ℚ) * (d : ℚ) * (q.den : ℚ) := by
          rw [heq]
          ring
      _ = (n : ℚ) * (q.den : ℚ) := by rw [div_mul_cancel₀ _ hdne]
  have hcrossZ : q.num * (d : ℤ) = n * (q.den : ℤ) := by exact_mod_cast hcross
  have habs : q.num.natAbs * d = n.natAbs * q.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcrossZ
  have hden_dvd : q.den ∣ d :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by rw [habs, mul_comm]⟩
  have hcop : Nat.Coprime (p ^ e) d := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
  have hpe_dvd : p ^ e ∣ q.num.natAbs * d :=
    habs.symm ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mp hnum) q.den
  exact ⟨fun h => hnd (dvd_trans h hden_dvd),
    Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right hpe_dvd)⟩

private theorem pDivBy_zero {p e : ℕ} (hp : p.Prime) : PDivBy p e 0 :=
  ⟨by simpa using hp.not_dvd_one, by simp⟩

private theorem pDivBy_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : PDivBy p 0 (z : ℚ) :=
  ⟨by simpa using hp.not_dvd_one, by simp⟩

private theorem pDivBy_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : PDivBy p 0 (n : ℚ) :=
  ⟨by simpa using hp.not_dvd_one, by simp⟩

private theorem pDivBy_natCast_of_pow_dvd {p e n : ℕ} (hp : p.Prime) (h : p ^ e ∣ n) :
    PDivBy p e (n : ℚ) :=
  ⟨by simpa using hp.not_dvd_one, by simpa using Int.natCast_dvd_natCast.mpr h⟩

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
    (h1 : PDivBy p e q₁) (h2 : PDivBy p e q₂) : PDivBy p e (q₁ - q₂) :=
  sub_eq_add_neg q₁ q₂ ▸ pDivBy_add hp h1 (pDivBy_neg hp h2)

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

private theorem pDivBy_nat_mul {p e : ℕ} (hp : p.Prime) (m : ℕ) {q : ℚ} (h : PDivBy p e q) :
    PDivBy p e ((m : ℚ) * q) := by
  simpa using pDivBy_mul hp (pDivBy_natCast hp m) h

private theorem pDivBy_cancel_pow {p e d : ℕ} (hp : p.Prime) {q : ℚ}
    (h : PDivBy p (e + d) ((p : ℚ) ^ d * q)) : PDivBy p e q := by
  set r := (p : ℚ) ^ d * q
  obtain ⟨m, hm⟩ := h.right
  have hpne : (p : ℚ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine pDivBy_of_eq_div (n := m * (p ^ e : ℕ)) hp r.den_pos h.left ⟨m, by ring⟩ ?_
  refine mul_left_cancel₀ hpne ?_
  have h1 : (p : ℚ) ^ d * q = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hm, pow_add, Nat.cast_mul] at h1
  push_cast at h1 ⊢
  rw [h1]
  ring

private theorem pDivBy_cancel_int {p e : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    {q : ℚ} (h : PDivBy p e ((u : ℚ) * q)) : PDivBy p e q := by
  set r := (u : ℚ) * q
  set s : ℤ := if 0 ≤ u then 1 else -1
  have hu_ne : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
  have hsu : s * (u.natAbs : ℤ) = u := by
    dsimp only [s]
    split_ifs <;> omega
  have hss : s * s = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hnu : ¬ p ∣ u.natAbs := fun hd => hu (Int.natCast_dvd.mpr hd)
  refine pDivBy_of_eq_div (n := s * r.num) hp (Nat.mul_pos (Int.natAbs_pos.mpr hu_ne) r.den_pos)
    (fun hd => (hp.dvd_mul.mp hd).elim hnu h.left) (dvd_mul_of_dvd_right h.right s) ?_
  have hune : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
  have hsuQ : (s : ℚ) * (u.natAbs : ℚ) = (u : ℚ) := by
    rw [← Int.cast_natCast u.natAbs, ← Int.cast_mul, hsu]
  have hssQ : (s : ℚ) * (s : ℚ) = 1 := by
    rw [← Int.cast_mul, hss, Int.cast_one]
  have habsne : (u.natAbs : ℚ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hune ?_
  change r = (u : ℚ) * (((s * r.num : ℤ) : ℚ) / ((u.natAbs * r.den : ℕ) : ℚ))
  conv_lhs => rw [← Rat.num_div_den r]
  push_cast
  rw [← hsuQ]
  field_simp [habsne]
  linear_combination (r.num : ℚ) * (hssQ.symm)

private theorem pDivBy_one_of_int_dvd {p : ℕ} {q : ℚ} {n : ℤ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ n) (hq : q = (n : ℚ)) : PDivBy p 1 q :=
  pDivBy_of_eq_div (n := n) hp one_pos hp.not_dvd_one (by simpa [pow_one] using hdvd)
    (by simpa [div_one] using hq)

private theorem pDivBy_nat_div_nat {p v r j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hpv : p ^ v ∣ r) (huv : j.factorization p ≤ v) :
    PDivBy p (v - j.factorization p) ((r : ℚ) / (j : ℚ)) := by
  set u := j.factorization p
  have hpu_j : p ^ u ∣ j := Nat.ordProj_dvd j p
  have hpu_r : p ^ u ∣ r := dvd_trans (Nat.pow_dvd_pow p huv) hpv
  set j' := j / p ^ u
  set r' := r / p ^ u
  have hj'_eq : p ^ u * j' = j := Nat.mul_div_cancel' hpu_j
  have hr'_eq : p ^ u * r' = r := Nat.mul_div_cancel' hpu_r
  have hj'_pos : 0 < j' := Nat.div_pos (Nat.le_of_dvd hj hpu_j) (pow_pos hp.pos u)
  have hpvu : p ^ (v - u) ∣ r' := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos u)).mp (by
    rw [← pow_add, Nat.add_sub_of_le huv, hr'_eq]
    exact hpv)
  refine pDivBy_of_eq_div (n := (r' : ℤ)) hp hj'_pos
    (Nat.not_dvd_ordCompl hp hj.ne') (Int.natCast_dvd_natCast.mpr hpvu) ?_
  rw [← hr'_eq, ← hj'_eq]
  push_cast
  have hpune : (p : ℚ) ^ u ≠ 0 := pow_ne_zero u (Nat.cast_ne_zero.mpr hp.ne_zero)
  field_simp [hpune]

private theorem pDivBy_pow_div_nat {p a t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hle : t.factorization p ≤ a) :
    PDivBy p (a - t.factorization p) ((p : ℚ) ^ a / (t : ℚ)) := by
  simpa only [Nat.cast_pow] using pDivBy_nat_div_nat hp ht (dvd_refl (p ^ a)) hle

/-! ### Valuation bounds and primitive roots -/

private theorem pow_dvd_ge_add_four {p w n : ℕ} (hp5 : 5 ≤ p) (hw : 1 ≤ w) (hn : 0 < n)
    (hdvd : p ^ w ∣ n) : w + 4 ≤ n := by
  have h5 : w + 4 ≤ 5 ^ w := by
    clear hdvd
    induction w with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ m' =>
        have := ih (by omega)
        rw [pow_succ]
        omega
  exact h5.trans ((Nat.pow_le_pow_left hp5 w).trans (Nat.le_of_dvd hn hdvd))

private theorem sub_factorization_ge {p t c : ℕ} (hp5 : 5 ≤ p) (hc0 : 1 ≤ c) (hc : c ≤ 4)
    (ht : c ≤ t) : c ≤ t - t.factorization p := by
  by_cases hw : t.factorization p = 0
  · omega
  · have := pow_dvd_ge_add_four hp5 (by omega : 1 ≤ t.factorization p) (by omega)
      (Nat.ordProj_dvd t p)
    omega

private theorem pDivBy_pow_pred_div_of_pow_dvd {p w t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 3 ≤ t) (hdvd : p ^ w ∣ t - 1) :
    PDivBy p (w + 2) ((p : ℚ) ^ (t - 1) / (t : ℚ)) := by
  by_cases hw : w = 0
  · rw [hw, zero_add]
    have h3 := sub_factorization_ge hp5 (by omega) (by omega) ht
    exact pDivBy_of_le (by omega) (pDivBy_pow_div_nat hp (by omega) (by omega))
  · have hnt : ¬ p ∣ t := fun hpt => by
      have hp_t1 : p ∣ t - 1 := dvd_trans (dvd_pow_self p hw) hdvd
      exact hp.not_dvd_one ((Nat.dvd_add_right hp_t1).mp
        (show p ∣ (t - 1) + 1 by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]))
    have hwt : t.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnt
    have ht1_ge := pow_dvd_ge_add_four hp5 (by omega : 1 ≤ w) (by omega) hdvd
    have hpt := pDivBy_pow_div_nat hp (by omega) (by omega : t.factorization p ≤ t - 1)
    rw [hwt, Nat.sub_zero] at hpt
    exact pDivBy_of_le (by omega) hpt

private theorem nat_choose_rat_eq_mul_pred_div {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    (r.choose j : ℚ) = (r : ℚ) * ((r - 1).choose (j - 1) : ℚ) / (j : ℚ) := by
  have hjne : (j : ℚ) ≠ 0 := by positivity
  have hmc_nat : r * (r - 1).choose (j - 1) = r.choose j * j := by
    simpa [Nat.sub_add_cancel hr, Nat.sub_add_cancel hj] using
      Nat.add_one_mul_choose_eq (r - 1) (j - 1)
  have hmc : (r.choose j : ℚ) * (j : ℚ) = (r : ℚ) * ((r - 1).choose (j - 1) : ℚ) := by
    exact_mod_cast hmc_nat.symm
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
    exact g.ne_zero
      (by rw [← ZMod.natCast_zmod_val g.val, show g.val.val = 0 by omega, Nat.cast_zero])
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd ha_pos hd
    omega).symm
  have hna : ¬ (p : ℤ) ∣ ((a : ℤ) ^ r - 1) := by
    intro hd
    have h0 : ((((a : ℤ) ^ r - 1 : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0
    rw [ZMod.natCast_zmod_val g.val, sub_eq_zero] at h0
    exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h0)))
  exact ⟨a, ha_pos, ha_lt, hcop, hna⟩

/-! ### Decomposed Faulhaber-to-Voronoi pipeline -/

private def voronoiSum (p r a : ℕ) : ℚ :=
  (a : ℚ) ^ (r - 1) *
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)

private def voronoiDiff (p r a : ℕ) : ℚ :=
  ((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - voronoiSum p r a

private theorem faulhaber_sum_pow_p_sub_mul_bernoulliQ (r p : ℕ) :
    ∑ x ∈ Finset.range p, (x : ℚ) ^ r - (p : ℚ) * bernoulliQ r =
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
    have hch : (r.choose j : ℚ) * ((r + 1 : ℕ) : ℚ) =
        ((r + 1).choose j : ℚ) * ((r + 1 - j : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq r j
    rw [← mul_div_assoc, eq_div_iff hsub_ne]
    linear_combination -(bernoulliQ j * (p : ℚ) ^ (r + 1 - j)) * hch
  rw [hterm] at hf
  exact mul_left_cancel₀ hr1_ne (by linarith)

private theorem pDivBy_p_mul_bernoulliQ_even {p k' : ℕ} (hp : p.Prime) (hk' : 1 ≤ k') :
    PDivBy p 0 ((p : ℚ) * bernoulliQ (2 * k')) := by
  have hsqf : Squarefree (bernoulliQ (2 * k')).den := (von_staudt_clausen hk').right.right.left
  by_cases hpd : p ∣ (bernoulliQ (2 * k')).den
  · set d' := (bernoulliQ (2 * k')).den / p
    have hd'_eq : p * d' = (bernoulliQ (2 * k')).den := Nat.mul_div_cancel' hpd
    have hd'_pos : 0 < d' :=
      Nat.div_pos (Nat.le_of_dvd (bernoulliQ (2 * k')).den_pos hpd) hp.pos
    have hnd' : ¬ p ∣ d' := fun hd =>
      (Nat.squarefree_iff_prime_squarefree.mp hsqf) p hp (hd'_eq ▸ mul_dvd_mul_left p hd)
    refine pDivBy_of_eq_div (n := (bernoulliQ (2 * k')).num) hp hd'_pos hnd' (by simp) ?_
    conv_lhs => rw [← Rat.num_div_den (bernoulliQ (2 * k'))]
    rw [← hd'_eq]
    push_cast
    have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [hpne]
  · exact pDivBy_nat_mul hp p (⟨hpd, by simp⟩ : PDivBy p 0 (bernoulliQ (2 * k')))

private theorem faulhaber_p_even_term_pDivBy {p k j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj_ge2 : 2 ≤ j) (hj_lt : j < 2 * k) (hjeven : j % 2 = 0)
    (hih_all : ∀ k' < k, 1 ≤ k' → ¬ (p - 1) ∣ 2 * k' →
      PDivBy p 0 (bernoulliQ (2 * k') / ((2 * k' : ℕ) : ℚ))) :
    PDivBy p ((2 * k).factorization p + 2)
      (((2 * k).choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ (2 * k + 1 - j) /
        ((2 * k + 1 - j : ℕ) : ℚ)) := by
  set r := 2 * k
  set v := r.factorization p
  set t := r + 1 - j
  have hpv_dvd : p ^ v ∣ r := Nat.ordProj_dvd r p
  have ht_ge3 : 3 ≤ t := by omega
  have hchoose := nat_choose_rat_eq_mul_pred_div (by omega : 1 ≤ r) (by omega : 1 ≤ j)
  set k' := j / 2
  have hj_eq : j = 2 * k' := by omega
  by_cases hndvd_j : ¬ (p - 1) ∣ j
  · have hih : PDivBy p 0 (bernoulliQ j / (j : ℚ)) :=
      hj_eq ▸ hih_all k' (by omega) (by omega) (hj_eq ▸ hndvd_j)
    have hrew : (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ t / (t : ℚ) =
        ((r - 1).choose (j - 1) : ℚ) *
          ((bernoulliQ j / (j : ℚ)) * ((r : ℚ) * ((p : ℚ) ^ t / (t : ℚ)))) := by
      rw [hchoose]
      ring
    have ht_sub3 := sub_factorization_ge hp5 (by omega) (by omega) ht_ge3
    rw [hrew]
    exact pDivBy_nat_mul hp _ (pDivBy_of_le (by omega) (pDivBy_mul hp hih
      (pDivBy_mul hp (pDivBy_natCast_of_pow_dvd hp hpv_dvd)
        (pDivBy_pow_div_nat hp (by omega) (by omega)))))
  · have hpBj : PDivBy p 0 ((p : ℚ) * bernoulliQ j) :=
      hj_eq ▸ pDivBy_p_mul_bernoulliQ_even hp (by omega)
    set u := j.factorization p
    have hpu_dvd : p ^ u ∣ j := Nat.ordProj_dvd j p
    have hpt_split : (p : ℚ) ^ t = (p : ℚ) * (p : ℚ) ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ']
    by_cases huv : u ≤ v
    · have hrew : (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ t / (t : ℚ) =
          ((r - 1).choose (j - 1) : ℚ) *
            (((p : ℚ) * bernoulliQ j) * (((r : ℚ) / (j : ℚ)) * ((p : ℚ) ^ (t - 1) / (t : ℚ)))) := by
        rw [hchoose, hpt_split]
        ring
      have hpu_t1 : p ^ u ∣ t - 1 := (show t - 1 = r - j by omega) ▸
        Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow p huv) hpv_dvd) hpu_dvd
      rw [hrew]
      exact pDivBy_nat_mul hp _ (pDivBy_of_le (by omega) (pDivBy_mul hp hpBj
        (pDivBy_mul hp (pDivBy_nat_div_nat hp (by omega : 0 < j) hpv_dvd huv)
          (pDivBy_pow_pred_div_of_pow_dvd hp hp5 ht_ge3 hpu_t1))))
    · have hrew : (r.choose j : ℚ) * bernoulliQ j * (p : ℚ) ^ t / (t : ℚ) =
          (r.choose j : ℚ) * (((p : ℚ) * bernoulliQ j) * ((p : ℚ) ^ (t - 1) / (t : ℚ))) := by
        rw [hpt_split]
        ring
      have hpv_t1 : p ^ v ∣ t - 1 := (show t - 1 = r - j by omega) ▸
        Nat.dvd_sub hpv_dvd (dvd_trans (Nat.pow_dvd_pow p (by omega)) hpu_dvd)
      rw [hrew]
      exact pDivBy_nat_mul hp _ (pDivBy_of_le (by omega) (pDivBy_mul hp hpBj
        (pDivBy_pow_pred_div_of_pow_dvd hp hp5 ht_ge3 hpv_t1)))

private theorem faulhaber_p_sum_pDivBy {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hih_all : ∀ k' < k, 1 ≤ k' → ¬ (p - 1) ∣ 2 * k' →
      PDivBy p 0 (bernoulliQ (2 * k') / ((2 * k' : ℕ) : ℚ))) :
    PDivBy p ((2 * k).factorization p + 2)
      (∑ x ∈ Finset.range p, (x : ℚ) ^ (2 * k) - (p : ℚ) * bernoulliQ (2 * k)) := by
  set r := 2 * k
  set v := r.factorization p
  have hpv_dvd : p ^ v ∣ r := Nat.ordProj_dvd r p
  rw [faulhaber_sum_pow_p_sub_mul_bernoulliQ]
  refine pDivBy_sum hp _ _ fun j hj => ?_
  have hj_lt : j < r := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.choose_zero_right, Nat.cast_one, bernoulliQ_zero_one_and_recurrence.left,
      mul_one, one_mul, Nat.sub_zero]
    rw [pow_succ', mul_div_assoc]
    exact pDivBy_nat_mul hp p
      (pDivBy_pow_pred_div_of_pow_dvd hp hp5 (by omega : 3 ≤ r + 1) (by simpa using hpv_dvd))
  · by_cases hj1 : j = 1
    · subst hj1
      rw [show r + 1 - 1 = r by omega, Nat.choose_one_right,
        bernoulliQ_zero_one_and_recurrence.right.left]
      have hrne : (r : ℚ) ≠ 0 := by positivity
      rw [show (r : ℚ) * (-1 / 2) * (p : ℚ) ^ r / (r : ℚ) = (-1 / 2) * (p : ℚ) ^ r by
        field_simp [hrne]]
      have hhalf : PDivBy p 0 (-1 / 2 : ℚ) := pDivBy_of_eq_div (n := -1) hp two_pos
        (fun h => by
          have := Nat.le_of_dvd two_pos h
          omega) (by simp) (by norm_num)
      have hrv := sub_factorization_ge hp5 (c := 2) (by omega) (by omega) (by omega : 2 ≤ r)
      simpa using pDivBy_mul hp hhalf
        (pDivBy_of_le (e₂ := r) (by omega)
          (by simpa using pDivBy_natCast_of_pow_dvd hp (dvd_refl (p ^ r))))
    · by_cases hodd : j % 2 = 1
      · rw [show j = 2 * (j / 2) + 1 by omega, bernoulliQ_odd_eq_zero (by omega),
          mul_zero, zero_mul, zero_div]
        exact pDivBy_zero hp
      · exact faulhaber_p_even_term_pDivBy hp hp5 (by omega) hj_lt (by omega) hih_all

private theorem sum_range_mod_pow_eq {p r a : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p) :
    ∑ x ∈ Finset.range p, (((a * x) % p : ℕ) : ℚ) ^ r =
      ∑ x ∈ Finset.range p, (x : ℚ) ^ r := by
  have : Fact p.Prime := ⟨hp⟩
  have ha_ne : (a : ZMod p) ≠ 0 := fun h0 =>
    hp.not_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp h0) (dvd_refl p))
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let e : ZMod (p' + 1) ≃ ZMod (p' + 1) :=
    { toFun := fun x => (a : ZMod (p' + 1)) * x
      invFun := fun x => (a : ZMod (p' + 1))⁻¹ * x
      left_inv := fun x => by simp [ha_ne]
      right_inv := fun x => by simp [ha_ne] }
  have h1 : ∑ x ∈ Finset.range (p' + 1), (((a * x) % (p' + 1) : ℕ) : ℚ) ^ r =
      ∑ x : ZMod (p' + 1), (((a * x.val) % (p' + 1) : ℕ) : ℚ) ^ r :=
    (Fin.sum_univ_eq_sum_range (fun x => (((a * x) % (p' + 1) : ℕ) : ℚ) ^ r) (p' + 1)).symm
  have h2 : ∑ x ∈ Finset.range (p' + 1), (x : ℚ) ^ r =
      ∑ x : ZMod (p' + 1), (x.val : ℚ) ^ r :=
    (Fin.sum_univ_eq_sum_range (fun x => (x : ℚ) ^ r) (p' + 1)).symm
  rw [h1, h2]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change (((a * x.val) % (p' + 1) : ℕ) : ℚ) ^ r = (((a : ZMod (p' + 1)) * x).val : ℚ) ^ r
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem sum_range_eq_sum_Icc_of_zero {p : ℕ} (hp : 1 ≤ p) (f : ℕ → ℚ) (h0 : f 0 = 0) :
    ∑ x ∈ Finset.range p, f x = ∑ x ∈ Finset.Icc 1 (p - 1), f x := by
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), h0, zero_add]

private theorem voronoi_bin_term_pDivBy {p r a x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    PDivBy p (r.factorization p + 2)
      ((a : ℚ) ^ r * (x : ℚ) ^ r - (((a * x) % p : ℕ) : ℚ) ^ r -
        (r : ℚ) * (p : ℚ) * (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)) := by
  set rem := (a * x) % p
  set quo := (a * x) / p
  have hdiv_eq : (a : ℚ) * (x : ℚ) = (p : ℚ) * (quo : ℚ) + (rem : ℚ) := by
    have hQ := congrArg (Nat.cast (R := ℚ)) (Nat.div_add_mod (a * x) p)
    cast_linarith
  have hdiff_eq : (a : ℚ) ^ r * (x : ℚ) ^ r - (rem : ℚ) ^ r -
      (r : ℚ) * (p : ℚ) * (rem : ℚ) ^ (r - 1) * (quo : ℚ) =
      ∑ i ∈ Finset.Icc 2 r, ((p : ℚ) * (quo : ℚ)) ^ i * (rem : ℚ) ^ (r - i) * (r.choose i : ℚ) := by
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
  obtain ⟨hi2, _⟩ := Finset.mem_Icc.mp hi
  have hrew : ((p : ℚ) * (quo : ℚ)) ^ i * (rem : ℚ) ^ (r - i) * (r.choose i : ℚ) =
      ((quo ^ i * rem ^ (r - i) * (r - 1).choose (i - 1) : ℕ) : ℚ) *
        ((r : ℚ) * ((p : ℚ) ^ i / (i : ℚ))) := by
    push_cast
    rw [mul_pow, nat_choose_rat_eq_mul_pred_div (by omega) (by omega)]
    ring
  have hi_sub := sub_factorization_ge hp5 (by omega) (by omega) hi2
  rw [hrew]
  exact pDivBy_nat_mul hp _ (pDivBy_of_le (by omega)
    (pDivBy_mul hp (pDivBy_natCast_of_pow_dvd hp (Nat.ordProj_dvd r p))
      (pDivBy_pow_div_nat hp (by omega) (by omega))))

private theorem voronoi_rem_sub_sum_pDivBy {p r a : ℕ} (hp : p.Prime) :
    PDivBy p 1
      ((∑ x ∈ Finset.Icc 1 (p - 1),
          (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)) -
        voronoiSum p r a) := by
  dsimp only [voronoiSum]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine pDivBy_sum hp _ _ fun x _ => ?_
  have hmod : (p : ℤ) ∣ (((a * x) % p : ℕ) : ℤ) - ((a * x : ℕ) : ℤ) :=
    ⟨-(((a * x) / p : ℕ) : ℤ), by
      have hZ := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod (a * x) p)
      rw [Nat.cast_add, Nat.cast_mul] at hZ
      linarith⟩
  refine pDivBy_one_of_int_dvd hp
    (dvd_mul_of_dvd_left (dvd_trans hmod (sub_dvd_pow_sub_pow _ _ (r - 1)))
      (((a * x) / p : ℕ) : ℤ)) ?_
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, mul_pow]
  ring

private theorem voronoi_of_faulhaber_div {p r a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 2 ≤ r) (hcop : Nat.Coprime a p)
    (hsum_div : PDivBy p (r.factorization p + 2)
      (∑ x ∈ Finset.range p, (x : ℚ) ^ r - (p : ℚ) * bernoulliQ r)) :
    PDivBy p 1 (voronoiDiff p r a) := by
  set v := r.factorization p
  let Srem : ℚ := ∑ x ∈ Finset.Icc 1 (p - 1),
    (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)
  have hsum_icc := sum_range_eq_sum_Icc_of_zero hp.one_le (fun x => (x : ℚ) ^ r)
    (by simp [zero_pow (by omega : r ≠ 0)])
  have hreidx : ∑ x ∈ Finset.Icc 1 (p - 1), (((a * x) % p : ℕ) : ℚ) ^ r =
      ∑ x ∈ Finset.range p, (x : ℚ) ^ r := by
    rw [← sum_range_eq_sum_Icc_of_zero hp.one_le (fun x => (((a * x) % p : ℕ) : ℚ) ^ r)
      (by simp [zero_pow (by omega : r ≠ 0)]), sum_range_mod_pow_eq hp hcop]
  have hsum_bin := pDivBy_sum hp (Finset.Icc 1 (p - 1)) _ fun x _ =>
    voronoi_bin_term_pDivBy (a := a) (x := x) hp hp5 hr
  have hsum_simp : ∑ x ∈ Finset.Icc 1 (p - 1),
        ((a : ℚ) ^ r * (x : ℚ) ^ r - (((a * x) % p : ℕ) : ℚ) ^ r -
          (r : ℚ) * (p : ℚ) * (((a * x) % p : ℕ) : ℚ) ^ (r - 1) * (((a * x) / p : ℕ) : ℚ)) =
      ((a : ℚ) ^ r - 1) * (∑ x ∈ Finset.range p, (x : ℚ) ^ r) - (r : ℚ) * (p : ℚ) * Srem := by
    sum_ring [Srem, hreidx, hsum_icc]
  rw [hsum_simp] at hsum_bin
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
      (p : ℚ) ^ (v + 1) * (((r / p ^ v : ℕ) : ℤ) : ℚ) *
        (((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - Srem) := by
    have hrne : (r : ℚ) ≠ 0 := by positivity
    have hr'_eq : (p : ℚ) ^ v * ((r / p ^ v : ℕ) : ℚ) = (r : ℚ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd r p)]
    have hrp : (p : ℚ) ^ (v + 1) * (((r / p ^ v : ℕ) : ℤ) : ℚ) = (r : ℚ) * (p : ℚ) := by
      rw [Int.cast_natCast, pow_succ]
      linear_combination (p : ℚ) * hr'_eq
    rw [hrp]
    field_simp [hrne]
    ring
  rw [hcomb_eq, mul_assoc] at hcomb
  have hnr' : ¬ (p : ℤ) ∣ ((r / p ^ v : ℕ) : ℤ) := fun hd =>
    Nat.not_dvd_ordCompl hp (by omega) (Int.natCast_dvd_natCast.mp hd)
  have hcancel := pDivBy_cancel_int hp hnr'
    (pDivBy_cancel_pow (e := 1) (d := v + 1) hp (by rwa [show 1 + (v + 1) = v + 2 by omega]))
  have hfinal := pDivBy_add hp hcancel (voronoi_rem_sub_sum_pDivBy (r := r) (a := a) hp)
  rwa [show ((a : ℚ) ^ r - 1) * (bernoulliQ r / (r : ℚ)) - Srem + (Srem - voronoiSum p r a) =
      voronoiDiff p r a by
    dsimp only [voronoiDiff]
    ring] at hfinal

private theorem faulhaber_p_sum_congr {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ k : ℕ, 1 ≤ k → ¬ (p - 1) ∣ 2 * k →
      PDivBy p 0 (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) ∧
      ∀ a : ℕ, Nat.Coprime a p → PDivBy p 1 (voronoiDiff p (2 * k) a) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hndvd
    have hsum_div := faulhaber_p_sum_pDivBy hp hp5 hk fun k' hk' hk'1 hnd =>
      (ih k' hk' hk'1 hnd).left
    have hvor : ∀ a : ℕ, Nat.Coprime a p → PDivBy p 1 (voronoiDiff p (2 * k) a) :=
      fun a hcop => voronoi_of_faulhaber_div hp hp5 (by omega) hcop hsum_div
    refine ⟨?_, hvor⟩
    obtain ⟨a, _, _, hcop, hna⟩ := exists_primitive_root_not_dvd hp hndvd
    have hsum_int : PDivBy p 0 (voronoiSum p (2 * k) a) :=
      pDivBy_mul hp (by simpa using pDivBy_natCast hp (a ^ (2 * k - 1)))
        (pDivBy_sum hp _ _ fun x _ => by
          simpa only [Nat.cast_mul, Nat.cast_pow] using
            pDivBy_natCast hp (x ^ (2 * k - 1) * ((a * x) / p)))
    have hprod := pDivBy_add hp (pDivBy_of_le (by omega : 0 ≤ 1) (hvor a hcop)) hsum_int
    have hprod_eq : voronoiDiff p (2 * k) a + voronoiSum p (2 * k) a =
        (((a : ℤ) ^ (2 * k) - 1 : ℤ) : ℚ) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) := by
      dsimp only [voronoiDiff]
      push_cast
      ring
    rw [hprod_eq] at hprod
    exact pDivBy_cancel_int hp hna hprod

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
    by_contra hlt
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hndvd (one_dvd _)
    · exact hndvd ⟨k, rfl⟩
    · exact absurd hp (by decide)
  obtain ⟨hint, hvor⟩ := faulhaber_p_sum_congr hp hp5 k hk hndvd
  have hv := hvor a hcop
  refine ⟨hint.left, ?_, by simpa [voronoiDiff, voronoiSum, pow_one] using hv.right, hv.left⟩
  intro v hpv
  have hmul : bernoulliQ (2 * k) =
      ((2 * k : ℕ) : ℚ) * (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ)) := by
    have hne : ((2 * k : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hne]
  have hd : PDivBy p v (bernoulliQ (2 * k)) := by
    rw [hmul]
    simpa using pDivBy_mul hp (pDivBy_natCast_of_pow_dvd hp hpv) hint
  exact hd.right

private theorem prime_dvd_pow_sub_pow_of_modEq {p c e₁ e₂ : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime c p) (he : e₁ ≡ e₂ [MOD (p - 1)]) :
    (p : ℤ) ∣ (c : ℤ) ^ e₁ - (c : ℤ) ^ e₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 =>
    hp.not_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff c p).mp h0) (dvd_refl p))
  have hpow_mod : ∀ e : ℕ, (c : ZMod p) ^ e = (c : ZMod p) ^ (e % (p - 1)) := fun e => by
    conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one hc_ne, one_pow, one_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    push_cast
    rw [hpow_mod e₁, hpow_mod e₂, (he : e₁ % (p - 1) = e₂ % (p - 1)), sub_self])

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
  obtain ⟨a, _, _, hcop, hna⟩ := exists_primitive_root_not_dvd hp hndvd
  obtain ⟨hk_den, _, hk_num, hk_vden⟩ :=
    adams_and_voronoi_mod_prime_bernoulli_congruence hp hk hndvd hcop
  obtain ⟨hm_den, _, hm_num, hm_vden⟩ :=
    adams_and_voronoi_mod_prime_bernoulli_congruence hp hm hndvd_m hcop
  have hvk : PDivBy p 1 (voronoiDiff p (2 * k) a) :=
    ⟨hk_vden, by simpa only [pow_one, voronoiDiff, voronoiSum] using hk_num⟩
  have hvm : PDivBy p 1 (voronoiDiff p (2 * m) a) :=
    ⟨hm_vden, by simpa only [pow_one, voronoiDiff, voronoiSum] using hm_num⟩
  have hmod1 : 2 * k - 1 ≡ 2 * m - 1 [MOD (p - 1)] :=
    Nat.ModEq.add_right_cancel' 1 (by
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)])
  have hrhs_diff : PDivBy p 1 (voronoiSum p (2 * k) a - voronoiSum p (2 * m) a) := by
    dsimp only [voronoiSum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine pDivBy_sum hp _ _ fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    have hcop_x : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega : 0 < x) hd
      omega).symm
    refine pDivBy_one_of_int_dvd hp
      (dvd_mul_of_dvd_left (prime_dvd_pow_sub_pow_of_modEq hp (hcop.mul_left hcop_x) hmod1)
        (((a * x) / p : ℕ) : ℤ)) ?_
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, mul_pow]
    ring
  have ha_pow_diff : PDivBy p 1
      (((a : ℚ) ^ (2 * k) - (a : ℚ) ^ (2 * m)) * (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ))) :=
    pDivBy_mul hp
      (pDivBy_one_of_int_dvd hp (prime_dvd_pow_sub_pow_of_modEq hp hcop hmod) (by
        push_cast
        ring))
      (⟨hm_den, by simp⟩ : PDivBy p 0 _)
  have hcomb3 := pDivBy_sub hp (pDivBy_add hp (pDivBy_sub hp hvk hvm) hrhs_diff) ha_pow_diff
  have hcomb3_eq : voronoiDiff p (2 * k) a - voronoiDiff p (2 * m) a +
        (voronoiSum p (2 * k) a - voronoiSum p (2 * m) a) -
        ((a : ℚ) ^ (2 * k) - (a : ℚ) ^ (2 * m)) * (bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)) =
      (((a : ℤ) ^ (2 * k) - 1 : ℤ) : ℚ) *
        (bernoulliQ (2 * k) / ((2 * k : ℕ) : ℚ) - bernoulliQ (2 * m) / ((2 * m : ℕ) : ℚ)) := by
    dsimp only [voronoiDiff]
    push_cast
    ring
  rw [hcomb3_eq] at hcomb3
  have hres := pDivBy_cancel_int hp hna hcomb3
  exact ⟨hk_den, hm_den, by simpa [pow_one] using hres.right, hres.left⟩

end Cslib.Combinatorics.StirlingBellBernoulli
