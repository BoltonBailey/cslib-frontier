/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Meshulam's arithmetic uncertainty bound

Purely arithmetic formalization of Meshulam's finite-abelian-group Fourier uncertainty bound
function `Cslib.ForMathlib.Matrix.meshulamBound n k`, defined for `1 ≤ k < n` as
`min { (n / d₂) * (d₂ / d₁ + 1 - k / d₁) | 1 ≤ d₁ ≤ k ≤ d₂ ≤ n, d₁ ∣ d₂, d₂ ∣ n }`.

This module isolates all number-theoretic and divisor-peeling ingredients needed by
`CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamUncertainty`, without
importing `Field`, `ZMod`, or `Matrix`.

## Main definitions

* `Cslib.ForMathlib.Matrix.meshulamBound`: Meshulam's exact finite-abelian-group uncertainty bound
  function.

## Main results

* `Cslib.ForMathlib.Matrix.meshulamBound_prime`: for prime `p` and `1 ≤ k ≤ p`,
  `meshulamBound p k = p + 1 - k`.
* `Cslib.ForMathlib.Matrix.meshulamBound_dvd`: for every divisor `d ∣ n` with `1 ≤ d`,
  `meshulamBound n d = n / d`.
* `Cslib.ForMathlib.Matrix.le_mul_meshulamBound`: Donoho–Stark product lower bound
  `n ≤ k * meshulamBound n k`.
* `Cslib.ForMathlib.Matrix.meshulamBound_step_le`: prime-quotient quadratic induction step
  `meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m)`.
* `Cslib.ForMathlib.Matrix.exists_prime_step_minimizer`: every value `meshulamBound n k`
  (`1 ≤ k < n`) is attained
  by a prime-ratio divisor pair `(d₁, p * d₁)` with `p` prime.
* `Cslib.ForMathlib.Matrix.peel_prime_step_prod`: peels a prime-step divisor pair
  `p * d₁ ∣ ∏ t, ns t` into
  coordinatewise divisors `ds t ∣ ns t` with a coordinate satisfying `p * ds t₀ ∣ ns t₀`.

## Implementation notes

* The minimum over divisor pairs is implemented via `Finset.fold min n` over the explicit product
  filter `meshulamSet n k`, keeping `meshulamBound` computable and avoiding `sInf` junk values.
* `exists_prime_step_minimizer` chooses a minimizer of minimal quotient `d₂ / d₁`; if `d₂ / d₁`
  were composite `a * b`, splitting at `a * d₁` would yield a strictly smaller quotient with no
  larger objective value.

## References

* R. Meshulam, *An uncertainty inequality for finite abelian groups*, European J. Combin.
  27(1):63-67, 2006 (arXiv:math/0312407v1, Theorem 1.2 p. 2, Proposition 1.4 p. 3; proves the
  consecutive-divisor lower bound `u(n, k)`, which `meshulamBound` refines via divisor chains
  `d₁ ∣ d₂ ∣ n`).
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.Matrix

open scoped BigOperators

section BoundAndBasic

/-- **Divisor-chain finite-abelian-group uncertainty bound** (refining the consecutive-divisor
lower bound `u(n, k)` of Meshulam, 2006, arXiv:math/0312407v1, Theorem 1.2 p. 2,
Proposition 1.4 p. 3, via divisor chains `d₁ ∣ d₂ ∣ n`):
`min { (n / d₂) * (d₂ / d₁ + 1 - k / d₁) | 1 ≤ d₁ ≤ k ≤ d₂ ≤ n, d₁ ∣ d₂, d₂ ∣ n }`. -/
@[expose] def meshulamBound (n k : ℕ) : ℕ :=
  if n = 0 ∨ k = 0 then 0
  else if n ≤ k then 1
  else
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun d =>
      1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n).fold
        min n fun d => (n / d.snd) * (d.snd / d.fst + 1 - k / d.fst)

private def meshulamSet (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun d =>
    1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n

private def meshulamVal (n k : ℕ) (d : ℕ × ℕ) : ℕ :=
  (n / d.snd) * (d.snd / d.fst + 1 - k / d.fst)

private theorem meshulamBound_eq_fold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    meshulamBound n k = (meshulamSet n k).fold min n (meshulamVal n k) := by
  have h0 : ¬ (n = 0 ∨ k = 0) := by omega
  have hle : ¬ (n ≤ k) := by omega
  simp only [meshulamBound, h0, hle, ↓reduceIte]
  rfl

private theorem mem_meshulamSet_of_dvd {n k d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₁)
    (hdk : d₁ ≤ k) (hkd2 : k ≤ d₂) (hd12 : d₁ ∣ d₂) (hd2n : d₂ ∣ n) :
    (d₁, d₂) ∈ meshulamSet n k := by
  have hd2_le : d₂ ≤ n := Nat.le_of_dvd hn hd2n
  have hd1_le : d₁ ≤ d₂ := hdk.trans hkd2
  simp only [meshulamSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, hd1, hdk, hkd2, hd12, hd2n⟩

private theorem one_pair_mem_meshulamSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1, n) ∈ meshulamSet n k :=
  mem_meshulamSet_of_dvd (hk1.trans hkn) le_rfl hk1 hkn (one_dvd n) (dvd_refl n)

private theorem mem_meshulamSet_cond {n k : ℕ} {d : ℕ × ℕ} (hd : d ∈ meshulamSet n k) :
    1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n :=
  (Finset.mem_filter.mp hd).right

private theorem fold_le_meshulamVal {n k : ℕ} {d : ℕ × ℕ} (hd : d ∈ meshulamSet n k) :
    (meshulamSet n k).fold min n (meshulamVal n k) ≤ meshulamVal n k d :=
  (Finset.fold_min_le _).mpr (Or.inr ⟨d, hd, le_rfl⟩)

private theorem meshulamBound_le_val {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {d : ℕ × ℕ} (hd : d ∈ meshulamSet n k) :
    meshulamBound n k ≤ meshulamVal n k d :=
  meshulamBound_eq_fold hk1 hkn ▸ fold_le_meshulamVal hd

private theorem meshulamBound_attained_in_set {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ d ∈ meshulamSet n k, meshulamBound n k = meshulamVal n k d := by
  rw [meshulamBound_eq_fold hk1 hkn]
  have hmem := one_pair_mem_meshulamSet hk1 hkn.le
  rcases (Finset.fold_min_le ((meshulamSet n k).fold min n (meshulamVal n k))).mp le_rfl with
      hinit | ⟨d, hd_mem, hd_le⟩
  · refine ⟨(1, n), hmem, le_antisymm (fold_le_meshulamVal hmem) ?_⟩
    have hval_le : meshulamVal n k (1, n) ≤ n := by
      simp only [meshulamVal, Nat.div_self (by omega : 0 < n), Nat.div_one, one_mul]
      omega
    exact hval_le.trans hinit
  · exact ⟨d, hd_mem, le_antisymm (fold_le_meshulamVal hd_mem) hd_le⟩

private theorem le_mul_meshulamVal {n k : ℕ} {d : ℕ × ℕ} (hd : d ∈ meshulamSet n k) :
    n ≤ k * meshulamVal n k d := by
  obtain ⟨hd1, hdk, hkd2, hd12, hd2n⟩ := mem_meshulamSet_cond hd
  dsimp only [meshulamVal]
  set A := d.snd / d.fst
  set q := n / d.snd
  set c := k / d.fst
  have hA_eq : d.fst * A = d.snd := Nat.mul_div_cancel' hd12
  have hq_eq : d.snd * q = n := Nat.mul_div_cancel' hd2n
  have hc1 : 1 ≤ c := Nat.div_pos hdk hd1
  have hcA : c ≤ A := Nat.div_le_div_right hkd2
  have hquad : A ≤ c * (A + 1 - c) := by
    rw [show A + 1 - c = (A - c) + 1 by omega, mul_add, mul_one]
    exact (Nat.sub_add_cancel hcA).symm.trans_le
      (Nat.add_le_add_right (Nat.le_mul_of_pos_left (A - c) hc1) c)
  calc n = q * (d.fst * A) := by rw [hA_eq, mul_comm q, hq_eq]
    _ ≤ q * (d.fst * (c * (A + 1 - c))) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left d.fst hquad)
    _ = (d.fst * c) * (q * (A + 1 - c)) := by ring
    _ ≤ k * (q * (A + 1 - c)) := Nat.mul_le_mul_right _ (Nat.mul_div_le k d.fst)

/-- For `1 ≤ n ≤ k`, `meshulamBound n k = 1`. -/
theorem meshulamBound_of_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) : meshulamBound n k = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  simp [meshulamBound, hn0, hk0, hnk]

/-- Donoho–Stark product lower bound `n ≤ k * meshulamBound n k` for `1 ≤ k ≤ n`. -/
theorem le_mul_meshulamBound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n ≤ k * meshulamBound n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [meshulamBound_of_le hk1 le_rfl, mul_one]
  · obtain ⟨d, hd_mem, hd_eq⟩ := meshulamBound_attained_in_set hk1 hlt
    rw [hd_eq]
    exact le_mul_meshulamVal hd_mem

/-- For prime `p` and `1 ≤ k ≤ p`, `meshulamBound p k = p + 1 - k`. -/
theorem meshulamBound_prime {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    meshulamBound p k = p + 1 - k := by
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · rw [meshulamBound_of_le hk1 le_rfl]
    omega
  · refine le_antisymm ?_ ?_
    · refine (meshulamBound_le_val hk1 hlt (one_pair_mem_meshulamSet hk1 hlt.le)).trans ?_
      simp [meshulamVal, Nat.div_self hp.pos]
    · rw [meshulamBound_eq_fold hk1 hlt, Finset.le_fold_min]
      refine ⟨by omega, fun d hd => ?_⟩
      obtain ⟨hd1, hdk, hkd2, hd12, hd2p⟩ := mem_meshulamSet_cond hd
      rcases hp.eq_one_or_self_of_dvd d.snd hd2p with hd2_1 | hd2_p
      · have hk_eq1 : k = 1 := by omega
        have hd1_eq1 : d.fst = 1 := by omega
        simp only [meshulamVal, hd2_1, hd1_eq1, hk_eq1, Nat.div_one]
        omega
      · rcases hp.eq_one_or_self_of_dvd d.fst (hd2_p ▸ hd12) with hd1_1 | hd1_p
        · simp [meshulamVal, hd2_p, hd1_1, Nat.div_self hp.pos]
        · omega

/-- When `1 ≤ d` and `d ∣ n`, `meshulamBound n d = n / d`. -/
theorem meshulamBound_dvd {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ∣ n) :
    meshulamBound n d = n / d := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [meshulamBound]
  · rcases eq_or_lt_of_le (Nat.le_of_dvd hnpos hdn) with rfl | hlt
    · rw [meshulamBound_of_le hd1 le_rfl, Nat.div_self hnpos]
    · refine le_antisymm ?_ ?_
      · refine (meshulamBound_le_val hd1 hlt
          (mem_meshulamSet_of_dvd hnpos hd1 le_rfl le_rfl dvd_rfl hdn)).trans ?_
        simp only [meshulamVal, Nat.div_self hd1]
        omega
      · have hmul : d * (n / d) ≤ d * meshulamBound n d :=
          (Nat.mul_div_cancel' hdn).symm ▸ le_mul_meshulamBound hd1 hlt.le
        exact Nat.le_of_mul_le_mul_left hmul hd1

end BoundAndBasic

section InductiveStep

private theorem meshulam_quad {p Q A B c m : ℕ} (hA : A + c = Q + 1) (hB : B + m = p + 1)
    (hA1 : 1 ≤ A) (hBQ : p + 1 ≤ B * (Q + 1)) (hAB : A * B ≤ p + 1) :
    (p + 1 - A * B) * Q ≤ c * m := by
  set a := A - 1
  set d := p + 1 - A * B
  have hA_eq : A = a + 1 := by omega
  have hQ_eq : Q = a + c := by omega
  have hm_eq : m = a * B + d := by
    have : d + A * B = p + 1 := by omega
    rw [hA_eq, add_mul, one_mul] at this
    omega
  have hid : d * Q + a * (B * (Q + 1)) = c * m + a * (p + 1) := by
    rw [← hB, hQ_eq, hm_eq]
    ring
  have hmul := Nat.mul_le_mul_left a hBQ
  omega

private theorem meshulam_win_bound {p Q A B c m e₁ d' k : ℕ}
    (hA : A + c = Q + 1) (hB : B + m = p + 1) (hA1 : 1 ≤ A)
    (hBQ : p + 1 ≤ B * (Q + 1)) (hd'_pos : 0 < d') (hd'k : d' ≤ k)
    (hdiv : e₁ * Q = d') (hcm : e₁ * (c * m) ≤ k) :
    p + 1 - k / d' ≤ A * B := by
  by_cases hpAB : p + 1 ≤ A * B
  · have : 1 ≤ k / d' := Nat.div_pos hd'k hd'_pos
    omega
  · have hkd' : p + 1 - A * B ≤ k / d' := (Nat.le_div_iff_mul_le hd'_pos).mpr <| by
      have hmul_le := Nat.mul_le_mul_left e₁ (meshulam_quad hA hB hA1 hBQ (by omega))
      calc (p + 1 - A * B) * d' = e₁ * ((p + 1 - A * B) * Q) := by
            rw [← hdiv]
            ring
        _ ≤ k := hmul_le.trans hcm
    omega

private theorem meshulam_mul_compl_ge {p Q B m : ℕ} (hB : B + m = p + 1) (hQ : 1 ≤ Q)
    (hlt : ¬ p + 1 ≤ B * (Q + 1)) : p + 1 ≤ m * (Q + 1) := by
  have h1 : B * (Q + 1) + m * (Q + 1) = (p + 1) * (Q + 1) := by rw [← add_mul, hB]
  have h2 : (p + 1) * 2 ≤ (p + 1) * (Q + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem meshulam_quad_step {p Q A B c m t : ℕ}
    (hA : A + c = Q + 1) (hB : B + m = p + 1) (hc1 : 1 ≤ c)
    (hmQ : p + 1 ≤ m * (Q + 1)) (hcmt : c * m ≤ t) :
    Q * (p + 1 - t) ≤ A * B := by
  by_cases hcmp : p + 1 ≤ c * m
  · have h0 : p + 1 - t = 0 := by omega
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · have hle := meshulam_quad (add_comm A c ▸ hA) (add_comm B m ▸ hB) hc1 hmQ (by omega)
    rw [mul_comm _ Q] at hle
    exact (Nat.mul_le_mul_left Q (by omega : p + 1 - t ≤ p + 1 - c * m)).trans hle

/-- Quotient-step quadratic induction inequality for `meshulamBound`: for `1 ≤ m ≤ min p k`,
`meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m)`. -/
theorem meshulamBound_step_le {p d k m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) (hmk : m ≤ k) :
    meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [meshulamBound]
  have hk1 : 1 ≤ k := hm1.trans hmk
  have hp_pos : 0 < p := by omega
  have hpd_pos : 1 ≤ p * d := Nat.mul_pos hp_pos hd
  set s := min d (k / m)
  have hs1 : 1 ≤ s := le_min hd (Nat.div_pos hmk hm1)
  have hsd : s ≤ d := min_le_left d (k / m)
  -- Boundary case 1: `p * d ≤ k`, where `meshulamBound (p * d) k = 1`.
  rcases le_or_gt (p * d) k with hk_ge | hk_lt
  · rw [meshulamBound_of_le hpd_pos hk_ge]
    have hds_pos : 1 ≤ meshulamBound d s := Nat.pos_of_ne_zero fun hz => by
      have hmul := le_mul_meshulamBound hs1 hsd
      rw [hz, mul_zero] at hmul
      omega
    exact Nat.mul_pos hds_pos (by omega)
  · -- Boundary case 2: `s = d`, handled directly by the divisor pair `(d, p * d)`.
    rcases eq_or_lt_of_le hsd with hs_eq_d | hs_lt_d
    · rw [hs_eq_d, meshulamBound_of_le hd le_rfl, one_mul]
      have hdm : d * m ≤ k := (Nat.le_div_iff_mul_le hm1).mp (hs_eq_d ▸ min_le_right d (k / m))
      have hm_le_kd : m ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr (mul_comm m d ▸ hdm)
      refine (meshulamBound_le_val hk1 hk_lt (mem_meshulamSet_of_dvd hpd_pos hd
        ((Nat.le_mul_of_pos_right d hm1).trans hdm) hk_lt.le (dvd_mul_left d p) dvd_rfl)).trans ?_
      simp only [meshulamVal, Nat.div_self hpd_pos, Nat.mul_div_cancel _ hd, one_mul]
      omega
    · -- Main case: `s < d`; lift an optimal divisor pair `e = (e₁, e₂)` for `(d, s)` to `p * d`.
      obtain ⟨e, he_mem, he_eq⟩ := meshulamBound_attained_in_set hs1 hs_lt_d
      rw [he_eq]
      dsimp only [meshulamVal]
      obtain ⟨he1, hes, hse2, he12, he2d⟩ := mem_meshulamSet_cond he_mem
      have hs_val : s = k / m := min_eq_right_of_lt (by omega)
      set qd := d / e.snd with hqd_def
      set Q := e.snd / e.fst with hQ_def
      set c := s / e.fst
      set A := Q + 1 - c
      set B := p + 1 - m
      set t := k / e.fst with ht_def
      rw [mul_assoc]
      have he2_pos : 1 ≤ e.snd := by omega
      have hqd_eq : e.snd * qd = d := Nat.mul_div_cancel' he2d
      have hQ_eq : e.fst * Q = e.snd := Nat.mul_div_cancel' he12
      have hc1 : 1 ≤ c := Nat.div_pos hes he1
      have hcQ : c ≤ Q := Nat.div_le_div_right hse2
      have hQ1 : 1 ≤ Q := hc1.trans hcQ
      have hA1 : 1 ≤ A := by omega
      have hB1 : 1 ≤ B := by omega
      have hcm_e1 : e.fst * (c * m) ≤ k :=
        (mul_assoc e.fst c m ▸ Nat.mul_le_mul_right m (Nat.mul_div_le s e.fst)).trans
          (hs_val ▸ Nat.div_mul_le_self k m)
      have hcm_le_t : c * m ≤ t := (Nat.le_div_iff_mul_le he1).mpr (mul_comm (c * m) e.fst ▸ hcm_e1)
      have he1_le_k : e.fst ≤ k := hes.trans (hs_val ▸ Nat.div_le_self k m)
      have hpe2_pos : 1 ≤ p * e.snd := Nat.mul_pos hp_pos he2_pos
      have hpe1_pos : 1 ≤ p * e.fst := Nat.mul_pos hp_pos he1
      -- If `p * e₂ ≤ k`, the candidate `(p * e₂, p * d)` wins outright.
      by_cases hpe2 : p * e.snd ≤ k
      · refine (meshulamBound_le_val hk1 hk_lt (mem_meshulamSet_of_dvd hpd_pos hpe2_pos hpe2
          hk_lt.le (mul_dvd_mul_left p he2d) dvd_rfl)).trans ?_
        have hkdiv1 : 1 ≤ k / (p * e.snd) := Nat.div_pos hpe2 hpe2_pos
        simp only [meshulamVal, Nat.div_self hpd_pos, Nat.mul_div_mul_left _ _ hp_pos,
          ← hqd_def, one_mul]
        exact (Nat.sub_le_of_le_add (Nat.add_le_add_left hkdiv1 qd)).trans
          (Nat.le_mul_of_pos_right qd (Nat.mul_pos hA1 hB1))
      · -- Otherwise `k < p * e₂`; compare the four lifted candidates
        -- `(e₁, e₂)`, `(e₁, p * e₁)`, `(e₂, p * e₂)`, `(p * e₁, p * e₂)`.
        push Not at hpe2
        have hW3 (he2k : e.snd ≤ k) (hfac : p + 1 - k / e.snd ≤ A * B) :
            meshulamBound (p * d) k ≤ qd * (A * B) := by
          refine (meshulamBound_le_val hk1 hk_lt (mem_meshulamSet_of_dvd hpd_pos he2_pos he2k
            hpe2.le (dvd_mul_left e.snd p) (mul_dvd_mul_left p he2d))).trans ?_
          simpa only [meshulamVal, Nat.mul_div_mul_left _ _ hp_pos, Nat.mul_div_left p he2_pos,
            ← hqd_def] using Nat.mul_le_mul_left qd hfac
        have hW4 (hpe1k : p * e.fst ≤ k) (hfac : Q + 1 - k / (p * e.fst) ≤ A * B) :
            meshulamBound (p * d) k ≤ qd * (A * B) := by
          refine (meshulamBound_le_val hk1 hk_lt (mem_meshulamSet_of_dvd hpd_pos hpe1_pos hpe1k
            hpe2.le (mul_dvd_mul_left p he12) (mul_dvd_mul_left p he2d))).trans ?_
          simpa only [meshulamVal, Nat.mul_div_mul_left _ _ hp_pos, ← hqd_def, ← hQ_def] using
            Nat.mul_le_mul_left qd hfac
        have hW2 (hk_pe1 : k ≤ p * e.fst) (hfac : Q * (p + 1 - t) ≤ A * B) :
            meshulamBound (p * d) k ≤ qd * (A * B) := by
          refine (meshulamBound_le_val hk1 hk_lt (mem_meshulamSet_of_dvd hpd_pos he1 he1_le_k
            hk_pe1 (dvd_mul_left e.fst p) (mul_dvd_mul_left p (dvd_trans he12 he2d)))).trans ?_
          have hdiv1 : d / e.fst = qd * Q := by
            rw [← hqd_eq, ← hQ_eq, mul_assoc, mul_comm Q qd, Nat.mul_div_right _ he1]
          simpa only [meshulamVal, Nat.mul_div_mul_left _ _ hp_pos, hdiv1, Nat.mul_div_left p he1,
            ← ht_def, mul_assoc] using Nat.mul_le_mul_left qd hfac
        have hW1 (hk_e2 : k ≤ e.snd) (hfac : p * (Q + 1 - t) ≤ A * B) :
            meshulamBound (p * d) k ≤ qd * (A * B) := by
          refine (meshulamBound_le_val hk1 hk_lt (mem_meshulamSet_of_dvd hpd_pos he1 he1_le_k hk_e2
            he12 (dvd_trans he2d (dvd_mul_left d p)))).trans ?_
          simpa only [meshulamVal, Nat.mul_div_assoc p he2d, ← hqd_def, ← hQ_def, ← ht_def,
            mul_comm p qd, mul_assoc] using Nat.mul_le_mul_left qd hfac
        have hA_id : A + c = Q + 1 := Nat.sub_add_cancel (hcQ.trans (Nat.le_succ Q))
        have hB_id : B + m = p + 1 := Nat.sub_add_cancel (hmp.trans (Nat.le_succ p))
        have hW3_win (he2k : e.snd ≤ k) (hBQ : p + 1 ≤ B * (Q + 1)) :=
          meshulam_win_bound hA_id hB_id hA1 hBQ he2_pos he2k hQ_eq hcm_e1
        have hW4_win (hpe1k : p * e.fst ≤ k) (hAp : Q + 1 ≤ A * (p + 1)) :
            Q + 1 - k / (p * e.fst) ≤ A * B :=
          mul_comm B A ▸ meshulam_win_bound hB_id hA_id hB1 hAp hpe1_pos hpe1k
            (mul_comm e.fst p) (mul_comm c m ▸ hcm_e1)
        clear_value qd Q c A B t
        by_cases he2k : e.snd ≤ k
        · by_cases hpe1k : p * e.fst ≤ k
          · rcases le_total p Q with hpQ | hQp
            · exact hW3 he2k (hW3_win he2k
                ((by omega : p + 1 ≤ Q + 1).trans (Nat.le_mul_of_pos_left _ hB1)))
            · exact hW4 hpe1k (hW4_win hpe1k
                ((by omega : Q + 1 ≤ p + 1).trans (Nat.le_mul_of_pos_left _ hA1)))
          · push Not at hpe1k
            by_cases hBQ : p + 1 ≤ B * (Q + 1)
            · exact hW3 he2k (hW3_win he2k hBQ)
            · exact hW2 hpe1k.le (meshulam_quad_step hA_id hB_id hc1
                (meshulam_mul_compl_ge hB_id hQ1 hBQ) hcm_le_t)
        · push Not at he2k
          by_cases hpe1k : p * e.fst ≤ k
          · by_cases hAp : Q + 1 ≤ A * (p + 1)
            · exact hW4 hpe1k (hW4_win hpe1k hAp)
            · exact hW1 he2k.le (mul_comm B A ▸ meshulam_quad_step hB_id hA_id hm1
                (meshulam_mul_compl_ge hA_id hp_pos hAp) (mul_comm c m ▸ hcm_le_t))
          · push Not at hpe1k
            by_cases hpcQ : Q + 1 ≤ c * (p + 1)
            · exact hW1 he2k.le (mul_comm B A ▸ meshulam_quad_step hB_id hA_id hm1 hpcQ
                (mul_comm c m ▸ hcm_le_t))
            · have hmQ : p + 1 ≤ m * (Q + 1) :=
                ((Nat.le_mul_of_pos_left _ hc1).trans (by omega : c * (p + 1) ≤ Q + 1)).trans
                  (Nat.le_mul_of_pos_left _ hm1)
              exact hW2 hpe1k.le (meshulam_quad_step hA_id hB_id hc1 hmQ hcm_le_t)

end InductiveStep

section PrimeStepMinimizerAndPeeling

/-- Every `meshulamBound n k` (`1 ≤ k < n`) is attained by a prime-ratio divisor pair
`(d₁, p * d₁)` with `p` prime, `1 ≤ d₁ ≤ k < p * d₁`, and `p * d₁ ∣ n`. -/
theorem exists_prime_step_minimizer {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (d₁ p : ℕ), p.Prime ∧ 1 ≤ d₁ ∧ d₁ ≤ k ∧ k < p * d₁ ∧ p * d₁ ∣ n ∧
      meshulamBound n k = (n / (p * d₁)) * (p + 1 - k / d₁) := by
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := meshulamBound_attained_in_set hk1 hkn
  -- First find an optimal divisor pair with strict upper inequality `k < d.snd`.
  let S_strict : Finset (ℕ × ℕ) :=
    (meshulamSet n k).filter fun d => k < d.snd ∧ meshulamVal n k d = meshulamBound n k
  have hS_nonempty : S_strict.Nonempty := by
    obtain ⟨_, _, hkd02, _, hd02n⟩ := mem_meshulamSet_cond hd₀_mem
    rcases eq_or_lt_of_le hkd02 with hkd_eq | hkd_lt
    · have hk_dvd_n : k ∣ n := hkd_eq ▸ hd02n
      let q := n / k
      have hkq : k * q = n := Nat.mul_div_cancel' hk_dvd_n
      have hq2 : 2 ≤ q := by rcases q with _ | _ | q' <;> omega
      let p₀ := q.minFac
      have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
      obtain ⟨r, hr⟩ := Nat.minFac_dvd q
      have hn_eq : n = p₀ * k * r := by
        rw [← hkq, hr]
        ring
      have hkp₀k : k < p₀ * k := lt_mul_of_one_lt_left hk1 hp₀.one_lt
      have hmem_new := mem_meshulamSet_of_dvd (by omega) hk1 le_rfl hkp₀k.le
        (dvd_mul_left k p₀) ⟨r, hn_eq⟩
      have hval_new : meshulamVal n k (k, p₀ * k) = meshulamBound n k := by
        rw [meshulamBound_dvd hk1 hk_dvd_n]
        simp only [meshulamVal, Nat.mul_div_left p₀ hk1, Nat.div_self hk1, Nat.add_sub_cancel]
        rw [← hkq, hr, Nat.mul_div_right (p₀ * r) hk1,
          show k * (p₀ * r) = p₀ * k * r by ring,
          Nat.mul_div_right r (Nat.mul_pos hp₀.pos hk1), mul_comm]
      exact ⟨(k, p₀ * k), Finset.mem_filter.mpr ⟨hmem_new, hkp₀k, hval_new⟩⟩
    · exact ⟨d₀, Finset.mem_filter.mpr ⟨hd₀_mem, hkd_lt, hd₀_eq.symm⟩⟩
  -- Pick a pair `d ∈ S_strict` minimizing the quotient `p = d.snd / d.fst`.
  obtain ⟨d, hd_S, hd_min⟩ := Finset.exists_min_image S_strict (fun x => x.snd / x.fst) hS_nonempty
  rcases Finset.mem_filter.mp hd_S with ⟨hd_mem, hkd2, hd_val⟩
  obtain ⟨hd1, hdk, _, hd12, hd2n⟩ := mem_meshulamSet_cond hd_mem
  set p := d.snd / d.fst with hp_def
  have hp_mul : p * d.fst = d.snd := mul_comm d.fst p ▸ Nat.mul_div_cancel' hd12
  have hp2 : 2 ≤ p := Nat.lt_of_mul_lt_mul_right <| by
    rw [one_mul, hp_mul]
    exact hdk.trans_lt hkd2
  -- If `p = a * b` were composite, splitting at `d' = a * d.fst` gives a smaller quotient.
  have hp_prime : p.Prime := by
    by_contra hnp
    let a := p.minFac
    have ha_prime : a.Prime := Nat.minFac_prime (by omega)
    have ha_dvd : a ∣ p := Nat.minFac_dvd p
    let b := p / a
    have hab : a * b = p := Nat.mul_div_cancel' ha_dvd
    have ha2 : 2 ≤ a := ha_prime.two_le
    have hb2 : 2 ≤ b := by
      rcases b with _ | _ | b'
      · omega
      · exact absurd ((by omega : a = p) ▸ ha_prime) hnp
      · omega
    let d' := a * d.fst
    have hd'_pos : 0 < d' := Nat.mul_pos ha_prime.pos hd1
    have hd'_div : d' / d.fst = a := Nat.mul_div_left a hd1
    have hd2_eq : d.snd = d' * b := by
      dsimp only [d']
      rw [← hp_mul, ← hab]
      ring
    have hd'_dvd_d2 : d' ∣ d.snd := ⟨b, hd2_eq⟩
    have hcontra_min (x : ℕ × ℕ) (hx_mem : x ∈ meshulamSet n k) (hkx : k < x.snd)
        (hval_le : meshulamVal n k x ≤ meshulamVal n k d) (hquot_lt : x.snd / x.fst < p) :
        False := by
      have hval_eq : meshulamVal n k x = meshulamBound n k :=
        le_antisymm (hval_le.trans_eq hd_val) (meshulamBound_le_val hk1 hkn hx_mem)
      have := hd_min x (Finset.mem_filter.mpr ⟨hx_mem, hkx, hval_eq⟩)
      omega
    by_cases hkd' : k < d'
    · have hmem' := mem_meshulamSet_of_dvd (by omega) hd1 hdk hkd'.le
        (dvd_mul_left d.fst a) (dvd_trans hd'_dvd_d2 hd2n)
      have hval_le : meshulamVal n k (d.fst, d') ≤ meshulamVal n k d := by
        have hnd' : n / d' = n / d.snd * b := by
          conv_lhs => rw [← Nat.mul_div_cancel' hd2n, hd2_eq, mul_assoc]
          rw [Nat.mul_div_right _ hd'_pos, mul_comm, ← hd2_eq]
        simp only [meshulamVal, hnd', hd'_div, ← hp_def, mul_assoc]
        refine Nat.mul_le_mul_left (n / d.snd) ?_
        set qk := k / d.fst
        have hqk1 : 1 ≤ qk := Nat.div_pos hdk hd1
        have hqka : qk < a := Nat.div_lt_of_lt_mul (mul_comm d.fst a ▸ hkd')
        have hb_mul : b * (a + 1 - qk) + b * qk = p + b := by
          rw [← mul_add, Nat.sub_add_cancel (Nat.le_add_right_of_le hqka.le), mul_add, mul_one,
            mul_comm b a, hab]
        have h1 : b * (a + 1 - qk) + (qk - 1) + b ≤ p + b :=
          calc b * (a + 1 - qk) + (qk - 1) + b
              = b * (a + 1 - qk) + ((qk - 1) + b) := add_assoc _ _ _
            _ ≤ b * (a + 1 - qk) + (b * (qk - 1) + b) := Nat.add_le_add_left
                (Nat.add_le_add_right (Nat.le_mul_of_pos_left (qk - 1) (by omega)) b) _
            _ = b * (a + 1 - qk) + b * qk := by rw [← mul_add_one, Nat.sub_add_cancel hqk1]
            _ = p + b := hb_mul
        have h2 := Nat.add_le_add_right (Nat.le_of_add_le_add_right h1) 1
        rw [add_assoc, Nat.sub_add_cancel hqk1] at h2
        exact Nat.le_sub_of_add_le h2
      exact hcontra_min (d.fst, d') hmem' hkd' hval_le (by
        simpa only [hd'_div] using hab ▸ lt_mul_of_one_lt_right ha_prime.pos hb2)
    · push Not at hkd'
      have hmem' := mem_meshulamSet_of_dvd (by omega) hd'_pos hkd' hkd2.le hd'_dvd_d2 hd2n
      have hd2_d' : d.snd / d' = b := by rw [hd2_eq, Nat.mul_div_right _ hd'_pos]
      have hval_le : meshulamVal n k (d', d.snd) ≤ meshulamVal n k d := by
        simp only [meshulamVal, hd2_d', ← hp_def]
        refine Nat.mul_le_mul_left (n / d.snd) ?_
        set qk := k / d.fst
        set q' := k / d'
        have hq'_eq : q' = qk / a := by
          dsimp only [q', qk, d']
          rw [Nat.div_div_eq_div_mul, mul_comm d.fst a]
        have hdiv_qk : a * q' + qk % a = qk := hq'_eq ▸ Nat.div_add_mod qk a
        have hρ_lt : qk % a < a := Nat.mod_lt qk ha_prime.pos
        have hq'_lt_b : q' < b := Nat.div_lt_of_lt_mul (hd2_eq ▸ hkd2)
        have hqk_lt_p : qk < p := Nat.div_lt_of_lt_mul (mul_comm d.fst p ▸ hp_mul ▸ hkd2)
        have hab_split : p = a * q' + a + a * (b - (q' + 1)) := by
          rw [← hab, ← mul_add_one, ← mul_add, Nat.add_sub_cancel' (Nat.add_one_le_of_lt hq'_lt_b)]
        have hle : b + qk ≤ p + q' :=
          calc b + qk = (q' + 1 + (b - (q' + 1))) + (a * q' + qk % a) := by
                rw [Nat.add_sub_cancel' (Nat.add_one_le_of_lt hq'_lt_b), hdiv_qk]
            _ = q' + (a * q' + (qk % a + 1) + (b - (q' + 1))) := by ring
            _ ≤ q' + (a * q' + a + a * (b - (q' + 1))) :=
                Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hρ_lt _)
                  (Nat.le_mul_of_pos_left _ ha_prime.pos)) _
            _ = p + q' := by rw [← hab_split, add_comm]
        exact (fun (x y z w : ℕ) (_ : y < x) (_ : w < z) (_ : x + w ≤ z + y) => by omega)
          b q' p qk hq'_lt_b hqk_lt_p hle
      exact hcontra_min (d', d.snd) hmem' hkd2 hval_le (by
        simpa only [hd2_d'] using hab ▸ lt_mul_of_one_lt_left (by omega : 0 < b) ha_prime.one_lt)
  refine ⟨d.fst, p, hp_prime, hd1, hdk, hp_mul.symm ▸ hkd2, hp_mul.symm ▸ hd2n,
    hd_val.symm.trans ?_⟩
  simp only [meshulamVal, ← hp_mul, Nat.mul_div_left p hd1]

private theorem div_gcd_dvd_of_dvd_mul {m a b : ℕ} (hm : 0 < m) (h : m ∣ a * b) :
    m / Nat.gcd m a ∣ b := by
  have hg : 0 < Nat.gcd m a := Nat.gcd_pos_of_pos_left a hm
  refine (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg).mp ?_)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m a), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right m a)]

private theorem peel_dvd_prod {r : ℕ} (ms : Fin r → ℕ) {m : ℕ}
    (hm_pos : 0 < m) (hdvd : m ∣ ∏ t : Fin r, ms t) :
    ∃ ds : Fin r → ℕ, (∀ t, 1 ≤ ds t ∧ ds t ∣ ms t) ∧ ∏ t : Fin r, ds t = m := by
  induction r generalizing m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
    exact ⟨Fin.elim0, fun t => Fin.elim0 t, by
      rw [Finset.univ_eq_empty, Finset.prod_empty, Nat.eq_one_of_dvd_one hdvd]⟩
  | succ r ih =>
    rw [Fin.prod_univ_succ] at hdvd
    let g := Nat.gcd m (ms 0)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (ms 0) hm_pos
    have hg_m : g ∣ m := Nat.gcd_dvd_left m (ms 0)
    have hm'_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm_pos hg_m) hg_pos
    obtain ⟨ds', hds', hprod'⟩ :=
      ih (fun i => ms i.succ) hm'_pos (div_gcd_dvd_of_dvd_mul hm_pos hdvd)
    refine ⟨Fin.cons g ds', fun t => Fin.cases ⟨hg_pos, Nat.gcd_dvd_right m (ms 0)⟩ hds' t, ?_⟩
    rw [Fin.prod_univ_succ]
    simp [hprod', Nat.mul_div_cancel' hg_m]

/-- Given a prime `p` and `d₁ ≥ 1` with `p * d₁ ∣ ∏ t, ns t`, factor `d₁ = ∏ t, ds t` into
coordinatewise divisors `ds t ∣ ns t` such that some coordinate `t₀` absorbs the extra factor `p`
(`p * ds t₀ ∣ ns t₀`). -/
theorem peel_prime_step_prod {r : ℕ} (ns : Fin r → ℕ)
    {p d₁ : ℕ} (hp : p.Prime) (hd₁ : 1 ≤ d₁) (hdvd : p * d₁ ∣ ∏ t : Fin r, ns t) :
    ∃ (t₀ : Fin r) (ds : Fin r → ℕ),
      (∀ t, 1 ≤ ds t ∧ ds t ∣ ns t) ∧ (∏ t : Fin r, ds t = d₁) ∧ p * ds t₀ ∣ ns t₀ := by
  induction r generalizing d₁ with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
    have h1 := Nat.le_of_dvd zero_lt_one hdvd
    have h2 := hp.two_le.trans (Nat.le_mul_of_pos_right p hd₁)
    omega
  | succ r ih =>
    rw [Fin.prod_univ_succ] at hdvd
    let g₂ := Nat.gcd (p * d₁) (ns 0)
    let g₁ := Nat.gcd d₁ (ns 0)
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left (ns 0) hd₁
    have hg₁_dvd_d₁ : g₁ ∣ d₁ := Nat.gcd_dvd_left d₁ (ns 0)
    have hg₁_dvd_ns0 : g₁ ∣ ns 0 := Nat.gcd_dvd_right d₁ (ns 0)
    have hg₁_dvd_g₂ : g₁ ∣ g₂ :=
      Nat.dvd_gcd (dvd_trans hg₁_dvd_d₁ (dvd_mul_left d₁ p)) hg₁_dvd_ns0
    have hg₂_dvd_pg₁ : g₂ ∣ p * g₁ := by
      have h3 := Nat.dvd_gcd (Nat.gcd_dvd_left (p * d₁) (ns 0))
        (dvd_trans (Nat.gcd_dvd_right (p * d₁) (ns 0)) (dvd_mul_left (ns 0) p))
      rwa [Nat.gcd_mul_left] at h3
    -- The quotient `g₂ / g₁` divides the prime `p`, so either `g₂ = g₁` or `g₂ = p * g₁`.
    have hq_dvd_p : g₂ / g₁ ∣ p := (Nat.mul_dvd_mul_iff_left hg₁_pos).mp <| by
      rwa [Nat.mul_div_cancel' hg₁_dvd_g₂, mul_comm]
    have htail_dvd₂ : (p * d₁) / g₂ ∣ ∏ i : Fin r, ns i.succ :=
      div_gcd_dvd_of_dvd_mul (Nat.mul_pos hp.pos hd₁) hdvd
    have hd₁'_pos : 1 ≤ d₁ / g₁ := Nat.div_pos (Nat.le_of_dvd hd₁ hg₁_dvd_d₁) hg₁_pos
    rcases hp.eq_one_or_self_of_dvd (g₂ / g₁) hq_dvd_p with hq1 | hqp
    · -- Case `g₂ = g₁`: coordinate `0` cannot absorb `p`, so recurse on the tail coordinates.
      have hg₂_eq : g₂ = g₁ := by
        simpa only [hq1, mul_one] using (Nat.mul_div_cancel' hg₁_dvd_g₂).symm
      have hdiv_eq : (p * d₁) / g₂ = p * (d₁ / g₁) := by
        rw [hg₂_eq, Nat.mul_div_assoc p hg₁_dvd_d₁]
      obtain ⟨t₀', ds', hds', hprod', hpt₀'⟩ :=
        ih (fun i => ns i.succ) hd₁'_pos (hdiv_eq ▸ htail_dvd₂)
      refine ⟨t₀'.succ, Fin.cons g₁ ds', fun t => Fin.cases ⟨hg₁_pos, hg₁_dvd_ns0⟩ hds' t,
        ?_, by simpa only [Fin.cons_succ] using hpt₀'⟩
      rw [Fin.prod_univ_succ]
      simp [hprod', Nat.mul_div_cancel' hg₁_dvd_d₁]
    · -- Case `g₂ = p * g₁`: coordinate `0` absorbs `p`, and `peel_dvd_prod` splits the rest.
      have hg₂_eq : g₂ = p * g₁ := by
        simpa only [hqp, mul_comm] using (Nat.mul_div_cancel' hg₁_dvd_g₂).symm
      have hdiv_eq : (p * d₁) / g₂ = d₁ / g₁ := by
        rw [hg₂_eq, Nat.mul_div_mul_left d₁ g₁ hp.pos]
      obtain ⟨ds', hds', hprod'⟩ :=
        peel_dvd_prod (fun i => ns i.succ) hd₁'_pos (hdiv_eq ▸ htail_dvd₂)
      refine ⟨0, Fin.cons g₁ ds', fun t => Fin.cases ⟨hg₁_pos, hg₁_dvd_ns0⟩ hds' t, ?_, ?_⟩
      · rw [Fin.prod_univ_succ]
        simp [hprod', Nat.mul_div_cancel' hg₁_dvd_d₁]
      · simp only [Fin.cons_zero, ← hg₂_eq]
        exact Nat.gcd_dvd_right (p * d₁) (ns 0)

end PrimeStepMinimizerAndPeeling

end Cslib.ForMathlib.Matrix
