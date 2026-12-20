/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `p`-adic forward-difference barrier for uniform univariate additive lift tests

Over `ℤ`, deterministic set-multilinear PIT uses the squared-norm test `∑_α c_α ^ 2 = 0` because
a sum of integer squares vanishes iff every entry vanishes. Trying to replicate this over `𝔽_p` by
lifting coefficients to `ℤ` and testing `∑_{α ∈ [t]^d} f(c_α) ≡ 0 (mod p^M)` with a single
univariate polynomial `f ∈ ℤ[z]` of degree `k` runs into a quantitative `p`-adic degree barrier:

1. **Univariate polynomial degree lower bound (`natDegree_ge_of_padic_vanish`):** for any prime
   `p`, modulus exponent `M ≥ 1`, `v < M`, and `f ∈ ℤ[z]` satisfying `p ^ M ∣ f(p * w)` for all
   `w : ℤ` and `¬ (p ^ (v + 1) ∣ f(1))`, we have `1 ≤ f.natDegree` and
   `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`. The proof interpolates `g(w) = f(p * w)` in the
   binomial polynomial basis `binom(w, j)` (iterated forward differences preserve divisibility by
   `p ^ M`), evaluates at `w = 1 / p ∈ ℚ`, and clears denominators using Legendre's formula
   `(p - 1) * v_p(j!) = j - s_p(j) ≤ j - 1`.
2. **Shifted uniform additive test barrier (`additive_lift_test_degree_barrier`):** if `f ∈ ℤ[z]`
   decides `∀ α, p ∣ c α` via `p ^ M ∣ ∑_{α : Fin d → Fin t} f(c α)` (`t ≥ 1`), shifting
   to `f₀(z) = f(z) - f(0)` handles nonzero `f(0)` (for instance `f(z) = (z - 1) ^ 2` satisfies
   `8 ∣ ∑_{α ∈ [2]^3} f(2 w_α)` while `8 ∤ f(2 w)` and `f(1) = 0`), forces `t ^ d < p ^ (M - v)`
   for `v = v_p(f₀(1)) < M`, yields `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`, and gives the real
   strict lower bound `((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p < f.natDegree`.

Scope: this barrier restricts *uniform univariate* additive tests modulo a prime power `p ^ M`
with singleton accepting residue `0`. It does not restrict composite moduli, coordinate-dependent
polynomials `f_α`, non-singleton accepting sets, or linear-algebraic subspace elimination.
Equality in `(p - 1) * (M - v) + 1 ≤ p * k` is witnessed by `z * (z - 2)` (`p = 2, M = 3, k = 2`)
and `z * (z - 3) * (z - 6)` (`p = 3, M = 4, k = 3`).

## Main results

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.natDegree_ge_of_padic_vanish`:
  `1 ≤ f.natDegree` and `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`.
* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.additive_lift_test_degree_barrier`:
  for any uniform univariate additive test modulo `p ^ M` on `Fin d → Fin t` (`t ≥ 1`),
  there exists `v < M` with `t ^ d < p ^ (M - v)`, `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`,
  and `((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p < f.natDegree`.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset Polynomial

/-! ### Forward differences and Newton binomial interpolation over `ℚ` -/

/-- `j`-th iterated forward difference of an integer sequence `g : ℤ → ℤ`. -/
private def fwdDiff (g : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, n => g n
  | j + 1, n => fwdDiff g j (n + 1) - fwdDiff g j n

private theorem dvd_fwdDiff {m : ℤ} {g : ℤ → ℤ} (hg : ∀ n : ℤ, m ∣ g n) (j : ℕ) :
    ∀ n : ℤ, m ∣ fwdDiff g j n := by
  induction j with
  | zero => exact hg
  | succ _ ih => exact fun n => dvd_sub (ih (n + 1)) (ih n)

private theorem newton_eval_nat (g : ℤ → ℤ) (n : ℕ) :
    g n = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j 0 := by
  suffices ∀ (n : ℕ) (a : ℤ),
      g (a + n) = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j a by
    simpa only [zero_add] using this n 0
  intro n
  induction n with
  | zero => exact fun a => by simp [fwdDiff]
  | succ n ih =>
    intro a
    rw [show a + ((n + 1 : ℕ) : ℤ) = a + 1 + n by simp only [Nat.cast_add, Nat.cast_one]; ring,
      ih (a + 1)]
    have h1 : ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j (a + 1) =
        (∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g (j + 1) a) +
        ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j a := by sum_ring [fwdDiff]
    have h2 : ∑ j ∈ range (n + 1), (n.choose j : ℤ) * fwdDiff g j a =
        (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * fwdDiff g (k + 1) a) + fwdDiff g 0 a := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp
    rw [h1, h2, Finset.sum_range_succ' (fun j => ((n + 1).choose j : ℤ) * fwdDiff g j a)]
    sum_ring [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one]

/-- The rational binomial polynomial `binom(X, j) = (∏_{i < j} (X - i)) / j!`. -/
private noncomputable def choosePoly (j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ)⁻¹) * ∏ i ∈ range j, (Polynomial.X - Polynomial.C (i : ℚ))

private theorem choosePoly_natDegree_le (j : ℕ) : (choosePoly j).natDegree ≤ j :=
  (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => show (Polynomial.X - Polynomial.C (i : ℚ)).natDegree ≤ 1 from
      (Polynomial.natDegree_sub_le _ _).trans (by simp)).trans (by simp)

private theorem choosePoly_eval_nat (j n : ℕ) :
    (choosePoly j).eval (n : ℚ) = (n.choose j : ℚ) := by
  have hprod : ∏ i ∈ range j, ((n : ℚ) - i) = (n.descFactorial j : ℚ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases h : j ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub h]
        ring
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show n < j by omega)]
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [choosePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, hprod, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  field_simp

private theorem poly_eq_newton (g : Polynomial ℚ) {k : ℕ} (hk : g.natDegree ≤ k)
    (gInt : ℤ → ℤ) (hagree : ∀ n : ℕ, g.eval (n : ℚ) = (gInt n : ℚ)) :
    g = ∑ j ∈ range (k + 1), Polynomial.C (fwdDiff gInt j 0 : ℚ) * choosePoly j := by
  set q := ∑ j ∈ range (k + 1), Polynomial.C (fwdDiff gInt j 0 : ℚ) * choosePoly j
  have hqdeg : q.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun j hj =>
      (Polynomial.natDegree_C_mul_le _ _).trans <|
        (choosePoly_natDegree_le j).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))
  by_contra hne
  have hsub_roots : (range (k + 1)).image (Nat.cast : ℕ → ℚ) ⊆ (g - q).roots.toFinset := by
    intro x hx
    rcases mem_image.mp hx with ⟨n, hn, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot,
      Polynomial.eval_sub, hagree n, newton_eval_nat gInt n, sub_eq_zero,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      choosePoly_eval_nat, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [← Finset.sum_subset (range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hn))))]
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro j _ hjn
      simp only [mem_range] at hjn
      simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]
  have hle := Finset.card_le_card hsub_roots
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
  have := (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' _).trans <|
    (Polynomial.natDegree_sub_le g q).trans (max_le hk hqdeg)
  omega

/-! ### Main `p`-adic barrier theorems -/

/-- **Univariate `p`-adic Mahler degree lower bound.** Let `p` be prime, `M ≥ 1`, `v < M`, and
`f ∈ ℤ[z]`. If `p ^ M ∣ f(p * w)` for every integer `w` and `¬ (p ^ (v + 1) ∣ f(1))`, then
`1 ≤ f.natDegree` and `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`. -/
theorem natDegree_ge_of_padic_vanish {p M v : ℕ} (hp : p.Prime) (hvM : v < M)
    {f : Polynomial ℤ}
    (hvan : ∀ w : ℤ, (p : ℤ) ^ M ∣ f.eval ((p : ℤ) * w))
    (hne : ¬ ((p : ℤ) ^ (v + 1) ∣ f.eval 1)) :
    1 ≤ f.natDegree ∧ (p - 1) * (M - v) + 1 ≤ p * f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  set k := f.natDegree
  have hk1 : 1 ≤ k := by_contra fun hk0 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)] at hvan hne
    simpa using hne ((pow_dvd_pow (p : ℤ) (show v + 1 ≤ M by omega)).trans (by simpa using hvan 0))
  refine ⟨hk1, by_contra fun hlt => ?_⟩
  let gInt : ℤ → ℤ := fun w => f.eval ((p : ℤ) * w)
  let gQ : Polynomial ℚ := (f.map (Int.castRingHom ℚ)).comp (Polynomial.C (p : ℚ) * Polynomial.X)
  have hgdeg : gQ.natDegree ≤ k := Polynomial.natDegree_comp_le.trans <| by
    simpa only [Polynomial.natDegree_X, mul_one] using Nat.mul_le_mul
      (Polynomial.natDegree_map_le (f := Int.castRingHom ℚ))
      (Polynomial.natDegree_C_mul_le (p : ℚ) Polynomial.X)
  have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1Q : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hagree (n : ℕ) : gQ.eval (n : ℚ) = (gInt n : ℚ) := by
    simpa [gQ, gInt] using Polynomial.eval_map_apply (Int.castRingHom ℚ) ((p : ℤ) * n)
  suffices padicNorm p ((f.eval 1 : ℤ) : ℚ) ≤ (p : ℚ) ^ (-((v + 1 : ℕ) : ℤ)) from
    hne (by exact_mod_cast (padicNorm.dvd_iff_norm_le.mpr this : ↑(p ^ (v + 1)) ∣ f.eval 1))
  rw [← show gQ.eval (p : ℚ)⁻¹ = ((f.eval 1 : ℤ) : ℚ) by simp [gQ, mul_inv_cancel₀ hpq0],
    poly_eq_newton gQ hgdeg gInt hagree, ← Polynomial.coe_evalRingHom, map_sum]
  refine padicNorm.sum_le' (fun j hj => ?_) (zpow_nonneg (by linarith) _)
  have hexp : j + multiplicity p j.factorial + (v + 1) ≤ M := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using hvM
    · have := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hj0
      have := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have : (p - 1) * j + j = p * j := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]
      have := Nat.lt_of_mul_lt_mul_left
        (show (p - 1) * (j + multiplicity p j.factorial) < (p - 1) * (M - v) by
          simp only [mul_add]; omega)
      omega
  have hprod : padicNorm p (∏ i ∈ range j, ((p : ℚ)⁻¹ - i)) ≤ (p : ℚ) ^ (j : ℤ) := by
    change (⟨⟨padicNorm p, padicNorm.one⟩, padicNorm.mul⟩ : ℚ →* ℚ) _ ≤ _
    rw [map_prod, zpow_natCast, show (p : ℚ) ^ j = ∏ _ ∈ range j, (p : ℚ) by simp]
    gcongr with i _
    · exact fun _ _ => padicNorm.nonneg _
    · exact padicNorm.sub.trans (max_le
        (by rw [IsAbsoluteValue.abv_inv (padicNorm p), padicNorm.padicNorm_p_of_prime, inv_inv])
        ((padicNorm.of_nat i).trans hp1Q.le))
  simp only [Polynomial.coe_evalRingHom, choosePoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, padicNorm.mul,
    IsAbsoluteValue.abv_inv (padicNorm p),
    padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
    ← zpow_neg, neg_neg, padicValRat.of_nat]
  refine (mul_le_mul ((padicNorm.dvd_iff_norm_le (n := M)).mp
      (by exact_mod_cast dvd_fwdDiff hvan j 0))
    (mul_le_mul_of_nonneg_left hprod (zpow_nonneg (zero_le_one.trans hp1Q.le) _))
    (mul_nonneg (zpow_nonneg (zero_le_one.trans hp1Q.le) _) (padicNorm.nonneg _))
    (zpow_nonneg (zero_le_one.trans hp1Q.le) _)).trans ?_
  rw [← zpow_add₀ hpq0, ← zpow_add₀ hpq0]
  exact zpow_le_zpow_right₀ hp1Q.le (by omega)

/-- **Shifted `p`-adic degree barrier for uniform univariate additive lift tests.** If a single
polynomial `f ∈ ℤ[z]` tests `∀ α, p ∣ c α` on `Fin d → Fin t` (`t ≥ 1`) via
`p ^ M ∣ ∑ α, f.eval (c α)`, then shifting to `f₀(z) = f(z) - f(0)` yields `v < M` with
`t ^ d < p ^ (M - v)`, `1 ≤ f.natDegree`, `(p - 1) * (M - v) + 1 ≤ p * f.natDegree`, and the real
strict inequality `((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p < f.natDegree`. -/
theorem additive_lift_test_degree_barrier {p M d t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) {f : Polynomial ℤ}
    (htest : ∀ c : (Fin d → Fin t) → ℤ,
      ((p : ℤ) ^ M ∣ ∑ α : Fin d → Fin t, f.eval (c α)) ↔ ∀ α, (p : ℤ) ∣ c α) :
    ∃ v : ℕ, v < M ∧ t ^ d < p ^ (M - v) ∧ 1 ≤ f.natDegree ∧
      (p - 1) * (M - v) + 1 ≤ p * f.natDegree ∧
      ((p - 1 : ℝ) / (p : ℝ)) * (d : ℝ) * Real.logb (p : ℝ) (t : ℝ) + 1 / (p : ℝ) <
        (f.natDegree : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f₀ : Polynomial ℤ := f - Polynomial.C (f.eval 0)
  have hsum_ind (S : Finset (Fin d → Fin t)) (x : ℤ) :
      ∑ α : Fin d → Fin t, f.eval (if α ∈ S then x else 0) =
        (S.card : ℤ) * f₀.eval x + ((t ^ d : ℕ) : ℤ) * f.eval 0 := by
    have : ∀ α : Fin d → Fin t, f.eval (if α ∈ S then x else 0) =
        (if α ∈ S then f₀.eval x else 0) + f.eval 0 := fun _ => by split_ifs <;> simp [f₀]
    simp [this, Finset.sum_add_distrib]
  have hzero_sum : (p : ℤ) ^ M ∣ ((t ^ d : ℕ) : ℤ) * f.eval 0 := by
    simpa [hsum_ind ∅ 0] using (htest (fun _ => 0)).mpr (fun _ => dvd_zero _)
  have hnot_dvd_mul (S : Finset (Fin d → Fin t)) (hS : S.Nonempty) :
      ¬ ((p : ℤ) ^ M ∣ (S.card : ℤ) * f₀.eval 1) := fun h => by
    obtain ⟨β, hβ⟩ := hS
    have h1 := ((htest (fun α => if α ∈ S then 1 else 0)).mp (hsum_ind S 1 ▸ dvd_add h hzero_sum)) β
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa [hβ] using h1))
  let α₀ : Fin d → Fin t := fun _ => ⟨0, by omega⟩
  have hvan (w : ℤ) : (p : ℤ) ^ M ∣ f₀.eval ((p : ℤ) * w) := by
    have h := (htest (fun α => if α ∈ ({α₀} : Finset _) then (p : ℤ) * w else 0)).mpr fun _ => by
      split_ifs <;> simp
    rw [hsum_ind {α₀}] at h
    simpa using (dvd_add_left hzero_sum).mp h
  have hf₀_one_ndvd : ¬ ((p : ℤ) ^ M ∣ f₀.eval 1) := by
    simpa using hnot_dvd_mul {α₀} (singleton_nonempty α₀)
  let v : ℕ := multiplicity p (f₀.eval 1).natAbs
  have hdvd_iff (n : ℕ) : (p : ℤ) ^ n ∣ f₀.eval 1 ↔ n ≤ v := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
      multiplicity_dvd_iff_le
        (Int.natAbs_ne_zero.mpr fun h0 : f₀.eval 1 = 0 => hf₀_one_ndvd (h0 ▸ dvd_zero _))]
  have hvM : v < M := lt_of_not_ge fun h => hf₀_one_ndvd ((hdvd_iff M).2 h)
  have htd_lt : t ^ d < p ^ (M - v) := by_contra fun hle => by
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (show p ^ (M - v) ≤ (Finset.univ : Finset (Fin d → Fin t)).card by simp; omega)
    refine hnot_dvd_mul S (card_pos.mp (hScard ▸ Nat.pow_pos hp.pos)) ?_
    simpa only [hScard, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hvM.le] using
      mul_dvd_mul_left ((p : ℤ) ^ (M - v)) ((hdvd_iff v).2 le_rfl)
  have ⟨hk0_pos, hk0_bound⟩ :=
    natDegree_ge_of_padic_vanish hp hvM hvan (mt (hdvd_iff (v + 1)).1 (by omega))
  rw [Polynomial.natDegree_sub_C] at hk0_pos hk0_bound
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlog : (d : ℝ) * Real.logb p t < ((M - v : ℕ) : ℝ) := by
    simpa [Real.logb_pow, Real.logb_self_eq_one hp1] using Real.logb_lt_logb hp1
      (by exact_mod_cast Nat.pow_pos ht : (0 : ℝ) < ((t ^ d : ℕ) : ℝ))
      (by exact_mod_cast htd_lt : ((t ^ d : ℕ) : ℝ) < ((p ^ (M - v) : ℕ) : ℝ))
  have hbR : ((p : ℝ) - 1) * ((M - v : ℕ) : ℝ) + 1 ≤ (p : ℝ) * f.natDegree := by
    simpa [Nat.cast_sub hp.one_le] using
      (by
        exact_mod_cast hk0_bound :
          (((p - 1) * (M - v) + 1 : ℕ) : ℝ) ≤ ((p * f.natDegree : ℕ) : ℝ))
  refine ⟨v, hvM, htd_lt, hk0_pos, hk0_bound, ?_⟩
  rw [show ((p - 1 : ℝ) / p) * d * Real.logb p t + 1 / p =
      (((p : ℝ) - 1) * (d * Real.logb p t) + 1) / p by ring, div_lt_iff₀ (by linarith)]
  nlinarith

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
