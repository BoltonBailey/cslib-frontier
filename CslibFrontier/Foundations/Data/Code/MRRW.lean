/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Krawtchouk
public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Code.Plotkin.Asymptotic
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Topology.Algebra.Polynomial

/-!
# The McEliece–Rodemich–Rumsey–Welch linear programming bound

This module proves the **first McEliece–Rodemich–Rumsey–Welch (MRRW1) upper bound** on the size
and asymptotic rate of unrestricted binary codes [McElieceRodemichRumseyWelch1977], building on
the Krawtchouk polynomial library and Delsarte's linear programming bound in
`CslibFrontier.Foundations.Data.Code.Krawtchouk` [Delsarte1972] [Delsarte1973]
[MacWilliamsSloane1977]:

1. **Roots and interlacing of binary Krawtchouk polynomials:**
   For every `k ≤ n`, `krawtchouk n k` has `k` distinct simple real roots strictly inside `(0, n)`
   (`card_krawtchouk_roots`, `nodup_krawtchouk_roots`, `mem_Ioo_of_mem_krawtchouk_roots`).
   Defining the smallest root `krawtchoukSmallestRoot n k` (`1 ≤ k ≤ n`), Christoffel–Darboux
   orthogonality implies strict interlacing `r₁(n, t + 1) < r₁(n, t)`
   (`krawtchoukSmallestRoot_succ_lt`), negativity `K_{t + 1}(a; n) < 0` throughout
   `(r₁(n, t + 1), r₁(n, t))` (`krawtchouk_eval_neg_of_mem_Ioo_smallestRoot`), and the lower bound
   `1 ≤ r₁(n, k)` whenever `1 ≤ k` and `2 k ≤ n` (`one_le_krawtchoukSmallestRoot`).
2. **Jacobi tridiagonal Rayleigh-quotient bound on the smallest root:**
   Viewing the orthonormalized Krawtchouk evaluations at the `t` distinct roots of `K_t` as an
   orthogonal eigenbasis of the symmetric `t × t` Jacobi tridiagonal matrix gives the variational
   bound `2 ∑_{j < t - 1} √((j + 1)(n - j)) v_j v_{j + 1} ≤ (n - 2 r₁(n, t)) ∑_j v_j²`
   (`krawtchouk_rayleigh_bound`). Testing on a constant window of length `m` yields
   `r₁(n, t) ≤ n / 2 - (1 - 1 / m) √((t - m + 1)(n - t + m))` for `1 ≤ m ≤ t` and `2 t ≤ n`
   (`krawtchoukSmallestRoot_le_window`).
3. **Finite MRRW1 code-size and rate bounds:**
   Choosing `a ∈ (r₁(n, t + 1), r₁(n, t))` balancing
   `C(n, t + 1) K_t(a; n) = -C(n, t) K_{t + 1}(a; n)` and feeding
   `f(x) = 2 (a - x) (∑_{k ≤ t} K_k(a; n) K_k(x; n) / C(n, k))²` into `delsarte_lp_bound` yields
   `|C| ≤ 2 (t + 1) C(n, t + 1)` (`mrrw1_card_le`) whenever `1 ≤ t`, `2 (t + 1) ≤ n`, and
   `r₁(n, t) ≤ d`, and hence the finite rate bound
   `rate C ≤ binEntropy ((t + 1) / n) / log 2 + log₂ n / n` (`mrrw1_rate_le`).
4. **Asymptotic first MRRW bound (`mrrw1Rate`, `eventually_rate_le_mrrw1`):**
   For every family of binary codes `C s` of growing block length `n_s → ∞` and relative minimum
   distance at least `δ ∈ [0, 1 / 2]`,
   `rate (C s) ≤ binEntropy (1 / 2 - √(δ (1 - δ))) / log 2 + ε` holds eventually along the filter
   for every `ε > 0`.

## Main definitions

* `Cslib.Code.krawtchoukSmallestRoot`: the smallest real root `r₁(n, k)` of `krawtchouk n k`.
* `Cslib.Code.mrrw1Rate`: the first MRRW asymptotic rate bound
  `binEntropy (1 / 2 - √(δ (1 - δ))) / log 2`.

## Main results

* `Cslib.Code.card_krawtchouk_roots`, `Cslib.Code.nodup_krawtchouk_roots`,
  `Cslib.Code.mem_Ioo_of_mem_krawtchouk_roots`: `krawtchouk n k` (`k ≤ n`) has `k` distinct simple
  roots in `(0, n)`.
* `Cslib.Code.krawtchouk_eval_smallestRoot`, `Cslib.Code.krawtchoukSmallestRoot_mem_Ioo`,
  `Cslib.Code.krawtchoukSmallestRoot_le_of_isRoot`,
  `Cslib.Code.krawtchouk_eval_pos_of_lt_smallestRoot`: basic properties of the smallest root.
* `Cslib.Code.krawtchoukSmallestRoot_succ_lt`,
  `Cslib.Code.krawtchouk_eval_neg_of_mem_Ioo_smallestRoot`,
  `Cslib.Code.one_le_krawtchoukSmallestRoot`: strict interlacing, sign between smallest roots, and
  `1 ≤ r₁(n, k)` for `1 ≤ k` and `2 k ≤ n`.
* `Cslib.Code.krawtchouk_rayleigh_bound`, `Cslib.Code.krawtchoukSmallestRoot_le_window`:
  tridiagonal Rayleigh-quotient upper bound on `r₁(n, t)`.
* `Cslib.Code.mrrw1_card_le`, `Cslib.Code.mrrw1_rate_le`: finite MRRW1 code-size and rate bounds.
* `Cslib.Code.eventually_rate_le_mrrw1`: asymptotic first MRRW rate upper bound.

## References

* [P. Delsarte, *Bounds for Unrestricted Codes, by Linear Programming*][Delsarte1972]
* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte–MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

open scoped BigOperators
open Filter Topology

public section

namespace Cslib.Code

/-! ### Real roots and interlacing of binary Krawtchouk polynomials -/

section KrawtchoukRoots

/-- For every `k ≤ n`, `krawtchouk n k` has exactly `k` real roots (counted with multiplicity). -/
theorem card_krawtchouk_roots {n k : ℕ} (hk : k ≤ n) :
    (krawtchouk n k).roots.card = k := by
  simpa only [krawtchoukFamily_poly] using ((krawtchoukFamily n).roots_card_and_Ioo hk).1

/-- For every `k ≤ n`, all `k` real roots of `krawtchouk n k` are simple (distinct). -/
theorem nodup_krawtchouk_roots {n k : ℕ} (hk : k ≤ n) :
    (krawtchouk n k).roots.Nodup := by
  simpa only [krawtchoukFamily_poly] using (krawtchoukFamily n).nodup_roots hk

/-- Every root of `krawtchouk n k` (`k ≤ n`) lies strictly inside `(0, n)`. -/
theorem mem_Ioo_of_mem_krawtchouk_roots {n k : ℕ} (hk : k ≤ n) {r : ℝ}
    (hr : r ∈ (krawtchouk n k).roots) :
    r ∈ Set.Ioo (0 : ℝ) (n : ℝ) :=
  ((krawtchoukFamily n).roots_card_and_Ioo hk).2 r (by simpa only [krawtchoukFamily_poly] using hr)

/-- The smallest real root `r₁(n, k)` of `krawtchouk n k` (defaulting to `0` when the root set is
empty) [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def krawtchoukSmallestRoot (n k : ℕ) : ℝ :=
  Cslib.ThreeTermOrthogonal.smallestRoot (krawtchouk n) k

/-- `krawtchoukSmallestRoot n k` is a root of `krawtchouk n k` for `1 ≤ k ≤ n`. -/
theorem krawtchouk_eval_smallestRoot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (krawtchouk n k).eval (krawtchoukSmallestRoot n k) = 0 := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).eval_smallestRoot_eq_zero hk1 hkn

/-- `krawtchoukSmallestRoot n k` lies strictly in `(0, n)` for `1 ≤ k ≤ n`. -/
theorem krawtchoukSmallestRoot_mem_Ioo {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    krawtchoukSmallestRoot n k ∈ Set.Ioo (0 : ℝ) (n : ℝ) := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).smallestRoot_mem_Ioo hk1 hkn

/-- Every real root of `krawtchouk n k` (`1 ≤ k ≤ n`) is at least `krawtchoukSmallestRoot n k`. -/
theorem krawtchoukSmallestRoot_le_of_isRoot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    (hr : (krawtchouk n k).eval r = 0) :
    krawtchoukSmallestRoot n k ≤ r := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).smallestRoot_le_of_isRoot hk1 hkn
      (by simpa only [krawtchoukFamily_poly] using hr)

/-- `krawtchouk n k` is strictly positive on `(-∞, r₁(n, k))` for `1 ≤ k ≤ n`. -/
theorem krawtchouk_eval_pos_of_lt_smallestRoot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : ℝ}
    (hx : x < krawtchoukSmallestRoot n k) :
    0 < (krawtchouk n k).eval x := by
  simpa only [krawtchoukFamily_poly] using
    (krawtchoukFamily n).eval_pos_of_lt_smallestRoot hk1 hkn
      (by simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using hx)

/-- **Strict interlacing of smallest Krawtchouk roots**: `r₁(n, t + 1) < r₁(n, t)` for
`1 ≤ t < n` [McElieceRodemichRumseyWelch1977]. -/
theorem krawtchoukSmallestRoot_succ_lt {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) :
    krawtchoukSmallestRoot n (t + 1) < krawtchoukSmallestRoot n t := by
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
    (krawtchoukFamily n).smallestRoot_succ_lt ht1 htn

/-- `krawtchouk n (t + 1)` is strictly negative on `(r₁(n, t + 1), r₁(n, t))` for `1 ≤ t < n`. -/
theorem krawtchouk_eval_neg_of_mem_Ioo_smallestRoot {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) {a : ℝ}
    (ha1 : krawtchoukSmallestRoot n (t + 1) < a) (ha2 : a < krawtchoukSmallestRoot n t) :
    (krawtchouk n (t + 1)).eval a < 0 := by
  simpa only [krawtchoukFamily_poly] using
    (krawtchoukFamily n).eval_neg_of_mem_Ioo_smallestRoot ht1 htn
      ⟨by simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using ha1,
       by simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using ha2⟩

/-- **Lower bound on the smallest root**: `1 ≤ r₁(n, k)` whenever `1 ≤ k` and `2 k ≤ n`. -/
theorem one_le_krawtchoukSmallestRoot {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    1 ≤ krawtchoukSmallestRoot n k := by
  have hres := (krawtchoukFamily n).one_le_smallestRoot_of_eval_one_nonneg hk1 (by omega)
    fun j hj1 hjk => by
      simp only [krawtchoukFamily_poly]
      rw [krawtchouk_eval_one (by omega)]
      have hsub : 0 ≤ (n : ℝ) - 2 * (j : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast (by omega : 2 * j ≤ n))
      positivity
  simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using hres

end KrawtchoukRoots

/-! ### Jacobi tridiagonal Rayleigh-quotient bound on the smallest root -/

section RayleighBound

/-- **Jacobi tridiagonal Rayleigh-quotient bound** [McElieceRodemichRumseyWelch1977]: for
`1 ≤ t ≤ n` and every vector `v : Fin t → ℝ`,
`2 ∑_{j : Fin (t - 1)} √((j + 1)(n - j)) v_j v_{j + 1} ≤ (n - 2 r₁(n, t)) ∑_j v_j²`. -/
theorem krawtchouk_rayleigh_bound {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (v : Fin t → ℝ) :
    2 * ∑ j : Fin (t - 1),
        Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
          v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ ≤
      ((n : ℝ) - 2 * krawtchoukSmallestRoot n t) * ∑ j : Fin t, v j ^ 2 := by
  let u : ℕ → ℝ := fun j => if h : j < t then v ⟨j, h⟩ else 0
  have hray := (krawtchoukFamily n).rayleigh_bound ht1 htn u
  simp only [krawtchoukFamily_poly, krawtchoukFamily_b, krawtchoukFamily_a,
    krawtchoukFamily_c] at hray
  have hu_sq : ∑ j ∈ Finset.range t, u j ^ 2 = ∑ j : Fin t, v j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [u]
  have hcross :
      2 * ∑ j ∈ Finset.range (t - 1),
          Real.sqrt (-(((j : ℝ) + 1) / 2) * (-(((n : ℝ) - ((j + 1 : ℕ) : ℝ) + 1) / 2))) *
            (u j * u (j + 1)) =
        ∑ j : Fin (t - 1),
          Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
            v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ (t - 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val + 1 < t := by omega
    simp only [neg_mul_neg, u, Nat.lt_of_succ_lt hj, hj, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
    rw [show ((j.val : ℝ) + 1) / 2 * (((n : ℝ) - ((j.val : ℝ) + 1) + 1) / 2) =
          (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) / 2 ^ 2 by ring,
      Real.sqrt_div (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : j.val ≤ n)))),
      Real.sqrt_sq two_pos.le]
    ring
  rw [← Finset.mul_sum, hu_sq, hcross] at hray
  change krawtchoukSmallestRoot n t * _ ≤ _ at hray
  linarith

/-- **Windowed upper bound on the smallest Krawtchouk root** [McElieceRodemichRumseyWelch1977]:
for every `1 ≤ m ≤ t` with `2 t ≤ n`,
`r₁(n, t) ≤ n / 2 - (1 - 1 / m) · √((t - m + 1) · (n - t + m))`. -/
theorem krawtchoukSmallestRoot_le_window {n t m : ℕ} (hm1 : 1 ≤ m) (hmt : m ≤ t)
    (h2t : 2 * t ≤ n) :
    krawtchoukSmallestRoot n t ≤
      (n : ℝ) / 2 - (1 - 1 / (m : ℝ)) *
        Real.sqrt ((((t - m + 1 : ℕ) : ℝ)) * (((n - t + m : ℕ) : ℝ))) := by
  set a := t - m
  have hray := krawtchouk_rayleigh_bound (n := n) (hm1.trans hmt) (by omega)
    (fun j : Fin t => if a ≤ j.val then (1 : ℝ) else 0)
  have hv_sq : ∑ j : Fin t, (if a ≤ j.val then (1 : ℝ) else 0) ^ 2 = (m : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (if a ≤ j then (1 : ℝ) else 0) ^ 2),
      show t = a + m by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hj)), zero_pow two_ne_zero],
      zero_add, Finset.sum_congr rfl fun j _ => by
        rw [ite_eq_left (Nat.le_add_right _ _), one_pow],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  set W : ℝ := Real.sqrt ((((a + 1 : ℕ) : ℝ)) * (((n - t + m : ℕ) : ℝ)))
  have hhalf_ge : ((m : ℝ) - 1) * W ≤
      ∑ j : Fin (t - 1),
        Real.sqrt (((j.val : ℝ) + 1) * ((n : ℝ) - (j.val : ℝ))) *
          (if a ≤ j.val then 1 else 0) * (if a ≤ j.val + 1 then 1 else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.sqrt (((j : ℝ) + 1) * ((n : ℝ) - (j : ℝ))) *
        (if a ≤ j then 1 else 0) * (if a ≤ j + 1 then 1 else 0)),
      show t - 1 = a + (m - 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hj)), mul_zero, zero_mul],
      zero_add]
    calc ((m : ℝ) - 1) * W = ∑ _s ∈ Finset.range (m - 1), W := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
      _ ≤ _ := Finset.sum_le_sum fun s hs => by
          rw [ite_eq_left (Nat.le_add_right _ _), ite_eq_left (by omega), mul_one, mul_one]
          refine Real.sqrt_le_sqrt ?_
          push_cast
          rw [show (a : ℝ) = (t : ℝ) - (m : ℝ) from Nat.cast_sub hmt,
            Nat.cast_sub (by omega : t ≤ n)]
          nlinarith only [Nat.cast_lt (α := ℝ).mpr
              (Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.sub_le m 1)),
            Nat.cast_nonneg (α := ℝ) s, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1,
            show 2 * (t : ℝ) ≤ (n : ℝ) by exact_mod_cast h2t]
  rw [hv_sq] at hray
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  field_simp
  linarith

end RayleighBound

/-! ### Finite MRRW1 code-size and rate bounds -/

section FiniteMRRW1

/-- Existence of the MRRW1 balancing point `a ∈ (r₁(n, t + 1), r₁(n, t))` where
`C(n, t + 1) K_t(a; n) + C(n, t) K_{t + 1}(a; n) = 0`, together with `1 ≤ a` and the sign
conditions `K_k(a; n) > 0` (`k ≤ t`) and `K_{t + 1}(a; n) < 0`. -/
private theorem exists_mrrw1_balance_point {n t : ℕ} (ht1 : 1 ≤ t) (h2t : 2 * (t + 1) ≤ n) :
    ∃ a : ℝ,
      1 ≤ a ∧
      a < krawtchoukSmallestRoot n t ∧
      (n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a +
        (n.choose t : ℝ) * (krawtchouk n (t + 1)).eval a = 0 ∧
      (∀ k ≤ t, 0 < (krawtchouk n k).eval a) ∧
      (krawtchouk n (t + 1)).eval a < 0 := by
  have htn : t < n := by omega
  have ht1n : t + 1 ≤ n := by omega
  set u₀ := krawtchoukSmallestRoot n (t + 1)
  set r₀ := krawtchoukSmallestRoot n t
  have hu_lt_r : u₀ < r₀ := krawtchoukSmallestRoot_succ_lt ht1 htn
  let hbal : ℝ → ℝ := fun a =>
    (n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a +
      (n.choose t : ℝ) * (krawtchouk n (t + 1)).eval a
  have hbal_cont : Continuous hbal :=
    (continuous_const.mul (krawtchouk n t).continuous).add
      (continuous_const.mul (krawtchouk n (t + 1)).continuous)
  have hbal_u : 0 < hbal u₀ := by
    simp only [hbal, u₀, krawtchouk_eval_smallestRoot (Nat.succ_pos t) ht1n, mul_zero, add_zero]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ht1n))
      (krawtchouk_eval_pos_of_lt_smallestRoot ht1 htn.le hu_lt_r)
  have hbal_r : hbal r₀ < 0 := by
    simp only [hbal, r₀, krawtchouk_eval_smallestRoot ht1 htn.le, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.choose_pos htn.le)) <| by
      simpa only [krawtchoukFamily_poly, krawtchoukSmallestRoot] using
        (krawtchoukFamily n).succ_eval_smallestRoot_neg ht1 htn
  obtain ⟨a, ha_mem, ha_zero⟩ := intermediate_value_Icc' hu_lt_r.le hbal_cont.continuousOn
    ⟨hbal_r.le, hbal_u.le⟩
  have ha_gt_u : u₀ < a := ha_mem.1.lt_of_ne fun h => by linarith [h ▸ ha_zero]
  have ha_lt_r : a < r₀ := ha_mem.2.lt_of_ne fun h => by linarith [h ▸ ha_zero]
  refine ⟨a, (one_le_krawtchoukSmallestRoot (Nat.succ_pos t) h2t).trans ha_gt_u.le, ha_lt_r,
    ha_zero, fun k hkt => ?_, krawtchouk_eval_neg_of_mem_Ioo_smallestRoot ht1 htn ha_gt_u ha_lt_r⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  · exact krawtchouk_eval_pos_of_lt_smallestRoot hk1 (hkt.trans htn.le)
      (ha_lt_r.trans_le (by
        simpa only [r₀, krawtchoukFamily_poly, krawtchoukSmallestRoot] using
          (krawtchoukFamily n).smallestRoot_anti hk1 hkt htn.le))

/-- The MRRW1 Christoffel–Darboux kernel polynomial
`Q_t(x; a) = ∑_{k ≤ t} (K_k(a) / C(n, k)) K_k(x)`. -/
private noncomputable def mrrw1KernelPoly (n t : ℕ) (a : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (t + 1),
    Polynomial.C ((krawtchouk n k).eval a / (n.choose k : ℝ)) * krawtchouk n k

private theorem eval_mrrw1KernelPoly (n t : ℕ) (a x : ℝ) :
    (mrrw1KernelPoly n t a).eval x = ∑ k ∈ Finset.range (t + 1),
      (krawtchouk n k).eval x * (krawtchouk n k).eval a / (n.choose k : ℝ) := by
  change Polynomial.evalRingHom x (mrrw1KernelPoly n t a) = _
  rw [mrrw1KernelPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [mul_comm, div_mul_eq_mul_div]

private theorem eval_two_mul_sub_mul_mrrw1KernelPoly {n t : ℕ} (htn : t < n) (a x : ℝ) :
    (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a).eval x =
      (((t : ℝ) + 1) / (n.choose t : ℝ)) *
        ((krawtchouk n t).eval a * (krawtchouk n (t + 1)).eval x -
          (krawtchouk n (t + 1)).eval a * (krawtchouk n t).eval x) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    eval_mrrw1KernelPoly]
  linarith [krawtchouk_christoffel_darboux htn x a]

/-- Nonnegativity of all Krawtchouk coefficients of the MRRW1 test polynomial
`f(x) = 2 (a - x) Q_t(x; a)^2` when `K_k(a; n) > 0` (`k ≤ t`) and `K_{t + 1}(a; n) < 0`. -/
private theorem mrrw1_testPoly_krawtchoukCoeff_nonneg {n t : ℕ} (htn : t < n) {a : ℝ}
    (hK_pos : ∀ k ≤ t, 0 < (krawtchouk n k).eval a)
    (hKt1_neg : (krawtchouk n (t + 1)).eval a < 0) :
    ∀ r ∈ Finset.range (n + 1),
      0 ≤ krawtchoukCoeff n
        (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a *
          mrrw1KernelPoly n t a) r := by
  let G : Polynomial ℝ := Polynomial.C (((t : ℝ) + 1) / (n.choose t : ℝ)) *
    (Polynomial.C ((krawtchouk n t).eval a) * krawtchouk n (t + 1) -
      Polynomial.C ((krawtchouk n (t + 1)).eval a) * krawtchouk n t)
  refine fun r _ => krawtchoukCoeff_mul_nonneg (fun r _ => ?_) (fun r _ => ?_) r
  · rw [krawtchoukCoeff_congr (g := G) (fun m _ => by
      simpa only [G, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C] using
        eval_two_mul_sub_mul_mrrw1KernelPoly htn a (m : ℝ))]
    simp only [G, krawtchoukCoeff_C_mul, krawtchoukCoeff_sub,
      krawtchoukCoeff_krawtchouk (by omega : t + 1 ≤ n), krawtchoukCoeff_krawtchouk htn.le]
    have hKt := hK_pos t le_rfl
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> linarith
  · rw [mrrw1KernelPoly, krawtchoukCoeff_sum]
    refine Finset.sum_nonneg fun k hk => ?_
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [krawtchoukCoeff_C_mul, krawtchoukCoeff_krawtchouk (hkt.trans htn.le)]
    have := (hK_pos k hkt).le
    split_ifs <;> positivity

/-- Zero-th Krawtchouk coefficient of the MRRW1 test polynomial `2 (a - x) Q_t(x; a)^2`. -/
private theorem mrrw1_testPoly_krawtchoukCoeff_zero {n t : ℕ} (htn : t < n) (a : ℝ) :
    krawtchoukCoeff n
      (Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * mrrw1KernelPoly n t a *
        mrrw1KernelPoly n t a) 0 =
      (((t : ℝ) + 1) / (n.choose t : ℝ)) * (-(krawtchouk n (t + 1)).eval a) *
        (krawtchouk n t).eval a := by
  have hct_ne : (n.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htn.le).ne'
  have hkk (j k : ℕ) : krawtchoukCoeff n (krawtchouk n j * krawtchouk n k) 0 =
      if j = k then (n.choose j : ℝ) else 0 := by
    simp only [krawtchoukCoeff, Polynomial.eval_mul, krawtchouk_zero, Polynomial.eval_one, mul_one,
      Nat.choose_zero_right, Nat.cast_one, ← mul_assoc, sum_choose_mul_krawtchouk_mul_krawtchouk]
    split_ifs <;> simp
  rw [krawtchoukCoeff_congr (g :=
        Polynomial.C (((t : ℝ) + 1) / (n.choose t : ℝ)) *
          ((Polynomial.C ((krawtchouk n t).eval a) * krawtchouk n (t + 1) -
            Polynomial.C ((krawtchouk n (t + 1)).eval a) * krawtchouk n t) *
            mrrw1KernelPoly n t a))
      (fun m _ => by
        rw [Polynomial.eval_mul, eval_two_mul_sub_mul_mrrw1KernelPoly htn]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, mul_assoc]),
    krawtchoukCoeff_C_mul, mrrw1KernelPoly, Finset.mul_sum, krawtchoukCoeff_sum,
    Finset.sum_congr rfl fun k _ => by
      rw [sub_mul, krawtchoukCoeff_sub, mul_mul_mul_comm, ← Polynomial.C_mul,
        krawtchoukCoeff_C_mul, hkk, mul_mul_mul_comm, ← Polynomial.C_mul,
        krawtchoukCoeff_C_mul, hkk],
    Finset.sum_eq_single t (fun k hk hne => by
        have hne' : t + 1 ≠ k := by
          have := Finset.mem_range.mp hk
          omega
        rw [ite_eq_right hne', ite_eq_right hne.symm]
        ring)
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) h),
    ite_eq_right (Nat.succ_ne_self t), ite_eq_left rfl]
  field_simp [hct_ne]
  ring

/-- **Finite first MRRW code-size bound** [McElieceRodemichRumseyWelch1977]: for every finite
binary code `C : Finset (ι → Bool)` (`n = |ι|`) of minimum distance at least `d`, and every `t`
with `1 ≤ t`, `2 (t + 1) ≤ n`, and `r₁(n, t) ≤ d`,
`|C| ≤ 2 (t + 1) · C(n, t + 1)`. -/
theorem mrrw1_card_le {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)} {d t : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    (ht1 : 1 ≤ t) (h2t : 2 * (t + 1) ≤ Fintype.card ι)
    (hr : krawtchoukSmallestRoot (Fintype.card ι) t ≤ (d : ℝ)) :
    (C.card : ℝ) ≤ 2 * ((t : ℝ) + 1) * ((Fintype.card ι).choose (t + 1) : ℝ) := by
  set n := Fintype.card ι
  have htn : t < n := by omega
  have hct_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn.le)
  obtain ⟨a, ha_ge_one, ha_lt_r, ha_zero, hK_pos, hKt1_neg⟩ :=
    exists_mrrw1_balance_point ht1 h2t
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha_ge_one
  let Q : Polynomial ℝ := mrrw1KernelPoly n t a
  let f : Polynomial ℝ := Polynomial.C 2 * (Polynomial.C a - Polynomial.X) * Q * Q
  have hf0_eq := mrrw1_testPoly_krawtchoukCoeff_zero htn a
  have hf0_pos : 0 < krawtchoukCoeff n f 0 := by
    rw [hf0_eq]
    have := hK_pos t le_rfl
    have : 0 < -(krawtchouk n (t + 1)).eval a := by linarith
    positivity
  have hf_neg : ∀ j ∈ Finset.Icc d n, f.eval (j : ℝ) ≤ 0 := fun j hj => by
    have hdj : a ≤ (j : ℝ) := ha_lt_r.le.trans (hr.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1))
    simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith only [hdj, mul_self_nonneg (Q.eval (j : ℝ))]
  have hf_zero : f.eval 0 / krawtchoukCoeff n f 0 =
      2 * ((t : ℝ) + 1) * (n.choose (t + 1) : ℝ) / a := by
    have h0 := eval_two_mul_sub_mul_mrrw1KernelPoly htn a 0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      sub_zero, krawtchouk_eval_zero] at h0
    field_simp [hct_pos.ne'] at h0
    have hQ1 : a * Q.eval 0 * (n.choose t : ℝ) =
        ((t : ℝ) + 1) * (-(krawtchouk n (t + 1)).eval a) * (n.choose t : ℝ) := by
      dsimp only [Q]
      linear_combination (h0 + ((t : ℝ) + 1) * ha_zero) / 2
    have hQ2 : a * Q.eval 0 * (n.choose t : ℝ) =
        ((t : ℝ) + 1) * ((n.choose (t + 1) : ℝ) * (krawtchouk n t).eval a) := by
      dsimp only [Q]
      linear_combination (h0 - ((t : ℝ) + 1) * ha_zero) / 2
    rw [div_eq_div_iff hf0_pos.ne' ha_pos.ne', hf0_eq]
    field_simp [hct_pos.ne']
    apply mul_right_cancel₀ hct_pos.ne'
    have hf0a : f.eval 0 * a * (n.choose t : ℝ) * (n.choose t : ℝ) =
        2 * (a * Q.eval 0 * (n.choose t : ℝ)) * (a * Q.eval 0 * (n.choose t : ℝ)) := by
      simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        sub_zero]
      ring
    rw [hf0a, congrArg₂ (fun x y => 2 * x * y) hQ1 hQ2]
    ring
  exact (delsarte_lp_bound hd hf0_pos
    (mrrw1_testPoly_krawtchoukCoeff_nonneg htn hK_pos hKt1_neg) hf_neg).trans
    (hf_zero.le.trans (div_le_self (by positivity) ha_ge_one))

/-- **Finite first MRRW rate bound** [McElieceRodemichRumseyWelch1977]: if `C : Finset (ι → Bool)`
(`n = |ι|`) has minimum distance at least `d` and `1 ≤ t`, `2 (t + 1) ≤ n`, `r₁(n, t) ≤ d`, then
`rate C ≤ binEntropy ((t + 1) / n) / log 2 + log₂ n / n`. -/
theorem mrrw1_rate_le {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)} {d t : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    (ht1 : 1 ≤ t) (h2t : 2 * (t + 1) ≤ Fintype.card ι)
    (hr : krawtchoukSmallestRoot (Fintype.card ι) t ≤ (d : ℝ)) :
    rate (C : Set (ι → Bool)) ≤
      Real.binEntropy (((t : ℝ) + 1) / (Fintype.card ι : ℝ)) / Real.log 2 +
        Real.logb 2 (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ) := by
  set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases C.eq_empty_or_nonempty with rfl | hC
  · have := Real.binEntropy_nonneg (p := ((t : ℝ) + 1) / n) (by positivity)
      ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : t + 1 ≤ n)))
    have := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
    simp only [Finset.coe_empty, rate, Nat.card_coe_set_eq, Set.ncard_empty, Nat.cast_zero,
      Real.logb_zero, zero_div]
    positivity
  have hchoose_le : (n.choose (t + 1) : ℝ) ≤
      Real.exp ((n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ))) :=
    (Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self (t + 1)))).trans <|
      Cslib.sum_choose_le_exp_mul_binEntropy (by positivity)
        ((div_le_iff₀ hn_pos).mpr (by
          linarith [show 2 * ((t : ℝ) + 1) ≤ (n : ℝ) by exact_mod_cast h2t]))
        (by
          rw [div_mul_cancel₀ _ hn_pos.ne']
          push_cast
          rfl)
  have hcomb : (C.card : ℝ) ≤
      (n : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ))) :=
    (mrrw1_card_le hd ht1 h2t hr).trans <|
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h2t) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hchoose_le hn_pos.le)
  have hlog_le : Real.log (C.card : ℝ) ≤
      Real.log (n : ℝ) + (n : ℝ) * Real.binEntropy (((t : ℝ) + 1) / (n : ℝ)) := by
    simpa only [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] using
      Real.log_le_log (Nat.cast_pos.mpr hC.card_pos) hcomb
  simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb]
  change Real.log (C.card : ℝ) / Real.log 2 / (n : ℝ) ≤ _
  field_simp
  linarith

end FiniteMRRW1

/-! ### Asymptotic first MRRW bound -/

section AsymptoticMRRW1

/-- The **first McEliece–Rodemich–Rumsey–Welch asymptotic rate bound**
`R₁(δ) = binEntropy (1 / 2 - √(δ (1 - δ))) / log 2` [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def mrrw1Rate (δ : ℝ) : ℝ :=
  Real.binEntropy (1 / 2 - Real.sqrt (δ * (1 - δ))) / Real.log 2

/-- Asymptotic smallest-root window bound: for `0 < δ < 1 / 2` and any `τ'` strictly between
`1 / 2 - √(δ (1 - δ))` and `1 / 2`, setting `t = ⌊τ' n⌋₊` satisfies `1 ≤ t`, `2 (t + 1) ≤ n`,
and `r₁(n, t) ≤ ⌈δ n⌉₊` for all sufficiently large `n`. -/
private theorem krawtchoukSmallestRoot_le_ceil_of_large {δ τ' : ℝ}
    (hδ_lt : δ < 1 / 2)
    (hτ_lt_τ' : 1 / 2 - Real.sqrt (δ * (1 - δ)) < τ') (hτ'_lt : τ' < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      let t := ⌊τ' * (n : ℝ)⌋₊
      1 ≤ t ∧ 2 * (t + 1) ≤ n ∧ krawtchoukSmallestRoot n t ≤ (⌈δ * (n : ℝ)⌉₊ : ℝ) := by
  have hτ'_pos : 0 < τ' := by
    linarith only [hτ_lt_τ', (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by nlinarith only [hδ_lt] : δ * (1 - δ) < (1 / 2) ^ 2)]
  have hsqrt_τ'_gt : 1 / 2 - δ < Real.sqrt (τ' * (1 - τ')) := by
    have hsq := (Real.lt_sqrt (by linarith only [hτ'_lt] : (0 : ℝ) ≤ 1 / 2 - τ')).mp
      (by linarith only [hτ_lt_τ'] : 1 / 2 - τ' < Real.sqrt (δ * (1 - δ)))
    exact (Real.lt_sqrt (by linarith only [hδ_lt])).mpr (by nlinarith only [hsq])
  have hm_lim : Tendsto (fun m : ℕ => (1 - 1 / (m : ℝ)) * Real.sqrt (τ' * (1 - τ'))) atTop
      (nhds (Real.sqrt (τ' * (1 - τ')))) := by
    simpa only [sub_zero, one_mul] using (tendsto_const_nhds (x := (1 : ℝ)).sub
      tendsto_one_div_atTop_nhds_zero_nat).mul_const (Real.sqrt (τ' * (1 - τ')))
  obtain ⟨m, hm1, hm_gt⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hm_lim.eventually (lt_mem_nhds hsqrt_τ'_gt))).exists
  let g (n : ℕ) : ℝ := τ' - ((m : ℝ) + 1) / (n : ℝ)
  have hg_lim : Tendsto g atTop (nhds τ') := by
    simpa only [g, sub_zero] using tendsto_const_nhds (x := τ').sub
      ((tendsto_const_nhds (x := (m : ℝ) + 1)).div_atTop tendsto_natCast_atTop_atTop)
  have h1m_nn : 0 ≤ 1 - 1 / (m : ℝ) :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hm1)).mpr (by exact_mod_cast hm1))
  filter_upwards [Filter.eventually_ge_atTop 1, hg_lim.eventually (lt_mem_nhds hτ'_pos),
    (((hg_lim.mul_const (1 - τ')).sqrt).const_mul (1 - 1 / (m : ℝ))).eventually (lt_mem_nhds hm_gt),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / (1 / 2 - τ'))]
    with n hn1 hg_pos hf_gt hbig2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set t : ℕ := ⌊τ' * (n : ℝ)⌋₊
  have ht_le : (t : ℝ) ≤ τ' * (n : ℝ) := Nat.floor_le (by positivity)
  have ht_gt : τ' * (n : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have hg_mul : g n * (n : ℝ) = τ' * (n : ℝ) - ((m : ℝ) + 1) := by
    dsimp only [g]
    rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']
  have hmt : m ≤ t := by
    exact_mod_cast (by nlinarith only [hg_pos, hg_mul, ht_gt, hn_pos] : (m : ℝ) < (t : ℝ)).le
  have h2t1 : 2 * (t + 1) ≤ n := by
    exact_mod_cast (by
      linarith only [ht_le, (div_le_iff₀ (sub_pos.mpr hτ'_lt)).mp hbig2] : 2 * ((t : ℝ) + 1) ≤ n)
  refine ⟨hm1.trans hmt, h2t1, ?_⟩
  have hwin := krawtchoukSmallestRoot_le_window (n := n) hm1 hmt (by omega)
  have hsqrt_ge : Real.sqrt (g n * (1 - τ')) * (n : ℝ) ≤
      Real.sqrt (((t - m + 1 : ℕ) : ℝ) * ((n - t + m : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq hn_pos.le, ← Real.sqrt_mul (by nlinarith only [hg_pos, hτ'_lt])]
    refine Real.sqrt_le_sqrt ?_
    have hlo : g n * (n : ℝ) ≤ ((t - m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hmt, Nat.cast_one, hg_mul]
      linarith only [ht_gt]
    have hhi : (1 - τ') * (n : ℝ) ≤ ((n - t + m : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : t ≤ n)]
      linarith only [ht_le, Nat.cast_nonneg (α := ℝ) m]
    nlinarith only [mul_le_mul hlo hhi (by nlinarith only [hτ'_lt, hn_pos]) (Nat.cast_nonneg _)]
  exact (by nlinarith only [hwin, hf_gt, hsqrt_ge, h1m_nn, hn_pos] :
    krawtchoukSmallestRoot n t ≤ δ * (n : ℝ)).trans (Nat.le_ceil _)

private theorem eventually_rate_le_of_half {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)}
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y →
      (1 / 2 : ℝ) * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ ε := by
  have hplot := Filter.eventually_inf_principal.mp <|
    eventually_logb_card_le_of_le_hammingDist (α := Bool)
      (l := l ⊓ Filter.principal {s | (C s).Nonempty}) (C := C) (δ := 1 / 2)
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h => h))
      (by norm_num) (by norm_num) hC (hn.mono_left inf_le_left) hε
  filter_upwards [hplot, hn.eventually_ge_atTop 1] with s hs hs1
  simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat]
  by_cases hne : (C s).Nonempty
  · have hs' := hs hne
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hs'
    rw [div_le_iff₀ (Nat.cast_pos.mpr hs1)]
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne, hε.le]

/-- **The asymptotic first MRRW bound** [McElieceRodemichRumseyWelch1977]: for every family of
binary codes `C s : Finset (ιs s → Bool)` whose block lengths `|ιs s|` tend to infinity along a
filter `l` and whose relative minimum distances are at least `δ ∈ [0, 1 / 2]`,
`rate (C s) ≤ mrrw1Rate δ + ε` holds eventually along `l` for every `ε > 0`. -/
theorem eventually_rate_le_mrrw1 {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw1Rate δ + ε := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    rw [show mrrw1Rate 0 = 1 by simp [mrrw1Rate, one_div, Real.binEntropy_two_inv, hlog2.ne']]
    refine le_add_of_le_of_nonneg ?_ hε.le
    simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool, Nat.cast_ofNat]
    rcases Nat.eq_zero_or_pos (C s).card with h0 | h0
    · simp [h0]
    rw [div_le_one (Nat.cast_pos.mpr hs1),
      Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast h0), Real.rpow_natCast]
    exact_mod_cast (Finset.card_le_univ (C s)).trans_eq (by simp)
  rcases hδ.eq_or_lt with rfl | hδ_lt
  · have hmhalf : mrrw1Rate (1 / 2) = 0 := by
      rw [mrrw1Rate, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), sub_self, Real.binEntropy_zero, zero_div]
    simpa only [hmhalf, zero_add] using eventually_rate_le_of_half hC hn hε
  set τ : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
  have hτ_lt : τ < 1 / 2 := sub_lt_self _ (Real.sqrt_pos.mpr (by nlinarith only [hδ_pos, hδ_lt]))
  have hF_cont : Continuous fun x => Real.binEntropy x / Real.log 2 :=
    Real.binEntropy_continuous.div_const _
  obtain ⟨τ', hτ'_ent, hτ_lt_τ', hτ'_lt⟩ := mem_closure_iff_nhds.mp
    (closure_Ioo hτ_lt.ne ▸ Set.left_mem_Icc.mpr hτ_lt.le) _
    (hF_cont.tendsto τ (Iio_mem_nhds (by linarith only [hε] : mrrw1Rate δ < mrrw1Rate δ + ε / 2)))
  have hτ'_pos : 0 < τ' := by
    linarith only [show 1 / 2 - Real.sqrt (δ * (1 - δ)) < τ' from hτ_lt_τ',
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        (by nlinarith only [hδ_lt] : δ * (1 - δ) < (1 / 2) ^ 2)]
  have hfrac : Tendsto (fun n : ℕ => ((⌊τ' * (n : ℝ)⌋₊ : ℝ) + 1) / (n : ℝ)) atTop (nhds τ') :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := τ')).add tendsto_one_div_atTop_nhds_zero_nat)
      (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        exact (le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr (Nat.lt_floor_add_one _).le)
      (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']
        linarith [Nat.floor_le (by positivity : 0 ≤ τ' * (n : ℝ))])
  filter_upwards [hn.eventually (krawtchoukSmallestRoot_le_ceil_of_large hδ_lt hτ_lt_τ' hτ'_lt),
    hn.eventually (((hF_cont.tendsto τ').comp hfrac).eventually (gt_mem_nhds hτ'_ent)),
    hn.eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.comp hn).eventually
      (Real.eventually_log_le_mul_rpow one_pos (mul_pos (half_pos hε) hlog2))]
    with s ⟨ht1, h2t1, hr_le_d⟩ hs_ent hs1 hslog
  dsimp only [Function.comp_apply] at hs_ent hslog
  have htail : Real.logb 2 (Fintype.card (ιs s) : ℝ) / (Fintype.card (ιs s) : ℝ) ≤ ε / 2 := by
    rw [Real.rpow_one] at hslog
    rw [div_le_iff₀ (Nat.cast_pos.mpr hs1), Real.logb, div_le_iff₀ hlog2]
    linarith only [hslog]
  linarith [mrrw1_rate_le (le_minDist_iff.mpr fun x hx y hy hxy =>
    mod_cast Nat.ceil_le.mpr (hC s x hx y hy hxy)) ht1 h2t1 hr_le_d]

end AsymptoticMRRW1

end Cslib.Code
