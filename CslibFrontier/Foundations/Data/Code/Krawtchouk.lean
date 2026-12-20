/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.Krawtchouk
public import CslibFrontier.Foundations.Algebra.Polynomial.ThreeTermOrthogonal
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Krawtchouk polynomials and Delsarte's linear programming bound

This module develops binary Krawtchouk polynomials, their orthogonality, symmetry,
Christoffel–Darboux identity, nonnegative linearization, MacWilliams–Delsarte inequalities, and
Delsarte's linear programming upper bound for unrestricted binary codes [Delsarte1972]
[Delsarte1973] [MacWilliamsSloane1977] [McElieceRodemichRumseyWelch1977]:

1. **Binary Krawtchouk polynomials (`krawtchouk`):**
   Defined as `Polynomial.krawtchoukPoly ℝ 2 n k`, satisfying `K_0(x; n) = 1`,
   `K_1(x; n) = n - 2 x`, and `(k + 2) K_{k + 2}(x; n) = (n - 2 x) K_{k + 1}(x; n) -`
   `(n - k) K_k(x; n)`, with exact degree
   `k` (`natDegree_krawtchouk`), leading coefficient `(-2) ^ k / k!` (`leadingCoeff_krawtchouk`),
   value `C(n, k)` at `0` (`krawtchouk_eval_zero`), and reflection symmetry
   `K_k(n - x; n) = (-1) ^ k K_k(x; n)` (`krawtchouk_eval_sub`).
2. **Walsh character-sum identity, orthogonality, symmetry, and linearization:**
   For every finite type `ι` (`n = |ι|`), `x : ι → Bool`, and `k : ℕ`,
   `K_k(weight x; n) = ∑_{S ∈ powersetCard k univ} χ_S(x)`
   (`krawtchouk_eval_weight_eq_sum_powersetCard`). Character orthogonality on the Boolean cube
   immediately yields discrete orthogonality (`sum_choose_mul_krawtchouk_mul_krawtchouk`),
   orthogonality against all polynomials of degree `< k`
   (`sum_choose_mul_krawtchouk_mul_poly_eq_zero`), symmetry
   `C(n, m) K_k(m; n) = C(n, k) K_m(k; n)` (`choose_mul_krawtchouk_eq`), Krawtchouk-basis
   expansion (`poly_eval_eq_sum_krawtchoukCoeff`), and nonnegativity of Krawtchouk coefficients
   of products (`krawtchoukCoeff_mul_nonneg`).
3. **Christoffel–Darboux identity (`krawtchouk_christoffel_darboux`):**
   For every `t < n` and all `x, a : ℝ`,
   `((t + 1) / C(n, t)) (K_{t + 1}(x; n) K_t(a; n) - K_t(x; n) K_{t + 1}(a; n)) =`
   `2 (a - x) ∑_{k ≤ t} K_k(x; n) K_k(a; n) / C(n, k)`.
4. **MacWilliams–Delsarte inequalities and Delsarte's LP bound:**
   For every nonempty unrestricted binary code `C : Finset (ι → Bool)` with distance distribution
   `distanceDistribution C j = |{(c, c') ∈ C × C | d_H(c, c') = j}| / |C|`, every `k ≤ |ι|`
   satisfies `∑_{j ≤ |ι|} A_j(C) K_k(j; |ι|) ≥ 0`
   (`sum_distanceDistribution_mul_krawtchouk_nonneg`). Consequently, every polynomial `f` with
   nonnegative Krawtchouk coefficients (`f_0 > 0`) that is nonpositive on `{d, …, |ι|}` bounds
   every code of minimum distance at least `d` by `|C| ≤ f(0) / f_0` (`delsarte_lp_bound`,
   `delsarte_lp_bound_of_coeffs`).

## Main definitions

* `Cslib.Code.krawtchouk`: the `k`-th binary Krawtchouk polynomial `K_k(X; n) ∈ ℝ[X]`.
* `Cslib.Code.krawtchoukCoeff`: the `k`-th Krawtchouk expansion coefficient of a real polynomial.
* `Cslib.Code.krawtchoukFamily`: the `OrthogonalPolyFamily` bundle of binary Krawtchouk polynomials.
* `Cslib.Code.distanceDistribution`: the distance distribution `A_j(C)` of a finite binary code.

## Main results

* `Cslib.Code.krawtchouk_eval_recurrence`, `Cslib.Code.natDegree_krawtchouk`,
  `Cslib.Code.leadingCoeff_krawtchouk`, `Cslib.Code.krawtchouk_eval_zero`,
  `Cslib.Code.krawtchouk_eval_sub`: basic algebraic properties of `krawtchouk`.
* `Cslib.Code.krawtchouk_eval_weight_eq_sum_powersetCard`: Walsh character-sum formula.
* `Cslib.Code.sum_choose_mul_krawtchouk_mul_krawtchouk`,
  `Cslib.Code.sum_choose_mul_krawtchouk_mul_poly_eq_zero`: Krawtchouk orthogonality.
* `Cslib.Code.choose_mul_krawtchouk_eq`: reciprocity `C(n, m) K_k(m; n) = C(n, k) K_m(k; n)`.
* `Cslib.Code.poly_eval_eq_sum_krawtchoukCoeff`, `Cslib.Code.krawtchoukCoeff_mul_nonneg`:
  Krawtchouk expansion and nonnegative linearization of products.
* `Cslib.Code.krawtchouk_christoffel_darboux`: Christoffel–Darboux identity.
* `Cslib.Code.sum_distanceDistribution_mul_krawtchouk_nonneg`: MacWilliams–Delsarte inequality.
* `Cslib.Code.delsarte_lp_bound`, `Cslib.Code.delsarte_lp_bound_of_coeffs`: Delsarte's LP bound.

## References

* [P. Delsarte, *Bounds for Unrestricted Codes, by Linear Programming*][Delsarte1972]
* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte–MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

open scoped BigOperators

public section

namespace Cslib.Code

/-! ### Binary Krawtchouk polynomials and three-term recurrence -/

section KrawtchoukPoly

/-- The `k`-th binary Krawtchouk polynomial `K_k(X; n) ∈ ℝ[X]`, specializing the `q`-ary
`Polynomial.krawtchoukPoly` to `q = 2` (so `K_0 = 1`, `K_1 = n - 2 X`, and
`(k + 2) K_{k + 2} = (n - 2 X) K_{k + 1} - (n - k) K_k`)
[MacWilliamsSloane1977] [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def krawtchouk (n k : ℕ) : Polynomial ℝ :=
  Polynomial.krawtchoukPoly ℝ 2 n k

/-- `K_0(X; n) = 1`. -/
@[simp] theorem krawtchouk_zero (n : ℕ) : krawtchouk n 0 = 1 :=
  Polynomial.krawtchoukPoly_zero (2 : ℝ) n

/-- `K_1(X; n) = n - 2 X`. -/
@[simp] theorem krawtchouk_one (n : ℕ) :
    krawtchouk n 1 = Polynomial.C (n : ℝ) - 2 * Polynomial.X := by
  rw [krawtchouk, Polynomial.krawtchoukPoly_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
    Polynomial.C_ofNat]

private theorem krawtchouk_recurrence (n k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * krawtchouk n (k + 2) =
      (Polynomial.C (n : ℝ) - 2 * Polynomial.X) * krawtchouk n (k + 1) -
        Polynomial.C ((n : ℝ) - (k : ℝ)) * krawtchouk n k := by
  have h := Polynomial.krawtchoukPoly_three_term (2 : ℝ) n k
  rw [show ((n : ℝ) - ((k : ℝ) + 1)) * (2 - 1) + ((k : ℝ) + 1) = (n : ℝ) by ring,
    show (2 - 1 : ℝ) * ((n : ℝ) - (k : ℝ)) = (n : ℝ) - (k : ℝ) by ring,
    Polynomial.C_ofNat] at h
  exact h

/-- Three-term recurrence for binary Krawtchouk polynomials evaluated at any `x : ℝ`. -/
theorem krawtchouk_eval_recurrence (n k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * (krawtchouk n (k + 2)).eval x =
      ((n : ℝ) - 2 * x) * (krawtchouk n (k + 1)).eval x -
        ((n : ℝ) - (k : ℝ)) * (krawtchouk n k).eval x := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_X] using
    congrArg (Polynomial.eval x) (krawtchouk_recurrence n k)

/-- `krawtchouk n k` has exact degree `k`. -/
theorem natDegree_krawtchouk (n k : ℕ) : (krawtchouk n k).natDegree = k :=
  Polynomial.natDegree_krawtchoukPoly two_ne_zero n k

/-- `krawtchouk n k` has leading coefficient `(-2) ^ k / k!`. -/
theorem leadingCoeff_krawtchouk (n k : ℕ) :
    (krawtchouk n k).leadingCoeff = (-2 : ℝ) ^ k / (k.factorial : ℝ) :=
  Polynomial.leadingCoeff_krawtchoukPoly two_ne_zero n k

/-- Every Krawtchouk polynomial is nonzero. -/
theorem krawtchouk_ne_zero (n k : ℕ) : krawtchouk n k ≠ 0 :=
  Polynomial.krawtchoukPoly_ne_zero two_ne_zero n k

/-- Evaluation at `0`: `K_k(0; n) = C(n, k)` for all `n, k : ℕ`. -/
theorem krawtchouk_eval_zero (n k : ℕ) :
    (krawtchouk n k).eval 0 = (n.choose k : ℝ) := by
  rw [krawtchouk, Polynomial.eval_krawtchoukPoly_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    one_pow, mul_one]

/-- Reflection symmetry `K_k(n - x; n) = (-1) ^ k · K_k(x; n)`. -/
theorem krawtchouk_eval_sub (n : ℕ) :
    ∀ (k : ℕ) (x : ℝ), (krawtchouk n k).eval ((n : ℝ) - x) = (-1 : ℝ) ^ k * (krawtchouk n k).eval x
  | 0, _ => by simp
  | 1, x => by
    simp only [krawtchouk_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, pow_one]
    ring
  | k + 2, x => by
      apply mul_left_cancel₀ (by positivity : (k : ℝ) + 2 ≠ 0)
      have hrec1 := krawtchouk_eval_recurrence n k ((n : ℝ) - x)
      rw [krawtchouk_eval_sub n k x, krawtchouk_eval_sub n (k + 1) x] at hrec1
      linear_combination hrec1 - (-1 : ℝ) ^ k * krawtchouk_eval_recurrence n k x

/-- Evaluation at `n`: `K_k(n; n) = (-1) ^ k · C(n, k)`. -/
theorem krawtchouk_eval_self (n k : ℕ) :
    (krawtchouk n k).eval (n : ℝ) = (-1 : ℝ) ^ k * (n.choose k : ℝ) := by
  simpa only [sub_zero, krawtchouk_eval_zero] using krawtchouk_eval_sub n k 0

end KrawtchoukPoly

/-! ### Walsh character-sum identity, orthogonality, symmetry, and linearization -/

section CharacterSum

variable {ι : Type*} [Fintype ι]

/-- **Walsh character-sum formula for Krawtchouk polynomials**: for every finite type `ι`,
`x : ι → Bool`, and `k : ℕ`,
`K_k(weight x; |ι|) = ∑_{S ∈ powersetCard k univ} χ_S(x)`. -/
theorem krawtchouk_eval_weight_eq_sum_powersetCard (x : ι → Bool) (k : ℕ) :
    (krawtchouk (Fintype.card ι) k).eval (BitString.weight x : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, BitString.chi ℝ S x := by
  let T : Finset ι := Finset.univ.filter fun i => x i = true
  classical
  change (Polynomial.krawtchoukPoly ℝ 2 (Fintype.card ι) k).eval (T.card : ℝ) = _
  rw [← Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly (2 : ℝ) T k]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_pow, mul_one, BitString.chi]
  have hpt : ∀ i ∈ S, (-1 : ℝ) ^ (x i).toNat = if x i = true then (-1 : ℝ) else 1 := fun i _ => by
    cases x i <;> simp
  rw [Finset.prod_congr rfl hpt, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext i
  simp [T, and_comm]

private theorem sum_range_choose_mul_eq_sum_bitString (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * f m =
      ∑ x : BitString n, f (BitString.weight x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := BitString.weight) (t := Finset.range (n + 1))
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length x)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  change _ = ∑ x ∈ BitString.weightLayer n m, f (BitString.weight x)
  rw [Finset.sum_congr rfl fun x hx => by rw [BitString.mem_weightLayer.mp hx],
    Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul]

private theorem krawtchouk_eval_weight_fin {n : ℕ} (x : BitString n) (k : ℕ) :
    (krawtchouk n k).eval (BitString.weight x : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, BitString.chi ℝ S x := by
  simpa only [Fintype.card_fin] using
    krawtchouk_eval_weight_eq_sum_powersetCard (ι := Fin n) x k

private theorem krawtchouk_eval_weight_fin_mul {n : ℕ} (x : BitString n) (j ℓ : ℕ) :
    (krawtchouk n j).eval (BitString.weight x : ℝ) *
        (krawtchouk n ℓ).eval (BitString.weight x : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
          BitString.chi ℝ (symmDiff S T) x := by
  sum_ring [krawtchouk_eval_weight_fin, BitString.chi_mul_chi]

/-- **Krawtchouk orthogonality** [MacWilliamsSloane1977] [McElieceRodemichRumseyWelch1977]:
for all `n, k, ℓ : ℕ`,
`∑_{m ≤ n} C(n, m) K_k(m; n) K_ℓ(m; n) = if k = ℓ then 2 ^ n C(n, k) else 0`. -/
theorem sum_choose_mul_krawtchouk_mul_krawtchouk (n k ℓ : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) *
        (krawtchouk n ℓ).eval (m : ℝ) =
      if k = ℓ then (2 : ℝ) ^ n * (n.choose k : ℝ) else 0 := by
  rw [show ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) *
      (krawtchouk n ℓ).eval (m : ℝ) =
      ∑ x : BitString n, (krawtchouk n k).eval (BitString.weight x : ℝ) *
        (krawtchouk n ℓ).eval (BitString.weight x : ℝ) by
    simpa only [mul_assoc] using sum_range_choose_mul_eq_sum_bitString n
      fun m => (krawtchouk n k).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ)]
  simp_rw [krawtchouk_eval_weight_fin_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ x : BitString n, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        BitString.chi ℝ (symmDiff S T) x = if k = ℓ then (2 : ℝ) ^ n else 0 := fun S hS => by
    rw [Finset.sum_comm]
    simp_rw [BitString.sum_chi, Fintype.card_fin, ← Finset.bot_eq_empty, symmDiff_eq_bot,
      Finset.sum_ite_eq, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

/-- Every polynomial of degree at most `m` is a real linear combination of `K_0, …, K_m`. -/
theorem exists_krawtchouk_linear_comb (n m : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ m) :
    ∃ c : ℕ → ℝ, P = ∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * krawtchouk n j :=
  Polynomial.exists_coeffs_eq_sum_krawtchoukPoly two_ne_zero n m P hP

/-- **Orthogonality against lower-degree polynomials**: for any `P : Polynomial ℝ`
with `P.natDegree < k`, `∑_{m ≤ n} C(n, m) K_k(m; n) P(m) = 0`. -/
theorem sum_choose_mul_krawtchouk_mul_poly_eq_zero {n k : ℕ}
    {P : Polynomial ℝ} (hP : P.natDegree < k) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) *
        P.eval (m : ℝ) = 0 := by
  cases k with
  | zero => exact absurd hP (Nat.not_lt_zero _)
  | succ k' =>
      obtain ⟨c, rfl⟩ := exists_krawtchouk_linear_comb n k' P (Nat.lt_succ_iff.mp hP)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : k' + 1 ≠ j := (Finset.mem_range.mp hj).ne'
      simp_rw [mul_left_comm _ (c j), ← Finset.mul_sum, sum_choose_mul_krawtchouk_mul_krawtchouk]
      simp only [hne, ↓reduceIte, mul_zero]

/-- **Krawtchouk reciprocity / symmetry**: for all `n, k, m : ℕ`,
`C(n, m) K_k(m; n) = C(n, k) K_m(k; n)`. -/
theorem choose_mul_krawtchouk_eq (n k m : ℕ) :
    (n.choose m : ℝ) * (krawtchouk n k).eval (m : ℝ) =
      (n.choose k : ℝ) * (krawtchouk n m).eval (k : ℝ) := by
  let chiSet (S T : Finset (Fin n)) : ℝ := BitString.chi ℝ S (fun i => decide (i ∈ T))
  have hsym : ∀ S T : Finset (Fin n), chiSet S T = chiSet T S := fun S T => by
    simp only [chiSet, BitString.chi_eq_prod_univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  have hcount (a b : ℕ) :
      (n.choose a : ℝ) * (krawtchouk n b).eval (a : ℝ) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b, chiSet S T := by
    have hinner : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b, chiSet S T) =
          (krawtchouk n b).eval (a : ℝ) := fun T hT => by
      have h := krawtchouk_eval_weight_fin (fun i : Fin n => decide (i ∈ T)) b
      simpa [BitString.weight, (Finset.mem_powersetCard.mp hT).2, chiSet] using h.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcount m k, hcount k m, Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => hsym S T

/-- Evaluation at `1`: for `n ≠ 0`, `K_k(1; n) = C(n, k) (n - 2 k) / n`. -/
theorem krawtchouk_eval_one {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (krawtchouk n k).eval 1 = (n.choose k : ℝ) * ((n : ℝ) - 2 * (k : ℝ)) / (n : ℝ) := by
  have h := choose_mul_krawtchouk_eq n k 1
  simp only [Nat.choose_one_right, Nat.cast_one, krawtchouk_one, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact eq_div_of_mul_eq hnR (by linarith)

/-- The `k`-th Krawtchouk expansion coefficient of a real polynomial `f` on `{0, …, n}`. -/
@[expose] noncomputable def krawtchoukCoeff (n : ℕ) (f : Polynomial ℝ) (k : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * f.eval (m : ℝ) *
      (krawtchouk n k).eval (m : ℝ)) /
    ((2 : ℝ) ^ n * (n.choose k : ℝ))

/-- `krawtchoukCoeff n f k` depends only on the values of `f` on `{0, …, n}`. -/
theorem krawtchoukCoeff_congr {n : ℕ} {f g : Polynomial ℝ}
    (h : ∀ m ≤ n, f.eval (m : ℝ) = g.eval (m : ℝ)) (k : ℕ) :
    krawtchoukCoeff n f k = krawtchoukCoeff n g k := by
  rw [krawtchoukCoeff, krawtchoukCoeff]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- `krawtchoukCoeff n 0 k = 0`. -/
theorem krawtchoukCoeff_zero (n k : ℕ) : krawtchoukCoeff n 0 k = 0 := by
  simp [krawtchoukCoeff]

/-- `krawtchoukCoeff` is additive in `f`. -/
theorem krawtchoukCoeff_add (n : ℕ) (f g : Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (f + g) k = krawtchoukCoeff n f k + krawtchoukCoeff n g k := by
  sum_ring [krawtchoukCoeff, Polynomial.eval_add]

/-- `krawtchoukCoeff` respects subtraction in `f`. -/
theorem krawtchoukCoeff_sub (n : ℕ) (f g : Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (f - g) k = krawtchoukCoeff n f k - krawtchoukCoeff n g k := by
  sum_ring [krawtchoukCoeff, Polynomial.eval_sub]

/-- `krawtchoukCoeff` is homogeneous in `f`. -/
theorem krawtchoukCoeff_C_mul (n : ℕ) (c : ℝ) (f : Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (Polynomial.C c * f) k = c * krawtchoukCoeff n f k := by
  sum_ring [krawtchoukCoeff, Polynomial.eval_mul, Polynomial.eval_C]

/-- `krawtchoukCoeff` distributes over finite sums of polynomials. -/
theorem krawtchoukCoeff_sum {α : Type*} (s : Finset α) (n : ℕ) (f : α → Polynomial ℝ) (k : ℕ) :
    krawtchoukCoeff n (∑ i ∈ s, f i) k = ∑ i ∈ s, krawtchoukCoeff n (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [krawtchoukCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, krawtchoukCoeff_add, Finset.sum_insert ha, ih]

/-- The Krawtchouk coefficients of `krawtchouk n j` (`j ≤ n`) are `δ_{j, k}`. -/
theorem krawtchoukCoeff_krawtchouk {n j : ℕ} (hj : j ≤ n) (k : ℕ) :
    krawtchoukCoeff n (krawtchouk n j) k = if j = k then 1 else 0 := by
  rw [krawtchoukCoeff, sum_choose_mul_krawtchouk_mul_krawtchouk]
  split_ifs with hjk
  · subst hjk
    exact div_self (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'))
  · exact zero_div _

/-- **Krawtchouk-basis expansion on `{0, …, n}`**: every real polynomial `f` agrees on all
integers `m ≤ n` with `∑_{k ≤ n} krawtchoukCoeff n f k · K_k(m; n)`. -/
theorem poly_eval_eq_sum_krawtchoukCoeff (n : ℕ) (f : Polynomial ℝ) {m : ℕ} (hm : m ≤ n) :
    f.eval (m : ℝ) =
      ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k * (krawtchouk n k).eval (m : ℝ) := by
  apply mul_left_cancel₀ (mul_ne_zero (by positivity : (2 : ℝ) ^ n ≠ 0)
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'))
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (2 : ℝ) ^ n * (n.choose m : ℝ) * (krawtchoukCoeff n f k * (krawtchouk n k).eval (m : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), f.eval (j : ℝ) *
          ((n.choose k : ℝ) * (krawtchouk n j).eval (k : ℝ) * (krawtchouk n m).eval (k : ℝ)) := by
    intro k hk
    have hck : (n.choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
    have hclear : (2 : ℝ) ^ n * (n.choose m : ℝ) *
        (krawtchoukCoeff n f k * (krawtchouk n k).eval (m : ℝ)) =
        (krawtchouk n m).eval (k : ℝ) * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * f.eval (j : ℝ) * (krawtchouk n k).eval (j : ℝ) := by
      rw [krawtchoukCoeff]
      field_simp [hck]
      linear_combination (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * f.eval (j : ℝ) * (krawtchouk n k).eval (j : ℝ)) *
        choose_mul_krawtchouk_eq n k m
    rw [hclear, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination f.eval (j : ℝ) * (krawtchouk n m).eval (k : ℝ) *
      choose_mul_krawtchouk_eq n k j
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_choose_mul_krawtchouk_mul_krawtchouk, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_of_le hm, ↓reduceIte]
  ring

/-- Triple-Krawtchouk sum is nonnegative (Hamming association scheme intersection numbers):
`0 ≤ ∑_{m ≤ n} C(n, m) K_j(m; n) K_ℓ(m; n) K_r(m; n)`. -/
theorem sum_choose_mul_krawtchouk_triple_nonneg (n j ℓ r : ℕ) :
    0 ≤ ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (krawtchouk n j).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ) *
        (krawtchouk n r).eval (m : ℝ) := by
  rw [show ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (krawtchouk n j).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ) *
        (krawtchouk n r).eval (m : ℝ) =
      ∑ x : BitString n, (krawtchouk n j).eval (BitString.weight x : ℝ) *
        (krawtchouk n ℓ).eval (BitString.weight x : ℝ) *
        (krawtchouk n r).eval (BitString.weight x : ℝ) by
    simpa only [mul_assoc] using sum_range_choose_mul_eq_sum_bitString n
      fun m => (krawtchouk n j).eval (m : ℝ) * (krawtchouk n ℓ).eval (m : ℝ) *
        (krawtchouk n r).eval (m : ℝ)]
  have hchar : ∀ x : BitString n,
      (krawtchouk n j).eval (BitString.weight x : ℝ) *
          (krawtchouk n ℓ).eval (BitString.weight x : ℝ) *
          (krawtchouk n r).eval (BitString.weight x : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              BitString.chi ℝ (symmDiff (symmDiff S T) U) x := fun x => by
    sum_ring [krawtchouk_eval_weight_fin_mul, krawtchouk_eval_weight_fin, BitString.chi_mul_chi]
  simp_rw [hchar]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun T _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun U _ => ?_
  rw [BitString.sum_chi]
  split_ifs <;> positivity

/-- **Nonnegative linearization of products** [McElieceRodemichRumseyWelch1977]:
if `f` and `g` both have nonnegative Krawtchouk coefficients on `{0, …, n}`, then so does `f * g`.
-/
theorem krawtchoukCoeff_mul_nonneg {n : ℕ} {f g : Polynomial ℝ}
    (hf : ∀ j ∈ Finset.range (n + 1), 0 ≤ krawtchoukCoeff n f j)
    (hg : ∀ ℓ ∈ Finset.range (n + 1), 0 ≤ krawtchoukCoeff n g ℓ)
    (r : ℕ) :
    0 ≤ krawtchoukCoeff n (f * g) r := by
  rw [krawtchoukCoeff]
  refine div_nonneg ?_ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hpt : ∀ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * (f * g).eval (m : ℝ) * (krawtchouk n r).eval (m : ℝ) =
        ∑ j ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (n + 1),
          krawtchoukCoeff n f j * krawtchoukCoeff n g ℓ *
            ((n.choose m : ℝ) * (krawtchouk n j).eval (m : ℝ) *
              (krawtchouk n ℓ).eval (m : ℝ) * (krawtchouk n r).eval (m : ℝ)) := fun m hm => by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Polynomial.eval_mul, poly_eval_eq_sum_krawtchoukCoeff n f hmn,
      poly_eval_eq_sum_krawtchoukCoeff n g hmn]
    sum_ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun ℓ hℓ => ?_
  rw [← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg (hf j hj) (hg ℓ hℓ))
    (sum_choose_mul_krawtchouk_triple_nonneg n j ℓ r)

end CharacterSum

/-! ### Three-term orthogonal family and Christoffel–Darboux identity -/

section ChristoffelDarboux

private theorem krawtchouk_three_term_zero (n : ℕ) :
    Polynomial.X * krawtchouk n 0 =
      Polynomial.C (-((((0 : ℕ) : ℝ) + 1) / 2)) * krawtchouk n 1 +
        Polynomial.C ((n : ℝ) / 2) * krawtchouk n 0 := by
  ext i
  rcases i with _ | _ | i <;> simp [Polynomial.coeff_X]
  ring

private theorem krawtchouk_three_term (n k : ℕ) (hk1 : 1 ≤ k) :
    Polynomial.X * krawtchouk n k =
      Polynomial.C (-(((k : ℝ) + 1) / 2)) * krawtchouk n (k + 1) +
        Polynomial.C ((n : ℝ) / 2) * krawtchouk n k +
        Polynomial.C (-(((n : ℝ) - (k : ℝ) + 1) / 2)) * krawtchouk n (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply mul_left_cancel₀ (show Polynomial.C (2 : ℝ) ≠ 0 by simp)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    mul_add, ← mul_assoc, ← map_mul]
  rw [show (2 : ℝ) * -(((m : ℝ) + 1 + 1) / 2) = -((m : ℝ) + 2) by ring,
    show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
    show (2 : ℝ) * -(((n : ℝ) - ((m : ℝ) + 1) + 1) / 2) = -((n : ℝ) - (m : ℝ)) by ring,
    map_neg, map_neg, Polynomial.C_ofNat]
  linear_combination krawtchouk_recurrence n m

private theorem krawtchouk_dualWeight_mul_c (n k : ℕ) (hk : k < n) :
    (n.choose (k + 1) : ℝ)⁻¹ * -(((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / 2) =
      (n.choose k : ℝ)⁻¹ * -(((k : ℝ) + 1) / 2) := by
  have hck : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk.le).ne'
  have hck1 : (n.choose (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hratio : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * (n.choose k : ℝ) := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub hk.le]
    exact_mod_cast (by linarith [Nat.choose_succ_right_eq n k] :
      (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
  push_cast
  field_simp [hck, hck1]
  linarith

/-- Binary Krawtchouk polynomials `krawtchouk n` bundled as a
`Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily n` with `a_k = -(k + 1) / 2`, `b_k = n / 2`,
`c_k = -(n - k + 1) / 2`, discrete weights `C(n, i)`, and dual weights `C(n, k)⁻¹`. -/
noncomputable def krawtchoukFamily (n : ℕ) :
    Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily n where
  poly := krawtchouk n
  a k := -(((k : ℝ) + 1) / 2)
  b _ := (n : ℝ) / 2
  c k := -(((n : ℝ) - (k : ℝ) + 1) / 2)
  weight i := (n.choose i : ℝ)
  dualWeight k := (n.choose k : ℝ)⁻¹
  poly_zero := krawtchouk_zero n
  natDegree_poly k _ := natDegree_krawtchouk n k
  eval_zero_pos k hk := (krawtchouk_eval_zero n k).symm ▸ Nat.cast_pos.mpr (Nat.choose_pos hk)
  weight_nonneg i _ := Nat.cast_nonneg _
  weight_zero_pos := by simp
  orth_poly hk hQ := sum_choose_mul_krawtchouk_mul_poly_eq_zero hQ
  dualWeight_zero := by simp
  dualWeight_pos k hk := inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk))
  a_neg k _ := neg_lt_zero.mpr (by positivity)
  c_neg k _ hk := by cast_linarith
  three_term_zero _ := krawtchouk_three_term_zero n
  three_term k hk1 _ := krawtchouk_three_term n k hk1
  dualWeight_mul_c k hk := krawtchouk_dualWeight_mul_c n k hk

@[simp] theorem krawtchoukFamily_poly (n : ℕ) : (krawtchoukFamily n).poly = krawtchouk n := by rfl
@[simp] theorem krawtchoukFamily_a (n k : ℕ) :
    (krawtchoukFamily n).a k = -(((k : ℝ) + 1) / 2) := by rfl
@[simp] theorem krawtchoukFamily_b (n k : ℕ) : (krawtchoukFamily n).b k = (n : ℝ) / 2 := by rfl
@[simp] theorem krawtchoukFamily_c (n k : ℕ) :
    (krawtchoukFamily n).c k = -(((n : ℝ) - (k : ℝ) + 1) / 2) := by rfl
@[simp] theorem krawtchoukFamily_weight (n i : ℕ) :
    (krawtchoukFamily n).weight i = (n.choose i : ℝ) := by rfl
@[simp] theorem krawtchoukFamily_dualWeight (n k : ℕ) :
    (krawtchoukFamily n).dualWeight k = (n.choose k : ℝ)⁻¹ := by rfl

/-- **Christoffel–Darboux identity for binary Krawtchouk polynomials**
[McElieceRodemichRumseyWelch1977] [MacWilliamsSloane1977]: for every `t < n` and all `x, a : ℝ`,
`((t + 1) / C(n, t)) (K_{t + 1}(x; n) K_t(a; n) - K_t(x; n) K_{t + 1}(a; n)) =`
`2 (a - x) ∑_{k ≤ t} K_k(x; n) K_k(a; n) / C(n, k)`. -/
theorem krawtchouk_christoffel_darboux {n t : ℕ} (ht : t < n) (x a : ℝ) :
    (((t : ℝ) + 1) / (n.choose t : ℝ)) *
        ((krawtchouk n (t + 1)).eval x * (krawtchouk n t).eval a -
          (krawtchouk n t).eval x * (krawtchouk n (t + 1)).eval a) =
      2 * (a - x) * ∑ k ∈ Finset.range (t + 1),
        (krawtchouk n k).eval x * (krawtchouk n k).eval a / (n.choose k : ℝ) := by
  have hcd := (krawtchoukFamily n).christoffel_darboux ht x a
  simp only [krawtchoukFamily_poly, krawtchoukFamily_a, krawtchoukFamily_dualWeight, neg_neg,
    inv_mul_eq_div, div_mul_eq_mul_div] at hcd
  linear_combination 2 * hcd

end ChristoffelDarboux

/-! ### Distance distribution, MacWilliams–Delsarte inequalities, and Delsarte's LP bound -/

section DelsarteLP

variable {ι : Type*} [Fintype ι]

/-- Distance distribution `A_j(C) = |{(c, c') ∈ C × C | d_H(c, c') = j}| / |C|` of a finite
binary code `C : Finset (ι → Bool)` [Delsarte1972] [MacWilliamsSloane1977]. -/
@[expose] noncomputable def distanceDistribution (C : Finset (ι → Bool)) (j : ℕ) : ℝ :=
  (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card : ℝ) / (C.card : ℝ)

/-- Every entry of `distanceDistribution` is nonnegative. -/
theorem distanceDistribution_nonneg (C : Finset (ι → Bool)) (j : ℕ) :
    0 ≤ distanceDistribution C j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For a nonempty code `C`, `A_0(C) = 1`. -/
theorem distanceDistribution_zero {C : Finset (ι → Bool)} (hC : C.Nonempty) :
    distanceDistribution C 0 = 1 := by
  classical
  have hdiag : (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = 0) = C.image fun c => (c, c) := by
    ext ⟨c, c'⟩
    simp only [Finset.mem_filter, Finset.mem_product, hammingDist_eq_zero, Finset.mem_image,
      Prod.mk.injEq]
    exact ⟨fun ⟨⟨hc, _⟩, h⟩ => ⟨c, hc, rfl, h⟩,
      fun ⟨a, ha, h1, h2⟩ => ⟨⟨h1 ▸ ha, h2 ▸ ha⟩, h1 ▸ h2⟩⟩
  rw [distanceDistribution, hdiag, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
  exact div_self (Nat.cast_ne_zero.mpr hC.card_pos.ne')

/-- For a nonempty code `C`, `∑_{j ≤ |ι|} A_j(C) = |C|`. -/
theorem sum_distanceDistribution {C : Finset (ι → Bool)} (hC : C.Nonempty) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1), distanceDistribution C j = (C.card : ℝ) := by
  simp only [distanceDistribution, ← Finset.sum_div]
  have hnat : ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card = (C ×ˢ C).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congr_arg Finset.card (Finset.filter_true_of_mem fun _ _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype))
  have hcast : (∑ j ∈ Finset.range (Fintype.card ι + 1),
      (((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = j).card : ℝ)) = (C.card : ℝ) * C.card := by
    rw [← Nat.cast_sum, hnat, Finset.card_product, Nat.cast_mul]
  rw [hcast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hC.card_pos.ne')]

/-- If `minDist C ≥ d`, then `A_j(C) = 0` for every `1 ≤ j < d`. -/
theorem distanceDistribution_eq_zero_of_lt_minDist {C : Finset (ι → Bool)} {d j : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool))) (hj0 : 1 ≤ j) (hjd : j < d) :
    distanceDistribution C j = 0 := by
  have hempty : (C ×ˢ C).filter (fun p => hammingDist p.1 p.2 = j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨c, c'⟩ hcc hdist
    dsimp only at hdist
    rcases Finset.mem_product.mp hcc with ⟨hc, hc'⟩
    have hne : c ≠ c' := fun h => (by omega : 0 ≠ j) ((hammingDist_self c').symm.trans (h ▸ hdist))
    have hge : d ≤ hammingDist c c' := by exact_mod_cast le_minDist_iff.mp hd c hc c' hc' hne
    omega
  rw [distanceDistribution, hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **MacWilliams–Delsarte inequality** [Delsarte1972] [Delsarte1973] [MacWilliamsSloane1977]:
for every nonempty binary code `C : Finset (ι → Bool)` and every `k : ℕ`,
`0 ≤ ∑_{j ≤ |ι|} A_j(C) · K_k(j; |ι|)`. -/
theorem sum_distanceDistribution_mul_krawtchouk_nonneg {C : Finset (ι → Bool)} (hC : C.Nonempty)
    (k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (Fintype.card ι + 1),
        distanceDistribution C j * (krawtchouk (Fintype.card ι) k).eval (j : ℝ) := by
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  refine nonneg_of_mul_nonneg_right ?_ hC_pos
  have hstep1 :
      (C.card : ℝ) * (∑ j ∈ Finset.range (Fintype.card ι + 1),
        distanceDistribution C j * (krawtchouk (Fintype.card ι) k).eval (j : ℝ)) =
      ∑ p ∈ C ×ˢ C, (krawtchouk (Fintype.card ι) k).eval (hammingDist p.1 p.2 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun p : (ι → Bool) × (ι → Bool) =>
      hammingDist p.1 p.2) (t := Finset.range (Fintype.card ι + 1))
      fun _ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [distanceDistribution, ← mul_assoc, mul_div_cancel₀ _ hC_pos.ne',
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
  have hchar : ∀ c c' : ι → Bool,
      (krawtchouk (Fintype.card ι) k).eval (hammingDist c c' : ℝ) =
        ∑ S ∈ Finset.univ.powersetCard k, BitString.chi ℝ S c * BitString.chi ℝ S c' := by
    intro c c'
    rw [BitString.hammingDist_eq_weight_add, krawtchouk_eval_weight_eq_sum_powersetCard]
    exact Finset.sum_congr rfl fun S _ => BitString.chi_add S c c'
  rw [hstep1, Finset.sum_product,
    show ∑ c ∈ C, ∑ c' ∈ C, (krawtchouk (Fintype.card ι) k).eval (hammingDist c c' : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, (∑ c ∈ C, BitString.chi ℝ S c) ^ 2 by sum_ring [hchar]]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Delsarte's Linear Programming Bound** (polynomial form) [Delsarte1972] [Delsarte1973]
[McElieceRodemichRumseyWelch1977]: if `C : Finset (ι → Bool)` is a binary code of
minimum distance at least `d` and `f : Polynomial ℝ` satisfies
* `0 < krawtchoukCoeff |ι| f 0`,
* `0 ≤ krawtchoukCoeff |ι| f k` for all `k ≤ |ι|`, and
* `f.eval j ≤ 0` for all `d ≤ j ≤ |ι|`,
then `|C| ≤ f(0) / krawtchoukCoeff |ι| f 0`. -/
theorem delsarte_lp_bound {C : Finset (ι → Bool)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    {f : Polynomial ℝ}
    (hf0 : 0 < krawtchoukCoeff (Fintype.card ι) f 0)
    (hfk : ∀ k ∈ Finset.range (Fintype.card ι + 1), 0 ≤ krawtchoukCoeff (Fintype.card ι) f k)
    (hfneg : ∀ j ∈ Finset.Icc d (Fintype.card ι), f.eval (j : ℝ) ≤ 0) :
    (C.card : ℝ) ≤ f.eval 0 / krawtchoukCoeff (Fintype.card ι) f 0 := by
  set n := Fintype.card ι
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [Finset.card_empty, Nat.cast_zero]
    refine div_nonneg ?_ hf0.le
    rw [show f.eval 0 = ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k * (n.choose k : ℝ) by
      simpa only [Nat.cast_zero, krawtchouk_eval_zero] using
        poly_eval_eq_sum_krawtchoukCoeff n f (Nat.zero_le n)]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hfk k hk) (Nat.cast_nonneg _)
  rw [le_div_iff₀ hf0]
  have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  calc (C.card : ℝ) * krawtchoukCoeff n f 0
      = krawtchoukCoeff n f 0 *
          ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * (krawtchouk n 0).eval (j : ℝ) := by
        simp only [krawtchouk_zero, Polynomial.eval_one, mul_one]
        rw [sum_distanceDistribution hC, mul_comm]
    _ ≤ ∑ k ∈ Finset.range (n + 1), krawtchoukCoeff n f k *
          ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * (krawtchouk n k).eval (j : ℝ) :=
        Finset.single_le_sum
          (fun k hk => mul_nonneg (hfk k hk) (sum_distanceDistribution_mul_krawtchouk_nonneg hC k))
          hmem0
    _ = ∑ j ∈ Finset.range (n + 1), distanceDistribution C j * f.eval (j : ℝ) := by
        symm
        rw [Finset.sum_congr rfl fun j hj => by
          rw [poly_eval_eq_sum_krawtchoukCoeff n f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]
        sum_ring
    _ ≤ f.eval 0 := by
        rw [← Finset.add_sum_erase _ _ hmem0, Nat.cast_zero, distanceDistribution_zero hC, one_mul]
        have hrest : ∑ j ∈ (Finset.range (n + 1)).erase 0,
            distanceDistribution C j * f.eval (j : ℝ) ≤ 0 := by
          refine Finset.sum_nonpos fun j hj => ?_
          have hj0 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          by_cases hjd : j < d
          · rw [distanceDistribution_eq_zero_of_lt_minDist hd hj0 hjd, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (distanceDistribution_nonneg C j)
              (hfneg j (Finset.mem_Icc.mpr ⟨by omega, hjn⟩))
        linarith

/-- **Delsarte's Linear Programming Bound** (explicit Krawtchouk-coefficient form) [Delsarte1972]
[Delsarte1973]: given `α : ℕ → ℝ` with `α 0 > 0`, `α k ≥ 0` for `k ≤ |ι|`, and
`∑_{k ≤ |ι|} α k · K_k(j; |ι|) ≤ 0` for all `d ≤ j ≤ |ι|`, every code `C` of minimum
distance at least `d` satisfies `|C| ≤ (∑_{k ≤ |ι|} α k · C(|ι|, k)) / α 0`. -/
theorem delsarte_lp_bound_of_coeffs {C : Finset (ι → Bool)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → Bool)))
    (α : ℕ → ℝ) (hα0 : 0 < α 0)
    (hαk : ∀ k ∈ Finset.range (Fintype.card ι + 1), 0 ≤ α k)
    (hαneg : ∀ j ∈ Finset.Icc d (Fintype.card ι),
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        α k * (krawtchouk (Fintype.card ι) k).eval (j : ℝ) ≤ 0) :
    (C.card : ℝ) ≤
      (∑ k ∈ Finset.range (Fintype.card ι + 1), α k * ((Fintype.card ι).choose k : ℝ)) / α 0 := by
  set n := Fintype.card ι
  let f : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (α k) * krawtchouk n k
  have hf_eval : ∀ x : ℝ, f.eval x =
      ∑ k ∈ Finset.range (n + 1), α k * (krawtchouk n k).eval x := fun x => by
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hf_coeff : ∀ r ∈ Finset.range (n + 1), krawtchoukCoeff n f r = α r := fun r hr => by
    rw [krawtchoukCoeff_sum, Finset.sum_congr rfl fun k hk => by
      rw [krawtchoukCoeff_C_mul,
        krawtchoukCoeff_krawtchouk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) r, mul_ite,
        mul_one, mul_zero]]
    simp only [Finset.sum_ite_eq', hr, ↓reduceIte]
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hbound := delsarte_lp_bound hd (f := f) (hf_coeff 0 h0 ▸ hα0)
    (fun k hk => hf_coeff k hk ▸ hαk k hk) (fun j hj => (hf_eval _).symm ▸ hαneg j hj)
  rw [hf_coeff 0 h0, hf_eval 0] at hbound
  simpa only [krawtchouk_eval_zero] using hbound

end DelsarteLP

end Cslib.Code
