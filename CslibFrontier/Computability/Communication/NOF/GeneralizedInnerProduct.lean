/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Cube
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi

/-!
# The generalized inner product

The *generalized inner product* of `k` strings `x i` of `n` bits, one on each player's forehead, is
the parity of the number of positions at which all the strings have a `1`:
`GIP(x) = ⊕_r ∧_i x i r` (`NOF.gip`). With two players it is the inner product modulo two
(`NOF.gip_fin_two`).

Babai, Nisan and Szegedy [BabaiNisanSzegedy1992] proved an `Ω(n / 4 ^ k)` lower bound for it by
discrepancy, which holds for protocols with public coins and constant error below `1 / 2`
[Jukna, Section 5.6][Jukna2012]. We follow
the cube-bound proof (`CslibFrontier.Computability.Communication.NOF.Cube`). Over the corners of a
cube
spanned by `a` and `b`, the generalized inner product adds up to its value at `a + b`. This follows
from the distributive law `∏ i, (b i + a i) = ∑ S, ∏_{i ∈ S} b i ∏_{i ∉ S} a i` in the two-element
Boolean ring. So the cube expectation of `GIP` equals its bias `𝔼 (-1) ^ GIP`
(`NOF.cubeExpectation_gip`). By independence of the positions, the bias is
`(1 - 2 / 2 ^ k) ^ n` (`NOF.expect_signVal_gip`), so
`disc(GIP) ^ (2 ^ k) ≤ (1 - 2 / 2 ^ k) ^ n` under the uniform distribution
(`NOF.discrepancy_gip_pow_le`). With the discrepancy bound and `1 - x ≤ exp (-x)`, a public-coin
protocol with error `1 / 2 - γ` sending `c` bits has
`(2 γ) ^ (2 ^ k) ≤ 2 ^ (c 2 ^ k) (1 - 2 / 2 ^ k) ^ n`
(`NOF.PublicCoin.pow_le_of_ecomplexityFun_gip_le`). For error `1 / 3` this gives
`2 n < 4 ^ k (c + 2)` (`NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le`), and
deterministic protocols give `2 n ≤ 4 ^ k c`
(`NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le`).

With one player the bias is `0` for `n ≥ 1`, so no protocol beats error `1 / 2`. That player
sees nothing.

## Main definitions

* `Cslib.Communication.NOF.gip`: the generalized inner product.

## Main results

* `Cslib.Communication.NOF.sum_powerset_prod_piecewise_apply`,
  `Cslib.Communication.NOF.expect_prod_coord_eq_pow`,
  `Cslib.Communication.NOF.expect_bitVal_prod`: distributive cube-corner identity and coordinatewise
  expectation factorization helpers shared with `NOF.BNSChung`.
* `Cslib.Communication.NOF.cubeExpectation_gip`, `Cslib.Communication.NOF.expect_signVal_gip`: the
  cube expectation of the generalized inner product is its bias `(1 - 2 / 2 ^ k) ^ n`.
* `Cslib.Communication.NOF.discrepancy_gip_pow_le`: `disc(GIP) ^ (2 ^ k) ≤ (1 - 2 / 2 ^ k) ^ n`.
* `Cslib.Communication.NOF.two_mul_le_of_pow_le`,
  `Cslib.Communication.NOF.two_mul_le_four_pow_mul_of_cube_discrepancy`: exponential trade-off from
  a cube-discrepancy bound to communication depth `Ω(n / 4 ^ k)`.
* `Cslib.Communication.NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le`,
  `Cslib.Communication.NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le`: the
  Babai–Nisan–Szegedy lower bound `Ω(n / 4 ^ k)`.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

universe u

variable {ι : Type u} [Fintype ι]

/-- The *generalized inner product* of `k` strings of `n` bits held by the players `ι`: the parity
of the number of positions `r` at which every string has a `1`, `⊕_r ∧_i x i r`, computed in the
two-element Boolean ring. -/
@[expose] def gip {n : ℕ} (x : ι → BitString n) : Bool :=
  ∑ r, ∏ i, x i r

/-- With two players, the generalized inner product is the inner product modulo two. -/
theorem gip_fin_two {n : ℕ} (x : Fin 2 → BitString n) : gip x = x 0 ⬝ᵥ x 1 := by
  simp only [gip, Fin.prod_univ_two, dotProduct]

end Cslib.Communication.NOF

namespace Cslib.Communication.NOF

open Finset Function BitString Probability
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Distributive expansion of a product of Boolean sums over a finite player set `T`:
summing `∏ i ∈ T, S.piecewise b a i r` over all subsets `S ⊆ T` yields
`∏ i ∈ T, (b i r + a i r)`. -/
theorem sum_powerset_prod_piecewise_apply {α : Type*} (T : Finset ι) (a b : ι → α → Bool)
    (r : α) :
    ∑ S ∈ T.powerset, ∏ i ∈ T, S.piecewise b a i r = ∏ i ∈ T, (b i r + a i r) := by
  rw [Finset.prod_add]
  refine sum_congr rfl fun S hS => ?_
  rw [← Finset.prod_sdiff (mem_powerset.mp hS), mul_comm]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun i hi => by rw [piecewise_eq_of_mem _ _ _ hi])
    (prod_congr rfl fun i hi => by rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hi).2])

/-- Independent coordinates factor an expectation of a coordinatewise product into an `n`-th
power: `𝔼 c : ι → BitString n, ∏ r, f (fun i => c i r) = (𝔼 v : ι → Bool, f v) ^ n`. -/
theorem expect_prod_coord_eq_pow (n : ℕ) (f : (ι → Bool) → ℝ) :
    𝔼 c : ι → BitString n, ∏ r : Fin n, f (fun i => c i r) = (𝔼 v : ι → Bool, f v) ^ n := by
  rw [Fintype.expect_equiv (Equiv.piComm fun (_ : ι) (_ : Fin n) => Bool)
    (fun c : ι → Fin n → Bool => ∏ r : Fin n, f (fun i => c i r))
    (fun c' : Fin n → ι → Bool => ∏ r : Fin n, f (c' r)) fun _ => rfl,
    ← prod_expect (fun (_ : Fin n) (v : ι → Bool) => f v), prod_const, card_univ,
    Fintype.card_fin]

/-- Under a uniform Boolean vector `v : ι → Bool`, the probability that all coordinates in `T` are
`true` is `(1 / 2) ^ #T`. -/
theorem expect_bitVal_prod (T : Finset ι) :
    𝔼 v : ι → Bool, bitVal ℝ (∏ i ∈ T, v i) = (1 / 2 : ℝ) ^ #T := by
  have hrew (v : ι → Bool) :
      bitVal ℝ (∏ i ∈ T, v i) = ∏ i, if i ∈ T then bitVal ℝ (v i) else 1 := by
    rw [bitVal_prod, prod_ite, prod_const_one, mul_one]
    exact prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [hrew]
  rw [← prod_expect (fun (i : ι) (b : Bool) => if i ∈ T then bitVal ℝ b else 1)]
  have hcoord (i : ι) :
      (𝔼 b : Bool, if i ∈ T then bitVal ℝ b else 1) = if i ∈ T then (1 / 2 : ℝ) else 1 := by
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte, Fintype.expect_bool, bitVal_false, bitVal_true]
      norm_num
    · simp only [hi, ↓reduceIte, Fintype.expect_const]
  simp_rw [hcoord, prod_ite, prod_const_one, mul_one, prod_const]
  rw [show (univ.filter (· ∈ T)) = T by ext i; simp]

/-- **The cube expectation of the generalized inner product is its bias**: over the corners of a
cube, the generalized inner product adds up to its value at `a + b`, by the distributive law
`∏ i, (b i + a i) = ∑ S, ∏_{i ∈ S} b i ∏_{i ∉ S} a i` in the Boolean ring, and `a + b` is
uniform. -/
theorem cubeExpectation_gip (n : ℕ) :
    cubeExpectation (X := fun _ : ι => BitString n) gip =
      𝔼 c : ι → BitString n, signVal (gip c) := by
  have key (a b : ι → BitString n) :
      ∏ S : Finset ι, signVal (gip (S.piecewise b a)) = signVal (gip (b + a)) := by
    rw [← signVal_sum]
    congr 1
    simp only [gip, Pi.add_apply]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simpa only [powerset_univ] using sum_powerset_prod_piecewise_apply (univ : Finset ι) a b r
  unfold cubeExpectation
  refine (Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => key a b).trans ?_
  rw [Finset.expect_congr rfl fun a _ =>
    Fintype.expect_equiv (Equiv.addRight a) (fun b => signVal (gip (b + a)))
      (fun c => signVal (gip c)) fun _ => rfl, Fintype.expect_const]

/-- **The bias of the generalized inner product** of `k` strings of `n` bits is
`(1 - 2 / 2 ^ k) ^ n`: the positions are independent, and at each the bits of the players are all
`1` with probability `2 ^ (-k)`. -/
theorem expect_signVal_gip (n : ℕ) :
    𝔼 c : ι → BitString n, signVal (gip c) = (1 - 2 / 2 ^ Fintype.card ι) ^ n := by
  simp only [gip, signVal_sum]
  rw [expect_prod_coord_eq_pow n fun v => signVal (∏ i, v i)]
  congr 1
  simp only [signVal_eq_one_sub_two_mul_bitVal]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect,
    expect_bitVal_prod (univ : Finset ι), card_univ, one_div, inv_pow, ← div_eq_mul_inv]

/-- **The discrepancy of the generalized inner product** under the uniform distribution:
`disc(GIP) ^ (2 ^ k) ≤ (1 - 2 / 2 ^ k) ^ n` for `k ≥ 1` players holding `n` bits each, by the cube
bound. -/
theorem discrepancy_gip_pow_le [Nonempty ι] (n : ℕ) :
    discrepancy (PMF.uniformOfFintype (ι → BitString n)) gip ^ (2 ^ Fintype.card ι) ≤
      (1 - 2 / 2 ^ Fintype.card ι) ^ n := by
  rw [← expect_signVal_gip, ← cubeExpectation_gip]
  exact discrepancy_uniformOfFintype_pow_le (X := fun _ : ι => BitString n) gip

/-- From a bound `A ^ (2 ^ k) ≤ 2 ^ (c 2 ^ k) (1 - 2 / 2 ^ k) ^ n` with `A⁻¹ ≤ exp m`, using
`1 - x ≤ exp (-x)`: `2 n ≤ 4 ^ k (c + m)`. -/
theorem two_mul_le_of_pow_le {k n c : ℕ} (hk : k ≠ 0) {A m : ℝ} (hA : 0 < A)
    (hAm : A⁻¹ ≤ Real.exp m) (h : A ^ (2 ^ k) ≤ 2 ^ (c * 2 ^ k) * (1 - 2 / 2 ^ k) ^ n) :
    2 * (n : ℝ) ≤ 4 ^ k * (c + m) := by
  -- Each factor is at most an exponential: `b ≤ exp t` gives `b ^ j ≤ exp (j t)`.
  have hpow {b t : ℝ} (j : ℕ) (hb : 0 ≤ b) (hbt : b ≤ Real.exp t) : b ^ j ≤ Real.exp (j * t) :=
    (pow_le_pow_left₀ hb hbt j).trans_eq (Real.exp_natCast_mul j _).symm
  have h0 : 0 ≤ 1 - 2 / (2 : ℝ) ^ k :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (le_self_pow₀ one_le_two hk))
  have hexp := hpow n h0 (Real.one_sub_le_exp_neg _)
  have htwo := hpow (c * 2 ^ k) zero_le_two (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)
  have hAinv := (inv_pow A (2 ^ k)).symm.trans_le (hpow (2 ^ k) (inv_nonneg.mpr hA.le) hAm)
  -- Hence `1 = A⁻ᴷ Aᴷ ≤ exp (K m + c K - 2 n / K)` for `K = 2 ^ k`.
  have hApos : 0 < A ^ (2 ^ k) := pow_pos hA _
  have h1 : 1 ≤ Real.exp ((2 ^ k : ℕ) * m + (c * 2 ^ k : ℕ) * 1 + n * -(2 / 2 ^ k)) :=
    calc (1 : ℝ) = (A ^ (2 ^ k))⁻¹ * A ^ (2 ^ k) := (inv_mul_cancel₀ hApos.ne').symm
      _ ≤ Real.exp ((2 ^ k : ℕ) * m) *
            (Real.exp ((c * 2 ^ k : ℕ) * 1) * Real.exp (n * -(2 / 2 ^ k))) :=
          mul_le_mul hAinv (h.trans (mul_le_mul htwo hexp (pow_nonneg h0 _) (Real.exp_pos _).le))
            hApos.le (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add, Real.exp_add, mul_assoc]
  have h2 := Real.one_le_exp_iff.mp h1
  push_cast at h2
  -- Multiply by `K`: `2 n ≤ K² (c + m) = 4 ^ k (c + m)`.
  have h3 : (n : ℝ) * (2 / 2 ^ k) ≤ 2 ^ k * (m + c) := by linarith
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h3
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  linarith

/-- Deterministic cube-discrepancy trade-off: from `1 ≤ 2 ^ c * D` and
`D ^ (2 ^ k) ≤ (1 - 2 / 2 ^ k) ^ n` (`k ≠ 0`), deduce `2 * n ≤ 4 ^ k * c`. -/
theorem two_mul_le_four_pow_mul_of_cube_discrepancy {k n c : ℕ} (hk : k ≠ 0) {D : ℝ}
    (h1 : 1 ≤ (2 : ℝ) ^ c * D) (hcube : D ^ (2 ^ k) ≤ (1 - 2 / (2 : ℝ) ^ k) ^ n) :
    2 * n ≤ 4 ^ k * c := by
  have hp : (1 : ℝ) ^ (2 ^ k) ≤ 2 ^ (c * 2 ^ k) * (1 - 2 / 2 ^ k) ^ n :=
    calc (1 : ℝ) ^ (2 ^ k) ≤ ((2 : ℝ) ^ c * D) ^ (2 ^ k) := pow_le_pow_left₀ zero_le_one h1 _
      _ = 2 ^ (c * 2 ^ k) * D ^ (2 ^ k) := by rw [mul_pow, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcube (by positivity)
  have hle := two_mul_le_of_pow_le hk zero_lt_one (by rw [inv_one, Real.exp_zero]) hp
  rw [add_zero] at hle
  exact_mod_cast hle

omit [DecidableEq ι] in
/-- **Randomized protocols for the generalized inner product**: if `k ≥ 1` players holding `n`
bits each compute the generalized inner product by a public-coin NOF protocol with error at most
`1 / 2 - γ`, for `γ ≥ 0`, sending at most `c` bits, then
`(2 γ) ^ (2 ^ k) ≤ 2 ^ (c 2 ^ k) (1 - 2 / 2 ^ k) ^ n`. -/
theorem PublicCoin.pow_le_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) (gip : (ι → BitString n) → Bool) ≤ c) :
    (2 * γ) ^ (2 ^ Fintype.card ι) ≤
      2 ^ (c * 2 ^ Fintype.card ι) * (1 - 2 / 2 ^ Fintype.card ι) ^ n := by
  classical
  have hd := ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy h
    (PMF.uniformOfFintype (ι → BitString n))
  calc (2 * γ) ^ (2 ^ Fintype.card ι)
      ≤ (2 ^ c * discrepancy (PMF.uniformOfFintype (ι → BitString n)) gip) ^
          (2 ^ Fintype.card ι) := pow_le_pow_left₀ (by positivity) hd _
    _ = 2 ^ (c * 2 ^ Fintype.card ι) *
          discrepancy (PMF.uniformOfFintype (ι → BitString n)) gip ^ (2 ^ Fintype.card ι) := by
        rw [mul_pow, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (discrepancy_gip_pow_le n) (by positivity)

omit [DecidableEq ι] in
/-- **Babai–Nisan–Szegedy lower bound for the generalized inner product** [BabaiNisanSzegedy1992]:
public-coin NOF protocols of `k ≥ 1` players holding `n` bits each that compute the generalized
inner product with error at most `1 / 3`, sending at most `c` bits, have `2 n < 4 ^ k (c + 2)`:
`R_{1/3}(GIP) = Ω(n / 4 ^ k)`. The proof gives `2 n ≤ 4 ^ k (c + 3 / 2)`, from `3 ≤ exp (3 / 2)`. -/
theorem PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ}
    (h : PublicCoin.ecomplexityFun (1 / 3) (gip : (ι → BitString n) → Bool) ≤ c) :
    2 * n < 4 ^ Fintype.card ι * (c + 2) := by
  have hp := PublicCoin.pow_le_of_ecomplexityFun_gip_le (γ := 1 / 6) (by norm_num)
    (by rwa [show (1 : ℝ) / 2 - 1 / 6 = 1 / 3 by norm_num])
  have h3 : (2 * (1 / 6 : ℝ))⁻¹ ≤ Real.exp (3 / 2) := by
    rw [show (2 * (1 / 6 : ℝ))⁻¹ = 3 by norm_num, show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num,
      Real.exp_add]
    nlinarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have := two_mul_le_of_pow_le Fintype.card_ne_zero (by norm_num) h3 hp
  have hk : (0 : ℝ) < 4 ^ Fintype.card ι := by positivity
  exact_mod_cast (by nlinarith : 2 * (n : ℝ) < 4 ^ Fintype.card ι * (c + 2))

omit [DecidableEq ι] in
/-- **Deterministic protocols for the generalized inner product**: a deterministic NOF protocol of
`k ≥ 1` players holding `n` bits each computing the generalized inner product exactly, sending at
most `c` bits, has `2 n ≤ 4 ^ k c`. This cannot be strict: with `n = 0` the function is constant
and `c = 0`. -/
theorem Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ}
    (h : Protocol.ecomplexityFun (gip : (ι → BitString n) → Bool) ≤ c) :
    2 * n ≤ 4 ^ Fintype.card ι * c := by
  classical
  exact two_mul_le_four_pow_mul_of_cube_discrepancy Fintype.card_ne_zero
    (ViewProtocol.one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le h
      (PMF.uniformOfFintype (ι → BitString n)))
    (discrepancy_gip_pow_le n)

end Cslib.Communication.NOF
