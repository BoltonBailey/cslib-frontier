/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IntegralCoordinates
public import CslibFrontier.Foundations.Data.Polynomial.TaperedHermite
import CslibFrontier.Tactic.NatDegree

/-!
# Tapered Hermite recovery with finite precision

This file finishes Lemma D.5 of [OpenAI2026ETH] (§D.4.4, pp. 60–61): the value `F(0)` modulo
`2 ^ p` is recovered from the local jets of `F(t + α z)` modulo `2 ^ p_t`.

**Setting.** Let `K` be a `ℚ`-algebra and `B` a subring of `K` containing `ℤ_(2)`, the rationals
with odd denominator (in the manuscript, `K = ℚ[U] / (f)` and `B = O`). The nodes are the nonzero
points `t` of the grid `S = [-L, L)` of `L = 2 ^ a` slots (`recoveryNodes`), with the tapered
multiplicities `q_t = h max(0, u - v₂ t)` (`taperMult`), and `α = 2 ^ (a + 1)`. From polynomials
`G t ∈ K[z]`, the recovered value (`taperedRecovery`) is the right side of (D.9),

  `∑_t E_t(0) (G t / E_t(t + α z) mod z ^ q_t)(-t / α)`,

with the Hermite basis `E_t` and quotient of
`Polynomial.eval_eq_sum_hermiteBasis_mul_hermiteQuotient`. For `G t = F(t + α z)` and
`deg F < ∑_t q_t` it is `F(0)` (`eval_zero_eq_taperedRecovery`), the manuscript's (D.9).

**Precision.** Each `E_t(t + α z)` is a product of powers of `1 + α z / (t - q)`, so it has
coefficients in `ℤ_(2)` and constant term one, and so has the inverse power series
(`hermiteBasis_comp_eq_map`, `coeff_invOfUnit_hermiteBasis_comp_mem`). The quotient of a jet that
is divisible by `2 ^ p_t` is therefore divisible by `2 ^ p_t`. Evaluating a polynomial of degree
at most `q_t` at `-t / α` multiplies by rationals of valuation at least `-q_t (a + 1)`, and `E_t(0)`
has valuation at least `-6 h D_t` with `D_t = 2 ^ (a - v₂ t)` ((D.10),
`Cslib.ForMathlib.Polynomial.neg_le_padicValRat_eval_zero_hermiteBasis_taper`). So if the jets
`G t` agree with `F(t + α z)` modulo `2 ^ p_t` below `z ^ q_t`, where
`p + 6 h D_t + q_t (a + 1) ≤ p_t`, the recovered value agrees with `F(0)` modulo `2 ^ p`
(`exists_taperedRecovery_eq_add`). The manuscript's choice `p_t = p + 8 h D_t + 8 M (a + 1)`
satisfies this when `q_t ≤ 4 M` (`taperMult_le`); the manuscript's multiplicities have enough
total weight (`le_sum_taperMult`).

Congruences are stated in `K` as `x = y + 2 ^ p * b` with `b ∈ B`.

## Main definitions

* `Cslib.Circuits.Frontier.recoveryNodes`: the nonzero points of the grid.
* `Cslib.Circuits.Frontier.taperMult`: the tapered multiplicities `q_t`.
* `Cslib.Circuits.Frontier.taperedRecovery`: the right side of (D.9) for given jets.

## Main results

* `Cslib.Circuits.Frontier.le_sum_taperMult`: the total multiplicity is at least `2 ^ a h u`.
* `Cslib.Circuits.Frontier.taperMult_le`: `q_t ≤ 4 M` for `h = ⌈3 M / u⌉` and `u ≤ M`.
* `Cslib.Circuits.Frontier.eval_zero_eq_taperedRecovery`: (D.9).
* `Cslib.Circuits.Frontier.hermiteBasis_comp_eq_map`: `E_t(t + α z)` is integral with constant
  term one.
* `Cslib.Circuits.Frontier.exists_taperedRecovery_eq_add`: recovery modulo `2 ^ p` from jets
  modulo `2 ^ p_t`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.4, Lemma D.5,
  (D.9)–(D.10), pp. 60–61.
-/

public section

namespace Cslib.Circuits.Frontier

open Polynomial Finset
open Cslib.ForMathlib (sum_Ico_erase_zero_padicValInt_two)
open Cslib.ForMathlib.Polynomial (hermiteBasis neg_le_padicValRat_eval_zero_hermiteBasis_taper)
open scoped TensorNetwork

/-! ### Nodes and multiplicities -/

/-- The nodes of tapered Hermite recovery: the nonzero points of the grid of `2 ^ a` slots. -/
@[expose] def recoveryNodes (a : ℕ) : Finset ℤ :=
  (cauchyGrid (2 ^ a)).erase 0

/-- The tapered multiplicity `q_t = h max(0, u - v₂ t)` of Lemma D.5, with natural
subtraction. -/
@[expose] noncomputable def taperMult (u h : ℕ) (t : ℤ) : ℕ :=
  h * (u - padicValInt 2 t)

/-- The grid of `2 ^ a` slots is `[-2 ^ a, 2 ^ a)`. -/
theorem cauchyGrid_two_pow (a : ℕ) : cauchyGrid (2 ^ a) = Ico (-(2 : ℤ) ^ a) (2 ^ a) := by
  simp only [cauchyGrid, Nat.cast_pow, Nat.cast_ofNat]

theorem recoveryNodes_eq (a : ℕ) : recoveryNodes a = (Ico (-(2 : ℤ) ^ a) (2 ^ a)).erase 0 := by
  rw [recoveryNodes, cauchyGrid_two_pow]

/-- **There is enough multiplicity.** The `2 ^ a` odd nodes have multiplicity `h u` each. -/
theorem le_sum_taperMult (a u h : ℕ) :
    2 ^ a * (h * u) ≤ ∑ t ∈ recoveryNodes a, taperMult u h t := by
  have key := sum_Ico_erase_zero_padicValInt_two a fun j => ((h * (u - j) : ℕ) : ℤ)
  rw [← recoveryNodes_eq, sum_range_succ', Nat.sub_zero, Nat.sub_zero] at key
  zify
  push_cast [taperMult] at key ⊢
  linarith [sum_nonneg (s := range a) fun j _ =>
    show (0 : ℤ) ≤ 2 ^ (a - (j + 1)) * ((h : ℤ) * ((u - (j + 1) : ℕ) : ℤ)) by positivity]

/-- **Multiplicities are at most `4 M`** when `h = ⌈3 M / u⌉` (any `h ≤ 3 M / u + 1`) and
`u ≤ M`. -/
theorem taperMult_le {u h M : ℕ} (hh : h * u ≤ 3 * M + u) (huM : u ≤ M) (t : ℤ) :
    taperMult u h t ≤ 4 * M :=
  (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by omega)

/-! ### The recovered value -/

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The value recovered by tapered Hermite interpolation from the polynomials `G t`: the right
side of (D.9) of [OpenAI2026ETH], `∑_t E_t(0) (G t / E_t(t + α z) mod z ^ q_t)(-t / α)` over the
nonzero grid points `t`, with `α = 2 ^ (a + 1)`. Only the first `q_t` coefficients of `G t`
matter (`Polynomial.hermiteQuotient_trunc`). -/
noncomputable def taperedRecovery (a u h : ℕ) (G : ℤ → K[X]) : K :=
  ∑ t ∈ recoveryNodes a,
    (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) t).eval 0 *
      (hermiteQuotient (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) (2 ^ (a + 1)) t
        (G t)).eval (algebraMap ℚ K (-(t : ℚ) / 2 ^ (a + 1)))

theorem taperedRecovery_def (a u h : ℕ) (G : ℤ → K[X]) :
    taperedRecovery a u h G = ∑ t ∈ recoveryNodes a,
      (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) t).eval 0 *
        (hermiteQuotient (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) (2 ^ (a + 1)) t
          (G t)).eval (algebraMap ℚ K (-(t : ℚ) / 2 ^ (a + 1))) := by
  rw [taperedRecovery]

/-- Distinct integers are units of a `ℚ`-algebra apart. -/
theorem pairwise_isUnit_sub (s : Finset ℤ) :
    (s : Set ℤ).Pairwise fun i j => IsUnit ((i : K) - (j : K)) := fun i _ j _ hij => by
  simpa using (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hij : (i : ℚ) ≠ j))).map
    (algebraMap ℚ K)

/-- **Hermite reconstruction (D.9)** of [OpenAI2026ETH]: for `deg F < ∑_t q_t`, the recovered value
from the local polynomials `F(t + α z)` is `F(0)`. -/
theorem eval_zero_eq_taperedRecovery {a u h : ℕ} {F : K[X]}
    (hF : F.degree < ↑(∑ t ∈ recoveryNodes a, taperMult u h t)) :
    F.eval 0 = taperedRecovery a u h fun t => F.comp (C (t : K) + C (2 ^ (a + 1)) * X) := by
  let α : Kˣ := Units.map (algebraMap ℚ K : ℚ →* K) (Units.mk0 ((2 : ℚ) ^ (a + 1)) (by positivity))
  rw [eval_eq_sum_hermiteBasis_mul_hermiteQuotient (pairwise_isUnit_sub _) α hF 0, taperedRecovery]
  refine sum_congr rfl fun t _ => ?_
  simp only [α, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, Units.val_inv_eq_inv_val,
    Units.coe_map_inv, map_pow, map_ofNat, zero_sub, ← map_intCast (algebraMap ℚ K) t, ← map_neg,
    ← map_mul, div_eq_inv_mul]

/-! ### Integrality of the Hermite basis in local coordinates -/

/-- The rationals `α / (t - q)` with `t ≠ q` on the grid, `α = 2 ^ (a + 1)`, lie in `ℤ_(2)`. -/
theorem padicValuation_two_pow_div_le_one {a : ℕ} {t q : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hq : q ∈ cauchyGrid (2 ^ a)) (hne : q ≠ t) :
    Rat.padicValuation 2 ((2 : ℚ) ^ (a + 1) / ((t : ℚ) - q)) ≤ 1 := by
  have hne' : ((t : ℚ) - q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  rw [map_div₀, div_le_one₀ ((Rat.padicValuation 2).pos_iff.mpr hne'), pow_succ, map_mul]
  exact (mul_le_of_le_one_right' (by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.padicValuation_natCast]
    exact Int.padicValuation_le_one 2 2)).trans (padicValuation_two_pow_le_sub ht hq hne)

/-- The Hermite basis over `ℚ` in local coordinates is a product of powers of
`1 + α / (t - q) z`. -/
theorem hermiteBasis_comp_rat (a u h : ℕ) (t : ℤ) :
    (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) t).comp
        (C (t : ℚ) + C (2 ^ (a + 1)) * X) =
      ∏ q ∈ (recoveryNodes a).erase t,
        (1 + C ((2 : ℚ) ^ (a + 1) / ((t : ℚ) - q)) * X) ^ taperMult u h q := by
  rw [hermiteBasis, Polynomial.prod_comp]
  refine prod_congr rfl fun q hq => ?_
  have hqt : ((t : ℚ) - q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase hq).symm)
  simp only [pow_comp, mul_comp, C_comp, sub_comp, X_comp, Ring.inverse_eq_inv']
  refine congrArg (· ^ _) ?_
  rw [add_sub_right_comm, ← C_sub, mul_add, ← mul_assoc, ← C_mul, ← C_mul, inv_mul_cancel₀ hqt,
    C_1, div_eq_inv_mul]

/-- **Lemma D.5, integrality.** For a nonzero grid point `t`, the Hermite basis polynomial in
local coordinates, `E_t(t + α z)`, is the image of a polynomial over `ℤ_(2)` with constant term
one: each factor is a power of `1 + α z / (t - q)` with `α / (t - q)` in `ℤ_(2)`. -/
theorem hermiteBasis_comp_eq_map (a u h : ℕ) {t : ℤ} (ht : t ∈ recoveryNodes a) :
    ∃ E : ℤ₍₂₎[X], E.coeff 0 = 1 ∧
      (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) t).comp
          (C (t : K) + C (2 ^ (a + 1)) * X) =
        E.map ((algebraMap ℚ K).comp (ℤ₍₂₎).subtype) := by
  let E : ℤ₍₂₎[X] := ∏ q ∈ ((recoveryNodes a).erase t).attach,
    (1 + C ⟨(2 : ℚ) ^ (a + 1) / ((t : ℚ) - q.val), padicValuation_two_pow_div_le_one
      (mem_of_mem_erase ht) (mem_of_mem_erase (mem_of_mem_erase q.property))
      (ne_of_mem_erase q.property)⟩ * X) ^ taperMult u h q.val
  refine ⟨E, by simp [E, coeff_zero_eq_eval_zero, eval_prod], ?_⟩
  have hEq : E.map (ℤ₍₂₎).subtype = (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ))
      (taperMult u h) t).comp (C (t : ℚ) + C (2 ^ (a + 1)) * X) := by
    rw [hermiteBasis_comp_rat, ← prod_attach]
    simp [E, Polynomial.map_prod]
  rw [← Polynomial.map_map, hEq, Polynomial.map_comp,
    map_hermiteBasis _ (pairwise_isUnit_sub _) ht, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
  simp only [map_intCast, map_pow, map_ofNat]

/-- The inverse power series of `E_t(t + α z)` is the image of a power series over `ℤ_(2)`. -/
private theorem invOfUnit_hermiteBasis_comp_eq_map (a u h : ℕ) {t : ℤ} (ht : t ∈ recoveryNodes a) :
    ∃ ψ : PowerSeries ℤ₍₂₎,
      PowerSeries.invOfUnit (((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K))
          (taperMult u h) t).comp (C (t : K) + C (2 ^ (a + 1)) * X) : K[X]) : PowerSeries K) 1 =
        PowerSeries.map ((algebraMap ℚ K).comp (ℤ₍₂₎).subtype) ψ := by
  obtain ⟨E, hE0, hE⟩ := hermiteBasis_comp_eq_map (K := K) a u h ht
  refine ⟨PowerSeries.invOfUnit (E : PowerSeries ℤ₍₂₎) 1, ?_⟩
  have hE1 := PowerSeries.mul_invOfUnit (E : PowerSeries ℤ₍₂₎) 1 (by simp [hE0])
  have h1 := PowerSeries.mul_invOfUnit ((E.map ((algebraMap ℚ K).comp (ℤ₍₂₎).subtype) : K[X]) :
    PowerSeries K) 1 (by rw [Polynomial.constantCoeff_coe, coeff_map, hE0, map_one, Units.val_one])
  rw [hE]
  exact left_inv_eq_right_inv (by rw [mul_comm, h1])
    (by rw [Polynomial.polynomial_map_coe, ← map_mul, hE1, map_one])

/-! ### Congruences modulo powers of two -/

omit [Algebra ℚ K] in
/-- The additive subgroup `2 ^ n * B` of `K`. -/
private def twoPowSubgroup (B : Subring K) (n : ℕ) : AddSubgroup K :=
  B.toAddSubgroup.map (AddMonoidHom.mulLeft ((2 : K) ^ n))

omit [Algebra ℚ K] in
private theorem mem_twoPowSubgroup {B : Subring K} {n : ℕ} {x : K} :
    x ∈ twoPowSubgroup B n ↔ ∃ b ∈ B, 2 ^ n * b = x := by
  simp [twoPowSubgroup]

/-- **The quotient of a jet divisible by `2 ^ n` is divisible by `2 ^ n`**: the inverse power
series of `E_t(t + α z)` is integral. -/
private theorem coeff_hermiteQuotient_mem_twoPowSubgroup {B : Subring K}
    (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B) {a u h n : ℕ} {t : ℤ} (ht : t ∈ recoveryNodes a)
    {P : K[X]} (hP : ∀ j < taperMult u h t, P.coeff j ∈ twoPowSubgroup B n) (j : ℕ) :
    (hermiteQuotient (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h)
      (2 ^ (a + 1)) t P).coeff j ∈ twoPowSubgroup B n := by
  obtain ⟨ψ, hψ⟩ := invOfUnit_hermiteBasis_comp_eq_map (K := K) a u h ht
  rw [hermiteQuotient, hψ, PowerSeries.coeff_trunc]
  split_ifs with hj
  · rw [PowerSeries.coeff_mul]
    refine sum_mem fun kl hkl => ?_
    obtain ⟨b, hb, hkb⟩ := mem_twoPowSubgroup.mp (hP kl.1 (by grind [mem_antidiagonal.mp hkl]))
    exact mem_twoPowSubgroup.mpr ⟨b * algebraMap ℚ K (PowerSeries.coeff kl.2 ψ).val,
      B.mul_mem hb (hB _ (PowerSeries.coeff kl.2 ψ).property), by
        simp only [Polynomial.coeff_coe, PowerSeries.coeff_map, RingHom.coe_comp,
          Subring.coe_subtype, Function.comp_apply, ← hkb]; ring⟩
  · exact zero_mem _

/-- The value of `E_t(0)` in `K` is the image of the rational one. -/
theorem eval_zero_hermiteBasis_eq (a u h : ℕ) {t : ℤ} (ht : t ∈ recoveryNodes a) :
    (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) t).eval 0 =
      algebraMap ℚ K
        ((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) t).eval 0) := by
  rw [← map_zero (algebraMap ℚ K), ← eval₂_at_apply, ← eval_map,
    map_hermiteBasis _ (pairwise_isUnit_sub _) ht]
  simp

/-- `E_t(0) ≠ 0`: its factors are `-q / (t - q)` with `q ≠ 0`. -/
theorem eval_zero_hermiteBasis_ne_zero (a u h : ℕ) {t : ℤ} :
    (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) t).eval 0 ≠ 0 := by
  rw [eval_hermiteBasis, prod_ne_zero_iff]
  exact fun q hq => by
    simp [Ring.inverse_eq_inv',
      (by exact_mod_cast ne_of_mem_erase (mem_of_mem_erase hq) : (q : ℚ) ≠ 0),
      sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase hq).symm : (t : ℚ) ≠ q)]

/-- **Lemma D.5, precision** ([OpenAI2026ETH], §D.4.4, pp. 60–61). Let `B` be a subring of the
`ℚ`-algebra `K` containing `ℤ_(2)`, and let `F ∈ K[T]` have degree below the total multiplicity
`∑_t q_t`. Suppose that at every nonzero grid point `t` the polynomial `G t` agrees with
`F(t + α z)` modulo `2 ^ p_t` below `z ^ q_t`, where `p + 6 h D_t + q_t (a + 1) ≤ p_t` and
`D_t = 2 ^ (a - v₂ t)`. Then the recovered value agrees with `F(0)` modulo `2 ^ p`. -/
theorem exists_taperedRecovery_eq_add (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B)
    {a u h p : ℕ} (pt : ℤ → ℕ)
    (hpt : ∀ t ∈ recoveryNodes a,
      p + 6 * h * 2 ^ (a - padicValInt 2 t) + taperMult u h t * (a + 1) ≤ pt t)
    {F : K[X]} (hF : F.degree < ↑(∑ t ∈ recoveryNodes a, taperMult u h t)) (G : ℤ → K[X])
    (hG : ∀ t ∈ recoveryNodes a, ∀ j < taperMult u h t, ∃ b ∈ B,
      (G t).coeff j = (F.comp (C (t : K) + C (2 ^ (a + 1)) * X)).coeff j + 2 ^ pt t * b) :
    ∃ b ∈ B, taperedRecovery a u h G = F.eval 0 + 2 ^ p * b := by
  suffices hsub : taperedRecovery a u h G - F.eval 0 ∈ twoPowSubgroup B p by
    obtain ⟨b, hb, hb'⟩ := mem_twoPowSubgroup.mp hsub
    exact ⟨b, hb, by linear_combination -hb'⟩
  rw [eval_zero_eq_taperedRecovery hF, taperedRecovery, taperedRecovery, ← sum_sub_distrib]
  refine sum_mem fun t ht => ?_
  set F' := F.comp (C (t : K) + C (2 ^ (a + 1)) * X)
  set Q := hermiteQuotient (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) (2 ^ (a + 1)) t
  have hQ := coeff_hermiteQuotient_mem_twoPowSubgroup hB ht (P := G t - F') fun j hj =>
    let ⟨b, hb, hb'⟩ := hG t ht j hj
    mem_twoPowSubgroup.mpr ⟨b, hb, by rw [coeff_sub, hb', add_sub_cancel_left]⟩
  have hdeg := degree_hermiteQuotient_lt (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h)
    (2 ^ (a + 1)) t ((G t - F' : K[X]) : PowerSeries K)
  rw [← mul_sub, ← eval_sub, show Q (G t) - Q F' = Q ((G t - F' : K[X]) : PowerSeries K) by
      simp only [Q, hermiteQuotient, Polynomial.coe_sub, sub_mul, map_sub],
    eval_eq_sum_range' (p := Q ((G t - F' : K[X]) : PowerSeries K)) (n := taperMult u h t + 1)
      (by nat_degree), mul_sum, eval_zero_hermiteBasis_eq a u h ht]
  set D := 6 * h * 2 ^ (a - padicValInt 2 t)
  set E0 := (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) t).eval 0
  have hE0_mem : E0 * 2 ^ D ∈ ℤ₍₂₎ := by
    have hE0 : -(6 * (h : ℤ) * 2 ^ (a - padicValInt 2 t)) ≤
        padicValRat 2
          ((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) t).eval 0) :=
      recoveryNodes_eq a ▸ neg_le_padicValRat_eval_zero_hermiteBasis_taper (a := a) u h
        (mem_of_mem_erase (recoveryNodes_eq a ▸ ht)) (ne_of_mem_erase ht)
    have hne : E0 * 2 ^ D ≠ 0 := mul_ne_zero (eval_zero_hermiteBasis_ne_zero a u h) (by positivity)
    simp only [Valuation.mem_integer_iff, Rat.padicValuation, Valuation.coe_mk,
      MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hne, ↓reduceIte, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    rw [padicValRat.mul (eval_zero_hermiteBasis_ne_zero a u h) (by positivity), padicValRat.pow,
      show padicValRat 2 (2 : ℚ) = 1 by exact_mod_cast padicValRat.self (p := 2) one_lt_two]
    push_cast [D]
    omega
  have hdiv : algebraMap ℚ K (-(t : ℚ) / 2 ^ (a + 1)) * 2 ^ (a + 1) = -(t : K) := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_pow, ← map_mul, div_mul_cancel₀ _ (by positivity),
      map_neg, map_intCast]
  refine sum_mem fun j hj => ?_
  obtain ⟨b, hb, hQb⟩ := mem_twoPowSubgroup.mp (hQ j)
  obtain ⟨r, hr⟩ := le_iff_exists_add.mp ((Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (mem_range.mp hj))) _).trans (hpt t ht))
  refine mem_twoPowSubgroup.mpr ⟨algebraMap ℚ K (E0 * 2 ^ D) * (-(t : K)) ^ j * 2 ^ r * b,
    B.mul_mem (B.mul_mem (B.mul_mem (hB _ hE0_mem) (pow_mem (neg_mem (intCast_mem B t)) j))
      (pow_mem (by simp) _)) hb, ?_⟩
  rw [← hQb, hr, ← hdiv, mul_pow, ← pow_mul, mul_comm (a + 1) j, pow_add, pow_add, pow_add,
    map_mul, map_pow, map_ofNat]
  ring

/-- **Lemma D.5 with the manuscript's parameters.** Let `1 ≤ u ≤ M`, let `h` satisfy
`3 M ≤ h u ≤ 3 M + u` (as `h = ⌈3 M / u⌉` does), and let `F` have degree at most `M (2 L - 1)`,
`L = 2 ^ a`. If the jets `G t` agree with `F(t + α z)` modulo `2 ^ p_t` below `z ^ q_t`, with
`p_t = p + 8 h D_t + 8 M (a + 1)`, then the recovered value agrees with `F(0)` modulo `2 ^ p`. -/
theorem exists_taperedRecovery_eq_add_of_params (B : Subring K)
    (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B) {a u h p M : ℕ} (hu : 1 ≤ u) (huM : u ≤ M)
    (hh : 3 * M ≤ h * u) (hh' : h * u ≤ 3 * M + u) {F : K[X]}
    (hF : F.natDegree ≤ M * (2 * 2 ^ a - 1)) (G : ℤ → K[X])
    (hG : ∀ t ∈ recoveryNodes a, ∀ j < taperMult u h t, ∃ b ∈ B,
      (G t).coeff j = (F.comp (C (t : K) + C (2 ^ (a + 1)) * X)).coeff j +
        2 ^ (p + 8 * h * 2 ^ (a - padicValInt 2 t) + 8 * M * (a + 1)) * b) :
    ∃ b ∈ B, taperedRecovery a u h G = F.eval 0 + 2 ^ p * b := by
  refine exists_taperedRecovery_eq_add B hB
    (fun t => p + 8 * h * 2 ^ (a - padicValInt 2 t) + 8 * M * (a + 1)) (fun t _ => ?_) ?_ G hG
  · have := taperMult_le hh' huM t
    gcongr <;> omega
  · refine degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr (hF.trans_lt (lt_of_lt_of_le ?_ (le_sum_taperMult a u h))))
    have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    zify [show 1 ≤ 2 * 2 ^ a by omega]
    nlinarith

end Cslib.Circuits.Frontier
