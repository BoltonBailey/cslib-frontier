/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.OddCircuit
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Field

/-!
# Counting odd circuits with Fourier analysis

For a finite set `B` of vectors over `𝔽₂` write `charSum B y = ∑_{x ∈ B} (-1) ^ (y ⬝ᵥ x)`
(`Cslib.Code.charSum`) for the unnormalized Fourier transform of its indicator; Saglam's
`μ̂(y)` is `charSum B y / |B|` [Saglam2027, Section 3.1]. Character orthogonality counts the
zero-sum tuples of elements of `B`:
`2 ^ n · #{t ∈ B ^ ℓ | ∑ t = 0} = ∑_y charSum B y ^ ℓ`
(`Cslib.Code.card_filter_sum_eq_zero_mul_two_pow`), and each `ℓ`-element zero-sum subset of `B`
gives `ℓ!` such tuples (`Cslib.Code.card_filter_sum_eq_zero_mul_factorial_le`).

Summing over odd sizes `ℓ ≥ 3` against the power series of `sinh` bounds the weighted number of
odd circuits by
`∑_S q ^ (-(|S| - 1)) ≤ (q / 2 ^ n) ∑_y s(charSum B y / q)`, `s(z) = sinh z - z`,
when `0 ∉ B` and `q > 0` (`Cslib.Code.sum_odd_circuit_le_sum_sinh_sub_self`). With `q = 2 ^ m` and
`τ = |B| / q` the right side is Saglam's `(V / τ) 𝔼_y s(τ μ̂(y))`, the bound on the expected number
`𝔼 Z` of odd circuits in a random kernel [Saglam2027, Sections 2 and 3.3]; the continuous-time
random walk of the paper is only a device for this identity and is not needed here.

The elementary estimates `s(z) ≤ 0` for `z ≤ 0`, `s(z) ≤ (sinh 1 - 1) z ^ 3` for `0 ≤ z ≤ 1` and
`s(z) ≤ e ^ z / 2` (`Cslib.Code.sinh_sub_self_le`) split this bound into a third-moment term and a
tail term (`Cslib.Code.sum_odd_circuit_le_moment_add_tail`). Combined with the odd-circuit argument
of `Cslib.Code.OddCircuit`, a linear code of distance `d` with `2 ^ (n - m - 1)` words exists as
soon as
`(V / τ) ((sinh 1 - 1) τ ^ 3 𝔼_y |μ̂ y| ^ 3 + (e ^ τ / 2) Pr_y[μ̂ y > 1 / τ]) < 1`
(`Cslib.Code.exists_le_minDist_parityCheckCode_of_moment_tail`). This is the reduction of
[Saglam2027, Section 3.3] to the Fourier estimates of its Lemma 3.1 (proved unconditionally in
`CslibFrontier.Foundations.Data.Code.PuncturedBallFourier`). The same Fourier argument with
`ϕ(z) = exp z - 1 - z - z ^ 2 / 2` bounds *all* zero-sum circuits
(`Cslib.Code.sum_circuit_le_sum_exp_sub`, `Cslib.Code.exp_sub_quad_le`,
`Cslib.Code.sum_circuit_le_moment_add_tail`, and
`Cslib.Code.card_filter_not_linearIndepOn_div_le_moment_add_tail`) for [Saglam2027, Remark 3.2].

## Main definitions

* `Cslib.Code.charSum`: the unnormalized Fourier transform of the indicator of a set of vectors.

## Main results

* `Cslib.Code.card_filter_sum_eq_zero_mul_two_pow`: zero-sum tuples by Fourier inversion.
* `Cslib.Code.card_filter_sum_eq_zero_mul_factorial_le`: zero-sum sets versus zero-sum tuples.
* `Cslib.Code.sum_odd_circuit_le_sum_sinh_sub_self`: the `sinh` bound on odd circuits.
* `Cslib.Code.sinh_sub_self_le`: the three-range estimate on `sinh z - z`.
* `Cslib.Code.sum_odd_circuit_le_moment_add_tail`: the moment and tail bound for odd circuits.
* `Cslib.Code.exists_le_minDist_parityCheckCode_of_moment_tail`: linear codes from the moment and
  tail estimates [Saglam2027, Section 3.3].
* `Cslib.Code.sum_circuit_le_sum_exp_sub`, `Cslib.Code.exp_sub_quad_le`,
  `Cslib.Code.sum_circuit_le_moment_add_tail`,
  `Cslib.Code.card_filter_not_linearIndepOn_div_le_moment_add_tail`: all-circuit Fourier bounds
  for linear independence of the kernel [Saglam2027, Remark 3.2].

## References

* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, Sections 2–3.
-/

public section

namespace Cslib.Code

open Finset Matrix Real

section CharSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unnormalized Fourier transform `∑_{x ∈ B} (-1) ^ (y ⬝ᵥ x)` of the indicator of a finite set
`B` of vectors over `𝔽₂`, at `y`. Saglam's `μ̂(y)` [Saglam2027, Section 3] is `charSum B y / |B|`.
-/
@[expose] noncomputable def charSum (B : Finset (ι → ZMod 2)) (y : ι → ZMod 2) : ℝ :=
  ∑ x ∈ B, (-1 : ℝ) ^ (y ⬝ᵥ x).val

omit [DecidableEq ι] in
/-- Each sign has absolute value one, so `|charSum B y| ≤ |B|`. -/
theorem abs_charSum_le (B : Finset (ι → ZMod 2)) (y : ι → ZMod 2) : |charSum B y| ≤ #B :=
  (abs_sum_le_sum_abs _ _).trans_eq (by simp)

/-- **Zero-sum tuples by Fourier inversion** [Saglam2027, Section 3.3]. The number of `ℓ`-tuples of
elements of `B` with sum zero, times `2 ^ n`, is the `ℓ`-th power sum of the Fourier transform of
the indicator of `B`. In probabilistic terms, `p_ℓ = 𝔼_y μ̂(y) ^ ℓ`. -/
theorem card_filter_sum_eq_zero_mul_two_pow (B : Finset (ι → ZMod 2)) (ℓ : ℕ) :
    (#{t ∈ Fintype.piFinset (fun _ : Fin ℓ => B) | ∑ i, t i = 0} : ℝ) * 2 ^ Fintype.card ι =
      ∑ y, charSum B y ^ ℓ := by
  have hpow (y) : charSum B y ^ ℓ =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin ℓ => B), (-1 : ℝ) ^ (y ⬝ᵥ ∑ i, t i).val := by
    rw [charSum, ← Fin.prod_const, prod_univ_sum]
    exact sum_congr rfl fun t _ => by rw [dotProduct_sum, ZMod.neg_one_pow_val_sum]
  simp_rw [hpow]
  rw [sum_comm]
  simp_rw [sum_neg_one_pow_val_dotProduct, sum_ite_const_zero, nsmul_eq_mul]

omit [Fintype ι] in
/-- **Zero-sum sets versus zero-sum tuples** [Saglam2027, Section 2]. Each `ℓ`-element subset of
`B` with sum zero gives `ℓ!` distinct `ℓ`-tuples with sum zero, one for each ordering. -/
theorem card_filter_sum_eq_zero_mul_factorial_le {V : Type*} [AddCommMonoid V] [DecidableEq V]
    (B : Finset V) (ℓ : ℕ) :
    #{S ∈ B.powerset | #S = ℓ ∧ ∑ x ∈ S, x = 0} * ℓ.factorial ≤
      #{t ∈ Fintype.piFinset (fun _ : Fin ℓ => B) | ∑ i, t i = 0} := by
  set 𝒮 := {S ∈ B.powerset | #S = ℓ ∧ ∑ x ∈ S, x = 0}
  set T := {t ∈ Fintype.piFinset (fun _ : Fin ℓ => B) | ∑ i, t i = 0}
  calc #𝒮 * ℓ.factorial = ∑ _S ∈ 𝒮, ℓ.factorial := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ S ∈ 𝒮, #{t ∈ T | univ.image t = S} := sum_le_sum fun S hS => by
        obtain ⟨hSB, hcard, hsum⟩ := by simpa [𝒮] using hS
        refine (show ℓ.factorial = #(univ : Finset (Fin ℓ ≃ S)) by
          rw [card_univ, Fintype.card_equiv (S.equivFinOfCardEq hcard).symm,
            Fintype.card_fin]).trans_le ?_
        refine card_le_card_of_injOn (fun e : Fin ℓ ≃ S => Subtype.val ∘ e) (fun e _ => ?_)
          fun _ _ _ _ h => Equiv.ext fun i => Subtype.ext (congr_fun h i)
        exact mem_filter.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => hSB (e i).property,
          (Equiv.sum_comp e Subtype.val).trans ((sum_coe_sort S id).trans hsum)⟩, by
          rw [← image_image, image_univ_of_surjective e.surjective, univ_eq_attach,
            attach_image_val]⟩
    _ = #{t ∈ T | univ.image t ∈ 𝒮} := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ #T := card_filter_le _ _

/-- An odd circuit avoiding `0` has at least three elements. -/
theorem three_le_card_of_isZeroSumCircuit {V : Type*} [AddCommGroup V] {S : Finset V}
    (hS : IsZeroSumCircuit S) (hodd : Odd #S) (h0 : (0 : V) ∉ S) : 3 ≤ #S := by
  obtain ⟨k, hk⟩ := hodd
  by_contra! h
  obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : #S = 1)
  exact h0 (by simpa using hS.sum_eq_zero.symm)

/-- Common Fourier-series bound for a family `C` of zero-sum subsets of `B` grouped by `f` with
cardinalities `sz (f S) ≥ 1`. -/
private theorem sum_circuit_le_hasSum {B : Finset (ι → ZMod 2)} {C : Finset (Finset (ι → ZMod 2))}
    {q L : ℝ} (hq : 0 < q) (f : Finset (ι → ZMod 2) → ℕ) (sz : ℕ → ℕ) (hsz : ∀ k, 1 ≤ sz k)
    (hC : ∀ S ∈ C, S ⊆ B ∧ ∑ x ∈ S, x = 0 ∧ f S ∈ range #B ∧ #S = sz (f S))
    (hsum : HasSum (fun k => q / 2 ^ Fintype.card ι *
      ∑ y, (charSum B y / q) ^ sz k / (sz k).factorial) L) :
    ∑ S ∈ C, q⁻¹ ^ (#S - 1) ≤ L := by
  have hR (k) : q / 2 ^ Fintype.card ι * ∑ y, (charSum B y / q) ^ sz k / (sz k).factorial =
      (#{t ∈ Fintype.piFinset (fun _ : Fin (sz k) => B) | ∑ i, t i = 0} : ℝ) /
        (sz k).factorial * q⁻¹ ^ (sz k - 1) := by
    simp_rw [div_pow, ← sum_div, ← card_filter_sum_eq_zero_mul_two_pow, inv_pow]
    rw [← mul_pow_sub_one (Nat.ne_of_gt (hsz k)) q]
    field_simp
  rw [← sum_fiberwise_of_maps_to fun S hS => (hC S hS).2.2.1]
  refine (sum_le_sum fun k _ => ?_).trans
    (sum_le_hasSum _ (fun k _ => (hR k).symm ▸ by positivity) hsum)
  rw [hR, sum_congr rfl fun S hS => by
      rw [(hC S (mem_filter.1 hS).1).2.2.2, (mem_filter.1 hS).2], sum_const, nsmul_eq_mul]
  gcongr
  rw [le_div_iff₀ (by positivity), ← Nat.cast_mul]
  refine Nat.cast_le.2 ((Nat.mul_le_mul_right _ <| card_le_card fun S hS => ?_).trans
    (card_filter_sum_eq_zero_mul_factorial_le B (sz k)))
  obtain ⟨hSC, rfl⟩ := mem_filter.1 hS
  exact mem_filter.2 ⟨mem_powerset.2 (hC S hSC).1, (hC S hSC).2.2.2, (hC S hSC).2.1⟩

/-- Pointwise moment-and-tail reduction for a Fourier-transform sum over `charSum B y / q`. -/
private theorem sum_le_moment_add_tail {B : Finset (ι → ZMod 2)} {q a : ℝ} (hq : 0 < q)
    {g b : ℝ → ℝ} (hb : Monotone b) (hg : ∀ z, g z ≤ a * |z| ^ 3 + if 1 < z then b z else 0) :
    q / 2 ^ Fintype.card ι * ∑ y, g (charSum B y / q) ≤
      q / 2 ^ Fintype.card ι * (a * ∑ y, |charSum B y / q| ^ 3 +
        b (#B / q) * #{y | q < charSum B y}) := by
  gcongr
  rw [mul_comm (b _), ← nsmul_eq_mul, ← sum_ite_const_zero, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => (hg _).trans ?_
  gcongr
  simp only [one_lt_div hq]
  split_ifs
  · exact hb (div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_charSum_le B y)) hq.le)
  · rfl

/-- Rescaling the moment-and-tail bound into normalized variables `τ = |B| / 2 ^ m` and
`μ y = charSum B y / |B|`. -/
private theorem moment_add_tail_rescale (B : Finset (ι → ZMod 2)) (hB : B.Nonempty) (m : ℕ)
    (a b : ℝ) :
    let τ : ℝ := #B / 2 ^ m
    let μ : (ι → ZMod 2) → ℝ := fun y => charSum B y / #B
    (2 : ℝ) ^ m / 2 ^ Fintype.card ι * (a * ∑ y, |charSum B y / 2 ^ m| ^ 3 +
        b * #{y | (2 : ℝ) ^ m < charSum B y}) =
      #B / τ * (a * τ ^ 3 * ((∑ y, |μ y| ^ 3) / 2 ^ Fintype.card ι) +
        b * (#{y | 1 / τ < μ y} / 2 ^ Fintype.card ι)) := by
  have hV : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hq : (0 : ℝ) < 2 ^ m := by positivity
  rw [show #{y | (2 : ℝ) ^ m < charSum B y} =
      #{y | 1 / (#B / (2 : ℝ) ^ m) < charSum B y / #B} from
    congrArg card <| filter_congr fun y _ => by
      rw [one_div, inv_div, div_lt_div_iff_of_pos_right hV]]
  simp_rw [show ∀ y, |charSum B y / 2 ^ m| ^ 3 = (#B / 2 ^ m) ^ 3 * |charSum B y / #B| ^ 3 from
    fun y => by rw [show charSum B y / 2 ^ m = #B / 2 ^ m * (charSum B y / #B) by field_simp,
      abs_mul, mul_pow, abs_of_pos (div_pos hV hq)], ← mul_sum]
  field_simp

/-- **The `sinh` bound on odd circuits** [Saglam2027, Sections 2 and 3.3]. For `0 ∉ B` and `q > 0`,
the odd zero-sum circuits `S` of `B` satisfy
`∑_S q ^ (-(|S| - 1)) ≤ (q / 2 ^ n) ∑_y (sinh (charSum B y / q) - charSum B y / q)`.

With `q = 2 ^ m`, `τ = |B| / q` and `μ̂ = charSum B / |B|` the right side is
`(V / τ) 𝔼_y (sinh (τ μ̂(y)) - τ μ̂(y))`, Saglam's bound on the expected number of odd circuits
in the kernel of a random `m`-row matrix. -/
theorem sum_odd_circuit_le_sum_sinh_sub_self {B : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ B)
    {q : ℝ} (hq : 0 < q) :
    ∑ S ∈ B.powerset with IsZeroSumCircuit S ∧ Odd #S, q⁻¹ ^ (#S - 1) ≤
      q / 2 ^ Fintype.card ι * ∑ y, (sinh (charSum B y / q) - charSum B y / q) := by
  refine sum_circuit_le_hasSum hq (fun S => #S / 2 - 1) (fun k => 2 * (k + 1) + 1) (by omega)
    (fun S hS => ?_) (HasSum.mul_left _ <| hasSum_sum fun y _ => by
      simpa using (hasSum_nat_add_iff' 1).2 (Real.hasSum_sinh (charSum B y / q)))
  obtain ⟨hSB, hcirc, j, hj⟩ := mem_filter.1 hS
  have hle := card_le_card (mem_powerset.1 hSB)
  have h3 := three_le_card_of_isZeroSumCircuit hcirc ⟨j, hj⟩ fun h => h0 (mem_powerset.1 hSB h)
  exact ⟨mem_powerset.1 hSB, hcirc.sum_eq_zero, mem_range.2 (by omega), by omega⟩

end CharSum

/-- Term-by-term cubic comparison on `[0, 1]` for a power series starting at degree at least `3`. -/
private lemma hasSum_le_pow_three_mul {sz : ℕ → ℕ} {f : ℝ → ℝ} {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hf : ∀ x : ℝ, HasSum (fun k => x ^ sz k / (sz k).factorial) (f x)) (hsz : ∀ k, 3 ≤ sz k) :
    f z ≤ f 1 * z ^ 3 := by
  rw [mul_comm]
  refine hasSum_le (fun k => ?_) (hf z) ((hf 1).mul_left (z ^ 3))
  rw [one_pow, mul_one_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hz0 hz1 (hsz k)) (by positivity)

/-- **The three-range estimate** [Saglam2027, Section 3.3]. With `s(z) = sinh z - z`,
`s(z) ≤ 0` for `z ≤ 0`, `s(z) ≤ (sinh 1 - 1) z ^ 3` for `0 ≤ z ≤ 1`, and `s(z) ≤ e ^ z / 2` for
all `z`; together, `s(z) ≤ (sinh 1 - 1) |z| ^ 3 + [z > 1] e ^ z / 2`. -/
theorem sinh_sub_self_le (z : ℝ) :
    sinh z - z ≤ (sinh 1 - 1) * |z| ^ 3 + if 1 < z then exp z / 2 else 0 := by
  have hs1 : 0 ≤ sinh 1 - 1 := sub_nonneg.2 (self_le_sinh_iff.2 zero_le_one)
  split_ifs with h1
  · rw [sinh_eq]
    nlinarith [exp_pos (-z), pow_nonneg (abs_nonneg z) 3]
  rcases le_total z 0 with hz | hz
  · nlinarith [sinh_le_self_iff.2 hz, pow_nonneg (abs_nonneg z) 3]
  rw [abs_of_nonneg hz, add_zero]
  exact hasSum_le_pow_three_mul hz (not_lt.1 h1) (fun x => by
    simpa using (hasSum_nat_add_iff' 1).2 (Real.hasSum_sinh x)) (by omega)

section CharSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The moment and tail bound** [Saglam2027, Section 3.3]. For `0 ∉ B` and `q > 0`, the odd
zero-sum circuits `S` of `B` satisfy
`∑_S q ^ (-(|S| - 1)) ≤ (q / 2 ^ n) ((sinh 1 - 1) ∑_y |charSum B y / q| ^ 3 +
  (e ^ (|B| / q) / 2) #{y | q < charSum B y})`. -/
theorem sum_odd_circuit_le_moment_add_tail {B : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ B)
    {q : ℝ} (hq : 0 < q) :
    ∑ S ∈ B.powerset with IsZeroSumCircuit S ∧ Odd #S, q⁻¹ ^ (#S - 1) ≤
      q / 2 ^ Fintype.card ι * ((sinh 1 - 1) * ∑ y, |charSum B y / q| ^ 3 +
        exp (#B / q) / 2 * #{y | q < charSum B y}) :=
  (sum_odd_circuit_le_sum_sinh_sub_self h0 hq).trans <|
    sum_le_moment_add_tail hq (fun _ _ h => div_le_div_of_nonneg_right (exp_le_exp.2 h) two_pos.le)
      sinh_sub_self_le

/-- **Linear codes from the moment and tail estimates** [Saglam2027, Section 3.3]. Let
`B = {x ≠ 0 | |x| < d}` have `V` elements, let `m : ℕ`, `τ = V / 2 ^ m`, and
`μ̂(y) = charSum B y / V`. If
`(V / τ) ((sinh 1 - 1) τ ^ 3 𝔼_y |μ̂ y| ^ 3 + (e ^ τ / 2) Pr_y[1 / τ < μ̂ y]) < 1`,
then some `(m + 1)`-row parity-check matrix over `𝔽₂` defines a linear code of minimum distance at
least `d` with at least `2 ^ (n - (m + 1))` codewords.

This is the conditional form of Saglam's argument: Lemma 3.1 of [Saglam2027] supplies the moment
and tail estimates that make the hypothesis hold for `log n ≪ d ≤ (1/2 - ε) n`. -/
theorem exists_le_minDist_parityCheckCode_of_moment_tail (d m : ℕ)
    (h : let B : Finset (ι → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
      let τ : ℝ := #B / 2 ^ m
      let μ : (ι → ZMod 2) → ℝ := fun y => charSum B y / #B
      #B / τ * ((sinh 1 - 1) * τ ^ 3 * ((∑ y, |μ y| ^ 3) / 2 ^ Fintype.card ι) +
        exp τ / 2 * (#{y | 1 / τ < μ y} / 2 ^ Fintype.card ι)) < 1) :
    ∃ H : Matrix (Fin (m + 1)) ι (ZMod 2),
      (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (ι → ZMod 2)) ∧
        2 ^ (Fintype.card ι - (m + 1)) ≤ Nat.card (parityCheckCode H) := by
  set B : Finset (ι → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d} with hB
  refine exists_le_minDist_parityCheckCode_of_sum_lt_one d m ?_
  rw [← hB]
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · simp [hBe, filter_singleton]
  exact (sum_odd_circuit_le_moment_add_tail (by simp [B]) (by positivity)).trans_lt <|
    (moment_add_tail_rescale B hBne m _ _).trans_lt h

/-- Over `𝔽₂` (any `ZMod 2`-module), every zero-sum circuit avoiding `0` has at least three
elements: singletons sum to their element and two distinct elements cannot sum to zero. -/
theorem three_le_card_of_isZeroSumCircuit_zmodTwo {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Finset V} (hS : IsZeroSumCircuit S) (h0 : (0 : V) ∉ S) : 3 ≤ #S := by
  classical
  have hne0 : #S ≠ 0 := (isZeroSumCircuit_iff.1 hS).1.card_pos.ne'
  by_contra! h
  rcases (by omega : #S = 1 ∨ #S = 2) with h1 | h2
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    exact h0 (by simpa using hS.sum_eq_zero.symm)
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    have hsum : x + y = 0 := by simpa [hxy] using hS.sum_eq_zero
    have hyy : y + y = 0 := by
      simpa [add_smul] using congrArg (· • y) (by decide : (1 + 1 : ZMod 2) = 0)
    exact hxy (by rw [← add_zero x, ← hyy, ← add_assoc, hsum, zero_add])

/-- Shifted power series for `exp z - 1 - z - z ^ 2 / 2`. -/
private lemma hasSum_exp_sub_quad (z : ℝ) :
    HasSum (fun k => z ^ (k + 3) / (k + 3).factorial) (exp z - 1 - z - z ^ 2 / 2) := by
  convert (hasSum_nat_add_iff' 3).2 (show HasSum (fun n : ℕ => z ^ n / n.factorial) (exp z) by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z) using 1
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, Nat.cast_mul,
    Nat.cast_one, pow_zero, pow_one, zero_add, mul_one, div_one]
  ring

/-- **The `exp` bound on all circuits** [Saglam2027, Remark 3.2]. For `0 ∉ B` and `q > 0`, all
zero-sum circuits `S` of `B` satisfy
`∑_S q ^ (-(|S| - 1)) ≤ (q / 2 ^ n) ∑_y (exp (charSum B y / q) - 1 - charSum B y / q -
  (charSum B y / q) ^ 2 / 2)`. -/
theorem sum_circuit_le_sum_exp_sub {B : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ B)
    {q : ℝ} (hq : 0 < q) :
    ∑ S ∈ B.powerset with IsZeroSumCircuit S, q⁻¹ ^ (#S - 1) ≤
      q / 2 ^ Fintype.card ι *
        ∑ y, (exp (charSum B y / q) - 1 - charSum B y / q - (charSum B y / q) ^ 2 / 2) := by
  refine sum_circuit_le_hasSum hq (fun S => #S - 3) (· + 3) (by omega) (fun S hS => ?_)
    (HasSum.mul_left _ (hasSum_sum fun y _ => hasSum_exp_sub_quad _))
  obtain ⟨hSB, hcirc⟩ := mem_filter.1 hS
  have hle := card_le_card (mem_powerset.1 hSB)
  have h3 := three_le_card_of_isZeroSumCircuit_zmodTwo hcirc fun h => h0 (mem_powerset.1 hSB h)
  exact ⟨mem_powerset.1 hSB, hcirc.sum_eq_zero, mem_range.2 (by omega), by omega⟩

end CharSum

/-- **The three-range estimate for `ϕ(z) = exp z - 1 - z - z ^ 2 / 2`** [Saglam2027, Remark 3.2]:
`ϕ(z) ≤ 0` for `z ≤ 0`, `ϕ(z) ≤ (e - 5 / 2) z ^ 3` for `0 ≤ z ≤ 1`, and `ϕ(z) ≤ e ^ z` for
`z > 1`; together, `ϕ(z) ≤ (e - 5 / 2) |z| ^ 3 + [z > 1] e ^ z`. -/
theorem exp_sub_quad_le (z : ℝ) :
    exp z - 1 - z - z ^ 2 / 2 ≤ (exp 1 - 5 / 2) * |z| ^ 3 + if 1 < z then exp z else 0 := by
  have he : 0 ≤ exp 1 - 5 / 2 := by linarith [exp_one_gt_d9]
  split_ifs with h1
  · nlinarith [sq_nonneg z, pow_nonneg (abs_nonneg z) 3]
  rw [add_zero]
  rcases le_total z 0 with hz | hz
  · have hmono : Monotone (fun x : ℝ => exp x - 1 - x - x ^ 2 / 2) :=
      monotone_of_deriv_nonneg (by fun_prop) fun x => by
        have hd : HasDerivAt (fun t : ℝ => exp t - 1 - t - t ^ 2 / 2) (exp x - 1 - x) x :=
          ((((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub
            ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
        linarith [hd.deriv, add_one_le_exp x]
    nlinarith [show exp z - 1 - z - z ^ 2 / 2 ≤ 0 by simpa using hmono hz,
      pow_nonneg (abs_nonneg z) 3]
  rw [abs_of_nonneg hz]
  simpa only [show (exp 1 - 1 - 1 - 1 ^ 2 / 2 : ℝ) = exp 1 - 5 / 2 by ring] using
    hasSum_le_pow_three_mul hz (not_lt.1 h1) hasSum_exp_sub_quad (by omega)

section CharSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The moment and tail bound for all circuits** [Saglam2027, Remark 3.2]: for `0 ∉ B` and
`q > 0`,
`∑_{S ⊆ B circuit} q ^ (-(|S| - 1)) ≤ (q / 2 ^ n) ((e - 5 / 2) ∑_y |charSum B y / q| ^ 3 +
  e ^ (|B| / q) #{y | q < charSum B y})`. -/
theorem sum_circuit_le_moment_add_tail {B : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ B)
    {q : ℝ} (hq : 0 < q) :
    ∑ S ∈ B.powerset with IsZeroSumCircuit S, q⁻¹ ^ (#S - 1) ≤
      q / 2 ^ Fintype.card ι * ((exp 1 - 5 / 2) * ∑ y, |charSum B y / q| ^ 3 +
        exp (#B / q) * #{y | q < charSum B y}) :=
  (sum_circuit_le_sum_exp_sub h0 hq).trans <| sum_le_moment_add_tail hq exp_monotone exp_sub_quad_le

open Classical in
/-- **Linear independence of the kernel from moment and tail estimates** [Saglam2027, Remark 3.2].
With `B = {x ≠ 0 | |x| < d}`, `τ = |B| / 2 ^ m`, and `μ̂(y) = charSum B y / |B|`, the fraction of
`m`-row matrices over `𝔽₂` whose kernel intersection `B ∩ ker M` is linearly dependent is at most
`(|B| / τ) ((e - 5 / 2) τ ^ 3 𝔼_y |μ̂ y| ^ 3 + e ^ τ Pr_y[1 / τ < μ̂ y])`. -/
theorem card_filter_not_linearIndepOn_div_le_moment_add_tail (d m : ℕ)
    (hBne : ({x : ι → ZMod 2 | x ≠ 0 ∧ hammingNorm x < d} : Finset _).Nonempty) :
    let B : Finset (ι → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
    let τ : ℝ := #B / 2 ^ m
    let μ : (ι → ZMod 2) → ℝ := fun y => charSum B y / #B
    (#{M : Matrix (Fin m) ι (ZMod 2) |
        ¬ LinearIndepOn (ZMod 2) id
          (({x ∈ B | M *ᵥ x = 0} : Finset (ι → ZMod 2)) : Set (ι → ZMod 2))} : ℝ) /
      2 ^ (m * Fintype.card ι) ≤
    #B / τ * ((exp 1 - 5 / 2) * τ ^ 3 * ((∑ y, |μ y| ^ 3) / 2 ^ Fintype.card ι) +
      exp τ * (#{y | 1 / τ < μ y} / 2 ^ Fintype.card ι)) := by
  intro B τ μ
  exact (card_filter_not_linearIndepOn_div_le B m).trans <|
    (sum_circuit_le_moment_add_tail (by simp [B]) (by positivity)).trans_eq
      (moment_add_tail_rescale B hBne m _ _)

end CharSum

end Cslib.Code
