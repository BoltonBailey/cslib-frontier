/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.InformationTheory.Hamming
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.NatDegree

/-!
# Stepanov polynomial-method character sum bounds

Over a finite field `F` of cardinality `q = p ^ n`, Stepanov's univariate polynomial method
(Stepanov 1969; Bombieri 1973; [LidlNiederreiter1997]) bounds both multiplicative quadratic
character sums on squarefree products `∏ y ∈ U, (x - y)` (`ringChar F ≠ 2`) and additive
Artin–Schreier trace character sums `∑ x : F, ω ^ (∑ y : F, Tr((x - y)⁻¹) * u y)` for every prime
`p ≥ 2` without algebraic-curve genus theory, Riemann–Roch, or `ℓ`-adic cohomology.

The proof constructs a nonzero auxiliary polynomial in `F[X]` combining `q`-expanded blocks
`expand F q (A_{e, j})` with local powers `(X - C α) ^ j` (`j < E`) and Frobenius-annihilated curve
factors (`f ^ ((q - 1) / 2)` in the quadratic case, or the trace polynomial
`G = ∑_{i < n} A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)` in the Artin–Schreier case). Because
`hasseDeriv k (expand F q a) = 0` for `1 ≤ k < q`, Hasse derivatives of order `< M` reduce on each
level set `S_c` to polynomial combinations of degree strictly smaller than `d + E + O(M * |U|)`.
Rank-nullity guarantees a nontrivial choice of block coefficients, while Taylor expansion at a
simple pole `α ∈ U` separates the `p` (or `2`) summands modulo `q` across disjoint valuation
residue classes `[e * E, (e + 1) * E)`.

## Main results

* `Cslib.ForMathlib.Polynomial.hasseDeriv_expand_char_pow`,
  `Cslib.ForMathlib.Polynomial.hasseDeriv_pow_char_pow`: Hasse derivatives of `expand R (p ^ i) f`
  and `f ^ (p ^ i)` in characteristic `p`.
* `Cslib.ForMathlib.FiniteField.abs_sum_quadraticChar_prod_sub_le`: Stepanov quadratic character
  sum bound `|∑ x : F, χ(∏ y ∈ U, (x - y))| ≤ 16 * |U| * √|F|` for odd-characteristic `F` and
  nonempty `U`.
* `Cslib.ForMathlib.FiniteField.norm_sum_stdAddChar_of_isSquare_sub`: `ZMod 2` additive character
  bias bound for Paley quadratic-residue kernels over any odd-characteristic finite field `F`.
* `Cslib.ForMathlib.FiniteField.norm_sum_stdAddChar_trace_inv_sub_le`: Artin–Schreier Stepanov
  additive character bias bound
  `‖∑ x : F, ω ^ (∑ y : F, Tr((x - y)⁻¹) * u y)‖ ≤ 16 * p ^ 3 * wt(u) * (√|F| + 1)` for every
  prime `p ≥ 2` and finite `ZMod p`-field `F`.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997]
-/

public section

open Finset

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial

private theorem natCast_choose_char_pow_mul {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (i c b : ℕ) :
    (((p ^ i * c).choose b : ℕ) : R) =
      if p ^ i ∣ b then ((c.choose (b / p ^ i) : ℕ) : R) else 0 := by
  have hp_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  have hpoly : expand R (p ^ i) ((X + 1 : R[X]) ^ c) = (X + 1 : R[X]) ^ (p ^ i * c) := by
    rw [map_pow, map_add, expand_X, map_one, pow_mul]
    congr 1
    simpa only [one_pow] using (add_pow_char_pow (X : R[X]) 1 p i).symm
  have hcoeff := congrArg (fun P : R[X] => P.coeff b) hpoly
  rw [coeff_expand hp_pos, coeff_X_add_one_pow] at hcoeff
  simpa only [coeff_X_add_one_pow] using hcoeff.symm

/-- In characteristic `p`, the `b`-th Hasse derivative of `expand R (p ^ i) f` vanishes unless
`p ^ i ∣ b`, in which case it equals `expand R (p ^ i) (hasseDeriv (b / p ^ i) f)`. -/
theorem hasseDeriv_expand_char_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (i b : ℕ) (f : R[X]) :
    hasseDeriv b (expand R (p ^ i) f) =
      if p ^ i ∣ b then expand R (p ^ i) (hasseDeriv (b / p ^ i) f) else 0 := by
  have hp_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  split_ifs with hpb <;> ext m
  · rw [hasseDeriv_coeff, coeff_expand hp_pos, coeff_expand hp_pos]
    by_cases hpm : p ^ i ∣ m
    · obtain ⟨k, rfl⟩ := hpb
      obtain ⟨j, rfl⟩ := hpm
      have hsum : p ^ i * j + p ^ i * k = p ^ i * (j + k) := (Nat.mul_add _ _ _).symm
      simp only [hsum, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp_pos,
        natCast_choose_char_pow_mul, hasseDeriv_coeff]
    · rw [ite_eq_right (fun h => hpm ((Nat.dvd_add_iff_left hpb).mpr h)),
        ite_eq_right hpm, mul_zero]
  · rw [hasseDeriv_coeff, coeff_expand hp_pos, coeff_zero]
    split_ifs with hpmb
    · obtain ⟨c, hc⟩ := hpmb
      rw [hc, natCast_choose_char_pow_mul, ite_eq_right hpb, zero_mul]
    · rw [mul_zero]

/-- In characteristic `p`, the `b`-th Hasse derivative of `f ^ (p ^ i)` vanishes unless
`p ^ i ∣ b`, in which case it equals `(hasseDeriv (b / p ^ i) f) ^ (p ^ i)`. -/
theorem hasseDeriv_pow_char_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (i b : ℕ) (f : R[X]) :
    hasseDeriv b (f ^ (p ^ i)) =
      if p ^ i ∣ b then (hasseDeriv (b / p ^ i) f) ^ (p ^ i) else 0 := by
  have : ExpChar R p := ExpChar.prime Fact.out
  rw [← map_iterateFrobenius_expand p f i, hasseDeriv_map, hasseDeriv_expand_char_pow]
  split_ifs with hpb
  · rw [map_iterateFrobenius_expand]
  · exact Polynomial.map_zero _

end Cslib.ForMathlib.Polynomial

namespace Cslib.ForMathlib.FiniteField

open _root_.FiniteField _root_.Polynomial
open Cslib.ForMathlib.Polynomial (hasseDeriv_expand_char_pow hasseDeriv_pow_char_pow)

/-! ### Shared polynomial-method primitives -/

private theorem card_le_mul_sqrt_of_le_sq {q C : ℕ} (hq : q ≤ C ^ 2) :
    (q : ℝ) ≤ (C : ℝ) * Real.sqrt q := by
  have hsqrt_le : Real.sqrt q ≤ (C : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg C)]
    exact_mod_cast hq
  calc (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
    _ ≤ (C : ℝ) * Real.sqrt q := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg q)

private theorem hasseDeriv_expand_card_eq_zero {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k < Fintype.card F) (a : F[X]) :
    hasseDeriv k (expand F (Fintype.card F) a) = 0 := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
  rw [hn, hasseDeriv_expand_char_pow, ite_eq_right]
  rw [← hn]
  exact Nat.not_dvd_of_pos_of_lt hk1 hkq

private theorem hasseDeriv_expand_card_mul {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hkq : k < Fintype.card F) (a g : F[X]) :
    hasseDeriv k (expand F (Fintype.card F) a * g) =
      expand F (Fintype.card F) a * hasseDeriv k g := by
  rw [hasseDeriv_mul,
    Finset.sum_eq_single_of_mem (0, k) (Finset.mem_antidiagonal.mpr (Nat.zero_add k))]
  · simp only [hasseDeriv_zero, LinearMap.id_apply]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hij1 : 1 ≤ ij.1 := Nat.pos_of_ne_zero fun h0 => hne (Prod.ext h0 (by omega))
    rw [hasseDeriv_expand_card_eq_zero hij1 (by omega), zero_mul]

private theorem eval_expand_card {F : Type*} [Field F] [Fintype F] (a : F[X]) (x : F) :
    (expand F (Fintype.card F) a).eval x = a.eval x := by
  rw [expand_eval, FiniteField.pow_card]

private theorem taylor_expand_card {F : Type*} [Field F] [Fintype F] (α : F) (a : F[X]) :
    taylor α (expand F (Fintype.card F) a) = expand F (Fintype.card F) (taylor α a) := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F (ringChar F)
  have hpow : (X + C α : F[X]) ^ Fintype.card F = X ^ Fintype.card F + C α := by
    rw [hn, add_pow_char_pow _ _ (ringChar F) n, ← C_pow, ← hn, FiniteField.pow_card]
  rw [taylor_apply, expand_eq_comp_X_pow, comp_assoc, X_pow_comp, hpow,
    expand_eq_comp_X_pow, taylor_apply, comp_assoc, add_comp, X_comp, C_comp]

private theorem exists_sum_mod_poly {R ι : Type*} [CommRing R] {s : Finset ι}
    {G P : R[X]} {D : ℕ} {f : ι → R[X]}
    (h : ∀ i ∈ s, ∃ A B : R[X], f i = G * A + P * B ∧ B.natDegree ≤ D) :
    ∃ A B : R[X], (∑ i ∈ s, f i) = G * A + P * B ∧ B.natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨A₁, B₁, h1, hd1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨A₂, B₂, h2, hd2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨A₁ + A₂, B₁ + B₂, by rw [Finset.sum_insert ha, h1, h2]; ring,
      (natDegree_add_le B₁ B₂).trans (max_le hd1 hd2)⟩

/-- Hasse-derivative decomposition invariant modulo `G` and powers of `Q`, closed under products
and powers without exponent case-splitting. -/
private def HasHasseDecomp {R : Type*} [CommRing R]
    (G Q : R[X]) (t c M w δ : ℕ) (H : R[X]) : Prop :=
  ∀ k < M, ∃ A B : R[X],
    hasseDeriv k H = G * A + Q ^ (w - c * k) * B ∧
      B.natDegree + (w - c * k) * t ≤ δ + w * t

private theorem HasHasseDecomp.of_natDegree_le {R : Type*} [CommRing R] {G Q H : R[X]}
    {t c M δ : ℕ} (hH : H.natDegree ≤ δ) : HasHasseDecomp G Q t c M 0 δ H := fun k _ =>
  ⟨0, hasseDeriv k H, by simp, by
    simpa using (natDegree_hasseDeriv_le H k).trans ((Nat.sub_le _ _).trans hH)⟩

private theorem HasHasseDecomp.self {R : Type*} [CommRing R] {G Q : R[X]}
    {t c M : ℕ} (hc : 1 ≤ c) (hQ : Q.natDegree ≤ t) : HasHasseDecomp G Q t c M 1 0 Q := by
  intro k _
  rcases k with _ | k'
  · exact ⟨0, 1, by simp, by simp⟩
  · have h0 : 1 - c * (k' + 1) = 0 := Nat.sub_eq_zero_of_le (by nlinarith)
    refine ⟨0, hasseDeriv (k' + 1) Q, by simp [h0], ?_⟩
    simp only [h0, Nat.zero_mul, Nat.add_zero, Nat.zero_add, one_mul]
    exact (natDegree_hasseDeriv_le Q _).trans ((Nat.sub_le _ _).trans hQ)

private theorem HasHasseDecomp.mul {R : Type*} [CommRing R] {G Q H₁ H₂ : R[X]}
    {t c M w₁ w₂ δ₁ δ₂ : ℕ} (hQ : Q.natDegree ≤ t)
    (h1 : HasHasseDecomp G Q t c M w₁ δ₁ H₁) (h2 : HasHasseDecomp G Q t c M w₂ δ₂ H₂) :
    HasHasseDecomp G Q t c M (w₁ + w₂) (δ₁ + δ₂) (H₁ * H₂) := by
  intro k hk
  rw [hasseDeriv_mul]
  set r := (w₁ + w₂) - c * k
  have hr_le_sum : r * t ≤ (w₁ + w₂) * t := Nat.mul_le_mul_right t (Nat.sub_le _ _)
  have hw_mul : (w₁ + w₂) * t = w₁ * t + w₂ * t := Nat.add_mul w₁ w₂ t
  obtain ⟨A, B, hAB, hB⟩ := exists_sum_mod_poly (s := Finset.antidiagonal k) (G := G) (P := Q ^ r)
    (D := (δ₁ + δ₂) + (w₁ + w₂) * t - r * t)
    (f := fun ab => hasseDeriv ab.fst H₁ * hasseDeriv ab.snd H₂)
    fun ab hab => by
    rw [Finset.mem_antidiagonal] at hab
    obtain ⟨A₁, B₁, hAB₁, hd₁⟩ := h1 ab.1 (by omega)
    obtain ⟨A₂, B₂, hAB₂, hd₂⟩ := h2 ab.2 (by omega)
    set r₁ := w₁ - c * ab.1
    set r₂ := w₂ - c * ab.2
    have hck : c * k = c * ab.1 + c * ab.2 := by rw [← hab, Nat.mul_add]
    have hr_le : r ≤ r₁ + r₂ := by omega
    refine ⟨A₁ * (G * A₂ + Q ^ r₂ * B₂) + Q ^ r₁ * B₁ * A₂, Q ^ (r₁ + r₂ - r) * B₁ * B₂, ?_, ?_⟩
    · rw [hAB₁, hAB₂]
      have hpow : Q ^ r₁ * Q ^ r₂ = Q ^ r * Q ^ (r₁ + r₂ - r) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hr_le]
      linear_combination B₁ * B₂ * hpow
    · have hdeg : (Q ^ (r₁ + r₂ - r) * B₁ * B₂).natDegree ≤
          (r₁ + r₂ - r) * t + B₁.natDegree + B₂.natDegree := by
        have hQ_pow : (Q ^ (r₁ + r₂ - r)).natDegree ≤ (r₁ + r₂ - r) * t :=
          natDegree_pow_le.trans (Nat.mul_le_mul_left _ hQ)
        nat_degree
      have hr_mul : (r₁ + r₂ - r) * t + r * t = r₁ * t + r₂ * t := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr_le, Nat.add_mul]
      omega
  exact ⟨A, B, hAB, by omega⟩

private theorem HasHasseDecomp.pow {R : Type*} [CommRing R] {G Q H : R[X]}
    {t c M w δ : ℕ} (hQ : Q.natDegree ≤ t) (hH : HasHasseDecomp G Q t c M w δ H) (e : ℕ) :
    HasHasseDecomp G Q t c M (e * w) (e * δ) (H ^ e) := by
  induction e with
  | zero =>
    simpa using HasHasseDecomp.of_natDegree_le (G := G) (Q := Q) (t := t) (c := c) (M := M)
      (show (1 : R[X]).natDegree ≤ 0 by simp)
  | succ e ih =>
    simpa [pow_succ, Nat.succ_mul] using ih.mul hQ hH

private theorem HasHasseDecomp.of_gen {R : Type*} [CommRing R] {G Q : R[X]}
    {t M E : ℕ} (h2M : 2 * M ≤ E)
    (hG : ∀ b, 1 ≤ b → b < M →
      ∃ Z : R[X], hasseDeriv b G = Q ^ (E - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t) :
    HasHasseDecomp G Q t 2 M E 0 G := by
  intro k hk
  rcases k with _ | k'
  · exact ⟨1, 0, by simp, by simp⟩
  · obtain ⟨Z, hZ, hdeg⟩ := hG (k' + 1) (Nat.succ_pos k') hk
    refine ⟨0, Z, by simpa using hZ, ?_⟩
    have : (E - 2 * (k' + 1)) * t + 2 * (k' + 1) * t = E * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega

private theorem HasHasseDecomp.shift_mul_lt {R : Type*} [CommRing R] {G Q H : R[X]}
    {t c M E w : ℕ} (hE_pos : 0 < E) (hQ : Q.natDegree ≤ t) (hcM : c * M ≤ w)
    (hH : HasHasseDecomp G Q t c M w 0 H) (α : R) (m : Fin M) (j : Fin E) :
    ∃ A W : R[X],
      hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) * H) = G * A + Q ^ (w - c * (m : ℕ)) * W ∧
        W.natDegree < E + c * M * t := by
  have hj_deg : ((X - C α) ^ (j : ℕ)).natDegree ≤ E - 1 := by
    have : ((X - C α) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by nat_degree
    omega
  obtain ⟨A, W, hW, hW_deg⟩ :=
    ((HasHasseDecomp.of_natDegree_le hj_deg).mul hQ hH) m.val m.isLt
  have hcm_le : c * (m : ℕ) ≤ w := (Nat.mul_le_mul_left c m.isLt.le).trans hcM
  have hmul : (w - c * (m : ℕ)) * t + c * (m : ℕ) * t = w * t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hcm_le]
  have hcmt : c * (m : ℕ) * t ≤ c * M * t :=
    Nat.mul_le_mul_right t (Nat.mul_le_mul_left c m.isLt.le)
  exact ⟨A, W, by simpa only [Nat.zero_add] using hW, by
    simp only [Nat.zero_add, Nat.add_zero] at hW_deg
    omega⟩

private theorem pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    {P : R[X]} {x : R} {M : ℕ} (h : ∀ k < M, (hasseDeriv k P).eval x = 0) :
    (X - C x) ^ M ∣ P := by
  obtain ⟨Q, hQ⟩ : X ^ M ∣ taylor x P := X_pow_dvd_iff.mpr fun d hd => by
    rw [taylor_coeff]
    exact h d hd
  refine ⟨taylor (-x) Q, ?_⟩
  have hinv : taylor (-x) (taylor x P) = P := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  rw [← hinv, hQ, taylor_mul, taylor_pow, taylor_X, C_neg, sub_eq_add_neg]

/-- Multiplicity root bound: a nonzero polynomial whose first `M` Hasse derivatives vanish on `S`
satisfies `M * #S ≤ P.natDegree`. -/
theorem mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero {F : Type*} [Field F]
    {P : F[X]} {S : Finset F} {M : ℕ} (hP : P ≠ 0)
    (h : ∀ x ∈ S, ∀ k < M, (hasseDeriv k P).eval x = 0) :
    M * S.card ≤ P.natDegree := by
  classical
  have hdvd : (∏ x ∈ S, (X - C x) ^ M) ∣ P :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow)
      (fun x hx => pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero (h x hx))
  have hdeg_prod : (∏ x ∈ S, (X - C x) ^ M).natDegree = M * S.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow M]
    simp [Nat.mul_comm]
  exact hdeg_prod ▸ natDegree_le_of_dvd hdvd hP

/-- Rank-nullity kernel vector for a system of `M` degree-`< D` polynomial linear combinations
with more than `M * D` unknowns. -/
theorem exists_ne_zero_ker_poly {F Idx : Type*} [Field F] [Fintype Idx]
    {M D : ℕ} (hdim : M * D < Fintype.card Idx)
    (Φ : Fin M → Idx → F[X]) (hdeg : ∀ k i, (Φ k i).natDegree < D) :
    ∃ v : Idx → F, (∃ i, v i ≠ 0) ∧ ∀ k : Fin M, ∑ i : Idx, C (v i) * Φ k i = 0 := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Idx)
    exact ⟨fun _ => 1, ⟨i₀, one_ne_zero⟩, fun k => absurd (hdeg k i₀) (Nat.not_lt_zero _)⟩
  let L : (Idx → F) →ₗ[F] (Fin M → Fin D → F) :=
    { toFun := fun v k d => ∑ i : Idx, v i * (Φ k i).coeff (d : ℕ)
      map_add' := fun v w => by ext k d; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext k d; simp [mul_assoc, Finset.mul_sum] }
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := fun hbot => by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [hbot, finrank_bot, Nat.add_zero] at h1
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h1 h2
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨v, Function.ne_iff.mp hv_ne, fun k => ?_⟩
  have hsum_deg : (∑ i : Idx, C (v i) * Φ k i).natDegree < D := by nat_degree
  ext m
  rw [coeff_zero]
  by_cases hm : m < D
  · simpa [L, finsetSum_coeff] using congrFun (congrFun (LinearMap.mem_ker.mp hv_mem) k) ⟨m, hm⟩
  · exact coeff_eq_zero_of_natDegree_lt (hsum_deg.trans_le (Nat.le_of_not_lt hm))

private noncomputable def blockExpand {R : Type*} [CommSemiring R] (q : ℕ) {J : ℕ}
    (c : Fin J → R[X]) : R[X] :=
  ∑ j : Fin J, expand R q (c j) * X ^ (j : ℕ)

private theorem coeff_expand_mul_X_pow {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (a : R[X]) (j : Fin J) (m : ℕ) :
    (expand R q a * X ^ (j : ℕ)).coeff m =
      if m % q = (j : ℕ) then a.coeff (m / q) else 0 := by
  have hj_lt_q : (j : ℕ) < q := j.isLt.trans_le hJq
  rw [coeff_mul_X_pow']
  by_cases hjm : (j : ℕ) ≤ m
  · rw [ite_eq_left hjm, coeff_expand hq]
    by_cases hdiv : q ∣ m - (j : ℕ)
    · obtain ⟨d, hd⟩ := hdiv
      have hm : m = q * d + (j : ℕ) := by omega
      rw [ite_eq_left ⟨d, hd⟩, ite_eq_left (by rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_q]),
        hd, Nat.mul_div_cancel_left d hq, hm, Nat.mul_add_div hq, Nat.div_eq_of_lt hj_lt_q,
        Nat.add_zero]
    · rw [ite_eq_right hdiv, ite_eq_right fun heq =>
        hdiv ⟨m / q, by have := Nat.div_add_mod m q; omega⟩]
  · rw [ite_eq_right hjm, ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega : m < q)]; omega)]

private theorem coeff_blockExpand {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (c : Fin J → R[X]) (m : ℕ) :
    (blockExpand q c).coeff m =
      if h : m % q < J then (c ⟨m % q, h⟩).coeff (m / q) else 0 := by
  rw [blockExpand, finsetSum_coeff]
  simp_rw [coeff_expand_mul_X_pow hq hJq]
  split_ifs with hlt
  · rw [Finset.sum_eq_single_of_mem ⟨m % q, hlt⟩ (Finset.mem_univ _)]
    · simp
    · intro j _ hj_ne
      exact ite_eq_right fun heq => hj_ne (Fin.ext heq.symm)
  · exact Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun (heq : m % q = (j : ℕ)) => hlt (heq ▸ j.isLt)

private theorem blockExpand_eq_zero_iff {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (c : Fin J → R[X]) :
    blockExpand q c = 0 ↔ ∀ j : Fin J, c j = 0 := by
  refine ⟨fun h0 j => ?_, fun h => by simp [blockExpand, h]⟩
  ext d
  have hj_lt : (j : ℕ) < q := j.isLt.trans_le hJq
  have hmod : (q * d + (j : ℕ)) % q = (j : ℕ) := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
  have hdiv : (q * d + (j : ℕ)) / q = d := by
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hj_lt, Nat.add_zero]
  have hc := congrArg (fun P : R[X] => P.coeff (q * d + (j : ℕ))) h0
  rw [coeff_blockExpand hq hJq, dite_eq_left (hmod.symm ▸ j.isLt), coeff_zero] at hc
  rwa [show (⟨(q * d + (j : ℕ)) % q, hmod.symm ▸ j.isLt⟩ : Fin J) = j from Fin.ext hmod, hdiv] at hc

private theorem coeff_mul_X_pow_eq_zero_of_lt_min {F : Type*} [Field F] {U V : F[X]}
    {s m₀ k : ℕ} (hmin : ∀ a < m₀, U.coeff a = 0) (hk : k < m₀ + s) :
    (U * X ^ s * V).coeff k = 0 := by
  rw [mul_right_comm, coeff_mul_X_pow']
  split_ifs with hks
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have := Finset.mem_antidiagonal.mp hab
    rw [hmin ab.1 (by omega), zero_mul]
  · rfl

private theorem coeff_mul_X_pow_ne_zero_at_min {F : Type*} [Field F] {U V : F[X]}
    {s m₀ : ℕ} (hm₀ : U.coeff m₀ ≠ 0) (hmin : ∀ a < m₀, U.coeff a = 0) (hV0 : V.coeff 0 ≠ 0) :
    (U * X ^ s * V).coeff (m₀ + s) ≠ 0 := by
  rw [mul_right_comm, coeff_mul_X_pow', ite_eq_left (Nat.le_add_left s m₀),
    Nat.add_sub_cancel, coeff_mul,
    Finset.sum_eq_single_of_mem (m₀, 0) (Finset.mem_antidiagonal.mpr (Nat.add_zero m₀))]
  · exact mul_ne_zero hm₀ hV0
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hab2 : ab.2 ≠ 0 := fun h2 => hne (Prod.ext (by omega) h2)
    rw [hmin ab.1 (by omega), zero_mul]

private theorem min_shift_mod_div_eq {q J E B m₀ : ℕ} {e : Fin B}
    (hE_pos : 0 < E) (hJE : J ≤ E) (hBE : B * E ≤ q) (hm₀_mod : m₀ % q < J) :
    ((m₀ + (e : ℕ) * E) % q) / E = (e : ℕ) := by
  have hrem_lt_E : m₀ % q < E := hm₀_mod.trans_le hJE
  have hrem_lt_q : m₀ % q + (e : ℕ) * E < q :=
    (Nat.add_lt_add_right hrem_lt_E _).trans_le
      ((by ring : E + (e : ℕ) * E = ((e : ℕ) + 1) * E) ▸ (Nat.mul_le_mul_right E e.isLt).trans hBE)
  have hmod : (m₀ + (e : ℕ) * E) % q = m₀ % q + (e : ℕ) * E := by
    have harg : m₀ + (e : ℕ) * E = q * (m₀ / q) + (m₀ % q + (e : ℕ) * E) := by
      have := Nat.div_add_mod m₀ q
      omega
    rw [harg, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_q]
  rw [hmod, add_comm, mul_comm (e : ℕ) E, Nat.mul_add_div hE_pos,
    Nat.div_eq_of_lt hrem_lt_E, Nat.add_zero]

private theorem sum_mul_X_pow_ne_zero_of_mod_lt {F : Type*} [Field F] {q J E B : ℕ}
    (hJE : J ≤ E) (hBE : B * E ≤ q) (U V : Fin B → F[X])
    (hU_mod : ∀ (e : Fin B) (m : ℕ), (U e).coeff m ≠ 0 → m % q < J)
    (hV0 : ∀ e : Fin B, (V e).coeff 0 ≠ 0) (hU_ne : ∃ e : Fin B, U e ≠ 0) :
    ∑ e : Fin B, U e * X ^ ((e : ℕ) * E) * V e ≠ 0 := by
  classical
  have hex_min : ∀ e : Fin B, U e ≠ 0 → ∃ m : ℕ, (U e).coeff m ≠ 0 := fun e he => by
    by_contra! hall
    exact he (by ext m; simpa using hall m)
  have hE_pos : 0 < E := by
    obtain ⟨e₀, he₀⟩ := hU_ne
    obtain ⟨m, hm⟩ := hex_min e₀ he₀
    exact (Nat.zero_le _).trans_lt ((hU_mod e₀ m hm).trans_le hJE)
  let L : Fin B → ℕ := fun e => if h : U e ≠ 0 then Nat.find (hex_min e h) + (e : ℕ) * E else 0
  have hL_quot : ∀ (e : Fin B) (he : U e ≠ 0), (L e % q) / E = (e : ℕ) := fun e he => by
    simpa only [L, dite_eq_left he] using
      min_shift_mod_div_eq hE_pos hJE hBE (hU_mod e _ (Nat.find_spec (hex_min e he)))
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := (Finset.univ.filter fun e : Fin B => U e ≠ 0).exists_min_image L
    (by obtain ⟨e, he⟩ := hU_ne; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩)
  have he₀_ne : U e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
  intro hsum_zero
  have hcoeff := congrArg (fun P : F[X] => P.coeff (L e₀)) hsum_zero
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single_of_mem e₀ (Finset.mem_univ e₀)] at hcoeff
  · rw [show L e₀ = Nat.find (hex_min e₀ he₀_ne) + (e₀ : ℕ) * E from dite_eq_left he₀_ne] at hcoeff
    exact coeff_mul_X_pow_ne_zero_at_min (Nat.find_spec (hex_min e₀ he₀_ne))
      (fun a ha => not_ne_iff.mp (Nat.find_min (hex_min e₀ he₀_ne) ha)) (hV0 e₀) hcoeff
  · intro e _ he_ne
    by_cases heU : U e = 0
    · simp [heU]
    · have hlt : L e₀ < L e := lt_of_le_of_ne
        (he₀_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heU⟩)) fun heq =>
          he_ne <| Fin.ext <| by
            simpa only [hL_quot e₀ he₀_ne, hL_quot e heU] using
              congrArg (fun x => (x % q) / E) heq.symm
      exact coeff_mul_X_pow_eq_zero_of_lt_min
        (fun a ha => not_ne_iff.mp (Nat.find_min (hex_min e heU) ha))
        (by simpa only [L, dite_eq_left heU] using hlt)

private theorem exists_taylor_prod_sub_eq_X_mul {F : Type*} [Field F]
    {U : Finset F} {α : F} (hα : α ∈ U) :
    ∃ g : F[X], taylor α (∏ y ∈ U, (X - C y)) = X * g ∧ g.coeff 0 ≠ 0 := by
  classical
  refine ⟨taylor α (∏ y ∈ U.erase α, (X - C y)), ?_, ?_⟩
  · rw [← Finset.mul_prod_erase U (fun y => X - C y) hα, taylor_mul, taylor_X_sub_C]
  · rw [taylor_coeff_zero]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm

/-- Named index type for the `B * E * d` auxiliary-polynomial coefficients in Stepanov's method. -/
private structure BlockIdx (B E d : ℕ) where
  blk : Fin B
  shift : Fin E
  deg : Fin d
  deriving DecidableEq

private def blockIdxEquiv (B E d : ℕ) : BlockIdx B E d ≃ Fin B × Fin E × Fin d where
  toFun i := (i.blk, i.shift, i.deg)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeBlockIdx (B E d : ℕ) : Fintype (BlockIdx B E d) :=
  Fintype.ofEquiv _ (blockIdxEquiv B E d).symm

private theorem card_blockIdx (B E d : ℕ) :
    Fintype.card (BlockIdx B E d) = B * E * d := by
  rw [Fintype.card_congr (blockIdxEquiv B E d)]
  simp [Nat.mul_assoc]

private noncomputable def fiberBlockPoly {F : Type*} [CommRing F] {B E d : ℕ}
    (v : BlockIdx B E d → F) (e : Fin B) (j : Fin E) : F[X] :=
  ∑ r : Fin d, C (v ⟨e, j, r⟩) * X ^ (r : ℕ)

private theorem exists_fiberBlockPoly_ne_zero {F : Type*} [CommRing F] {B E d : ℕ}
    {v : BlockIdx B E d → F} (hv : ∃ i, v i ≠ 0) :
    ∃ e j, fiberBlockPoly v e j ≠ 0 := by
  obtain ⟨⟨e₀, j₀, r₀⟩, hv₀⟩ := hv
  refine ⟨e₀, j₀, fun h0 => hv₀ ?_⟩
  have hc := congrArg (fun P : F[X] => P.coeff (r₀ : ℕ)) h0
  rw [coeff_zero, fiberBlockPoly, finsetSum_coeff,
    Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)] at hc
  · simpa [coeff_C_mul, coeff_X_pow] using hc
  · intro r _ hr_ne
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (fun heq => hr_ne (Fin.ext heq.symm)), mul_zero]

private theorem blockExpand_taylor_sum_mul_ne_zero {F : Type*} [Field F] [Fintype F]
    {B E d : ℕ} {α : F} (hE_pos : 0 < E) (hEq : E ≤ Fintype.card F)
    (hBE : B * E ≤ Fintype.card F) {v : BlockIdx B E d → F}
    (hv : ∃ i, v i ≠ 0) (V : Fin B → F[X]) (hV0 : ∀ e : Fin B, (V e).coeff 0 ≠ 0) :
    ∑ e : Fin B,
      blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
        X ^ ((e : ℕ) * E) * V e ≠ 0 := by
  let U_blk : Fin B → F[X] := fun e =>
    blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j))
  have hU_mod : ∀ (e : Fin B) (m : ℕ), (U_blk e).coeff m ≠ 0 → m % Fintype.card F < E := by
    intro e m hm
    rw [coeff_blockExpand (by omega) hEq] at hm
    by_contra hnot
    exact hm (dite_eq_right hnot)
  have hU_ne : ∃ e : Fin B, U_blk e ≠ 0 := by
    obtain ⟨e₀, j₀, hA₀⟩ := exists_fiberBlockPoly_ne_zero hv
    exact ⟨e₀, fun h0 => hA₀ ((taylor_eq_zero α _).mp
      ((blockExpand_eq_zero_iff (by omega) hEq _).mp h0 j₀))⟩
  exact sum_mul_X_pow_ne_zero_of_mod_lt le_rfl hBE U_blk V hU_mod hV0 hU_ne

private theorem eval_sum_fiberBlockPoly_mul_eq_kernel {F : Type*} [CommRing F] {B E d : ℕ}
    (v : BlockIdx B E d → F) (W : Fin B → Fin E → F[X]) (w : Fin B → F) (x : F) :
    (∑ e : Fin B, ∑ j : Fin E, (fiberBlockPoly v e j).eval x * (w e * (W e j).eval x)) =
      (∑ i : BlockIdx B E d,
        C (v i) * (C (w i.blk) * X ^ (i.deg : ℕ) * W i.blk i.shift)).eval x := by
  rw [eval_finsetSum, ← (blockIdxEquiv B E d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockIdxEquiv, Equiv.coe_fn_symm_mk, fiberBlockPoly, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem stepanov_dim_lt {B c d E t : ℕ} (hE : 0 < E)
    (hk : (B * d ^ 2 + c * (B * d) ^ 2 * t) / E + 1 ≤ B * d) :
    let M := B * d - ((B * d ^ 2 + c * (B * d) ^ 2 * t) / E + 1)
    M * (d + E + c * M * t) < B * E * d := by
  intro M
  set k := (B * d ^ 2 + c * (B * d) ^ 2 * t) / E + 1
  have hM_le : M ≤ B * d := Nat.sub_le _ _
  have hMD : M * d + c * M ^ 2 * t ≤ B * d ^ 2 + c * (B * d) ^ 2 * t := by
    have h1 : M * d ≤ B * d ^ 2 := (Nat.mul_le_mul_right d hM_le).trans_eq (by ring)
    have h2 : c * M ^ 2 * t ≤ c * (B * d) ^ 2 * t := by gcongr
    omega
  have hkE : B * d ^ 2 + c * (B * d) ^ 2 * t < k * E := by
    rw [mul_comm k E]
    exact Nat.lt_mul_div_succ _ hE
  calc M * (d + E + c * M * t) = M * E + (M * d + c * M ^ 2 * t) := by ring
    _ < M * E + k * E := Nat.add_lt_add_left (hMD.trans_lt hkE) _
    _ = (M + k) * E := (Nat.add_mul M k E).symm
    _ = B * E * d := by rw [Nat.sub_add_cancel hk]; ring

private theorem mul_card_le_stepanov {F : Type*} [Field F] [Fintype F]
    {B E d M D₀ D_R : ℕ} {U S : Finset F} {α : F} (hα : α ∈ U)
    (hE_pos : 0 < E) (hBE : B * E ≤ Fintype.card F) (hMq : M < Fintype.card F)
    (hdim : M * (d + D₀) < B * E * d)
    (F₀ : F[X]) (hF₀ : F₀ ≠ 0) (H : Fin B → F[X]) (hHα : ∀ e, (H e).eval α ≠ 0)
    (hR_deg : ∀ e : Fin B,
      (F₀ * (H e * (∏ y ∈ U, (X - C y)) ^ ((e : ℕ) * E))).natDegree ≤ D_R)
    (w : Fin B → F) (W : Fin M → Fin B → Fin E → F[X])
    (hW_deg : ∀ m e j, (W m e j).natDegree < D₀)
    (hW_eval : ∀ x ∈ S, ∀ m : Fin M, ∃ scale : F, ∀ (e : Fin B) (j : Fin E),
      (hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) *
        (F₀ * (H e * (∏ y ∈ U, (X - C y)) ^ ((e : ℕ) * E))))).eval x =
        scale * (w e * (W m e j).eval x)) :
    M * S.card ≤ (d - 1) * Fintype.card F + (E - 1) + D_R := by
  let R : Fin B → F[X] := fun e => F₀ * (H e * (∏ y ∈ U, (X - C y)) ^ ((e : ℕ) * E))
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_poly ((card_blockIdx B E d).symm ▸ hdim)
    (fun m (i : BlockIdx B E d) => C (w i.blk) * X ^ (i.deg : ℕ) * W m i.blk i.shift)
    fun m i => by have := hW_deg m i.blk i.shift; nat_degree
  let P : F[X] := ∑ e : Fin B, ∑ j : Fin E,
    expand F (Fintype.card F) (fiberBlockPoly v e j) * ((X - C α) ^ (j : ℕ) * R e)
  have hP_ne : P ≠ 0 := fun hP0 => by
    obtain ⟨g, htf, hg0⟩ := exists_taylor_prod_sub_eq_X_mul hα
    let V_blk : Fin B → F[X] := fun e => taylor α (H e) * g ^ ((e : ℕ) * E)
    have ht0 : taylor α F₀ * ∑ e : Fin B,
        blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
          X ^ ((e : ℕ) * E) * V_blk e = 0 := by
      rw [← map_zero (taylor α), ← hP0]
      simp only [P, R, map_sum, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_expand_card,
        V_blk, blockExpand, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
      rw [htf, mul_pow X g ((e : ℕ) * E)]
      ring
    have hV0 (e : Fin B) : (V_blk e).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
        ← coeff_zero_eq_eval_zero, taylor_coeff_zero]
      exact mul_ne_zero (hHα e) (pow_ne_zero _ hg0)
    exact blockExpand_taylor_sum_mul_ne_zero hE_pos
      ((Nat.le_mul_of_pos_left E (Nat.pos_of_ne_zero fun hB => by simp [hB] at hdim)).trans hBE)
      hBE hv_ne V_blk hV0
        ((mul_eq_zero.mp ht0).resolve_left fun h => hF₀ ((taylor_eq_zero α F₀).mp h))
  have hP_vanish : ∀ x ∈ S, ∀ m < M, (hasseDeriv m P).eval x = 0 := fun x hx m hm => by
    obtain ⟨scale, hscale⟩ := hW_eval x hx ⟨m, hm⟩
    have hderiv : hasseDeriv m P = ∑ e : Fin B, ∑ j : Fin E,
        expand F (Fintype.card F) (fiberBlockPoly v e j) *
          hasseDeriv m ((X - C α) ^ (j : ℕ) * R e) := by
      simp only [P, map_sum, hasseDeriv_expand_card_mul (hm.trans hMq)]
    have hterm (e : Fin B) (j : Fin E) :
        (fiberBlockPoly v e j).eval x * (scale * (w e * (W ⟨m, hm⟩ e j).eval x)) =
          scale * ((fiberBlockPoly v e j).eval x * (w e * (W ⟨m, hm⟩ e j).eval x)) := by ring
    rw [hderiv, eval_finsetSum]
    simp_rw [eval_finsetSum, eval_mul, eval_expand_card, R, hscale, hterm, ← Finset.mul_sum]
    rw [eval_sum_fiberBlockPoly_mul_eq_kernel v (W ⟨m, hm⟩) w x,
      hv_ker ⟨m, hm⟩, eval_zero, mul_zero]
  refine (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne hP_vanish).trans ?_
  have h1 (e : Fin B) (j : Fin E) :
      (expand F (Fintype.card F) (fiberBlockPoly v e j)).natDegree ≤ (d - 1) * Fintype.card F := by
    rw [natDegree_expand]
    exact Nat.mul_le_mul_right _ (by unfold fiberBlockPoly; nat_degree)
  dsimp only [P]
  nat_degree

/-! ### Quadratic character Stepanov bound -/

private theorem exists_quadratic_stepanov_nat_params {q t E : ℕ}
    (ht1 : 1 ≤ t) (htq : t ≤ q) (h2E : 2 * E + 1 = q) (hlarge : 16 * t ≤ Nat.sqrt q) :
    ∃ d M : ℕ, 1 ≤ d ∧ 1 ≤ M ∧ M < q ∧ 256 ≤ q ∧ Nat.sqrt q + 1 ≤ 5 * M ∧
      M * (d + E + M * t) < 2 * E * d ∧
      2 * ((d - 1) * q + (E - 1) + (M + E) * t) ≤ M * (q - t) + 2 * t * q + 3 * M * t := by
  have hq_ge : 256 ≤ q := by nlinarith [Nat.sqrt_le q]
  have hE_pos : 0 < E := by omega
  set d : ℕ := Nat.sqrt q / 4
  have h4d_le : 4 * d ≤ Nat.sqrt q := Nat.mul_div_le (Nat.sqrt q) 4
  have h8d2_E : 8 * d ^ 2 ≤ E := by nlinarith [Nat.sqrt_le q]
  set k : ℕ := (2 * d ^ 2 + (2 * d) ^ 2 * t) / E + 1
  have hk_le : k ≤ t + 1 :=
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hE_pos).mpr (by nlinarith))
  have h2dq_lt : 2 * d < q := by nlinarith
  have hdim := stepanov_dim_lt (B := 2) (c := 1) (d := d) (t := t) hE_pos (by
    rw [one_mul]
    omega)
  refine ⟨d, 2 * d - k, by omega, by omega, (Nat.sub_le _ _).trans_lt h2dq_lt, hq_ge, by omega,
    by simpa only [one_mul] using hdim, ?_⟩
  have hMq : (2 * d - k) * (q - t) + (2 * d - k) * t = (2 * d - k) * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel htq]
  have h2dq : (2 * (d - 1) + 1) * q ≤ (2 * d - k + t) * q := Nat.mul_le_mul_right q (by omega)
  have h2Et : 2 * E * t ≤ q * t := Nat.mul_le_mul_right t (by omega)
  have h2E1 : 2 * (E - 1) ≤ q := by omega
  linarith

private theorem quadratic_stepanov_real_bound {q t E d M : ℕ}
    (htq : t ≤ q) (hq_ge : 256 ≤ q) (h5M : Nat.sqrt q + 1 ≤ 5 * M)
    (h2deg_nat : 2 * ((d - 1) * q + (E - 1) + (M + E) * t) ≤
      M * (q - t) + 2 * t * q + 3 * M * t) :
    (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      (M : ℝ) * (((q : ℝ) - (t : ℝ)) / 2 + 8 * (t : ℝ) * Real.sqrt q) := by
  have h2deg : 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      (M : ℝ) * ((q : ℝ) - (t : ℝ)) + 2 * (t : ℝ) * (q : ℝ) + 3 * (M : ℝ) * (t : ℝ) := by
    have h : ((2 * ((d - 1) * q + (E - 1) + (M + E) * t) : ℕ) : ℝ) ≤
        ((M * (q - t) + 2 * t * q + 3 * M * t : ℕ) : ℝ) := Nat.cast_le.mpr h2deg_nat
    push_cast [htq] at h ⊢
    linarith
  have hq_le_5M : (q : ℝ) ≤ 5 * (M : ℝ) * Real.sqrt q := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      card_le_mul_sqrt_of_le_sq (C := 5 * M) (by nlinarith [Nat.lt_succ_sqrt q])
  have hsqrt_ge_16 : (16 : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg q)]
    have : (16 : ℝ) ^ 2 = ((256 : ℕ) : ℝ) := by norm_num
    linarith [show ((256 : ℕ) : ℝ) ≤ (q : ℝ) from Nat.cast_le.mpr hq_ge]
  nlinarith [mul_le_mul_of_nonneg_left hq_le_5M (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ)),
    show (0 : ℝ) ≤ (M : ℝ) * (t : ℝ) by positivity]

private theorem mul_card_quadraticChar_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} (hα : α ∈ U)
    {d M : ℕ} (hMq : M < Fintype.card F)
    (hE_pos : 0 < Fintype.card F / 2) (h2E : 2 * (Fintype.card F / 2) ≤ Fintype.card F)
    (hdim : M * (d + Fintype.card F / 2 + M * U.card) < 2 * (Fintype.card F / 2) * d)
    (c : ℤ) :
    M * (Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card ≤
      (d - 1) * Fintype.card F + (Fintype.card F / 2 - 1) +
        (M + Fintype.card F / 2) * U.card := by
  set E := Fintype.card F / 2
  set f : F[X] := ∏ y ∈ U, (X - C y)
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hf_deg : f.natDegree = U.card := by
    rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]
    simp
  have hpow (e : Fin 2) : HasHasseDecomp 0 f U.card 1 M (M + (e : ℕ) * E) 0
      (f ^ (M + (e : ℕ) * E)) := by
    simpa using (HasHasseDecomp.self le_rfl hf_deg.le (G := 0) (M := M)).pow hf_deg.le _
  choose _ W hW using fun (m : Fin M) (e : Fin 2) (j : Fin E) =>
    (hpow e).shift_mul_lt hE_pos hf_deg.le (by omega) α m j
  have hR_deg : ∀ e : Fin 2,
      (f ^ M * (1 * f ^ ((e : ℕ) * E))).natDegree ≤ (M + E) * U.card := fun e => by
    have he1 : (e : ℕ) ≤ 1 := Nat.le_of_lt_succ e.isLt
    nat_degree
    have : (e : ℕ) * E ≤ E := by nlinarith
    nlinarith
  refine mul_card_le_stepanov hα hE_pos h2E hMq (by simpa only [Nat.add_assoc] using hdim)
    (f ^ M) (pow_ne_zero M hf_monic.ne_zero) (fun _ => 1) (fun _ => by simp) hR_deg
    (fun e => (c : F) ^ (e : ℕ)) W (fun m e j => by simpa only [one_mul] using (hW m e j).2)
    fun x hx m => ?_
  have hfx_E : (f.eval x) ^ E = (c : F) := by
    rw [← quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x)]
    simpa [f, eval_prod] using congrArg (Int.cast (R := F)) (Finset.mem_filter.mp hx).2.2
  refine ⟨(f.eval x) ^ (M - (m : ℕ)), fun e j => ?_⟩
  rw [one_mul, ← pow_add, (hW m e j).1, zero_mul, zero_add, one_mul, eval_mul, eval_pow,
    show M + (e : ℕ) * E - (m : ℕ) = (M - (m : ℕ)) + (e : ℕ) * E by omega, pow_add,
    pow_mul' (f.eval x) (e : ℕ) E, hfx_E]
  ring

private theorem card_quadraticChar_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} (hα : α ∈ U)
    (hlarge : 16 * U.card ≤ Nat.sqrt (Fintype.card F)) (c : ℤ) :
    ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card : ℝ) ≤
      (Fintype.card F - U.card : ℝ) / 2 + 8 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have htq : U.card ≤ Fintype.card F := Finset.card_le_univ U
  obtain ⟨d, M, _, hM1, hMq, hq_ge, h5M, hdim, h2deg_nat⟩ :=
    exists_quadratic_stepanov_nat_params (E := Fintype.card F / 2)
      (Finset.card_pos.mpr ⟨α, hα⟩) htq (by omega) hlarge
  have hreal : (M : ℝ) * ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card : ℝ) ≤
      (((d - 1) * Fintype.card F + (Fintype.card F / 2 - 1) +
        (M + Fintype.card F / 2) * U.card : ℕ) : ℝ) := by
    exact_mod_cast mul_card_quadraticChar_fiber_le hF hα hMq (by omega) (by omega) hdim c
  exact le_of_mul_le_mul_left
    (hreal.trans (quadratic_stepanov_real_bound htq hq_ge h5M h2deg_nat))
    (by exact_mod_cast hM1)

private theorem sum_quadraticChar_prod_sub_eq_card_sub {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (U : Finset F) :
    let S_pos := Finset.univ.filter fun x : F => x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = 1
    let S_neg := Finset.univ.filter fun x : F => x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = -1
    (S_pos.card : ℝ) + (S_neg.card : ℝ) = (Fintype.card F : ℝ) - (U.card : ℝ) ∧
      (∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)) =
        (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
  intro S_pos S_neg
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : S_pos ∪ S_neg = Finset.univ \ U := by
    ext x
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim And.left And.left, fun hxU => ?_⟩
    have hne : ∏ y ∈ U, (x - y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
      sub_ne_zero.mpr fun heq => hxU (heq ▸ hy)
    exact (quadraticChar_dichotomy hne).imp (⟨hxU, ·⟩) (⟨hxU, ·⟩)
  have hcard_sum : S_pos.card + S_neg.card = Fintype.card F - U.card := by
    simpa [Finset.card_sdiff] using (Finset.card_union_of_disjoint hdisj).symm.trans
      (congrArg Finset.card hunion)
  refine ⟨by simpa [Nat.cast_sub (Finset.card_le_univ U)] using
      congrArg (Nat.cast (R := ℝ)) hcard_sum,
    ?_⟩
  rw [← Finset.sum_sdiff (Finset.subset_univ U),
    Finset.sum_eq_zero (s := U) fun x hx => by rw [Finset.prod_eq_zero hx (sub_self x)]; simp,
    add_zero, ← hunion, Finset.sum_union hdisj,
    Finset.sum_congr (s₁ := S_pos) rfl (g := fun _ => (1 : ℝ)) fun x hx => by
      exact_mod_cast (Finset.mem_filter.mp hx).2.2,
    Finset.sum_congr (s₁ := S_neg) rfl (g := fun _ => (-1 : ℝ)) fun x hx => by
      exact_mod_cast (Finset.mem_filter.mp hx).2.2]
  simp [sub_eq_add_neg]

/-- **Stepanov quadratic character sum bound** [LidlNiederreiter1997]: over any finite field `F` of
odd characteristic and any nonempty subset `U : Finset F`, the character sum of
`∏ y ∈ U, (x - y)` satisfies `|∑ x : F, χ(∏ y ∈ U, (x - y))| ≤ 16 * |U| * √|F|`. -/
theorem abs_sum_quadraticChar_prod_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} (hU : U.Nonempty) :
    |(∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ))| ≤
      16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  by_cases h_small : Nat.sqrt (Fintype.card F) < 16 * U.card
  · have hsum_le_q : |(∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ))| ≤
        (Fintype.card F : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => by
        by_cases hz : ∏ y ∈ U, (x - y) = 0
        · simp [hz]
        · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]).trans (by simp)
    exact hsum_le_q.trans <| by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        card_le_mul_sqrt_of_le_sq (C := 16 * U.card)
          (by nlinarith [Nat.lt_succ_sqrt (Fintype.card F)])
  · obtain ⟨α, hα⟩ := hU
    have hlarge : 16 * U.card ≤ Nat.sqrt (Fintype.card F) := Nat.le_of_not_lt h_small
    have hpos_le := card_quadraticChar_fiber_le hF hα hlarge 1
    have hneg_le := card_quadraticChar_fiber_le hF hα hlarge (-1)
    obtain ⟨hcard_real, hsum_eq⟩ := sum_quadraticChar_prod_sub_eq_card_sub U
    rw [hsum_eq, abs_le]
    constructor <;> linarith

private theorem stdAddChar_zmod2_zero : ZMod.stdAddChar (0 : ZMod 2) = 1 :=
  ZMod.stdAddChar.map_zero_eq_one

private theorem stdAddChar_zmod2_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hsum : ∑ c : ZMod 2, ZMod.stdAddChar c = 0 := AddChar.sum_eq_zero_of_ne_one (by
    simpa using (ZMod.isPrimitive_stdAddChar 2) (by decide : (1 : ZMod 2) ≠ 0))
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), stdAddChar_zmod2_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem stdAddChar_paley_eq_outside {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : F → F → ZMod 2) (hK : ∀ x y : F, x ≠ y → (K x y = 1 ↔ IsSquare (y - x)))
    (u : F → ZMod 2) {x : F} (hxU : x ∉ Finset.univ.filter fun y : F => u y ≠ 0) :
    let U := Finset.univ.filter fun y : F => u y ≠ 0
    (ZMod.stdAddChar (∑ y : F, K x y * u y) : ℂ) =
      (-(quadraticChar F (-1) : ℂ)) ^ U.card * (quadraticChar F (∏ y ∈ U, (x - y)) : ℂ) := by
  intro U
  set sgn : ℂ := -(quadraticChar F (-1) : ℂ)
  have hsum_U : (∑ y : F, K x y * u y) = ∑ y ∈ U, K x y :=
    Cslib.ForMathlib.dotProduct_zmodTwo_eq_sum_filter (K x) u
  have hsum_prod : ZMod.stdAddChar (∑ y ∈ U, K x y) = ∏ y ∈ U, ZMod.stdAddChar (K x y) := by
    have h := map_prod (ZMod.stdAddChar (N := 2)).toMonoidHom
      (fun y => Multiplicative.ofAdd (K x y)) U
    rwa [← ofAdd_sum] at h
  rw [hsum_U, hsum_prod, map_prod]
  have hfactor : ∀ y ∈ U, (ZMod.stdAddChar (K x y) : ℂ) = sgn * (quadraticChar F (x - y) : ℂ) := by
    intro y hy
    have hxy : x ≠ y := fun heq => hxU (heq ▸ hy)
    have hchi_neg : (quadraticChar F (y - x) : ℂ) = -sgn * (quadraticChar F (x - y) : ℂ) := by
      rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, Int.cast_mul]
      simp [sgn]
    rcases ZMod.eq_zero_or_one (K x y) with hK0 | hK1
    · have hq : quadraticChar F (y - x) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
        fun hsq => zero_ne_one (hK0 ▸ (hK x y hxy).mpr hsq)
      rw [hK0, stdAddChar_zmod2_zero]
      linear_combination -hchi_neg + (by exact_mod_cast hq : (quadraticChar F (y - x) : ℂ) = -1)
    · have hq : quadraticChar F (y - x) = 1 :=
        (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy.symm)).mpr ((hK x y hxy).mp hK1)
      rw [hK1, stdAddChar_zmod2_one]
      linear_combination -hchi_neg + (by exact_mod_cast hq : (quadraticChar F (y - x) : ℂ) = 1)
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, Int.cast_prod]

/-- **`ZMod 2` additive character Stepanov bound for Paley quadratic-residue kernels**
[LidlNiederreiter1997]: for any finite field `F` of odd characteristic, any kernel
`K : F → F → ZMod 2` agreeing off-diagonal with `1[y - x ∈ (Fˣ)²]`, and any nonzero weight vector
`u : F → ZMod 2`, `‖∑ x : F, (-1) ^ (∑ y : F, K x y * u y)‖ ≤ 17 * wt(u) * (√|F| + 1)`. -/
theorem norm_sum_stdAddChar_of_isSquare_sub {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (K : F → F → ZMod 2)
    (hK : ∀ x y : F, x ≠ y → (K x y = 1 ↔ IsSquare (y - x)))
    (u : F → ZMod 2) (hu : 1 ≤ hammingNorm u) :
    ‖∑ x : F, (ZMod.stdAddChar (∑ y : F, K x y * u y) : ℂ)‖ ≤
      17 * (hammingNorm u : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
  classical
  let U := Finset.univ.filter fun y : F => u y ≠ 0
  have hU_card : U.card = hammingNorm u := rfl
  let g : F → ℂ := fun x => ZMod.stdAddChar (∑ y : F, K x y * u y)
  let sgn : ℂ := -(quadraticChar F (-1) : ℂ)
  have hsgn_norm : ‖sgn‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h | h <;>
      simp [sgn, h]
  have hsplit : (∑ x : F, g x) =
      (∑ x ∈ U, g x) + sgn ^ U.card * ((∑ x : F, quadraticChar F (∏ y ∈ U, (x - y)) : ℤ) : ℂ) := by
    have hU_chi : ∑ x ∈ U, quadraticChar F (∏ y ∈ U, (x - y)) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [Finset.prod_eq_zero hx (sub_self x), quadraticChar_zero]
    rw [← Finset.sum_sdiff (Finset.subset_univ U) (f := g),
      ← Finset.sum_sdiff (Finset.subset_univ U) (f := fun x => quadraticChar F (∏ y ∈ U, (x - y))),
      hU_chi, add_zero, Int.cast_sum, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x hx =>
      stdAddChar_paley_eq_outside K hK u (Finset.mem_sdiff.mp hx).2
  have hnorm_U : ‖∑ x ∈ U, g x‖ ≤ (U.card : ℝ) :=
    (norm_sum_le U g).trans (by simp [g, ZMod.stdAddChar_apply, Circle.norm_coe])
  have hnorm_rest :
      ‖sgn ^ U.card * ((∑ x : F, quadraticChar F (∏ y ∈ U, (x - y)) : ℤ) : ℂ)‖ ≤
        16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
    rw [norm_mul, norm_pow, hsgn_norm, one_pow, one_mul, Complex.norm_intCast]
    simpa [Int.cast_sum] using abs_sum_quadraticChar_prod_sub_le hF (Finset.card_pos.mp hu)
  have hle := (hsplit ▸ norm_add_le _ _).trans (add_le_add hnorm_U hnorm_rest)
  rw [hU_card] at hle
  nlinarith [Nat.cast_nonneg (α := ℝ) (hammingNorm u), Real.sqrt_nonneg (Fintype.card F)]

/-! ### Artin–Schreier Cauchy-trace character Stepanov bound -/

private theorem card_eq_pow_finrank_zmod {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] :
    Fintype.card F = p ^ Module.finrank (ZMod p) F := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
    Nat.card_zmod]

private theorem exists_artinSchreier_stepanov_dim {p q t E : ℕ}
    (hp2 : 2 ≤ p) (ht1 : 1 ≤ t) (hpE : p * E = q)
    (hlarge : 16 * p ^ 3 * t ≤ Nat.sqrt q) :
    ∃ d M : ℕ, 16 ≤ d ∧ d ≤ M ∧ M ≤ p * d ∧ 2 * M ≤ E ∧
      Nat.sqrt q < 2 * p ^ 2 * (d + 1) ∧ p * (d - 1) ≤ M + t ∧
      M * (d + E + 2 * M * t) < p * E * d := by
  have hp2_pos : 0 < 2 * p ^ 2 := by positivity
  set d : ℕ := Nat.sqrt q / (2 * p ^ 2)
  have h2p2d_le : 2 * p ^ 2 * d ≤ Nat.sqrt q := Nat.mul_div_le (Nat.sqrt q) (2 * p ^ 2)
  have h2p2d_gt : Nat.sqrt q < 2 * p ^ 2 * (d + 1) := Nat.lt_mul_div_succ (Nat.sqrt q) hp2_pos
  have hd16 : 16 ≤ d := (Nat.le_div_iff_mul_le hp2_pos).mpr <|
    (calc 16 * (2 * p ^ 2) = 16 * (2 * p ^ 2) * 1 := by ring
      _ ≤ 16 * (p * p ^ 2) * t := by gcongr
      _ = 16 * p ^ 3 * t := by ring).trans hlarge
  have h4p3d2_E : 4 * p ^ 3 * d ^ 2 ≤ E := Nat.le_of_mul_le_mul_left (by
    calc p * (4 * p ^ 3 * d ^ 2) = (2 * p ^ 2 * d) * (2 * p ^ 2 * d) := by ring
      _ ≤ Nat.sqrt q * Nat.sqrt q := by gcongr
      _ ≤ p * E := hpE ▸ Nat.sqrt_le q) (by omega)
  have hE_pos : 0 < E := lt_of_lt_of_le (by positivity) h4p3d2_E
  set k : ℕ := (p * d ^ 2 + 2 * (p * d) ^ 2 * t) / E + 1
  have hk_le : k ≤ t + 1 := Nat.succ_le_of_lt <| (Nat.div_lt_iff_lt_mul hE_pos).mpr <|
    (calc p * d ^ 2 + 2 * (p * d) ^ 2 * t = (p + 2 * p ^ 2 * t) * d ^ 2 := by ring
      _ < (4 * p ^ 3 * (t + 1)) * d ^ 2 := by
        have hlt : p + 2 * p ^ 2 * t < 4 * p ^ 3 * (t + 1) := by
          have : 2 * p ^ 2 < 4 * p ^ 3 := by nlinarith
          nlinarith
        exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (t + 1) * (4 * p ^ 3 * d ^ 2) := by ring).trans_le (Nat.mul_le_mul_left _ h4p3d2_E)
  have ht1_le_d : t + 1 ≤ d := by
    have h8pt : 8 * p * t < d + 1 := lt_of_mul_lt_mul_left (a := 2 * p ^ 2)
      (by nlinarith) (Nat.zero_le _)
    nlinarith
  set M : ℕ := p * d - k
  have hpd_ge : 2 * d ≤ p * d := Nat.mul_le_mul_right d hp2
  have h2M_le_E : 2 * M ≤ E := (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans <|
    ((by ring : 2 * (p * d) = (2 * p) * d) ▸
      Nat.mul_le_mul (by nlinarith : 2 * p ≤ 4 * p ^ 3) (Nat.le_self_pow (by decide) d)).trans <|
      (by ring : 4 * p ^ 3 * d ^ 2 = 4 * p ^ 3 * d ^ 2) ▸ h4p3d2_E
  have hpd1 : p * (d - 1) ≤ M + t := by
    rw [Nat.mul_sub, mul_one]
    omega
  exact ⟨d, M, hd16, by omega, Nat.sub_le _ _, h2M_le_E, h2p2d_gt, hpd1,
    stepanov_dim_lt (B := p) (c := 2) hE_pos (by omega)⟩

private theorem artinSchreier_stepanov_deg_bound {p q t E d M : ℕ}
    (hp2 : 2 ≤ p) (ht1 : 1 ≤ t) (hpE : p * E = q) (hd16 : 16 ≤ d) (hM_ge_d : d ≤ M)
    (h2p2d_gt : Nat.sqrt q < 2 * p ^ 2 * (d + 1)) (hpd1 : p * (d - 1) ≤ M + t) :
    (((d - 1) * q + (E - 1) + (p - 1) * E * t : ℕ) : ℝ) ≤
      (M : ℝ) * ((q : ℝ) / (p : ℝ) + 9 * (p : ℝ) ^ 2 * (t : ℝ) * Real.sqrt q) := by
  have hpdeg_nat : p * ((d - 1) * q + (E - 1) + (p - 1) * E * t) ≤ M * q + 3 * p * t * q := by
    have h1 : p * (d - 1) * q ≤ (M + t) * q := Nat.mul_le_mul_right q hpd1
    have h2 : p * (E - 1) ≤ t * q :=
      (Nat.mul_le_mul_left p (Nat.sub_le E 1)).trans (hpE.symm ▸ Nat.le_mul_of_pos_left q ht1)
    have h3 : p * ((p - 1) * E * t) ≤ p * (t * q) := Nat.mul_le_mul_left p <|
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_right E (Nat.sub_le p 1))).trans_eq
        (by rw [hpE, Nat.mul_comm])
    have h4 : (p + 2) * (t * q) ≤ 3 * p * (t * q) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hpdeg_real : (p : ℝ) * (((d - 1) * q + (E - 1) + (p - 1) * E * t : ℕ) : ℝ) ≤
      (M : ℝ) * (q : ℝ) + 3 * (p : ℝ) * (t : ℝ) * (q : ℝ) := by exact_mod_cast hpdeg_nat
  have h3p2M : Nat.sqrt q + 1 ≤ 3 * p ^ 2 * M := by nlinarith
  have hq_le : (q : ℝ) ≤ 3 * (p : ℝ) ^ 2 * (M : ℝ) * Real.sqrt q := by
    have h := card_le_mul_sqrt_of_le_sq (q := q) (C := 3 * p ^ 2 * M)
      (by nlinarith [Nat.lt_succ_sqrt q])
    push_cast at h
    exact h
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast (by omega : 0 < p) : (0 : ℝ) < p)
  have hdiv : (p : ℝ) * ((M : ℝ) * ((q : ℝ) / (p : ℝ))) = (M : ℝ) * (q : ℝ) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ 3 * p * t)]

private theorem hasseDeriv_artinSchreier_term_dvd {F : Type*} [Field F] {p n t M b i s : ℕ}
    [Fact p.Prime] [CharP F p] (h2M : 2 * M ≤ p ^ (n - 1))
    {A_c Q : F[X]} (hA_deg : A_c.natDegree ≤ t) (hQ_deg : Q.natDegree ≤ t)
    (hb1 : 1 ≤ b) (hbM : b < M) (hexp_split : p ^ (n - 1) = p ^ i * p ^ (n - 1 - i))
    (hs_eq : b = p ^ i * s) :
    ∃ Z : F[X],
      hasseDeriv b ((A_c * Q ^ (p ^ (n - 1 - i) - 1)) ^ (p ^ i)) =
        Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hs_eq; omega
  have h2s_lt : 2 * s < p ^ (n - 1 - i) := lt_of_mul_lt_mul_left (a := p ^ i)
    (by nlinarith) (Nat.zero_le _)
  have hQ_pow : HasHasseDecomp 0 Q t 1 (s + 1) (p ^ (n - 1 - i) - 1) 0
      (Q ^ (p ^ (n - 1 - i) - 1)) := by
    simpa using (HasHasseDecomp.self le_rfl hQ_deg (G := 0) (M := s + 1)).pow hQ_deg _
  obtain ⟨_, W, hW_eq, hW_deg⟩ :=
    ((HasHasseDecomp.of_natDegree_le hA_deg).mul hQ_deg hQ_pow) s (Nat.lt_succ_self s)
  simp only [Nat.zero_add, Nat.add_zero, zero_mul, one_mul] at hW_eq hW_deg
  have hW_le : W.natDegree ≤ (s + 1) * t := by
    nlinarith [Nat.sub_add_cancel (by omega : s ≤ p ^ (n - 1 - i) - 1)]
  have hpi_le_b : p ^ i ≤ b := hs_eq ▸ Nat.le_mul_of_pos_right _ hs1
  refine ⟨Q ^ (b - p ^ i) * W ^ (p ^ i), ?_, ?_⟩
  · have hexp_Q : (p ^ (n - 1 - i) - 1 - s) * p ^ i = (p ^ (n - 1) - 2 * b) + (b - p ^ i) := by
      rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one,
        ← hexp_split, ← hs_eq]
      omega
    rw [hasseDeriv_pow_char_pow, ite_eq_left ⟨s, hs_eq⟩, hs_eq,
      Nat.mul_div_cancel_left s (pow_pos (Fact.out : p.Prime).pos i), ← hs_eq, hW_eq,
      zero_add, mul_pow, ← pow_mul, hexp_Q, pow_add]
    ring
  · nat_degree
    nlinarith [Nat.mul_le_mul_left (b - p ^ i) hQ_deg, Nat.mul_le_mul_left (p ^ i) hW_le,
      show (b - p ^ i) + p ^ i * (s + 1) = 2 * b by nlinarith [Nat.sub_add_cancel hpi_le_b]]

private theorem hasseDeriv_artinSchreier_term {F : Type*} [Field F] {p n t M b i : ℕ}
    [Fact p.Prime] [CharP F p] (h2M : 2 * M ≤ p ^ (n - 1))
    {A_c Q : F[X]} (hA_deg : A_c.natDegree ≤ t) (hQ_deg : Q.natDegree ≤ t)
    (hb1 : 1 ≤ b) (hbM : b < M) (hi : i < n) :
    ∃ Z : F[X],
      hasseDeriv b (A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)) =
        Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t := by
  have hexp_split : p ^ (n - 1) = p ^ i * p ^ (n - 1 - i) := by
    rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
  have hfactor : A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i) =
      (A_c * Q ^ (p ^ (n - 1 - i) - 1)) ^ (p ^ i) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    rw [Nat.mul_comm, Nat.mul_sub_left_distrib, mul_one, ← hexp_split]
  rw [hfactor]
  by_cases hdiv : p ^ i ∣ b
  · obtain ⟨s, hs_eq⟩ := hdiv
    exact hasseDeriv_artinSchreier_term_dvd h2M hA_deg hQ_deg hb1 hbM hexp_split hs_eq
  · exact ⟨0, by rw [hasseDeriv_pow_char_pow, ite_eq_right hdiv, mul_zero], by simp⟩

private theorem hasseDeriv_artinSchreier_gen {F : Type*} [Field F] {p n t M : ℕ}
    [Fact p.Prime] [CharP F p] (h2M : 2 * M ≤ p ^ (n - 1))
    {A_c Q : F[X]} (hA_deg : A_c.natDegree ≤ t) (hQ_deg : Q.natDegree ≤ t) :
    ∀ b, 1 ≤ b → b < M →
      ∃ Z : F[X],
        hasseDeriv b (∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)) =
          Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t := by
  intro b hb1 hbM
  rw [map_sum]
  obtain ⟨_, Z, hZ, hdeg⟩ := exists_sum_mod_poly (G := 0) (P := Q ^ (p ^ (n - 1) - 2 * b))
    (D := 2 * b * t) fun i hi => by
      obtain ⟨Z, hZ, hdeg⟩ := hasseDeriv_artinSchreier_term h2M hA_deg hQ_deg hb1 hbM
        (Finset.mem_range.mp hi)
      exact ⟨0, Z, by simpa using hZ, hdeg⟩
  exact ⟨Z, by simpa using hZ, hdeg⟩

private theorem artinSchreier_gen_eval_alpha {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} {α : F} (hα : α ∈ U) (huα : u α ≠ 0)
    (γ_c : F) {n : ℕ} (hn2 : 2 ≤ n) :
    let Q : F[X] := ∏ y ∈ U, (X - C y)
    let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
    let A_c : F[X] := P₀ - C γ_c * Q
    let G : F[X] := ∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)
    G.eval α ≠ 0 := by
  intro Q P₀ A_c G
  have hQα : Q.eval α = 0 := by simp [Q, eval_prod, Finset.prod_eq_zero hα (sub_self α)]
  have hP₀α : P₀.eval α = algebraMap (ZMod p) F (u α) * ∏ y' ∈ U.erase α, (α - y') := by
    rw [eval_finsetSum, Finset.sum_eq_single_of_mem α hα]
    · simp [eval_prod]
    · intro y _ hy_ne
      simp [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy_ne.symm, hα⟩) (sub_self α)]
  have hA_ne : A_c.eval α ≠ 0 := by
    simp only [A_c, eval_sub, eval_mul, eval_C, hQα, mul_zero, sub_zero, hP₀α]
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap (ZMod p) F) (RingHom.injective _)).mpr huα)
      (Finset.prod_ne_zero_iff.mpr fun y' hy' => sub_ne_zero.mpr (Finset.ne_of_mem_erase hy').symm)
  rw [eval_finsetSum, Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self, pow_zero, mul_one, eval_pow]
    exact pow_ne_zero _ hA_ne
  · intro i hi hi_ne
    have hlt : p ^ i < p ^ (n - 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
      (lt_of_le_of_ne (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)) hi_ne)
    rw [eval_mul, eval_pow, eval_pow, hQα, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]

private theorem artinSchreier_gen_eval_eq_zero {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} (hU_def : U = Finset.univ.filter fun y => u y ≠ 0)
    {c : ZMod p} {γ_c : F} (htr_γ : Algebra.trace (ZMod p) F γ_c = c)
    {x : F} (hxU : x ∉ U) (hxc : ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c) :
    let n := Module.finrank (ZMod p) F
    let Q : F[X] := ∏ y ∈ U, (X - C y)
    let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
    let A_c : F[X] := P₀ - C γ_c * Q
    (∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)).eval x = 0 := by
  intro n Q P₀ A_c
  set E := p ^ (n - 1)
  have hxy : ∀ y ∈ U, x - y ≠ 0 := fun y hy => sub_ne_zero.mpr fun h => hxU (h ▸ hy)
  have hQx_ne : Q.eval x ≠ 0 := by
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr hxy
  have hP₀_div : P₀.eval x * (Q.eval x)⁻¹ =
      ∑ y ∈ U, algebraMap (ZMod p) F (u y) * (x - y)⁻¹ := by
    rw [eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hQ_er : Q.eval x = (x - y) * (∏ y' ∈ U.erase y, (X - C y')).eval x := by
      dsimp only [Q]
      rw [← Finset.mul_prod_erase U (fun z => X - C z) hy, eval_mul, eval_sub, eval_X, eval_C]
    rw [eval_mul, eval_C, hQ_er]
    field_simp [hxy y hy, right_ne_zero_of_mul (hQ_er ▸ hQx_ne)]
  have htr_zero : Algebra.trace (ZMod p) F (A_c.eval x * (Q.eval x)⁻¹) = 0 := by
    have hsum_U : (∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y) =
        Algebra.trace (ZMod p) F (∑ y ∈ U, algebraMap (ZMod p) F (u y) * (x - y)⁻¹) := by
      rw [map_sum, ← Finset.sum_subset (Finset.subset_univ U) fun y _ hyU => by
        simp [show u y = 0 by simpa [hU_def] using hyU]]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
    simp only [A_c, eval_sub, eval_mul, eval_C, sub_mul, mul_inv_cancel_right₀ hQx_ne, hP₀_div,
      map_sub, ← hsum_U, hxc, htr_γ, sub_self]
  have hpow_sum := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F (A_c.eval x * (Q.eval x)⁻¹)
  rw [htr_zero, map_zero, Nat.card_zmod] at hpow_sum
  rw [eval_finsetSum, ← mul_zero ((Q.eval x) ^ E), hpow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpi_le : p ^ i ≤ E :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  rw [eval_mul, eval_pow, eval_pow, mul_pow, inv_pow,
    show (Q.eval x) ^ E = (Q.eval x) ^ (E - p ^ i) * (Q.eval x) ^ (p ^ i) by
      rw [← pow_add, Nat.sub_add_cancel hpi_le]]
  field_simp [pow_ne_zero (p ^ i) hQx_ne]

private theorem artinSchreier_gen_natDegree_le {p n : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [DecidableEq F] [Algebra (ZMod p) F] (u : F → ZMod p) (U : Finset F) (γ_c : F) :
    let Q : F[X] := ∏ y ∈ U, (X - C y)
    let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
    let A_c : F[X] := P₀ - C γ_c * Q
    let G : F[X] := ∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)
    Q.natDegree = U.card ∧ A_c.natDegree ≤ U.card ∧ G.natDegree ≤ p ^ (n - 1) * U.card := by
  intro Q P₀ A_c G
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hQ_deg : Q.natDegree = U.card := by
    rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]
    simp
  have hA_deg : A_c.natDegree ≤ U.card := by
    nat_degree
    exact Finset.card_erase_le
  refine ⟨hQ_deg, hA_deg, natDegree_sum_le_of_forall_le _ _ fun i hi => ?_⟩
  have hpi_le : p ^ i ≤ p ^ (n - 1) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  nat_degree
  nlinarith [Nat.mul_le_mul_left (p ^ i) hA_deg, Nat.sub_add_cancel hpi_le]

private theorem mul_card_artinSchreier_fiber_le {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} (hU_def : U = Finset.univ.filter fun y => u y ≠ 0)
    {α : F} (hα : α ∈ U) (hn2 : 2 ≤ Module.finrank (ZMod p) F)
    {d M : ℕ} (hM1 : 1 ≤ M)
    (h2M : 2 * M ≤ p ^ (Module.finrank (ZMod p) F - 1))
    (hdim : M * (d + p ^ (Module.finrank (ZMod p) F - 1) + 2 * M * U.card) <
      p * p ^ (Module.finrank (ZMod p) F - 1) * d)
    (c : ZMod p) :
    M * (Finset.univ.filter fun x : F =>
        x ∉ U ∧ ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c).card ≤
      (d - 1) * Fintype.card F + (p ^ (Module.finrank (ZMod p) F - 1) - 1) +
        (p - 1) * p ^ (Module.finrank (ZMod p) F - 1) * U.card := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  set n := Module.finrank (ZMod p) F
  set E := p ^ (n - 1)
  have hpE : p * E = Fintype.card F := by
    rw [card_eq_pow_finrank_zmod (p := p), show E = p ^ (n - 1) from rfl, ← pow_succ',
      Nat.sub_add_cancel (by omega)]
  have hE_pos : 0 < E := pow_pos hp_prime.pos _
  have hMq : M < Fintype.card F :=
    (by omega : M < 2 * M).trans_le
      (h2M.trans ((Nat.le_mul_of_pos_left E hp_prime.pos).trans_eq hpE))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : F, Algebra.trace (ZMod p) F x₀ ≠ 0 :=
    DFunLike.ne_iff.mp (Algebra.trace_ne_zero (ZMod p) F)
  let γ_c : F := (c * (Algebra.trace (ZMod p) F x₀)⁻¹) • x₀
  have htr_γ : Algebra.trace (ZMod p) F γ_c = c := by
    simp only [γ_c, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
  let Q : F[X] := ∏ y ∈ U, (X - C y)
  let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
  let G : F[X] := ∑ i ∈ Finset.range n, (P₀ - C γ_c * Q) ^ (p ^ i) * Q ^ (E - p ^ i)
  obtain ⟨hQ_deg, hA_deg, hG_deg⟩ := artinSchreier_gen_natDegree_le (n := n) u U γ_c
  have hGQ (e : Fin p) : HasHasseDecomp G Q U.card 2 M ((p - 1) * E) 0
      (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)) := by
    have hG := HasHasseDecomp.of_gen h2M
      (hasseDeriv_artinSchreier_gen (n := n) h2M hA_deg hQ_deg.le)
    have hQ : HasHasseDecomp G Q U.card 2 M 1 0 Q := HasHasseDecomp.self (by decide) hQ_deg.le
    have hsum : (p - 1 - (e : ℕ)) * E + (e : ℕ) * E = (p - 1) * E := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt e.isLt)]
    simpa only [hsum, mul_one, mul_zero, Nat.add_zero] using
      (hG.pow hQ_deg.le (p - 1 - (e : ℕ))).mul hQ_deg.le (hQ.pow hQ_deg.le ((e : ℕ) * E))
  choose R_g W hRW using fun (m : Fin M) (e : Fin p) (j : Fin E) =>
    (hGQ e).shift_mul_lt hE_pos hQ_deg.le (h2M.trans (Nat.le_mul_of_pos_left E (by omega))) α m j
  have huα : u α ≠ 0 := by
    simpa only [hU_def, Finset.mem_filter, Finset.mem_univ, true_and] using hα
  have hR_deg (e : Fin p) : (1 * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E))).natDegree ≤
      (p - 1) * E * U.card := by
    nat_degree
    dsimp only [E]
    nlinarith [Nat.sub_add_cancel (Nat.le_sub_one_of_lt e.isLt)]
  refine mul_card_le_stepanov hα hE_pos hpE.le hMq (by simpa only [Nat.add_assoc] using hdim)
    1 one_ne_zero (fun e => G ^ (p - 1 - (e : ℕ)))
    (fun e => by rw [eval_pow]; exact pow_ne_zero _ (artinSchreier_gen_eval_alpha u hα huα γ_c hn2))
    hR_deg (fun _ => 1) W (fun m e j => (hRW m e j).2) fun x hx m => ?_
  obtain ⟨_, hxU, hxc⟩ := Finset.mem_filter.mp hx
  refine ⟨(Q.eval x) ^ ((p - 1) * E - 2 * (m : ℕ)), fun e j => ?_⟩
  rw [one_mul, (hRW m e j).1, eval_add, eval_mul,
    artinSchreier_gen_eval_eq_zero u hU_def htr_γ hxU hxc, zero_mul, zero_add, eval_mul, eval_pow,
    one_mul]

private theorem norm_sum_stdAddChar_outside_le_of_fiber_bound {p : ℕ} [Fact p.Prime] {F : Type*}
    [Fintype F] [DecidableEq F] (U : Finset F) (f : F → ZMod p) {B_upper : ℝ}
    (hfiber : ∀ c : ZMod p,
      ((Finset.univ.filter fun x : F => x ∉ U ∧ f x = c).card : ℝ) ≤ B_upper) :
    ‖∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
      (p : ℝ) * B_upper - ((Fintype.card F : ℝ) - (U.card : ℝ)) := by
  let S_fiber : ZMod p → Finset F := fun c => (Finset.univ \ U).filter fun x : F => f x = c
  have hfib_le (c : ZMod p) : ((S_fiber c).card : ℝ) ≤ B_upper := by
    convert hfiber c using 3
    ext x
    simp [S_fiber]
  have hsum_out : (∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)) =
      ∑ c : ZMod p, ((S_fiber c).card : ℂ) * ZMod.stdAddChar c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun x hx => congrArg ZMod.stdAddChar (Finset.mem_filter.mp hx).2]
    simp [S_fiber]
  have hcard_fibers : (∑ c : ZMod p, ((S_fiber c).card : ℝ)) =
      (Fintype.card F : ℝ) - (U.card : ℝ) := by
    have hnat : (∑ c : ZMod p, (S_fiber c).card) = Fintype.card F - U.card := by
      simpa [Finset.card_sdiff] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ \ U)
        (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
    simpa [Nat.cast_sub (Finset.card_le_univ U)] using congrArg (Nat.cast (R := ℝ)) hnat
  have hchar_zero : ∑ c : ZMod p, ZMod.stdAddChar c = 0 :=
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    AddChar.sum_eq_zero_of_ne_one (by
      simpa using (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hshift : (∑ c : ZMod p, ((S_fiber c).card : ℂ) * ZMod.stdAddChar c) =
      -∑ c : ZMod p, ((B_upper - ((S_fiber c).card : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar c := by
    rw [← sub_zero (∑ c : ZMod p, _), ← mul_zero (B_upper : ℂ), ← hchar_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by push_cast; ring
  rw [hsum_out, hshift, norm_neg]
  refine (norm_sum_le _ _).trans_eq ?_
  have hnorm_term (c : ZMod p) :
      ‖((B_upper - ((S_fiber c).card : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar c‖ =
        B_upper - ((S_fiber c).card : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hfib_le c)),
      ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  rw [Finset.sum_congr rfl fun c _ => hnorm_term c, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, hcard_fibers]

private theorem norm_sum_artinSchreier_small {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (f : F → ZMod p) {t : ℕ} (ht1 : 1 ≤ t)
    (h_small : Module.finrank (ZMod p) F < 2 ∨ Nat.sqrt (Fintype.card F) < 16 * p ^ 3 * t) :
    ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
      16 * (p : ℝ) ^ 3 * (t : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
  have hq_le : Fintype.card F ≤ (16 * p ^ 3 * t) ^ 2 := by
    rcases h_small with hn1 | hlt_sq
    · have : Module.finrank (ZMod p) F = 1 := by
        have := Module.finrank_pos (R := ZMod p) (M := F)
        omega
      rw [card_eq_pow_finrank_zmod (p := p), this, pow_one]
      have hp3 : p ≤ 16 * p ^ 3 * t := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) p]
      exact hp3.trans (Nat.le_self_pow (by decide) _)
    · nlinarith [Nat.lt_succ_sqrt (Fintype.card F)]
  have hnorm_all : ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖ ≤ (Fintype.card F : ℝ) :=
    (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply, Circle.norm_coe])
  have hq_real : (Fintype.card F : ℝ) ≤
      16 * (p : ℝ) ^ 3 * (t : ℝ) * Real.sqrt (Fintype.card F) := by
    have h := card_le_mul_sqrt_of_le_sq hq_le
    push_cast at h
    exact h
  nlinarith [hnorm_all.trans hq_real, show (0 : ℝ) ≤ 16 * (p : ℝ) ^ 3 * (t : ℝ) by positivity]

private theorem card_artinSchreier_fiber_le {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} (hU_def : U = Finset.univ.filter fun y => u y ≠ 0)
    {α : F} (hα : α ∈ U) (hn2 : 2 ≤ Module.finrank (ZMod p) F)
    (hlarge : 16 * p ^ 3 * U.card ≤ Nat.sqrt (Fintype.card F)) (c : ZMod p) :
    ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c).card : ℝ) ≤
      (Fintype.card F : ℝ) / (p : ℝ) +
        9 * (p : ℝ) ^ 2 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ht1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨α, hα⟩
  have hpE : p * p ^ (Module.finrank (ZMod p) F - 1) = Fintype.card F := by
    rw [card_eq_pow_finrank_zmod (p := p), ← pow_succ',
      show Module.finrank (ZMod p) F - 1 + 1 = Module.finrank (ZMod p) F by omega]
  obtain ⟨d, M, hd16, hMd, _, h2M, h2p2d_gt, hpd1, hdim⟩ :=
    exists_artinSchreier_stepanov_dim hp2 ht1 hpE hlarge
  have hreal : (M : ℝ) * ((Finset.univ.filter fun x : F =>
      x ∉ U ∧ ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c).card : ℝ) ≤
      (((d - 1) * Fintype.card F + (p ^ (Module.finrank (ZMod p) F - 1) - 1) +
        (p - 1) * p ^ (Module.finrank (ZMod p) F - 1) * U.card : ℕ) : ℝ) := by
    exact_mod_cast mul_card_artinSchreier_fiber_le u hU_def hα hn2 (by omega) h2M hdim c
  exact le_of_mul_le_mul_left
    (hreal.trans (artinSchreier_stepanov_deg_bound hp2 ht1 hpE hd16 hMd h2p2d_gt hpd1))
    (by exact_mod_cast (by omega : 0 < M))

/-- **Artin–Schreier Stepanov additive character sum bound** [LidlNiederreiter1997]: for every
prime `p`, every finite extension field `F` over `ZMod p`, and every nonzero weight vector
`u : F → ZMod p`,
`‖∑ x : F, ω ^ (∑ y : F, Tr((x - y)⁻¹) * u y)‖ ≤ 16 * p ^ 3 * wt(u) * (√|F| + 1)`. -/
theorem norm_sum_stdAddChar_trace_inv_sub_le {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (u : F → ZMod p) (hu : 1 ≤ hammingNorm u) :
    ‖∑ x : F, (ZMod.stdAddChar
        (∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y) : ℂ)‖ ≤
      16 * (p : ℝ) ^ 3 * (hammingNorm u : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
  classical
  have hp_prime : p.Prime := Fact.out
  let U := Finset.univ.filter fun y : F => u y ≠ 0
  have hU_card : U.card = hammingNorm u := rfl
  let f : F → ZMod p := fun x => ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y
  by_cases h_small : Module.finrank (ZMod p) F < 2 ∨
      Nat.sqrt (Fintype.card F) < 16 * p ^ 3 * U.card
  · exact hU_card ▸ norm_sum_artinSchreier_small f (hU_card.symm ▸ hu) h_small
  · push Not at h_small
    obtain ⟨hn2, hlarge⟩ := h_small
    obtain ⟨α, hα⟩ : U.Nonempty := Finset.card_pos.mp (hU_card.symm ▸ hu)
    have hnorm_out : ‖∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
        9 * (p : ℝ) ^ 3 * (U.card : ℝ) * Real.sqrt (Fintype.card F) + (U.card : ℝ) := by
      refine (norm_sum_stdAddChar_outside_le_of_fiber_bound U f
        (card_artinSchreier_fiber_le u rfl hα hn2 hlarge)).trans_eq ?_
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      field_simp
      ring
    have hle : ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
        (U.card : ℝ) +
          (9 * (p : ℝ) ^ 3 * (U.card : ℝ) * Real.sqrt (Fintype.card F) + (U.card : ℝ)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_sum_le U _).trans (by simp [ZMod.stdAddChar_apply, Circle.norm_coe])) hnorm_out)
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    rw [hU_card] at hle
    nlinarith [(by norm_num : (8 : ℝ) = 2 ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hp2_r 3,
      show (0 : ℝ) ≤ (p : ℝ) ^ 3 * (hammingNorm u : ℝ) * Real.sqrt (Fintype.card F) by positivity,
      Nat.cast_nonneg (α := ℝ) (hammingNorm u)]

end Cslib.ForMathlib.FiniteField

end
