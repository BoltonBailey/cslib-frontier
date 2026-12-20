/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Fan
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Analysis.InnerProductSpace.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Cube geometry, network endpoints, and unit-exponent convexity in the flat case

Geometric placements in `ℝ ^ k` for the flat-case lower bounds: cube points `u / 2`
(`Flat.cubePoint`), wire endpoints and balanced-set hubs (`Flat.endPoint`,
`Flat.exists_norm_eq_sum_dist_endPoint_le`), and Proposition E.9 (`Flat.exists_spectralPoint_cube`),
which yields a spectral point on facet centres of `[-1/2, 1/2] ^ k` whose scaled wire exponents
match distances and whose scaled unit exponent is at most `√k + δ`.

## Main definitions

* `Flat.boolSign`, `Flat.cubePoint`: sign-vector points `u / 2` of the cube `[-1/2, 1/2] ^ k`.
* `Flat.endPoint`: endpoint placement in `ℝ ^ k` for Proposition E.5.

## Main results

* `Flat.dist_cubePoint_neg`: opposite vertices of the cube are at distance `√k`.
* `Flat.dist_endPoint`, `Flat.exists_norm_eq_sum_dist_endPoint_le`: unit-length wires and balanced
  hub directions.
* `Flat.exists_spectralPoint_cube`: Proposition E.9.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition E.5 (pp. 33–34), Proposition E.9 (p. 36); modules `Nc.CaseI.Cube`, `Nc.CaseI.Lower`,
  `Paper.Flat`, and `Paper.Convex`
-/

/-! ## Cube points `u / 2` -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

variable {k : ℕ}

/-- The sign `1` of `true` and `-1` of `false`. -/
@[expose] def boolSign (b : Bool) : SignType := if b then 1 else -1

/-- The point `u / 2` of `ℝ ^ k` for a sign vector `u`. -/
noncomputable def cubePoint (u : Fin k → SignType) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun x => ((u x : SignType) : ℝ) / 2

/-- The coordinates of `u / 2`. -/
@[simp] theorem cubePoint_apply (u : Fin k → SignType) (x : Fin k) :
    cubePoint u x = ((u x : SignType) : ℝ) / 2 := by
  rfl

/-- Opposite vertices of the cube are at distance `√k`. -/
theorem dist_cubePoint_neg (π : Fin k → Bool) :
    dist (cubePoint fun x => boolSign (π x)) (cubePoint fun x => -boolSign (π x)) = √k := by
  rw [EuclideanSpace.dist_eq]
  simpa using congrArg Real.sqrt (Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ =>
    show dist (cubePoint (fun x => boolSign (π x)) x)
      (cubePoint (fun x => -boolSign (π x)) x) ^ 2 = 1 by
    cases hπ : π x <;> norm_num [hπ, boolSign, Real.dist_eq])

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Wire endpoints and balanced hubs -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset

variable {k : ℕ}

/-- The unit vector `(e_a - e_b) / √2`. -/
private noncomputable def unitDiff (a b : Fin k) : EuclideanSpace ℝ (Fin k) :=
  (√2)⁻¹ • (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)

private theorem norm_unitDiff {a b : Fin k} (h : a ≠ b) : ‖unitDiff a b‖ = 1 := by
  rw [unitDiff, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single,
    EuclideanSpace.inner_single_left,
    show (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin k)) a = 0 by simp [h]]
  norm_num

private theorem inner_unitDiff (a b : Fin k) (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (unitDiff a b) v = (√2)⁻¹ * (v a - v b) := by
  simp [unitDiff, real_inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left]

/-- The place of the end at `a` of the wire between the nodes `a` and `b`:
`(e_a - e_b) / (2 √2)`. -/
@[expose] noncomputable def endPoint (a b : Fin k) : EuclideanSpace ℝ (Fin k) :=
  (1 / 2 : ℝ) • (√2)⁻¹ • (EuclideanSpace.single a 1 - EuclideanSpace.single b 1)

/-- The two ends of a wire are at distance one. -/
theorem dist_endPoint {a b : Fin k} (h : a ≠ b) : dist (endPoint a b) (endPoint b a) = 1 := by
  have he : endPoint a b - endPoint b a = unitDiff a b := by
    simp only [endPoint, unitDiff]
    module
  rw [dist_eq_norm, he, norm_unitDiff h]

/-- The direction of the hubs for the set `A`: `k - |A|` at the nodes of `A` and `-|A|` at the
others. -/
private noncomputable def hubDir (A : Finset (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => if a ∈ A then (k : ℝ) - A.card else -(A.card : ℝ)

private theorem norm_hubDir_sq (A : Finset (Fin k)) :
    ‖hubDir A‖ ^ 2 = A.card * ((k : ℝ) - A.card) * k := by
  rw [EuclideanSpace.norm_sq_eq, sum_congr rfl fun a _ => show ‖hubDir A a‖ ^ 2 =
      if a ∈ A then ((k : ℝ) - A.card) ^ 2 else (A.card : ℝ) ^ 2 by
    simp only [hubDir, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring]
  simp only [Fintype.sum_ite_mem_const, Fintype.card_fin]
  ring

/-- The gain of the two hubs: the signed sum of the differences of `hubDir A`. -/
private theorem sum_sign_mul_hubDir_sub (A : Finset (Fin k)) :
    ∑ a, ∑ b, (if a ∈ A then (1 : ℝ) else -1) * (hubDir A a - hubDir A b) =
      2 * (A.card * ((k : ℝ) - A.card) * k) := by
  have h0 : ∑ b, hubDir A b = 0 := by
    simp only [hubDir, WithLp.ofLp_toLp, Fintype.sum_ite_mem_const, Fintype.card_fin]
    ring
  simp only [← mul_sum, sum_sub_distrib, h0, sub_zero, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_congr rfl fun a _ => show (if a ∈ A then (1 : ℝ) else -1) * (k * hubDir A a) =
      if a ∈ A then k * ((k : ℝ) - A.card) else k * A.card by
    simp only [hubDir, WithLp.ofLp_toLp]
    split_ifs <;> ring]
  simp only [Fintype.sum_ite_mem_const, Fintype.card_fin]
  ring

/-- **Two hubs for a balanced set** ([AnthropicVPVNP2026], proof of Proposition E.5). For a set
`A` of nodes with `k / 3 ≤ |A| ≤ 2 k / 3` there is a point `x` of norm `1 / (6 √k)` such that the
distances from the ends at the nodes of `A` to `x` and from the other ends to `-x` add up to at
most `k (k - 1) / 2 - k / 12`. -/
theorem exists_norm_eq_sum_dist_endPoint_le (hk : 1 ≤ k) (A : Finset (Fin k))
    (h1 : k ≤ 3 * A.card) (h2 : 3 * A.card ≤ 2 * k) :
    ∃ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 / (6 * √k) ∧
      ∑ a, ∑ b, (if a = b then 0 else dist (endPoint a b) (if a ∈ A then x else -x)) ≤
        (k : ℝ) * (k - 1) / 2 - k / 12 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set Q : ℝ := A.card * ((k : ℝ) - A.card) * k
  have hQk : 2 / 9 * (k : ℝ) ^ 3 ≤ Q := by
    nlinarith [mul_nonneg hk0.le (mul_nonneg
      (sub_nonneg.2 (by exact_mod_cast h1 : (k : ℝ) ≤ 3 * A.card))
      (sub_nonneg.2 (by exact_mod_cast h2 : 3 * (A.card : ℝ) ≤ 2 * k)))]
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQk
  set η : ℝ := 1 / (6 * √k)
  have hηsq : η ^ 2 = 1 / (36 * k) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]
    norm_num
  have hnorm : ‖(η / √Q) • hubDir A‖ = η := by
    rw [norm_smul, ← Real.sqrt_sq (norm_nonneg (hubDir A)), norm_hubDir_sq,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (Real.sqrt_pos.2 hQ0).ne']
  refine ⟨(η / √Q) • hubDir A, hnorm, ?_⟩
  have hterm (a b : Fin k) : (if a = b then 0 else dist (endPoint a b)
      (if a ∈ A then (η / √Q) • hubDir A else -((η / √Q) • hubDir A))) ≤
      (1 / 2 + η ^ 2 - if a = b then 1 / 2 + η ^ 2 else 0) - η / √Q * (√2)⁻¹ *
        ((if a ∈ A then (1 : ℝ) else -1) * (hubDir A a - hubDir A b)) := by
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab, ite_eq_right hab, sub_zero]
      refine (dist_half_smul_le (norm_unitDiff hab) _).trans_eq ?_
      split_ifs <;>
        simp only [inner_neg_right, real_inner_smul_right, inner_unitDiff, norm_neg, hnorm] <;> ring
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b).trans ?_
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  rw [← sum_congr rfl fun _ _ => mul_sum .., ← mul_sum, sum_sign_mul_hubDir_sub]
  have hgain : (k : ℝ) / 9 ≤ η / √Q * (√2)⁻¹ * (2 * Q) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, div_pow, div_pow, inv_pow, Real.sq_sqrt hQ0.le,
      Real.sq_sqrt (by norm_num), hηsq]
    field_simp
    linarith
  nlinarith [show (k : ℝ) * (k - 1) * η ^ 2 = (k - 1) / 36 by rw [hηsq]; field_simp]

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Unit-exponent convexity on facet centres -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.TwoCases

variable {K : Type} [Field K]

section Midpoints

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- A spectral point `F` over `V` extends to `F'` with a new party for every element of `A`,
placed half at `a` and half at `b`. -/
private theorem exists_mix (F : SpectralPoint K V) (a b m : A → V) :
    ∃ F' : SpectralPoint K (V ⊕ A),
      (∀ p p', F'.wireExponent (Sum.inl p) (Sum.inl p') = F.wireExponent p p') ∧
      F'.unitExponent (Sum.inl ∘ m) = F.unitExponent m ∧
      (∀ x y, F'.wireExponent x y ≤ (F.wireExponent (Sum.elim id a x) (Sum.elim id a y) +
        F.wireExponent (Sum.elim id b x) (Sum.elim id b y)) / 2) ∧
      F'.unitExponent Sum.inr ≤ (F.unitExponent a + F.unitExponent b) / 2 := by
  obtain ⟨F', hle, hd, he⟩ := F.exists_extend_keep (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num) ![a, b]
  refine ⟨F', fun p q => by rw [← F'.pull_wireExponent, he],
    by rw [← F'.pull_unitExponent, he],
    fun x y => (hd x y).trans_eq (by simp [Fin.sum_univ_two]; ring), ?_⟩
  have h := hle (push Sum.inr (unit K A 2))
  simp only [F'.apply_push_unit_two, Fin.prod_univ_two, F.congr (antisymmRel_push_push _ _ _),
    F.apply_push_unit_two, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_comp_inr,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two] at h
  linarith [(Real.rpow_le_rpow_left_iff one_lt_two).1 h]

/-- If, for the scaled wire exponents `c d_F`, every `m v` is a midpoint of `a v` and `b v` up to
`δ`, then the scaled unit exponent at `m` is at most the mean of those at `a` and `b`, up to
`∑ v, √(c d_F(a v, b v) δ + δ ^ 2)`. -/
private theorem unitExponent_le_mean_add (F : SpectralPoint K V) {c : ℝ} (hc : 0 ≤ c)
    (a b m : A → V) {δ : ℝ}
    (ha : ∀ v, c * F.wireExponent (m v) (a v) ≤ c * F.wireExponent (a v) (b v) / 2 + δ)
    (hb : ∀ v, c * F.wireExponent (m v) (b v) ≤ c * F.wireExponent (a v) (b v) / 2 + δ) :
    c * F.unitExponent m ≤ (c * F.unitExponent a + c * F.unitExponent b) / 2 +
      ∑ v, √(c * F.wireExponent (a v) (b v) * δ + δ ^ 2) := by
  obtain ⟨F', he, hm, hd, hg⟩ := exists_mix F a b m
  refine ((mul_le_mul_of_nonneg_left (hm ▸ F'.unitExponent_le_move (Sum.inl ∘ m) Sum.inr)
    hc).trans_eq (by rw [mul_add, Finset.mul_sum])).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hg hc)
    (Finset.sum_le_sum fun v _ => Real.le_sqrt_of_sq_le ?_)).trans_eq (by ring)
  have hcn := Curvature.isPrice_sq_le_of_mid ((isPrice_wireExponent F').smul hc)
    (.inl (a v)) (.inl (b v)) (.inr v) (.inl (m v)) (D := c * F.wireExponent (a v) (b v) / 2)
    (by simpa [F.wireExponent_self, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (hd (.inl (a v)) (.inr v)) hc)
    (by simpa [F.wireExponent_self, F.wireExponent_comm (b v), mul_div_assoc] using
      mul_le_mul_of_nonneg_left (hd (.inl (b v)) (.inr v)) hc)
    (by rw [he]; ring)
  simp only [he] at hcn
  dsimp only [Function.comp_apply]
  nlinarith [pow_le_pow_left₀ (mul_nonneg hc (F.wireExponent_nonneg _ _)) (ha v) 2,
    pow_le_pow_left₀ (mul_nonneg hc (F.wireExponent_nonneg _ _)) (hb v) 2]

variable (K) in
/-- **Lemma E.8.** For a finite `V ⊆ ℝⁿ`, maps `a`, `b`, `m` from `I` to `V` with every
`m i` the midpoint of `a i` and `b i`, and `ε > 0`, there is `δ > 0` such that for every spectral
point `F` on `V` and `c ≥ 0` with `|c d_F(x, y) - ‖x - y‖| < δ` on `V`, the scaled unit exponent
at `m` is at most the mean of those at `a` and `b`, plus `ε`. -/
private theorem unitExponent_convex {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n)))
    (I : Type) [Fintype I] [DecidableEq I] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (F : SpectralPoint K V) (c : ℝ), 0 ≤ c →
      (∀ x y : V, |c * F.wireExponent x y - dist x y| < δ) → ∀ a b m : I → V,
        (∀ i, (m i : EuclideanSpace ℝ (Fin n)) = midpoint ℝ (a i).val (b i).val) →
          c * F.unitExponent m ≤ 1 / 2 * (c * F.unitExponent a) + 1 / 2 * (c * F.unitExponent b) +
            ε := by
  classical
  set R : ℝ := ∑ u : V, ∑ v : V, dist u v
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dist_nonneg
  have hwR (u v : V) : dist u v ≤ R :=
    (single_le_sum (f := fun v : V => dist u v) (fun _ _ => dist_nonneg) (mem_univ v)).trans
      (single_le_sum (f := fun u : V => ∑ v : V, dist u v)
        (fun _ _ => sum_nonneg fun _ _ => dist_nonneg) (mem_univ u))
  have hden : 0 < ((Fintype.card I : ℝ) ^ 2 + 1) * (2 * R + 4) := by positivity
  set δ : ℝ := min 1 (ε ^ 2 / (((Fintype.card I : ℝ) ^ 2 + 1) * (2 * R + 4)))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ0, fun F c hc hF a b m hm => ?_⟩
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 := (le_div_iff₀ hden).1 (min_le_right _ _ : δ ≤ _)
  have key := unitExponent_le_mean_add F hc a b m (δ := 3 / 2 * δ)
    (fun i => by
      linarith [(abs_lt.1 (hF (m i) (a i))).2, (abs_lt.1 (hF (a i) (b i))).1,
        (show dist (m i) (a i) = dist (a i) (b i) / 2 by
          simp [Subtype.dist_eq, hm, dist_midpoint_left, div_eq_inv_mul])])
    (fun i => by
      linarith [(abs_lt.1 (hF (m i) (b i))).2, (abs_lt.1 (hF (a i) (b i))).1,
        (show dist (m i) (b i) = dist (a i) (b i) / 2 by
          simp [Subtype.dist_eq, hm, dist_midpoint_right, div_eq_inv_mul])])
  have hsum : ∑ i : I, √(c * F.wireExponent (a i) (b i) * (3 / 2 * δ) + (3 / 2 * δ) ^ 2) ≤ ε := by
    refine (sum_le_sum fun i _ => Real.sqrt_le_sqrt (y := δ * (2 * R + 4))
      (by nlinarith [(abs_lt.1 (hF (a i) (b i))).2, hwR (a i) (b i)])).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_sq hε.le).le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hδ0.le (by positivity : 0 ≤ 2 * R + 4)]
  linarith

end Midpoints

section Cube

/-- The sign vectors `α_χ` of the proof of Proposition E.9 at level `j`: the centre `±½ e_d`
(the sign `s`) stays where it is if `d < j`, and otherwise goes to `±½ χ_d (0, …, 0, χ)` with `j`
zeros. -/
private def cubeSign {k : ℕ} (j : ℕ) (χ : Fin k → Bool) (d : Fin k) (s : Bool) : Fin k → SignType :=
  fun x => if d.val < j then (if x = d then boolSign s else 0) else
    (if x.val < j then 0 else boolSign s * boolSign (χ d) * boolSign (χ x))

/-- At level `j + 1` the point is the midpoint of the two points of level `j` for the two values
of `χ` at `j`. -/
private theorem cubePoint_cubeSign_succ {k j : ℕ} (hj : j < k) (χ : Fin k → Bool) (d : Fin k)
    (s : Bool) :
    cubePoint (cubeSign (j + 1) χ d s) =
      midpoint ℝ (cubePoint (cubeSign j (Function.update χ ⟨j, hj⟩ true) d s))
        (cubePoint (cubeSign j (Function.update χ ⟨j, hj⟩ false) d s)) := by
  ext x
  rw [midpoint_eq_smul_add]
  simp only [PiLp.smul_apply, PiLp.add_apply, cubePoint_apply, smul_eq_mul, invOf_eq_inv]
  unfold cubeSign
  by_cases h1 : d.val < j
  · simp [h1, h1.trans (Nat.lt_succ_self j)]
    ring
  · rcases eq_or_ne d ⟨j, hj⟩ with rfl | h2
    · rcases eq_or_ne x ⟨j, hj⟩ with rfl | h4
      · cases s <;> norm_num [boolSign]
      · by_cases h3 : x.val < j <;> cases s <;> cases hχ : χ x <;>
          simp [h3, h4, hχ, boolSign] <;> ring
    · have h2' : ¬ d.val < j + 1 := fun h => h2 (Fin.ext (by dsimp; omega))
      rcases eq_or_ne x ⟨j, hj⟩ with rfl | h4
      · cases s <;> cases χ d <;> simp [h1, h2, h2', boolSign] <;> ring
      · have h4' : x.val < j + 1 ↔ x.val < j :=
          ⟨fun h => by have := Fin.val_ne_of_ne h4; dsimp at this; omega, Nat.lt_succ_of_lt⟩
        simp only [h1, h2', h4', Function.update_of_ne h2, Function.update_of_ne h4, ite_false]
        ring

/-- **Proposition E.9.** In the flat case, let `V ⊆ ℝᵏ` be finite and `P ⊆ V` a nonempty set
of centres `±½ e_d` of facets of the cube. For every `ε > 0` there are a spectral point `F` on `V`
and `c ≥ 0` with `|c d_F(x, y) - ‖x - y‖| < ε` on `V` and `c · g(P) ≤ √k + ε`, where `g(P)` is the
unit exponent at `P`. -/
theorem exists_spectralPoint_cube (hK : FlatCase K) {k : ℕ} (V : Finset (EuclideanSpace ℝ (Fin k)))
    (P : Finset (EuclideanSpace ℝ (Fin k))) (hPV : P ⊆ V) (hP : P.Nonempty)
    (hc : ∀ x ∈ P, ∃ (j : Fin k) (b : Bool),
      x = (if b then (1 / 2 : ℝ) else -(1 / 2)) • EuclideanSpace.single j 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : SpectralPoint K V) (c : ℝ), 0 ≤ c ∧
      (∀ x y : V, |c * F.wireExponent x y - dist x y| < ε) ∧
      c * F.unitExponent (fun x : P => (⟨x.val, hPV x.property⟩ : V)) ≤ √k + ε := by
  classical
  have : Nonempty P := hP.coe_sort
  have hk : 0 < k := (hc hP.choose hP.choose_spec).choose.pos
  choose j b hjb using fun x : P => hc x.val x.property
  let V' : Finset (EuclideanSpace ℝ (Fin k)) := V ∪ univ.image cubePoint
  let incl : V → V' := fun x => ⟨x.val, mem_union_left _ x.property⟩
  let pt : (Fin k → SignType) → V' :=
    fun u => ⟨cubePoint u, mem_union_right _ (mem_image_of_mem _ (mem_univ u))⟩
  obtain ⟨δ, hδ, hconv⟩ := unitExponent_convex K V' P (show 0 < ε / (2 * k) by positivity)
  obtain ⟨F, c, hc0, hF⟩ := (hK k V' fun x => x.val).exists_spectralPoint id
    (show 0 < min δ (ε / 2) by positivity)
  have hF' (x y : V') : |c * F.wireExponent x y - dist x y| < min δ (ε / 2) := by
    simpa only [abs_sub_comm, Subtype.dist_eq, id_eq] using hF x y
  let α : ℕ → (Fin k → Bool) → P → V' := fun i χ x => pt (cubeSign i χ (j x) (b x))
  have hlevel : ∀ i ≤ k, ∀ χ, c * F.unitExponent (α i χ) ≤ √k + ε / 2 + i * (ε / (2 * k)) := by
    intro i hi χ
    induction i generalizing χ with
    | zero =>
      have h0 (x : P) : α 0 χ x = pt (fun y => boolSign (χ y)) ∨
          α 0 χ x = pt (fun y => -boolSign (χ y)) := by
        rcases Bool.eq_or_eq_not (b x) (χ (j x)) with h | h
        · exact .inl (congrArg pt <| funext fun y => by
            cases hx : χ (j x) <;> simp [cubeSign, h, hx, boolSign])
        · exact .inr (congrArg pt <| funext fun y => by
            cases hx : χ (j x) <;> cases hy : χ y <;> simp [cubeSign, h, hx, hy, boolSign])
      have h2 := (abs_lt.1 (hF' (pt fun x => boolSign (χ x)) (pt fun x => -boolSign (χ x)))).2
      rw [Subtype.dist_eq, dist_cubePoint_neg] at h2
      linarith [mul_le_mul_of_nonneg_left (F.unitExponent_le_of_two _ _ _ h0) hc0,
        min_le_right δ (ε / 2), show ((0 : ℕ) : ℝ) * (ε / (2 * k)) = 0 by simp]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith [hconv F c hc0 (fun x y => (hF' x y).trans_le (min_le_left _ _))
          (α i (Function.update χ ⟨i, hi⟩ true)) (α i (Function.update χ ⟨i, hi⟩ false))
          (α (i + 1) χ) fun x => cubePoint_cubeSign_succ hi χ (j x) (b x),
        ih (Nat.le_of_succ_le hi) (Function.update χ ⟨i, hi⟩ true),
        ih (Nat.le_of_succ_le hi) (Function.update χ ⟨i, hi⟩ false)]
  refine ⟨F.pull incl, c, hc0, fun x y => ?_, ?_⟩
  · rw [F.pull_wireExponent, Subtype.dist_eq]
    exact (hF' (incl x) (incl y)).trans_le ((min_le_right _ _).trans (by linarith))
  · rw [F.pull_unitExponent, show incl ∘ (fun x : P => (⟨x.val, hPV x.property⟩ : V)) =
        α k fun _ => true from funext fun x => Subtype.ext <| (hjb x).trans <| by
      ext y
      by_cases hy : y = j x <;> cases hb : b x <;>
        simp [α, pt, cubeSign, boolSign, hy, hb]
      ring]
    exact (hlevel k le_rfl _).trans_eq (by
      have : (0 : ℝ) < k := Nat.cast_pos.2 hk
      field_simp
      ring)

end Cube

end Cslib.Circuits.Arithmetic.Separation.Flat

end
