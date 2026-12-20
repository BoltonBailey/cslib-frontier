/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Fourier-Free Bourgain Regular Bohr Sets on `Fin n → ZMod M`

Public Fourier-free core for Bohr sets over `Fin n → ZMod M` requiring only `[NeZero M]`
(no `Odd M`, no `ℂ`, no characters or trigonometric functions, and no `ThreeAPFree` dependency).
Extracted from `KelleyMekaRoth.lean` for reuse across additive combinatorics and anti-concentration
tooling.

## Main definitions

* `Cslib.Combinatorics.Additive.TorusBohr.Vec`: ambient finite abelian group `Fin n → ZMod M`.
* `Cslib.Combinatorics.Additive.TorusBohr.innerG`: standard dot product `∑ i, γ i * x i` on
  `Vec n M`.
* `Cslib.Combinatorics.Additive.TorusBohr.signedRep`: centered integer representative in
  `(-M / 2, M / 2]`.
* `Cslib.Combinatorics.Additive.TorusBohr.torusNorm`: circle distance `min(a.val, M - a.val) / M`
  on `ZMod M`.
* `Cslib.Combinatorics.Additive.TorusBohr.bohr`: closed Bohr set
  `{x | ∀ γ ∈ Γ, torusNorm (innerG γ x) ≤ ρ}`.
* `Cslib.Combinatorics.Additive.TorusBohr.IsRegularBohr`: Bourgain `C = 100` regularity on
  `Vec n M`.
* `Cslib.Combinatorics.Additive.TorusBohr.indSet`: real `{0, 1}` indicator of a
  `Finset (Vec n M)`.

## Main results

* `Cslib.Combinatorics.Additive.TorusBohr.card_bohr_ge_dirichlet`: Dirichlet pigeonhole lower bound
  `M ^ n * (ρ / 2) ^ Γ.card ≤ (bohr Γ ρ).card`.
* `Cslib.Combinatorics.Additive.TorusBohr.card_bohr_le_four_pow_mul`: `4 ^ Γ.card` doubling bound.
* `Cslib.Combinatorics.Additive.TorusBohr.exists_isRegularBohr`: Bourgain existence of a regular
  scale in `[ρ₀ / 2, ρ₀]` for every `0 < ρ₀ ≤ 1 / 4`.
* `Cslib.Combinatorics.Additive.TorusBohr.card_bohr_symmDiff_le`: translation symmetric difference
  bound `≤ 200 * Γ.card * η * (bohr Γ ρ).card`.
* `Cslib.Combinatorics.Additive.TorusBohr.avg_inter_shift_bohr`: regular Bohr averaging lower bound
  on shifted sub-Bohr densities.

## References

* J. Bourgain, *On triples in arithmetic progression*, GAFA 9 (1999).
* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine true

namespace Cslib.Combinatorics.Additive.TorusBohr

open Finset Real

/-! ### Section 1: Analytic Helpers for Bourgain Regularity -/

/-- Concavity lower bound `w ≤ log₂(1 + w)` for `w ∈ [0, 1]`. -/
public lemma logb_two_one_add_ge {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w ≤ Real.logb 2 (1 + w) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by linarith : 0 ≤ 1 - w) hw0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add,
    show (1 - w) * 1 + w * 2 = 1 + w by ring] at h
  rwa [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

private lemma neg_logb_two_one_sub_ge {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    w ≤ -Real.logb 2 (1 - w) := by
  have hlog_le : Real.log (1 - w) ≤ -w := by
    rw [← Real.log_exp (-w)]
    exact Real.log_le_log (sub_pos.mpr hw1) (by linarith only [Real.add_one_le_exp (-w)])
  rw [Real.logb, ← neg_div, le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith only [hw0, Real.log_two_lt_d9, hlog_le]

private lemma two_rpow_gt_one_add {k : ℝ} (hk : 0 < k) : 1 + k < (2 : ℝ) ^ (2 * k) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [hk, hlog2, Real.add_one_le_exp (Real.log 2 * (2 * k))]

private lemma two_rpow_neg_lt_one_sub {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1 / 100) :
    (2 : ℝ) ^ (-(2 * k)) < 1 - k := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_lt_comm₀ (by positivity) (by linarith),
    inv_lt_iff_one_lt_mul₀ (by linarith), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfac : 0 < 2 * Real.log 2 - 1 - 2 * k * Real.log 2 := by
    nlinarith only [hk1, Real.log_two_gt_d9, Real.log_two_lt_d9]
  nlinarith only [hk0, hfac, mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (Real.log 2 * (2 * k))) (show 0 ≤ 1 - k by linarith)]

/-! ### Section 2: Ambient Group `Vec n M`, Inner Product, and Torus Norm -/

/-- The finite abelian group `Fin n → ZMod M`. -/
public abbrev Vec (n M : ℕ) := Fin n → ZMod M

/-- Cardinality of `Vec n M` is `M ^ n`. -/
public lemma card_vec (n M : ℕ) [NeZero M] : Fintype.card (Vec n M) = M ^ n := by
  simp only [Vec, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]

/-- Bilinear inner product `∑ i, γ i * x i` on `Vec n M`. -/
@[expose] public def innerG {n M : ℕ} (γ x : Vec n M) : ZMod M := ∑ i : Fin n, γ i * x i

public lemma innerG_comm {n M : ℕ} (γ x : Vec n M) : innerG γ x = innerG x γ := by
  simp only [innerG, mul_comm]

public lemma innerG_zero_right {n M : ℕ} (γ : Vec n M) : innerG γ 0 = 0 := by
  simp only [innerG, Pi.zero_apply, mul_zero, sum_const_zero]

public lemma innerG_zero_left {n M : ℕ} (x : Vec n M) : innerG 0 x = 0 := by
  simp only [innerG, Pi.zero_apply, zero_mul, sum_const_zero]

public lemma innerG_add_right {n M : ℕ} (γ x y : Vec n M) :
    innerG γ (x + y) = innerG γ x + innerG γ y := by
  simp only [innerG, Pi.add_apply, mul_add, sum_add_distrib]

public lemma innerG_add_left {n M : ℕ} (γ δ x : Vec n M) :
    innerG (γ + δ) x = innerG γ x + innerG δ x := by
  simp only [innerG, Pi.add_apply, add_mul, sum_add_distrib]

public lemma innerG_neg_right {n M : ℕ} (γ x : Vec n M) : innerG γ (-x) = -innerG γ x := by
  simp only [innerG, Pi.neg_apply, mul_neg, sum_neg_distrib]

public lemma innerG_neg_left {n M : ℕ} (γ x : Vec n M) : innerG (-γ) x = -innerG γ x := by
  simp only [innerG, Pi.neg_apply, neg_mul, sum_neg_distrib]

public lemma innerG_sub_right {n M : ℕ} (γ x y : Vec n M) :
    innerG γ (x - y) = innerG γ x - innerG γ y := by
  rw [sub_eq_add_neg, innerG_add_right, innerG_neg_right, ← sub_eq_add_neg]

/-- Centered integer representative of `a : ZMod M` in `(-M / 2, M / 2]`. -/
@[expose] public def signedRep {M : ℕ} (a : ZMod M) : ℤ :=
  if 2 * a.val ≤ M then (a.val : ℤ) else (a.val : ℤ) - (M : ℤ)

public lemma intCast_signedRep {M : ℕ} [NeZero M] (a : ZMod M) :
    ((signedRep a : ℤ) : ZMod M) = a := by
  dsimp only [signedRep]
  split_ifs <;> simp

public lemma abs_signedRep {M : ℕ} [NeZero M] (a : ZMod M) :
    |signedRep a| = (min a.val (M - a.val) : ℤ) := by
  have hlt : a.val < M := ZMod.val_lt a
  dsimp only [signedRep]
  split_ifs <;> [rw [abs_of_nonneg (Int.natCast_nonneg _)]; rw [abs_of_neg (by omega)]] <;> omega

public lemma min_val_le_abs_of_intCast {M : ℕ} [NeZero M] {a : ZMod M} {k : ℤ}
    (hk : (k : ZMod M) = a) : (min a.val (M - a.val) : ℤ) ≤ |k| := by
  have hlt : a.val < M := ZMod.val_lt a
  obtain ⟨q, hq⟩ : (M : ℤ) ∣ k - (a.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hk, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have : k ≤ (a.val : ℤ) - (M : ℤ) ∨ (a.val : ℤ) ≤ k :=
    (le_or_gt q (-1)).imp (fun _ => by nlinarith) fun _ => by nlinarith
  have := neg_le_abs k
  have := le_abs_self k
  omega

/-- Circle distance `min(a.val, M - a.val) / M` on `ZMod M`. -/
@[expose] public noncomputable def torusNorm {M : ℕ} (a : ZMod M) : ℝ :=
  ((min a.val (M - a.val) : ℕ) : ℝ) / (M : ℝ)

public lemma torusNorm_nonneg {M : ℕ} (a : ZMod M) : 0 ≤ torusNorm a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

public lemma torusNorm_zero {M : ℕ} : torusNorm (0 : ZMod M) = 0 := by
  simp only [torusNorm, ZMod.val_zero, Nat.sub_zero, Nat.zero_min, Nat.cast_zero, zero_div]

public lemma torusNorm_le_half {M : ℕ} [NeZero M] (a : ZMod M) : torusNorm a ≤ 1 / 2 := by
  have hlt : a.val < M := ZMod.val_lt a
  rw [torusNorm, div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos M)) two_pos]
  exact_mod_cast (show min a.val (M - a.val) * 2 ≤ 1 * M by omega)

public lemma torusNorm_eq_abs_signedRep {M : ℕ} [NeZero M] (a : ZMod M) :
    torusNorm a = |(signedRep a : ℝ)| / (M : ℝ) :=
  congrArg (· / (M : ℝ)) <| by
    exact_mod_cast (by rw [abs_signedRep a, Nat.cast_min, Nat.cast_sub (ZMod.val_lt a).le] :
      |signedRep a| = ((min a.val (M - a.val) : ℕ) : ℤ)).symm

public lemma torusNorm_le_of_intCast {M : ℕ} [NeZero M] {a : ZMod M} {k : ℤ}
    (hk : (k : ZMod M) = a) : torusNorm a ≤ |(k : ℝ)| / (M : ℝ) :=
  div_le_div_of_nonneg_right (by
    exact_mod_cast (Nat.cast_min (α := ℤ) .. ▸ Nat.cast_sub (R := ℤ) (ZMod.val_lt a).le ▸
      min_val_le_abs_of_intCast hk : ((min a.val (M - a.val) : ℕ) : ℤ) ≤ |k|)) (Nat.cast_nonneg M)

public lemma torusNorm_neg {M : ℕ} [NeZero M] (a : ZMod M) : torusNorm (-a) = torusNorm a := by
  have hle (b : ZMod M) : torusNorm (-b) ≤ torusNorm b :=
    (torusNorm_le_of_intCast (k := -signedRep b) (by rw [Int.cast_neg, intCast_signedRep])).trans_eq
      (by rw [Int.cast_neg, abs_neg, torusNorm_eq_abs_signedRep])
  exact le_antisymm (hle a) (by simpa only [neg_neg] using hle (-a))

public lemma torusNorm_add_le {M : ℕ} [NeZero M] (a b : ZMod M) :
    torusNorm (a + b) ≤ torusNorm a + torusNorm b := by
  rw [torusNorm_eq_abs_signedRep a, torusNorm_eq_abs_signedRep b, ← add_div]
  exact (torusNorm_le_of_intCast (k := signedRep a + signedRep b)
    (by rw [Int.cast_add, intCast_signedRep, intCast_signedRep])).trans
    (div_le_div_of_nonneg_right
      (by simpa only [Int.cast_add] using abs_add_le (signedRep a : ℝ) (signedRep b : ℝ))
      (Nat.cast_nonneg M))

public lemma torusNorm_sub_le {M : ℕ} [NeZero M] (a b : ZMod M) :
    torusNorm (a - b) ≤ torusNorm a + torusNorm b :=
  (sub_eq_add_neg a b ▸ torusNorm_add_le a (-b)).trans_eq (by rw [torusNorm_neg])

/-! ### Section 3: Bohr Sets, Basic Properties, Dirichlet Volume, and `4 ^ d` Doubling -/

/-- Closed Bohr set `B(Γ, ρ) = {x : Vec n M | ∀ γ ∈ Γ, torusNorm (innerG γ x) ≤ ρ}`. -/
@[expose] public noncomputable def bohr {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) (ρ : ℝ) :
    Finset (Vec n M) := by
  classical
  exact univ.filter fun x => ∀ γ ∈ Γ, torusNorm (innerG γ x) ≤ ρ

public lemma mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ : ℝ} {x : Vec n M} :
    x ∈ bohr Γ ρ ↔ ∀ γ ∈ Γ, torusNorm (innerG γ x) ≤ ρ := by
  classical
  simp only [bohr, mem_filter, mem_univ, true_and]

/-- Bourgain regularity (`C = 100`) on `Vec n M` for radius `0 < ρ ≤ 1 / 4`. -/
@[expose] public def IsRegularBohr {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 / 4 ∧
    ∀ κ : ℝ, |κ| ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)) →
      |((bohr Γ ((1 + κ) * ρ)).card : ℝ) - ((bohr Γ ρ).card : ℝ)| ≤
        100 * (Γ.card : ℝ) * |κ| * ((bohr Γ ρ).card : ℝ)

public lemma zero_mem_bohr {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Vec n M) ∈ bohr Γ ρ :=
  mem_bohr.mpr fun _ _ => by simpa only [innerG_zero_right, torusNorm_zero]

public lemma bohr_nonempty {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohr Γ ρ).Nonempty := ⟨0, zero_mem_bohr Γ hρ⟩

public lemma neg_mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ : ℝ} {x : Vec n M}
    (hx : x ∈ bohr Γ ρ) : -x ∈ bohr Γ ρ :=
  mem_bohr.mpr fun γ hγ => by
    simpa only [innerG_neg_right, torusNorm_neg] using mem_bohr.mp hx γ hγ

public lemma add_mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ₁ ρ₂ : ℝ} {x y : Vec n M}
    (hx : x ∈ bohr Γ ρ₁) (hy : y ∈ bohr Γ ρ₂) : x + y ∈ bohr Γ (ρ₁ + ρ₂) :=
  mem_bohr.mpr fun γ hγ =>
    (innerG_add_right γ x y ▸ torusNorm_add_le _ _).trans
      (add_le_add (mem_bohr.mp hx γ hγ) (mem_bohr.mp hy γ hγ))

public lemma sub_mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ₁ ρ₂ : ℝ} {x y : Vec n M}
    (hx : x ∈ bohr Γ ρ₁) (hy : y ∈ bohr Γ ρ₂) : x - y ∈ bohr Γ (ρ₁ + ρ₂) :=
  sub_eq_add_neg x y ▸ add_mem_bohr hx (neg_mem_bohr hy)

public lemma bohr_mono {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    bohr Γ ρ₁ ⊆ bohr Γ ρ₂ := fun _ hx => mem_bohr.mpr fun γ hγ => (mem_bohr.mp hx γ hγ).trans h

public lemma bohr_antitone {n M : ℕ} [NeZero M] {Γ₁ Γ₂ : Finset (Vec n M)} (h : Γ₁ ⊆ Γ₂) (ρ : ℝ) :
    bohr Γ₂ ρ ⊆ bohr Γ₁ ρ := fun _ hx => mem_bohr.mpr fun γ hγ => mem_bohr.mp hx γ (h hγ)

public lemma bohr_empty {n M : ℕ} [NeZero M] (ρ : ℝ) : bohr (∅ : Finset (Vec n M)) ρ = univ := by
  ext x
  simp only [mem_bohr, notMem_empty, IsEmpty.forall_iff, implies_true, mem_univ]

public lemma isRegularBohr_empty {n M : ℕ} [NeZero M] {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) :
    IsRegularBohr (∅ : Finset (Vec n M)) ρ :=
  ⟨h0, h1, fun _ _ => by simp only [bohr_empty, sub_self, abs_zero, card_empty, Nat.cast_zero,
    mul_zero, zero_mul, le_refl]⟩

private lemma torusNorm_sub_le_inv_of_div_eq {M Q : ℕ} [NeZero M] (hQ : 0 < Q)
    {u v : ZMod M} (heq : (Q * u.val) / M = (Q * v.val) / M) :
    torusNorm (u - v) ≤ 1 / (Q : ℝ) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hdiv (c : ℕ) : (Q : ℤ) * c = (M : ℤ) * (Q * c / M : ℕ) + (Q * c % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod (Q * c) M).symm
  have hdiff : |(Q : ℤ) * ((u.val : ℤ) - (v.val : ℤ))| ≤ (M : ℤ) := by
    rw [mul_sub, hdiv u.val, hdiv v.val, heq, abs_le]
    have := Nat.mod_lt (Q * u.val) hM_pos
    have := Nat.mod_lt (Q * v.val) hM_pos
    omega
  exact (torusNorm_le_of_intCast (k := (u.val : ℤ) - (v.val : ℤ))
    (by simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val])).trans <|
    (div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (Nat.cast_pos.mpr hQ)).mpr <| by
      simpa only [one_mul, Int.cast_abs, Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_pos (Nat.cast_pos (α := ℝ).mpr hQ), mul_comm (Q : ℝ)] using
        (Int.cast_le (R := ℝ).mpr hdiff)

private lemma card_le_card_mul_bohr_of_fiber_sub {n M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (Γ : Finset (Vec n M)) (S : Finset (Vec n M)) (φ : Vec n M → ι) (ρ' : ℝ)
    (hfib : ∀ x ∈ S, ∀ x₀ ∈ S, φ x = φ x₀ → x - x₀ ∈ bohr Γ ρ') :
    S.card ≤ Fintype.card ι * (bohr Γ ρ').card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := (univ : Finset ι)) (f := φ) (fun _ _ => mem_univ _)]
  refine (sum_le_sum (g := fun _ => (bohr Γ ρ').card) fun y _ => ?_).trans_eq (by simp)
  rcases (S.filter fun x => φ x = y).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  · exact (card_image_of_injective _ fun _ _ h => sub_left_inj.mp h).symm.trans_le <|
      card_le_card fun z hz => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact hfib x (mem_filter.mp hx).1 x₀ (mem_filter.mp hx₀).1
          ((mem_filter.mp hx).2.trans (mem_filter.mp hx₀).2.symm)

/-- Dirichlet pigeonhole volume lower bound for Bohr sets: `|G| · (ρ / 2) ^ d ≤ |B(Γ, ρ)|`. -/
public lemma card_bohr_ge_dirichlet {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ((M : ℝ) ^ n) * (ρ / 2) ^ Γ.card ≤ ((bohr Γ ρ).card : ℝ) := by
  let Q : ℕ := Nat.ceil (1 / ρ)
  have hQ_pos : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  have hQ_ge : 1 ≤ ρ * (Q : ℝ) := (div_le_iff₀' hρ0).mp (Nat.le_ceil (1 / ρ))
  have hQ_le : ρ * (Q : ℝ) ≤ 2 := by
    nlinarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ρ by positivity),
      mul_one_div_cancel hρ0.ne']
  have hnat := card_le_card_mul_bohr_of_fiber_sub Γ univ
    (fun x (γ : Γ) => (⟨(Q * (innerG γ.val x).val) / M, Nat.div_lt_of_lt_mul
      (mul_comm M Q ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hQ_pos)⟩ : Fin Q))
    ρ fun x _ x₀ _ heq => mem_bohr.mpr fun γ hγ => innerG_sub_right γ x x₀ ▸
      (torusNorm_sub_le_inv_of_div_eq hQ_pos (congrArg Fin.val (congrFun heq ⟨γ, hγ⟩))).trans
        ((div_le_iff₀ (Nat.cast_pos.mpr hQ_pos)).mpr (by linarith))
  rw [card_univ, card_vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hnat
  have hreal : (M : ℝ) ^ n ≤ (Q : ℝ) ^ Γ.card * ((bohr Γ ρ).card : ℝ) := by exact_mod_cast hnat
  have hρQ : ρ / 2 ≤ 1 / (Q : ℝ) :=
    (div_le_div_iff₀ two_pos (Nat.cast_pos.mpr hQ_pos)).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρQ _)
    (by positivity)).trans <| by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    linarith

private noncomputable def fourBin (R : ℝ) (s : ℤ) : Fin 4 := by
  classical
  exact if (s : ℝ) < -R / 2 then 0
    else if (s : ℝ) < 0 then 1
    else if (s : ℝ) < R / 2 then 2
    else 3

private lemma abs_sub_le_half_of_fourBin_eq {R : ℝ} {s t : ℤ} (hs : |(s : ℝ)| ≤ R)
    (ht : |(t : ℝ)| ≤ R) (heq : fourBin R s = fourBin R t) : |(s : ℝ) - (t : ℝ)| ≤ R / 2 := by
  have ⟨hs1, hs2⟩ := abs_le.mp hs
  have ⟨ht1, ht2⟩ := abs_le.mp ht
  classical
  dsimp only [fourBin] at heq
  split_ifs at heq with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
    try (exfalso; revert heq; decide)
  all_goals (rw [abs_le]; constructor <;> linarith)

/-- `4 ^ d` doubling bound for Bohr sets: `|B(Γ, ρ)| ≤ 4 ^ Γ.card * |B(Γ, ρ / 2)|`. -/
public lemma card_bohr_le_four_pow_mul {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    (ρ : ℝ) :
    ((bohr Γ ρ).card : ℝ) ≤ (4 : ℝ) ^ Γ.card * ((bohr Γ (ρ / 2)).card : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hnat := card_le_card_mul_bohr_of_fiber_sub Γ (bohr Γ ρ)
    (fun x (γ : Γ) => fourBin (ρ * M) (signedRep (innerG γ.val x))) (ρ / 2) fun x hx x₀ hx₀ heq =>
    mem_bohr.mpr fun γ hγ => by
      have hbd {u} (hu : u ∈ bohr Γ ρ) : |(signedRep (innerG γ u) : ℝ)| ≤ ρ * M :=
        (div_le_iff₀ hM_pos).mp (torusNorm_eq_abs_signedRep (innerG γ u) ▸ mem_bohr.mp hu γ hγ)
      exact (torusNorm_le_of_intCast (a := innerG γ (x - x₀))
        (k := signedRep (innerG γ x) - signedRep (innerG γ x₀))
        (by rw [innerG_sub_right, Int.cast_sub, intCast_signedRep, intCast_signedRep])).trans <| by
        rw [Int.cast_sub]
        exact (div_le_div_of_nonneg_right
          (abs_sub_le_half_of_fourBin_eq (hbd hx) (hbd hx₀) (congrFun heq ⟨γ, hγ⟩))
          hM_pos.le).trans_eq (by field_simp)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hnat
  exact_mod_cast hnat

/-! ### Section 4: Bourgain Existence of Regular Bohr Scales -/

private lemma sub_le_sum_length_of_cover {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    ∀ L R : ℝ, (∀ x ∈ Set.Icc L R, ∃ i ∈ s, a i < x ∧ x < b i) →
      R - L ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro L R hcov
    rcases le_or_gt R L with hRL | hLR
    · linarith [sum_nonneg fun i hi => sub_nonneg.mpr (hab i hi)]
    · obtain ⟨i₀, hi₀s, ha₀, hb₀⟩ := hcov R ⟨hLR.le, le_rfl⟩
      linarith [add_sum_erase s (fun i => b i - a i) hi₀s,
        ih (s.erase i₀) (erase_ssubset hi₀s) (fun i hi => hab i (mem_of_mem_erase hi)) L (a i₀)
          fun x hx => by
            obtain ⟨i, his, hai, hbi⟩ := hcov x ⟨hx.1, hx.2.trans ha₀.le⟩
            exact ⟨i, mem_erase.mpr ⟨fun h => by linarith [h ▸ hx.2], his⟩, hai, hbi⟩]

private lemma sum_monotone_sub_le_of_chain {f : ℝ → ℝ} (hf : Monotone f) {L R : ℝ} (hLR : L ≤ R)
    (l : List (ℝ × ℝ))
    (hbounds : ∀ p ∈ l, L ≤ p.fst ∧ p.fst ≤ p.snd ∧ p.snd ≤ R)
    (hchain : l.Pairwise fun p q => p.snd ≤ q.fst) :
    (l.map fun p => f p.snd - f p.fst).sum ≤ f R - f L := by
  induction l generalizing L with
  | nil => simpa using sub_nonneg.mpr (hf hLR)
  | cons p tl ih =>
    rw [List.map_cons, List.sum_cons]
    have hp := hbounds p (List.mem_cons_self ..)
    have ⟨hpl, htl⟩ := List.pairwise_cons.mp hchain
    linarith [hf hp.1, ih hp.2.2
      (fun q hq => ⟨hpl q hq, (hbounds q (List.mem_cons_of_mem p hq)).2⟩) htl]

private def evenSublist {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenSublist xs

private lemma mem_evenSublist {α : Type*} : ∀ {l : List α} {x : α}, x ∈ evenSublist l → x ∈ l
  | [], _, hx => by simp [evenSublist] at hx
  | [_], _, hx => hx
  | _ :: _ :: _, _, hx => (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self ..)
      fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_evenSublist h))

private lemma split_sum_even_odd (g : ℝ × ℝ → ℝ) : ∀ l : List (ℝ × ℝ),
    ((evenSublist l).map g).sum + ((evenSublist l.tail).map g).sum = (l.map g).sum
  | [] => by simp [evenSublist]
  | [_] => by simp [evenSublist]
  | a :: b :: xs => by
    have ih := split_sum_even_odd g (b :: xs)
    simp only [evenSublist, List.tail_cons, List.map_cons, List.sum_cons] at ih ⊢
    linarith

private lemma logb_card_bohr_monotone {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ₀ : ℝ} (hρ₀0 : 0 < ρ₀) :
    Monotone (fun u : ℝ => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)) :=
  fun _ _ huv =>
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr (bohr_nonempty Γ (by positivity)).card_pos)
      (by exact_mod_cast card_le_card (bohr_mono Γ
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) huv) hρ₀0.le)))

private lemma log_jump_of_violation {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    (hd_pos : 0 < Γ.card) {ρ₀ t κ : ℝ} (hρ₀0 : 0 < ρ₀) (hρ : 0 < (2 : ℝ) ^ t * ρ₀)
    (hκ_pos : 0 < |κ|) (hκ_le : |κ| ≤ 1 / (100 * (Γ.card : ℝ))) (hle100 : |κ| ≤ 1 / 100)
    (hκ_gt : 100 * (Γ.card : ℝ) * |κ| * ((bohr Γ ((2 : ℝ) ^ t * ρ₀)).card : ℝ) <
      |((bohr Γ ((1 + κ) * ((2 : ℝ) ^ t * ρ₀))).card : ℝ) -
        ((bohr Γ ((2 : ℝ) ^ t * ρ₀)).card : ℝ)|) :
    let f : ℝ → ℝ := fun u => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)
    50 * (Γ.card : ℝ) * (2 * |κ|) < f (t + 2 * |κ|) - f (t - 2 * |κ|) := by
  intro f
  set d : ℕ := Γ.card
  set ρ : ℝ := (2 : ℝ) ^ t * ρ₀
  have hcardρ_pos : (0 : ℝ) < ((bohr Γ ρ).card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hρ.le).card_pos
  have hpow (u : ℝ) : (2 : ℝ) ^ (t + u) * ρ₀ = (2 : ℝ) ^ u * ρ := by
    rw [Real.rpow_add two_pos, mul_right_comm, mul_comm]
  have hmono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : ((bohr Γ r₁).card : ℝ) ≤ ((bohr Γ r₂).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (bohr_mono Γ h))
  rcases le_or_gt 0 κ with hκ0 | hκ0
  · rw [abs_of_nonneg hκ0] at hκ_pos hκ_le hκ_gt ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono (le_mul_of_one_le_left hρ.le (by linarith))))] at hκ_gt
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) <|
      (show (1 + 100 * (d : ℝ) * κ) * ((bohr Γ ρ).card : ℝ) <
          ((bohr Γ ((1 + κ) * ρ)).card : ℝ) by linarith only [hκ_gt]).trans_le <|
        hmono <| (hpow (2 * κ)).symm ▸ mul_le_mul_of_nonneg_right
          (two_rpow_gt_one_add hκ_pos).le hρ.le
    rw [Real.logb_mul (by positivity) hcardρ_pos.ne'] at hlog
    linarith only [hlog, logb_two_one_add_ge (w := 100 * (d : ℝ) * κ) (by positivity)
      (by linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (d : ℝ))).mp hκ_le]),
      logb_card_bohr_monotone Γ hρ₀0 (show t - 2 * κ ≤ t by linarith only [hκ0])]
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono (mul_le_of_le_one_left hρ.le (by linarith))))] at hκ_gt
    have hlt2 : ((bohr Γ ((2 : ℝ) ^ (t - 2 * |κ|) * ρ₀)).card : ℝ) <
        (1 - 100 * (d : ℝ) * |κ|) * ((bohr Γ ρ).card : ℝ) :=
      (hmono <| (sub_eq_add_neg t (2 * |κ|) ▸ hpow (-(2 * |κ|))).symm ▸
        mul_le_mul_of_nonneg_right
          (by linarith only [two_rpow_neg_lt_one_sub hκ_pos hle100, abs_of_neg hκ0]) hρ.le).trans_lt
        (show ((bohr Γ ((1 + κ) * ρ)).card : ℝ) < _ by linarith only [hκ_gt])
    have hpos : (0 : ℝ) < ((bohr Γ ((2 : ℝ) ^ (t - 2 * |κ|) * ρ₀)).card : ℝ) :=
      Nat.cast_pos.mpr (bohr_nonempty Γ (by positivity)).card_pos
    have hw1 : 100 * (d : ℝ) * |κ| < 1 := by
      linarith only [pos_of_mul_pos_left (hpos.trans hlt2) hcardρ_pos.le]
    have hlog := Real.logb_lt_logb one_lt_two hpos hlt2
    rw [Real.logb_mul (by linarith only [hw1]) hcardρ_pos.ne'] at hlog
    linarith only [hlog, neg_logb_two_one_sub_ge (by positivity) hw1,
      logb_card_bohr_monotone Γ hρ₀0 (show t ≤ t + 2 * |κ| by linarith only [hκ_pos])]

private lemma two_rpow_mul_mem_Icc {ρ₀ : ℝ} (t : ℝ) (hρ₀0 : 0 < ρ₀)
    (ht1 : -1 ≤ t) (ht0 : t ≤ 0) :
    (2 : ℝ) ^ t * ρ₀ ∈ Set.Icc (ρ₀ / 2) ρ₀ :=
  ⟨(by simpa only [Real.rpow_neg_one, inv_mul_eq_div] using mul_le_mul_of_nonneg_right
         (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht1) hρ₀0.le),
   (by simpa only [Real.rpow_zero, one_mul] using mul_le_mul_of_nonneg_right
         (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht0) hρ₀0.le)⟩

private lemma log_jump_of_not_regular {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    (hd_pos : 0 < Γ.card) {ρ₀ t : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1 / 4)
    (ht : t ∈ Set.Icc (-(5 / 6 : ℝ)) (-(1 / 6 : ℝ)))
    (hnotreg : ¬ IsRegularBohr Γ ((2 : ℝ) ^ t * ρ₀)) :
    let f : ℝ → ℝ := fun u => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)
    ∃ p : ℝ × ℝ, -1 < p.fst ∧ p.fst < t ∧ t < p.snd ∧ p.snd < 0 ∧
      25 * (Γ.card : ℝ) * (p.snd - p.fst) < f p.snd - f p.fst := by
  intro f
  have hd_r : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hd_pos
  obtain ⟨hρ_lo, hρ_hi⟩ :=
    two_rpow_mul_mem_Icc t hρ₀0 (by linarith only [ht.1]) (by linarith only [ht.2])
  dsimp only [IsRegularBohr] at hnotreg
  push Not at hnotreg
  obtain ⟨κ, hκ_le, hκ_gt⟩ := hnotreg (by linarith only [hρ₀0, hρ_lo]) (hρ_hi.trans hρ₀1)
  rw [max_eq_right hd_r] at hκ_le
  have hκ_pos : 0 < |κ| := abs_pos.mpr fun h0 => by
    simp only [h0, abs_zero, mul_zero, zero_mul, add_zero, one_mul, sub_self,
      lt_self_iff_false] at hκ_gt
  have hle100 : |κ| ≤ 1 / 100 :=
    hκ_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hd_r]))
  have hjump := log_jump_of_violation Γ hd_pos hρ₀0 (by linarith only [hρ₀0, hρ_lo]) hκ_pos hκ_le
    hle100 hκ_gt
  exact ⟨(t - 2 * |κ|, t + 2 * |κ|), by linarith only [ht.1, hle100], by linarith only [hκ_pos],
    by linarith only [hκ_pos], by linarith only [ht.2, hle100], by linarith only [hjump]⟩

private lemma evenSublist_chain_of_no_triple {S : Finset (ℝ × ℝ)}
    (hno_triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a.fst < b.fst → b.fst < c.fst → a.snd < b.snd → b.snd < c.snd → a.snd ≤ c.fst) :
    ∀ l : List (ℝ × ℝ), (∀ p ∈ l, p ∈ S) →
      (l.Pairwise fun a b => a.fst < b.fst ∧ a.snd < b.snd) →
      (evenSublist l).Pairwise fun a b => a.snd ≤ b.fst
  | [], _, _ => List.Pairwise.nil
  | [a], _, _ => List.pairwise_singleton _ a
  | a :: b :: xs, hlS, hlp => by
    have ⟨ha, hbc⟩ := List.pairwise_cons.mp hlp
    have ⟨hb, hxs⟩ := List.pairwise_cons.mp hbc
    have hab := ha b (List.mem_cons_self ..)
    refine List.pairwise_cons.mpr ⟨fun c hc => hno_triple a (hlS a (List.mem_cons_self ..))
      b (hlS b (List.mem_cons_of_mem a (List.mem_cons_self ..)))
      c (hlS c (List.mem_cons_of_mem a (List.mem_cons_of_mem b (mem_evenSublist hc))))
      hab.1 (hb c (mem_evenSublist hc)).1 hab.2 (hb c (mem_evenSublist hc)).2,
      evenSublist_chain_of_no_triple hno_triple xs
        (fun q hq => hlS q (List.mem_cons_of_mem a (List.mem_cons_of_mem b hq))) hxs⟩

private lemma minimal_cover_sum_le_twice {f : ℝ → ℝ} (hf : Monotone f) {S : Finset (ℝ × ℝ)}
    (hbounds : ∀ q ∈ S, -1 < q.fst ∧ q.fst < q.snd ∧ q.snd < 0)
    (hno_sub : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬(b.fst ≤ a.fst ∧ a.snd ≤ b.snd))
    (hno_triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a.fst < b.fst → b.fst < c.fst → a.snd < b.snd → b.snd < c.snd → a.snd ≤ c.fst) :
    ∑ q ∈ S, (f q.snd - f q.fst) ≤ 2 * (f 0 - f (-1)) := by
  classical
  let r : S → S → Prop := fun a b => a.val.fst ≤ b.val.fst
  have : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans S r := ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm r := ⟨fun a b h1 h2 => Subtype.ext <| by_contra fun hne =>
    (le_total a.val.snd b.val.snd).elim (fun h => hno_sub _ a.property _ b.property hne ⟨h2, h⟩)
      fun h => hno_sub _ b.property _ a.property (Ne.symm hne) ⟨h1, h⟩⟩
  let L := (S.attach.sort r).map Subtype.val
  have hL_mem (q : ℝ × ℝ) : q ∈ L ↔ q ∈ S := by
    simp only [L, List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists,
      exists_prop, exists_eq_right]
  have hL_strict : L.Pairwise fun a b => a.fst < b.fst ∧ a.snd < b.snd :=
    List.pairwise_map.mpr <|
      (List.pairwise_and_iff.mpr ⟨S.attach.pairwise_sort r, S.attach.sort_nodup r⟩).imp
        fun {a b} ⟨hab, hne⟩ =>
          have hfst : a.val.fst < b.val.fst := lt_of_le_of_ne hab fun he =>
            hne (Std.Antisymm.antisymm a b hab he.ge)
          ⟨hfst, not_le.mp fun hge =>
            hno_sub _ b.property _ a.property (Ne.symm (Subtype.coe_ne_coe.mpr hne)) ⟨hfst.le, hge⟩⟩
  have hchain_le (l : List (ℝ × ℝ)) (hlS : ∀ q ∈ l, q ∈ S)
      (hlp : l.Pairwise fun a b => a.fst < b.fst ∧ a.snd < b.snd) :
      ((evenSublist l).map fun q => f q.snd - f q.fst).sum ≤ f 0 - f (-1) :=
    sum_monotone_sub_le_of_chain hf (by norm_num) (evenSublist l)
      (fun q hq => let h := hbounds q (hlS q (mem_evenSublist hq)); ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
      (evenSublist_chain_of_no_triple hno_triple l hlS hlp)
  have hL_sum : (L.map fun q => f q.snd - f q.fst).sum = ∑ q ∈ S, (f q.snd - f q.fst) :=
    (List.sum_toFinset _ ((S.attach.sort_nodup r).map Subtype.val_injective)).symm.trans
      (sum_congr (Finset.ext fun q => List.mem_toFinset.trans (hL_mem q)) fun _ _ => rfl)
  linarith only [hchain_le L (fun q => (hL_mem q).mp) hL_strict,
    hchain_le L.tail (fun q hq => (hL_mem q).mp ((List.tail_sublist L).subset hq))
      (hL_strict.sublist (List.tail_sublist L)),
    split_sum_even_odd (fun q => f q.snd - f q.fst) L, hL_sum]

private lemma exists_minimal_interval_cover {L R : ℝ} {P : ℝ × ℝ → Prop}
    (hpt : ∀ t ∈ Set.Icc L R, ∃ p : ℝ × ℝ, p.fst < t ∧ t < p.snd ∧ P p) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ q ∈ S, P q) ∧
      (∀ x ∈ Set.Icc L R, ∃ q ∈ S, q.fst < x ∧ x < q.snd) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬(b.fst ≤ a.fst ∧ a.snd ≤ b.snd)) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        a.fst < b.fst → b.fst < c.fst → a.snd < b.snd → b.snd < c.snd → a.snd ≤ c.fst) := by
  classical
  choose p hp using hpt
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc L R => Set.Ioo (p t.val t.property).fst (p t.val t.property).snd)
    (fun _ => isOpen_Ioo) fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hp x hx).1, (hp x hx).2.1⟩
  have hex_good : ∃ m : ℕ, ∃ S : Finset (ℝ × ℝ), S.card = m ∧ (∀ q ∈ S, P q) ∧
      (∀ x ∈ Set.Icc L R, ∃ q ∈ S, q.fst < x ∧ x < q.snd) :=
    ⟨_, F.image fun t => p t.val t.property, rfl,
      fun _ hq => by
        obtain ⟨t, _, rfl⟩ := mem_image.mp hq
        exact (hp t.val t.property).2.2,
      fun x hx => by
        obtain ⟨t, htF, hxt⟩ := Set.mem_iUnion₂.mp (hF hx)
        exact ⟨p t.val t.property, mem_image_of_mem _ htF, hxt.1, hxt.2⟩⟩
  obtain ⟨S, hScard, hS1, hS2⟩ := Nat.find_spec hex_good
  have herase {a} (ha : a ∈ S)
      (hrep : ∀ x, a.fst < x → x < a.snd → ∃ q ∈ S, q ≠ a ∧ q.fst < x ∧ x < q.snd) : False :=
    (card_erase_lt_of_mem ha).not_ge <| hScard ▸ Nat.find_min' hex_good
      ⟨S.erase a, rfl, fun q hq => hS1 q (mem_of_mem_erase hq), fun x hx => by
        obtain ⟨q, hqS, hq1, hq2⟩ := hS2 x hx
        by_cases hqa : q = a
        · obtain ⟨q', hq'S, hne, h1, h2⟩ := hrep x (hqa ▸ hq1) (hqa ▸ hq2)
          exact ⟨q', mem_erase.mpr ⟨hne, hq'S⟩, h1, h2⟩
        · exact ⟨q, mem_erase.mpr ⟨hqa, hqS⟩, hq1, hq2⟩⟩
  refine ⟨S, hS1, hS2, fun a ha b hb hne ⟨h1, h2⟩ => herase ha fun x hx1 hx2 =>
    ⟨b, hb, hne.symm, lt_of_le_of_lt h1 hx1, lt_of_lt_of_le hx2 h2⟩,
    fun a ha b hb c hc hab hbc _ hbs => not_lt.mp fun hlt => herase hb fun x hx1 hx2 =>
      (lt_or_ge x a.snd).elim
        (fun hxa => ⟨a, ha, fun h => by linarith [h ▸ hab], hab.trans hx1, hxa⟩)
        fun hxa => ⟨c, hc, fun h => by linarith [h ▸ hbc], hlt.trans_le hxa, hx2.trans hbs⟩⟩

/-- Bourgain existence of regular Bohr scales in `[ρ₀ / 2, ρ₀]` for `0 < ρ₀ ≤ 1 / 4`. -/
public lemma exists_isRegularBohr {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ₀ : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1 / 4) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀, IsRegularBohr Γ ρ := by
  classical
  rcases Nat.eq_zero_or_pos Γ.card with hd0 | hd_pos
  · rw [card_eq_zero.mp hd0]
    exact ⟨ρ₀, ⟨by linarith, le_rfl⟩, isRegularBohr_empty hρ₀0 hρ₀1⟩
  · by_contra hno
    push Not at hno
    set d : ℕ := Γ.card
    let f : ℝ → ℝ := fun u => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)
    have hf_range : f 0 - f (-1) ≤ 2 * (d : ℝ) := by
      have hlog := Real.logb_le_logb_of_le one_lt_two
        (Nat.cast_pos.mpr (bohr_nonempty Γ hρ₀0.le).card_pos)
        ((card_bohr_le_four_pow_mul Γ ρ₀).trans_eq (by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]))
      rw [Real.logb_mul (by positivity)
        (Nat.cast_pos.mpr (bohr_nonempty Γ (by positivity)).card_pos).ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hlog
      simpa only [f, Real.rpow_zero, one_mul, Real.rpow_neg_one, inv_mul_eq_div] using
        sub_le_iff_le_add.mpr hlog
    obtain ⟨S, hSP, hScov, hno_sub, hno_triple⟩ := exists_minimal_interval_cover
      (P := fun q => -1 < q.fst ∧ q.fst < q.snd ∧ q.snd < 0 ∧
        25 * (d : ℝ) * (q.snd - q.fst) < f q.snd - f q.fst)
      fun t ht => by
        obtain ⟨p, h1, h2, h3, h4, h5⟩ := log_jump_of_not_regular Γ hd_pos hρ₀0 hρ₀1 ht
          (hno _ (two_rpow_mul_mem_Icc t hρ₀0 (by linarith [ht.1]) (by linarith [ht.2])))
        exact ⟨p, h2, h3, h1, h2.trans h3, h4, h5⟩
    obtain ⟨q₀, hq₀S, _, _⟩ := hScov (-(1 / 2 : ℝ)) (by norm_num)
    nlinarith only [hf_range,
      minimal_cover_sum_le_twice (logb_card_bohr_monotone Γ hρ₀0)
        (fun q hq => ⟨(hSP q hq).1, (hSP q hq).2.1, (hSP q hq).2.2.1⟩) hno_sub hno_triple,
      sub_le_sum_length_of_cover S Prod.fst Prod.snd
        (fun q hq => (hSP q hq).2.1.le) (-(5 / 6 : ℝ)) (-(1 / 6 : ℝ)) hScov,
      (mul_sum S (fun q => q.snd - q.fst) (25 * (d : ℝ))).trans_lt <|
        sum_lt_sum_of_nonempty ⟨q₀, hq₀S⟩ fun q hq => (hSP q hq).2.2.2,
      (Nat.one_le_cast.mpr hd_pos : (1 : ℝ) ≤ d)]

/-! ### Section 5: Translation Stability and Regular Bohr Averaging -/

/-- Translation symmetric difference bound for a regular Bohr set (`C₀ = 200`). -/
public lemma card_bohr_symmDiff_le {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {y : Vec n M} (hy : y ∈ bohr Γ (η * ρ)) :
    ∑ x : Vec n M,
        |(if x ∈ bohr Γ ρ then (1 : ℝ) else 0) - (if x - y ∈ bohr Γ ρ then (1 : ℝ) else 0)| ≤
      200 * (Γ.card : ℝ) * η * ((bohr Γ ρ).card : ℝ) := by
  classical
  let B := bohr Γ ρ
  let Bin := bohr Γ ((1 - η) * ρ)
  let Bout := bohr Γ ((1 + η) * ρ)
  have hBin_B : Bin ⊆ B := bohr_mono Γ (by nlinarith only [hη0, hreg.1])
  have hB_Bout : B ⊆ Bout := bohr_mono Γ (by nlinarith only [hη0, hreg.1])
  refine le_trans (?_ : _ ≤ (Bout.card : ℝ) - (Bin.card : ℝ)) ?_
  · calc _ ≤ ∑ x : Vec n M, if x ∈ Bout \ Bin then (1 : ℝ) else 0 := sum_le_sum fun x _ => by
          by_cases hmem : x ∈ Bout \ Bin
          · simp only [hmem, ↓reduceIte]
            split_ifs <;> norm_num
          · have hiff : x ∈ bohr Γ ρ ↔ x - y ∈ bohr Γ ρ :=
              ⟨fun hx => by simpa only [show (1 - η) * ρ + η * ρ = ρ by ring] using
                sub_mem_bohr (by_contra fun h => hmem (mem_sdiff.mpr ⟨hB_Bout hx, h⟩)) hy,
               fun hxy => hBin_B <| by_contra fun h => hmem <| mem_sdiff.mpr ⟨by
                 simpa only [sub_add_cancel, show ρ + η * ρ = (1 + η) * ρ by ring] using
                   add_mem_bohr hxy hy, h⟩⟩
            simp [hmem, hiff]
      _ = (Bout.card : ℝ) - (Bin.card : ℝ) := by
          rw [sum_boole, filter_univ_mem, card_sdiff_of_subset (hBin_B.trans hB_Bout),
            Nat.cast_sub (card_le_card (hBin_B.trans hB_Bout))]
  · linarith only [(le_abs_self _).trans (abs_of_nonneg hη0 ▸
        hreg.2.2 η (by rwa [abs_of_nonneg hη0])),
      (neg_le_abs _).trans (by
        simpa only [abs_neg, abs_of_nonneg hη0, show (1 + -η) * ρ = (1 - η) * ρ by ring] using
          hreg.2.2 (-η) (by rwa [abs_neg, abs_of_nonneg hη0]))]

/-- Boundary-escape count bound for a regular Bohr set shifted by `y ∈ B(Γ, η ρ)`. -/
public lemma card_bohr_sdiff_shift_le {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {y : Vec n M} (hy : y ∈ bohr Γ (η * ρ)) :
    ((bohr Γ ρ).filter (fun x => x - y ∉ bohr Γ ρ)).card ≤
      200 * (Γ.card : ℝ) * η * ((bohr Γ ρ).card : ℝ) := by
  refine le_trans ?_ (card_bohr_symmDiff_le hreg hη0 hη1 hy)
  rw [show (((bohr Γ ρ).filter fun x => x - y ∉ bohr Γ ρ).card : ℝ) =
    ∑ x : Vec n M, if x ∈ bohr Γ ρ ∧ x - y ∉ bohr Γ ρ then (1 : ℝ) else 0 from
      (congrArg (Nat.cast ∘ card) (Finset.ext fun _ => by simp)).trans (sum_boole ..).symm]
  exact sum_le_sum fun x _ => by
    by_cases h1 : x ∈ bohr Γ ρ <;> by_cases h2 : x - y ∈ bohr Γ ρ <;> simp [h1, h2]

/-- Real `{0, 1}` indicator function of a finite subset `S ⊆ Vec n M`. -/
@[expose] public noncomputable def indSet {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

public lemma indSet_nonneg {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) : 0 ≤ indSet S x := by
  classical
  dsimp only [indSet]; split_ifs <;> norm_num

public lemma indSet_le_one {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) : indSet S x ≤ 1 := by
  classical
  dsimp only [indSet]; split_ifs <;> norm_num

public lemma sum_indSet {n M : ℕ} [NeZero M] (S : Finset (Vec n M)) :
    ∑ x : Vec n M, indSet S x = (S.card : ℝ) := by
  classical
  simp only [indSet, sum_boole, filter_univ_mem]

private lemma sum_indSet_shift_ge {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)))
    (A : Finset (Vec n M)) {u : Vec n M} (hu : u ∈ bohr Γ (η * ρ)) :
    ((A ∩ bohr Γ ρ).card : ℝ) - 200 * (Γ.card : ℝ) * η * ((bohr Γ ρ).card : ℝ) ≤
      ∑ x ∈ bohr Γ ρ, indSet A (x + u) := by
  classical
  let B₀ := bohr Γ ρ
  have hA0 : ((A ∩ B₀).card : ℝ) = ∑ x : Vec n M, indSet A x * indSet B₀ x := by
    simp only [indSet, ite_mul, one_mul, zero_mul, ← ite_and, ← mem_inter, sum_boole,
      filter_univ_mem]
  have hAu : ∑ x ∈ B₀, indSet A (x + u) = ∑ y : Vec n M, indSet A y * indSet B₀ (y - u) :=
    (by simp [indSet, mul_ite, sum_ite_mem] :
      ∑ x ∈ B₀, indSet A (x + u) = ∑ x : Vec n M, indSet A (x + u) * indSet B₀ x).trans <|
    Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => by simp [Equiv.addRight]
  have hdiff : ((A ∩ B₀).card : ℝ) - ∑ x ∈ B₀, indSet A (x + u) ≤
      ∑ y : Vec n M, |indSet B₀ y - indSet B₀ (y - u)| := by
    rw [hA0, hAu, ← sum_sub_distrib]
    exact sum_le_sum fun y _ => by
      rw [← mul_sub]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (indSet_nonneg A y)).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (indSet_le_one A y) (abs_nonneg _)
  linarith only [hdiff, show ∑ y : Vec n M, |indSet B₀ y - indSet B₀ (y - u)| ≤
    200 * (Γ.card : ℝ) * η * (B₀.card : ℝ) from card_bohr_symmDiff_le hreg hη0 hη1 hu]

/-- Regular Bohr averaging lower bound on shifted densities of `A` along `Bsub ⊆ B(Γ, η ρ)`. -/
public lemma avg_inter_shift_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)))
    {A Bsub : Finset (Vec n M)} (hBsub : Bsub.Nonempty) (hsub : Bsub ⊆ bohr Γ (η * ρ)) :
    ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ) - 200 * (Γ.card : ℝ) * η ≤
      (1 / ((bohr Γ ρ).card : ℝ)) *
        ∑ x₀ ∈ bohr Γ ρ, ((A ∩ Bsub.image (· + x₀)).card : ℝ) / (Bsub.card : ℝ) := by
  classical
  have hB₀_pos : (0 : ℝ) < ((bohr Γ ρ).card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hreg.1.le).card_pos
  have hdouble : ∑ x₀ ∈ bohr Γ ρ, ((A ∩ Bsub.image (· + x₀)).card : ℝ) =
      ∑ u ∈ Bsub, ∑ x ∈ bohr Γ ρ, indSet A (x + u) := by
    rw [sum_comm]
    refine sum_congr rfl fun x₀ _ => ?_
    rw [show A ∩ Bsub.image (· + x₀) = (Bsub.filter fun u => x₀ + u ∈ A).image (· + x₀) by
        ext y
        simp only [mem_inter, mem_image, mem_filter]
        exact ⟨fun ⟨hA, u, hu, hy⟩ => ⟨u, ⟨hu, by rwa [add_comm, hy]⟩, hy⟩,
          fun ⟨u, ⟨hu, hA⟩, hy⟩ => ⟨by rwa [← hy, add_comm], u, hu, hy⟩⟩,
      card_image_of_injective _ (add_left_injective x₀)]
    simp only [indSet, sum_boole]
  rw [← sum_div, one_div_mul_eq_div, div_div, mul_comm (Bsub.card : ℝ),
    le_div_iff₀ (mul_pos hB₀_pos (Nat.cast_pos.mpr hBsub.card_pos))]
  calc _ = (Bsub.card : ℝ) *
        (((A ∩ bohr Γ ρ).card : ℝ) - 200 * (Γ.card : ℝ) * η * ((bohr Γ ρ).card : ℝ)) := by
        field_simp
    _ ≤ ∑ x₀ ∈ bohr Γ ρ, ((A ∩ Bsub.image (· + x₀)).card : ℝ) := by
        rw [hdouble, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun u hu => sum_indSet_shift_ge hreg hη0 hη1 A (hsub hu)

end Cslib.Combinatorics.Additive.TorusBohr
