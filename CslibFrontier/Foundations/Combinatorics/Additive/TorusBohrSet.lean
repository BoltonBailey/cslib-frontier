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
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have h := hconc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 - w by linarith) hw0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have h1w : (1 - w) * 1 + w * 2 = 1 + w := by ring
  rw [h1w] at h
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact h

private lemma neg_logb_two_one_sub_ge {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    w ≤ -Real.logb 2 (1 - w) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hlog_le : Real.log (1 - w) ≤ -w := by
    have hexp : 1 - w ≤ Real.exp (-w) := by linarith only [Real.add_one_le_exp (-w)]
    calc Real.log (1 - w) ≤ Real.log (Real.exp (-w)) := Real.log_le_log h1w hexp
      _ = -w := Real.log_exp (-w)
  rw [Real.logb, ← neg_div, le_div_iff₀ hlog2_pos]
  nlinarith only [hw0, hlog2_le, hlog_le]

private lemma two_rpow_gt_one_add {k : ℝ} (hk : 0 < k) : 1 + k < (2 : ℝ) ^ (2 * k) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith only [hk, hlog2, Real.add_one_le_exp (Real.log 2 * (2 * k))]

private lemma two_rpow_neg_lt_one_sub {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1 / 100) :
    (2 : ℝ) ^ (-(2 * k)) < 1 - k := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hpos : 0 < (2 : ℝ) ^ (2 * k) := by positivity
  have h1k : 0 < 1 - k := by linarith only [hk1]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_lt_comm₀ hpos h1k]
  have hexp : 1 + Real.log 2 * (2 * k) ≤ (2 : ℝ) ^ (2 * k) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [Real.add_one_le_exp (Real.log 2 * (2 * k))]
  rw [inv_lt_iff_one_lt_mul₀ h1k]
  have hmul : (1 + Real.log 2 * (2 * k)) * (1 - k) ≤ (2 : ℝ) ^ (2 * k) * (1 - k) :=
    mul_le_mul_of_nonneg_right hexp h1k.le
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hfac : 0 < 2 * Real.log 2 - 1 - 2 * k * Real.log 2 := by
    nlinarith only [hk1, hlog2, hlog2_lt]
  have hprod : 0 < k * (2 * Real.log 2 - 1 - 2 * k * Real.log 2) := mul_pos hk0 hfac
  have hid : (1 + Real.log 2 * (2 * k)) * (1 - k) =
      1 + k * (2 * Real.log 2 - 1 - 2 * k * Real.log 2) := by ring
  linarith only [hmul, hprod, hid]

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
  split_ifs
  · exact_mod_cast ZMod.natCast_zmod_val a
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

public lemma abs_signedRep {M : ℕ} [NeZero M] (a : ZMod M) :
    |signedRep a| = (min a.val (M - a.val) : ℤ) := by
  have hlt : a.val < M := ZMod.val_lt a
  dsimp only [signedRep]
  split_ifs with h
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · rw [abs_of_neg (by omega)]; omega

public lemma min_val_le_abs_of_intCast {M : ℕ} [NeZero M] {a : ZMod M} {k : ℤ}
    (hk : (k : ZMod M) = a) : (min a.val (M - a.val) : ℤ) ≤ |k| := by
  have hlt : a.val < M := ZMod.val_lt a
  have hmod : (k : ZMod M) = ((a.val : ℤ) : ZMod M) := by
    rw [hk, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (M : ℤ) ∣ k - (a.val : ℤ) := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  obtain ⟨q, hq⟩ := hdvd
  have hk_eq : k = (a.val : ℤ) + (M : ℤ) * q := by linarith
  have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · rcases lt_or_eq_of_le (show q ≤ -1 by omega) with hq2 | rfl
    · have : k ≤ (a.val : ℤ) - 2 * (M : ℤ) := by nlinarith
      have : |k| ≥ (M : ℤ) := le_trans (by omega) (neg_le_abs k)
      omega
    · rw [hk_eq]
      have : (a.val : ℤ) + (M : ℤ) * (-1) = -((M - a.val : ℕ) : ℤ) := by omega
      rw [this, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · rw [hk_eq, mul_zero, add_zero, abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · have : k ≥ (M : ℤ) := by nlinarith
    have : |k| ≥ (M : ℤ) := le_trans this (le_abs_self k)
    omega

/-- Circle distance `min(a.val, M - a.val) / M` on `ZMod M`. -/
@[expose] public noncomputable def torusNorm {M : ℕ} (a : ZMod M) : ℝ :=
  ((min a.val (M - a.val) : ℕ) : ℝ) / (M : ℝ)

public lemma torusNorm_nonneg {M : ℕ} (a : ZMod M) : 0 ≤ torusNorm a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

public lemma torusNorm_zero {M : ℕ} : torusNorm (0 : ZMod M) = 0 := by
  simp only [torusNorm, ZMod.val_zero, Nat.sub_zero, Nat.zero_min, Nat.cast_zero, zero_div]

public lemma torusNorm_le_half {M : ℕ} [NeZero M] (a : ZMod M) : torusNorm a ≤ 1 / 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlt : a.val < M := ZMod.val_lt a
  rw [torusNorm, div_le_div_iff₀ hM (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast (show min a.val (M - a.val) * 2 ≤ 1 * M by omega)

public lemma torusNorm_eq_abs_signedRep {M : ℕ} [NeZero M] (a : ZMod M) :
    torusNorm a = |(signedRep a : ℝ)| / (M : ℝ) := by
  dsimp only [torusNorm]
  congr 1
  have h : |signedRep a| = ((min a.val (M - a.val) : ℕ) : ℤ) := by
    rw [abs_signedRep a, Nat.cast_min, Nat.cast_sub (ZMod.val_lt a).le]
  have hcast : ((|signedRep a| : ℤ) : ℝ) = (((min a.val (M - a.val) : ℕ) : ℤ) : ℝ) :=
    congrArg Int.cast h
  rw [Int.cast_abs, Int.cast_natCast] at hcast
  exact hcast.symm

public lemma torusNorm_le_of_intCast {M : ℕ} [NeZero M] {a : ZMod M} {k : ℤ}
    (hk : (k : ZMod M) = a) : torusNorm a ≤ |(k : ℝ)| / (M : ℝ) := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  dsimp only [torusNorm]
  refine div_le_div_of_nonneg_right ?_ hM.le
  have h : ((min a.val (M - a.val) : ℕ) : ℤ) ≤ |k| := by
    rw [Nat.cast_min, Nat.cast_sub (ZMod.val_lt a).le]
    exact min_val_le_abs_of_intCast hk
  have hcast : (((min a.val (M - a.val) : ℕ) : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs, Int.cast_natCast] at hcast
  exact hcast

public lemma torusNorm_neg {M : ℕ} [NeZero M] (a : ZMod M) : torusNorm (-a) = torusNorm a := by
  have hle : ∀ b : ZMod M, torusNorm (-b) ≤ torusNorm b := fun b => by
    have hk : ((-signedRep b : ℤ) : ZMod M) = -b := by rw [Int.cast_neg, intCast_signedRep]
    calc torusNorm (-b) ≤ |((-signedRep b : ℤ) : ℝ)| / (M : ℝ) := torusNorm_le_of_intCast hk
      _ = |(signedRep b : ℝ)| / (M : ℝ) := by rw [Int.cast_neg, abs_neg]
      _ = torusNorm b := (torusNorm_eq_abs_signedRep b).symm
  exact le_antisymm (hle a) (by simpa only [neg_neg] using hle (-a))

public lemma torusNorm_add_le {M : ℕ} [NeZero M] (a b : ZMod M) :
    torusNorm (a + b) ≤ torusNorm a + torusNorm b := by
  have hk : ((signedRep a + signedRep b : ℤ) : ZMod M) = a + b := by
    rw [Int.cast_add, intCast_signedRep, intCast_signedRep]
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  calc torusNorm (a + b) ≤ |((signedRep a + signedRep b : ℤ) : ℝ)| / (M : ℝ) :=
        torusNorm_le_of_intCast hk
    _ = |(signedRep a : ℝ) + (signedRep b : ℝ)| / (M : ℝ) := by rw [Int.cast_add]
    _ ≤ (|(signedRep a : ℝ)| + |(signedRep b : ℝ)|) / (M : ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) hM.le
    _ = torusNorm a + torusNorm b := by
        rw [add_div, torusNorm_eq_abs_signedRep, torusNorm_eq_abs_signedRep]

public lemma torusNorm_sub_le {M : ℕ} [NeZero M] (a b : ZMod M) :
    torusNorm (a - b) ≤ torusNorm a + torusNorm b := by
  rw [sub_eq_add_neg]
  exact (torusNorm_add_le a (-b)).trans (by rw [torusNorm_neg])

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
    (0 : Vec n M) ∈ bohr Γ ρ := by
  rw [mem_bohr]
  intro γ _
  rw [innerG_zero_right, torusNorm_zero]
  exact hρ

public lemma bohr_nonempty {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohr Γ ρ).Nonempty := ⟨0, zero_mem_bohr Γ hρ⟩

public lemma neg_mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ : ℝ} {x : Vec n M}
    (hx : x ∈ bohr Γ ρ) : -x ∈ bohr Γ ρ := by
  rw [mem_bohr] at hx ⊢
  intro γ hγ
  rw [innerG_neg_right, torusNorm_neg]
  exact hx γ hγ

public lemma add_mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ₁ ρ₂ : ℝ} {x y : Vec n M}
    (hx : x ∈ bohr Γ ρ₁) (hy : y ∈ bohr Γ ρ₂) : x + y ∈ bohr Γ (ρ₁ + ρ₂) := by
  rw [mem_bohr] at hx hy ⊢
  intro γ hγ
  rw [innerG_add_right]
  exact (torusNorm_add_le _ _).trans (add_le_add (hx γ hγ) (hy γ hγ))

public lemma sub_mem_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ₁ ρ₂ : ℝ} {x y : Vec n M}
    (hx : x ∈ bohr Γ ρ₁) (hy : y ∈ bohr Γ ρ₂) : x - y ∈ bohr Γ (ρ₁ + ρ₂) := by
  rw [sub_eq_add_neg]
  exact add_mem_bohr hx (neg_mem_bohr hy)

public lemma bohr_mono {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M)) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    bohr Γ ρ₁ ⊆ bohr Γ ρ₂ := fun _ hx => mem_bohr.mpr fun γ hγ => (mem_bohr.mp hx γ hγ).trans h

public lemma bohr_antitone {n M : ℕ} [NeZero M] {Γ₁ Γ₂ : Finset (Vec n M)} (h : Γ₁ ⊆ Γ₂) (ρ : ℝ) :
    bohr Γ₂ ρ ⊆ bohr Γ₁ ρ := fun _ hx => mem_bohr.mpr fun γ hγ => mem_bohr.mp hx γ (h hγ)

public lemma bohr_empty {n M : ℕ} [NeZero M] (ρ : ℝ) : bohr (∅ : Finset (Vec n M)) ρ = univ := by
  ext x
  simp only [mem_bohr, notMem_empty, IsEmpty.forall_iff, implies_true, mem_univ]

public lemma isRegularBohr_empty {n M : ℕ} [NeZero M] {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) :
    IsRegularBohr (∅ : Finset (Vec n M)) ρ := by
  refine ⟨h0, h1, fun κ _ => ?_⟩
  simp only [bohr_empty, sub_self, abs_zero, card_empty, Nat.cast_zero, mul_zero, zero_mul, le_refl]

private lemma torusNorm_sub_le_inv_of_div_eq {M Q : ℕ} [NeZero M] (hQ : 0 < Q)
    {u v : ZMod M} (heq : (Q * u.val) / M = (Q * v.val) / M) :
    torusNorm (u - v) ≤ 1 / (Q : ℝ) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hbd : ∀ c : ℕ, (Q * c) / M = (Q * u.val) / M →
      (((Q * u.val) / M : ℕ) : ℤ) * (M : ℤ) ≤ (Q : ℤ) * (c : ℤ) ∧
        (Q : ℤ) * (c : ℤ) < (((Q * u.val) / M : ℕ) : ℤ) * (M : ℤ) + (M : ℤ) := by
    intro c hc
    have h1 : ((Q * c) / M) * M ≤ Q * c := Nat.div_mul_le_self _ _
    have h2 : Q * c < ((Q * c) / M + 1) * M := by linarith [Nat.lt_div_mul_add hM_pos (a := Q * c)]
    rw [hc] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast (by linarith : Q * c < (Q * u.val / M) * M + M)⟩
  obtain ⟨ha1, ha2⟩ := hbd u.val rfl
  obtain ⟨hb1, hb2⟩ := hbd v.val heq.symm
  let d : ℤ := (u.val : ℤ) - (v.val : ℤ)
  have hdiff_int : |(Q : ℤ) * d| < (M : ℤ) := by
    rw [show (Q : ℤ) * d = (Q : ℤ) * (u.val : ℤ) - (Q : ℤ) * (v.val : ℤ) by dsimp only [d]; ring,
      abs_lt]
    constructor <;> omega
  have hcast : (d : ZMod M) = u - v := by
    simp only [d, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiff_r : (Q : ℝ) * |(d : ℝ)| ≤ (M : ℝ) := by
    have h1 : |((Q : ℤ) * d : ℝ)| ≤ (M : ℝ) := by
      have hlt : ((|(Q : ℤ) * d| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdiff_int.le
      simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast] using hlt
    rwa [abs_mul, abs_of_pos (Nat.cast_pos.mpr hQ)] at h1
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  exact (torusNorm_le_of_intCast hcast).trans ((div_le_div_iff₀ hM_r hQ_r).mpr (by linarith))

/-- Dirichlet pigeonhole volume lower bound for Bohr sets: `|G| · (ρ / 2) ^ d ≤ |B(Γ, ρ)|`. -/
public lemma card_bohr_ge_dirichlet {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ((M : ℝ) ^ n) * (ρ / 2) ^ Γ.card ≤ ((bohr Γ ρ).card : ℝ) := by
  classical
  let Q : ℕ := Nat.ceil (1 / ρ)
  have hQ_ge : 1 / ρ ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q := by
    have : (1 : ℝ) < 1 / ρ := by rw [one_lt_div hρ0]; linarith
    exact_mod_cast lt_trans zero_lt_one (lt_of_lt_of_le this hQ_ge)
  have hQ_le : (Q : ℝ) ≤ 2 / ρ := by
    have h1 : (1 : ℝ) ≤ 1 / ρ := by rw [one_le_div hρ0]; linarith
    have h2 : 1 / ρ + 1 / ρ = 2 / ρ := by ring
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ρ by positivity)]
  let φ : Vec n M → (Γ → Fin Q) := fun x γ =>
    ⟨(Q * (innerG γ.val x).val) / M, Nat.div_lt_of_lt_mul
      (by rw [mul_comm M Q]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hQ_pos)⟩
  have hsum : ∑ y : Γ → Fin Q, (univ.filter fun x => φ x = y).card = M ^ n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Vec n M)))
      (t := (univ : Finset (Γ → Fin Q))) (f := φ) (fun _ _ => mem_univ _)
    rw [card_univ, card_vec] at hpart; exact hpart.symm
  have hcard_cod : Fintype.card (Γ → Fin Q) = Q ^ Γ.card := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨y₀, _, hy₀⟩ := exists_le_of_sum_le (s := (univ : Finset (Γ → Fin Q)))
    (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by rw [hcard_cod]; exact pow_pos hQ_pos _)))
    (f := fun _ => ((M : ℝ) ^ n) / ((Q : ℝ) ^ Γ.card))
    (g := fun y => ((univ.filter fun x => φ x = y).card : ℝ)) (by
      rw [sum_const, card_univ, hcard_cod, nsmul_eq_mul, Nat.cast_pow,
        mul_div_cancel₀ _ (by positivity)]
      exact_mod_cast hsum.ge)
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
    (show 0 < (univ.filter fun x => φ x = y₀).card by
      exact_mod_cast lt_of_lt_of_le (show (0 : ℝ) < ((M : ℝ) ^ n) / ((Q : ℝ) ^ Γ.card) by
        positivity) hy₀)
  have hsub : (univ.filter fun x => φ x = y₀).image (fun x => x - x₀) ⊆ bohr Γ ρ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [mem_bohr]; intro γ hγ
    have heq : (Q * (innerG γ x).val) / M = (Q * (innerG γ x₀).val) / M :=
      congrArg Fin.val (congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hx₀).2.symm) ⟨γ, hγ⟩)
    rw [innerG_sub_right]
    exact (torusNorm_sub_le_inv_of_div_eq hQ_pos heq).trans
      ((div_le_iff₀ (Nat.cast_pos.mpr hQ_pos)).mpr (by linarith [(div_le_iff₀ hρ0).mp hQ_ge]))
  have hcard_le : ((univ.filter fun x => φ x = y₀).card : ℝ) ≤ ((bohr Γ ρ).card : ℝ) := by
    have hle := card_le_card hsub
    rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at hle
    exact_mod_cast hle
  have hrho_le : ρ / 2 ≤ 1 / (Q : ℝ) :=
    (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hQ_pos)).mpr
      (by linarith [(le_div_iff₀ hρ0).mp hQ_le])
  calc ((M : ℝ) ^ n) * (ρ / 2) ^ Γ.card
      ≤ ((M : ℝ) ^ n) * (1 / (Q : ℝ)) ^ Γ.card := by gcongr
    _ = ((M : ℝ) ^ n) / ((Q : ℝ) ^ Γ.card) := by rw [one_div_pow, mul_one_div]
    _ ≤ ((bohr Γ ρ).card : ℝ) := hy₀.trans hcard_le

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
  classical
  let R : ℝ := ρ * (M : ℝ)
  let φ : Vec n M → (Γ → Fin 4) := fun x γ => fourBin R (signedRep (innerG γ.val x))
  have hpart := Finset.card_eq_sum_card_fiberwise (s := bohr Γ ρ)
    (t := (univ : Finset (Γ → Fin 4))) (f := φ) (fun _ _ => mem_univ _)
  have hfib : ∀ y : Γ → Fin 4,
      ((bohr Γ ρ).filter fun x => φ x = y).card ≤ (bohr Γ (ρ / 2)).card := by
    intro y
    rcases ((bohr Γ ρ).filter fun x => φ x = y).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, card_empty]; exact Nat.zero_le _
    · have hsub : ((bohr Γ ρ).filter fun x => φ x = y).image (fun x => x - x₀) ⊆
          bohr Γ (ρ / 2) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        rw [mem_bohr]; intro γ hγ
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
        have hbd : ∀ u ∈ bohr Γ ρ, |(signedRep (innerG γ u) : ℝ)| ≤ R := fun u hu => by
          have h := (mem_bohr.mp hu) γ hγ
          rwa [torusNorm_eq_abs_signedRep, div_le_iff₀ hM_pos] at h
        have hdiff := abs_sub_le_half_of_fourBin_eq (hbd x (mem_filter.mp hx).1)
          (hbd x₀ (mem_filter.mp hx₀).1)
          (congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hx₀).2.symm) ⟨γ, hγ⟩)
        have hcast : ((signedRep (innerG γ x) - signedRep (innerG γ x₀) : ℤ) : ZMod M) =
            innerG γ (x - x₀) := by
          rw [innerG_sub_right, Int.cast_sub, intCast_signedRep, intCast_signedRep]
        calc torusNorm (innerG γ (x - x₀))
            ≤ |((signedRep (innerG γ x) - signedRep (innerG γ x₀) : ℤ) : ℝ)| / (M : ℝ) :=
              torusNorm_le_of_intCast hcast
          _ = |(signedRep (innerG γ x) : ℝ) - (signedRep (innerG γ x₀) : ℝ)| / (M : ℝ) := by
              rw [Int.cast_sub]
          _ ≤ (R / 2) / (M : ℝ) := div_le_div_of_nonneg_right hdiff hM_pos.le
          _ = ρ / 2 := by dsimp only [R]; field_simp [hM_pos.ne']
      calc ((bohr Γ ρ).filter fun x => φ x = y).card
          = (((bohr Γ ρ).filter fun x => φ x = y).image (fun x => x - x₀)).card :=
            (card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)).symm
        _ ≤ (bohr Γ (ρ / 2)).card := card_le_card hsub
  have hnat : (bohr Γ ρ).card ≤ 4 ^ Γ.card * (bohr Γ (ρ / 2)).card := by
    rw [hpart]
    calc ∑ y : Γ → Fin 4, ((bohr Γ ρ).filter fun x => φ x = y).card
        ≤ ∑ _y : Γ → Fin 4, (bohr Γ (ρ / 2)).card := sum_le_sum fun y _ => hfib y
      _ = 4 ^ Γ.card * (bohr Γ (ρ / 2)).card := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
            smul_eq_mul]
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
    · have hsum_nn : 0 ≤ ∑ i ∈ s, (b i - a i) :=
        sum_nonneg fun i hi => sub_nonneg.mpr (hab i hi)
      linarith
    · obtain ⟨i₀, hi₀s, ha₀, hb₀⟩ := hcov R ⟨hLR.le, le_rfl⟩
      have hcov' : ∀ x ∈ Set.Icc L (a i₀), ∃ i ∈ s.erase i₀, a i < x ∧ x < b i := by
        intro x hx
        obtain ⟨i, his, hai, hbi⟩ := hcov x ⟨hx.1, hx.2.trans ha₀.le⟩
        have hne : i ≠ i₀ := by rintro rfl; linarith [hx.2]
        exact ⟨i, mem_erase.mpr ⟨hne, his⟩, hai, hbi⟩
      have hih := ih (s.erase i₀) (erase_ssubset hi₀s)
        (fun i hi => hab i (mem_of_mem_erase hi)) L (a i₀) hcov'
      have hsplit : ∑ i ∈ s, (b i - a i) = (b i₀ - a i₀) + ∑ i ∈ s.erase i₀, (b i - a i) :=
        (add_sum_erase s (fun i => b i - a i) hi₀s).symm
      linarith

private lemma sum_monotone_sub_le_of_chain {f : ℝ → ℝ} (hf : Monotone f) {L R : ℝ} (hLR : L ≤ R)
    (l : List (ℝ × ℝ))
    (hbounds : ∀ p ∈ l, L ≤ p.fst ∧ p.fst ≤ p.snd ∧ p.snd ≤ R)
    (hchain : l.Pairwise fun p q => p.snd ≤ q.fst) :
    (l.map fun p => f p.snd - f p.fst).sum ≤ f R - f L := by
  induction l generalizing L with
  | nil => simp only [List.map_nil, List.sum_nil]; linarith [hf hLR]
  | cons p tl ih =>
    rw [List.map_cons, List.sum_cons]
    have hp := hbounds p (List.mem_cons_self ..)
    have hpair := List.pairwise_cons.mp hchain
    have hih := ih hp.right.right
      (fun q hq => ⟨hpair.left q hq, (hbounds q (List.mem_cons_of_mem p hq)).right⟩)
      hpair.right
    linarith [hf hp.left]

private def evenSublist {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenSublist xs

private def oddSublist {α : Type*} : List α → List α
  | [] => []
  | _ :: xs => evenSublist xs

private lemma mem_evenSublist {α : Type*} {l : List α} {x : α} (hx : x ∈ evenSublist l) :
    x ∈ l := by
  match l with
  | [] => simp only [evenSublist, List.not_mem_nil] at hx
  | [a] => simpa only [evenSublist] using hx
  | a :: b :: xs =>
    simp only [evenSublist, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_evenSublist hx))

private lemma mem_oddSublist {α : Type*} {l : List α} {x : α} (hx : x ∈ oddSublist l) :
    x ∈ l := by
  match l with
  | [] => simp only [oddSublist, List.not_mem_nil] at hx
  | a :: xs => exact List.mem_cons_of_mem a (mem_evenSublist hx)

private lemma split_sum_even_odd (g : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) :
    ((evenSublist l).map g).sum + ((oddSublist l).map g).sum = (l.map g).sum := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    match l with
    | [] => simp only [evenSublist, oddSublist, List.map_nil, List.sum_nil, add_zero]
    | [a] => simp only [evenSublist, oddSublist, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    | a :: b :: xs =>
      simp only [evenSublist, oddSublist, List.map_cons, List.sum_cons]
      have hsub := ih (b :: xs).length
        (by simp only [List.length_cons] at hlen ⊢; omega) (b :: xs) rfl
      simp only [oddSublist, List.map_cons, List.sum_cons] at hsub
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
    {ρ₀ t κ : ℝ} (hρ₀0 : 0 < ρ₀) (hρ : 0 < (2 : ℝ) ^ t * ρ₀)
    (hκ_pos : 0 < |κ|) (hκ_le : |κ| ≤ 1 / (100 * (Γ.card : ℝ))) (hle100 : |κ| ≤ 1 / 100)
    (hκ_gt : 100 * (Γ.card : ℝ) * |κ| * ((bohr Γ ((2 : ℝ) ^ t * ρ₀)).card : ℝ) <
      |((bohr Γ ((1 + κ) * ((2 : ℝ) ^ t * ρ₀))).card : ℝ) -
        ((bohr Γ ((2 : ℝ) ^ t * ρ₀)).card : ℝ)|) :
    let f : ℝ → ℝ := fun u => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)
    50 * (Γ.card : ℝ) * (2 * |κ|) < f (t + 2 * |κ|) - f (t - 2 * |κ|) := by
  intro f
  set d : ℕ := Γ.card
  set ρ : ℝ := (2 : ℝ) ^ t * ρ₀
  set s : ℝ := 2 * |κ|
  have hf_mono : Monotone f := logb_card_bohr_monotone Γ hρ₀0
  have hcardρ_pos : (0 : ℝ) < ((bohr Γ ρ).card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hρ.le).card_pos
  have hpow_add : (2 : ℝ) ^ (t + s) * ρ₀ = (2 : ℝ) ^ s * ρ := by
    dsimp only [ρ]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  have hpow_sub : (2 : ℝ) ^ (t - s) * ρ₀ = (2 : ℝ) ^ (-s) * ρ := by
    dsimp only [ρ]
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  rcases le_or_gt 0 κ with hκ0 | hκ0
  · have habs : |κ| = κ := abs_of_nonneg hκ0
    have hcard_ge : ((bohr Γ ρ).card : ℝ) ≤ ((bohr Γ ((1 + κ) * ρ)).card : ℝ) := by
      exact_mod_cast card_le_card (bohr_mono Γ (by nlinarith only [hκ0, hρ]))
    rw [abs_of_nonneg (sub_nonneg.mpr hcard_ge), habs] at hκ_gt
    have hrad : (1 + κ) * ρ ≤ (2 : ℝ) ^ s * ρ := mul_le_mul_of_nonneg_right
      (by
        dsimp only [s]
        rw [habs]
        linarith only [two_rpow_gt_one_add (by rwa [← habs] : 0 < κ)]) hρ.le
    have hcard2 : ((bohr Γ ((1 + κ) * ρ)).card : ℝ) ≤
        ((bohr Γ ((2 : ℝ) ^ (t + s) * ρ₀)).card : ℝ) := by
      rw [hpow_add]; exact_mod_cast card_le_card (bohr_mono Γ hrad)
    have hlt2 : (1 + 100 * (d : ℝ) * κ) * ((bohr Γ ρ).card : ℝ) <
        ((bohr Γ ((2 : ℝ) ^ (t + s) * ρ₀)).card : ℝ) :=
      lt_of_lt_of_le (by linarith only [hκ_gt]) hcard2
    have hw1 : 100 * (d : ℝ) * κ ≤ 1 := by
      rw [habs] at hκ_le
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) d) with hd0 | hdpos
      · rw [← hd0]; norm_num
      · linarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (d : ℝ))).mp hκ_le]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt2
    rw [Real.logb_mul (by positivity) hcardρ_pos.ne'] at hlog
    have hlogw := logb_two_one_add_ge (by positivity) hw1
    have hft : f (t - s) ≤ f t :=
      hf_mono (by linarith only [abs_nonneg κ, show s = 2 * |κ| from rfl])
    dsimp only [f, ρ, s] at hlog hft ⊢; rw [habs] at hlog hft ⊢; linarith only [hlog, hlogw, hft]
  · have hcard_le : ((bohr Γ ((1 + κ) * ρ)).card : ℝ) ≤ ((bohr Γ ρ).card : ℝ) := by
      exact_mod_cast card_le_card (bohr_mono Γ (by nlinarith only [hκ0, hρ]))
    rw [abs_of_nonpos (sub_nonpos.mpr hcard_le)] at hκ_gt
    have hrad : (2 : ℝ) ^ (-s) * ρ ≤ (1 + κ) * ρ := mul_le_mul_of_nonneg_right
      (by
        dsimp only [s]
        linarith only [two_rpow_neg_lt_one_sub hκ_pos hle100, abs_of_neg hκ0]) hρ.le
    have hcard2 : ((bohr Γ ((2 : ℝ) ^ (t - s) * ρ₀)).card : ℝ) ≤
        ((bohr Γ ((1 + κ) * ρ)).card : ℝ) := by
      rw [hpow_sub]; exact_mod_cast card_le_card (bohr_mono Γ hrad)
    have hlt2 : ((bohr Γ ((2 : ℝ) ^ (t - s) * ρ₀)).card : ℝ) <
        (1 - 100 * (d : ℝ) * |κ|) * ((bohr Γ ρ).card : ℝ) :=
      lt_of_le_of_lt hcard2 (by linarith only [hκ_gt])
    have hcard_ts_pos : (0 : ℝ) < ((bohr Γ ((2 : ℝ) ^ (t - s) * ρ₀)).card : ℝ) :=
      Nat.cast_pos.mpr (bohr_nonempty Γ (by positivity)).card_pos
    have hw_lt1 : 100 * (d : ℝ) * |κ| < 1 := by
      linarith only [pos_of_mul_pos_left (lt_trans hcard_ts_pos hlt2) hcardρ_pos.le]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hcard_ts_pos hlt2
    rw [Real.logb_mul (by linarith only [hw_lt1]) hcardρ_pos.ne'] at hlog
    have hlogw := neg_logb_two_one_sub_ge (by positivity) hw_lt1
    have hft : f t ≤ f (t + s) :=
      hf_mono (by linarith only [abs_nonneg κ, show s = 2 * |κ| from rfl])
    dsimp only [f, ρ, s] at hlog hft ⊢; linarith only [hlog, hlogw, hft]

private lemma two_rpow_mul_mem_Icc {ρ₀ : ℝ} (t : ℝ) (hρ₀0 : 0 < ρ₀)
    (ht1 : -1 ≤ t) (ht0 : t ≤ 0) :
    (2 : ℝ) ^ t * ρ₀ ∈ Set.Icc (ρ₀ / 2) ρ₀ :=
  ⟨calc ρ₀ / 2 = (2 : ℝ) ^ (-1 : ℝ) * ρ₀ := by
          rw [Real.rpow_neg_one, inv_eq_one_div, one_div_mul_eq_div]
      _ ≤ (2 : ℝ) ^ t * ρ₀ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1) hρ₀0.le,
   calc (2 : ℝ) ^ t * ρ₀ ≤ (2 : ℝ) ^ (0 : ℝ) * ρ₀ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht0) hρ₀0.le
      _ = ρ₀ := by rw [Real.rpow_zero, one_mul]⟩

private lemma log_jump_of_not_regular {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    (hd_pos : 0 < Γ.card) {ρ₀ t : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1 / 4)
    (ht : t ∈ Set.Icc (-(5 / 6 : ℝ)) (-(1 / 6 : ℝ)))
    (hnotreg : ¬ IsRegularBohr Γ ((2 : ℝ) ^ t * ρ₀)) :
    let f : ℝ → ℝ := fun u => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)
    ∃ p : ℝ × ℝ, -1 < p.fst ∧ p.fst < t ∧ t < p.snd ∧ p.snd < 0 ∧
      25 * (Γ.card : ℝ) * (p.snd - p.fst) < f p.snd - f p.fst := by
  intro f
  set d : ℕ := Γ.card
  set ρ : ℝ := (2 : ℝ) ^ t * ρ₀
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  obtain ⟨hρ_lo, hρ_hi⟩ := two_rpow_mul_mem_Icc t hρ₀0 (by linarith only [ht.left])
    (by linarith only [ht.right])
  dsimp only [IsRegularBohr] at hnotreg
  push Not at hnotreg
  obtain ⟨κ, hκ_le, hκ_gt⟩ := hnotreg (by linarith only [hρ₀0, hρ_lo]) (hρ_hi.trans hρ₀1)
  rw [max_eq_right hd_r] at hκ_le
  have hκ_pos : 0 < |κ| := by
    by_contra h0
    have hk0 : κ = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg κ))
    subst hk0
    simp only [add_zero, one_mul, sub_self, abs_zero, mul_zero, zero_mul,
      lt_self_iff_false] at hκ_gt
  have hle100 : |κ| ≤ 1 / 100 := hκ_le.trans
    ((div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)).mpr (by linarith only [hd_r]))
  have hjump :=
    log_jump_of_violation Γ hρ₀0 (by linarith only [hρ₀0, hρ_lo]) hκ_pos hκ_le hle100 hκ_gt
  refine ⟨(t - 2 * |κ|, t + 2 * |κ|), by linarith only [ht.left, hle100], by linarith only [hκ_pos],
    by linarith only [hκ_pos], by linarith only [ht.right, hle100], ?_⟩
  rw [show (t + 2 * |κ|) - (t - 2 * |κ|) = 2 * (2 * |κ|) by ring]
  linarith only [hjump]

private lemma evenSublist_chain_of_no_triple {S : Finset (ℝ × ℝ)}
    (hno_triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a.fst < b.fst → b.fst < c.fst → a.snd < b.snd → b.snd < c.snd → a.snd ≤ c.fst) :
    ∀ l : List (ℝ × ℝ), (∀ p ∈ l, p ∈ S) →
      (l.Pairwise fun a b => a.fst < b.fst ∧ a.snd < b.snd) →
      (evenSublist l).Pairwise fun a b => a.snd ≤ b.fst := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    intro hlS hlp
    match l with
    | [] => exact List.Pairwise.nil
    | [a] => exact List.pairwise_singleton _ a
    | a :: b :: xs =>
      simp only [evenSublist, List.pairwise_cons]
      have hp1 := List.pairwise_cons.mp hlp
      have hp2 := List.pairwise_cons.mp hp1.right
      have hab := hp1.left b (List.mem_cons_self ..)
      refine ⟨fun c hc => hno_triple a (hlS a (List.mem_cons_self ..))
        b (hlS b (List.mem_cons_of_mem a (List.mem_cons_self ..)))
        c (hlS c (List.mem_cons_of_mem a (List.mem_cons_of_mem b (mem_evenSublist hc))))
        hab.left (hp2.left c (mem_evenSublist hc)).left hab.right
        (hp2.left c (mem_evenSublist hc)).right,
        ih xs.length (by simp only [List.length_cons] at hlen; omega) xs rfl
          (fun q hq => hlS q (List.mem_cons_of_mem a (List.mem_cons_of_mem b hq))) hp2.right⟩

private lemma minimal_cover_sum_le_twice {f : ℝ → ℝ} (hf : Monotone f) {S : Finset (ℝ × ℝ)}
    (hbounds : ∀ q ∈ S, -1 < q.fst ∧ q.fst < q.snd ∧ q.snd < 0)
    (hno_sub : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬(b.fst ≤ a.fst ∧ a.snd ≤ b.snd))
    (hno_triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a.fst < b.fst → b.fst < c.fst → a.snd < b.snd → b.snd < c.snd → a.snd ≤ c.fst) :
    ∑ q ∈ S, (f q.snd - f q.fst) ≤ 2 * (f 0 - f (-1)) := by
  classical
  let r : ℝ × ℝ → ℝ × ℝ → Prop := fun a b => a.fst < b.fst ∨ (a.fst = b.fst ∧ a.snd ≤ b.snd)
  have : Std.Antisymm r := ⟨fun a b hab hba => by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩ <;>
      first | linarith | exact Prod.ext h1 (le_antisymm h2 h4)⟩
  have : Std.Total r := ⟨fun a b => by
    rcases lt_trichotomy a.fst b.fst with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.snd b.snd with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact Or.inr (Or.inl h)⟩
  have : IsTrans (ℝ × ℝ) r := ⟨fun a b c hab hbc => by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩ <;>
      first | exact Or.inl (by linarith) | exact Or.inr ⟨h1.trans h3, h2.trans h4⟩⟩
  let L : List (ℝ × ℝ) := S.sort r
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ S := fun q => Finset.mem_sort r
  have hL_strict : L.Pairwise fun a b => a.fst < b.fst ∧ a.snd < b.snd := by
    refine (List.pairwise_and_iff.mpr ⟨S.pairwise_sort r, S.sort_nodup r⟩).imp_of_mem
      fun {a b} ha hb ⟨hab, hne⟩ => ?_
    have hfst : a.fst < b.fst := by
      rcases hab with h | ⟨heq, hle⟩
      · exact h
      · exact absurd ⟨heq.symm.le, hle⟩ (hno_sub a ((hL_mem a).mp ha) b ((hL_mem b).mp hb) hne)
    have hsnd : a.snd < b.snd := by
      by_contra hge
      exact hno_sub b ((hL_mem b).mp hb) a ((hL_mem a).mp ha) hne.symm ⟨hfst.le, not_lt.mp hge⟩
    exact ⟨hfst, hsnd⟩
  have hodd_chain : (oddSublist L).Pairwise fun a b => a.snd ≤ b.fst := by
    cases hL : L with
    | nil => exact List.Pairwise.nil
    | cons a xs =>
      rw [hL] at hL_strict
      exact evenSublist_chain_of_no_triple hno_triple xs
        (fun q hq => (hL_mem q).mp (hL.symm ▸ List.mem_cons_of_mem a hq))
        (List.pairwise_cons.mp hL_strict).right
  have heven_le := sum_monotone_sub_le_of_chain hf (by norm_num : (-1 : ℝ) ≤ 0) (evenSublist L)
    (fun q hq => by
      have h := hbounds q ((hL_mem q).mp (mem_evenSublist hq))
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
    (evenSublist_chain_of_no_triple hno_triple L (fun q hq => (hL_mem q).mp hq) hL_strict)
  have hodd_le := sum_monotone_sub_le_of_chain hf (by norm_num : (-1 : ℝ) ≤ 0) (oddSublist L)
    (fun q hq => by
      have h := hbounds q ((hL_mem q).mp (mem_oddSublist hq))
      exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
    hodd_chain
  have hL_sum : (L.map fun q => f q.snd - f q.fst).sum = ∑ q ∈ S, (f q.snd - f q.fst) := by
    rw [← List.sum_toFinset _ (S.sort_nodup r)]
    congr 1; ext q; rw [List.mem_toFinset, hL_mem]
  linarith [split_sum_even_odd (fun q => f q.snd - f q.fst) L]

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
  let Good (S : Finset (ℝ × ℝ)) : Prop :=
    (∀ q ∈ S, P q) ∧ (∀ x ∈ Set.Icc L R, ∃ q ∈ S, q.fst < x ∧ x < q.snd)
  have hex_good : ∃ m : ℕ, ∃ S : Finset (ℝ × ℝ), S.card = m ∧ Good S := by
    let S₀ := F.image fun t => p t.val t.property
    refine ⟨S₀.card, S₀, rfl, fun q hq => ?_, fun x hx => ?_⟩
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hq; exact (hp t.val t.property).2.2
    · have hxU := hF hx
      simp only [Set.mem_iUnion, exists_prop] at hxU
      obtain ⟨t, htF, hxt⟩ := hxU
      exact ⟨p t.val t.property, mem_image_of_mem _ htF, hxt.1, hxt.2⟩
  obtain ⟨S, hScard, hSgood⟩ := Nat.find_spec hex_good
  have hSmin : ∀ S' : Finset (ℝ × ℝ), Good S' → S.card ≤ S'.card := fun S' hS' =>
    hScard ▸ Nat.find_min' hex_good ⟨S', rfl, hS'⟩
  refine ⟨S, hSgood.1, hSgood.2, ?_, ?_⟩
  · intro a ha b hb hne ⟨h1, h2⟩
    have hle := hSmin (S.erase a) ⟨fun q hq => hSgood.1 q (mem_of_mem_erase hq), fun x hx => by
      obtain ⟨q, hqS, hq1, hq2⟩ := hSgood.2 x hx
      by_cases hqa : q = a
      · subst hqa
        exact ⟨b, mem_erase.mpr ⟨hne.symm, hb⟩, lt_of_le_of_lt h1 hq1, lt_of_lt_of_le hq2 h2⟩
      · exact ⟨q, mem_erase.mpr ⟨hqa, hqS⟩, hq1, hq2⟩⟩
    have := card_erase_lt_of_mem ha; omega
  · intro a ha b hb c hc hab hbc has hbs
    by_contra hlt; push Not at hlt
    have hle := hSmin (S.erase b) ⟨fun q hq => hSgood.1 q (mem_of_mem_erase hq), fun x hx => by
      obtain ⟨q, hqS, hq1, hq2⟩ := hSgood.2 x hx
      by_cases hqb : q = b
      · subst hqb
        rcases lt_or_ge x a.snd with hxa | hxa
        · exact ⟨a, mem_erase.mpr ⟨fun h => by subst h; linarith, ha⟩, lt_trans hab hq1, hxa⟩
        · exact ⟨c, mem_erase.mpr ⟨fun h => by subst h; linarith, hc⟩, lt_of_lt_of_le hlt hxa,
            lt_trans hq2 hbs⟩
      · exact ⟨q, mem_erase.mpr ⟨hqb, hqS⟩, hq1, hq2⟩⟩
    have := card_erase_lt_of_mem hb; omega

/-- Bourgain existence of regular Bohr scales in `[ρ₀ / 2, ρ₀]` for `0 < ρ₀ ≤ 1 / 4`. -/
public lemma exists_isRegularBohr {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ₀ : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1 / 4) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀, IsRegularBohr Γ ρ := by
  classical
  rcases Nat.eq_zero_or_pos Γ.card with hd0 | hd_pos
  · have hΓ : Γ = ∅ := card_eq_zero.mp hd0
    subst hΓ
    exact ⟨ρ₀, ⟨by linarith, le_rfl⟩, isRegularBohr_empty hρ₀0 hρ₀1⟩
  · by_contra hno; push Not at hno
    set d : ℕ := Γ.card
    let f : ℝ → ℝ := fun u => Real.logb 2 ((bohr Γ ((2 : ℝ) ^ u * ρ₀)).card : ℝ)
    have hf_range : f 0 - f (-1) ≤ 2 * (d : ℝ) := by
      have hcard0 : (0 : ℝ) < ((bohr Γ ρ₀).card : ℝ) :=
        Nat.cast_pos.mpr (bohr_nonempty Γ hρ₀0.le).card_pos
      have hcard1 : (0 : ℝ) < ((bohr Γ (ρ₀ / 2)).card : ℝ) :=
        Nat.cast_pos.mpr (bohr_nonempty Γ (by positivity)).card_pos
      have h0 : (2 : ℝ) ^ (0 : ℝ) * ρ₀ = ρ₀ := by rw [Real.rpow_zero, one_mul]
      have h1 : (2 : ℝ) ^ (-1 : ℝ) * ρ₀ = ρ₀ / 2 := by
        rw [Real.rpow_neg_one]
        ring
      dsimp only [f]
      rw [h0, h1]
      have h4 : ((bohr Γ ρ₀).card : ℝ) ≤ (2 : ℝ) ^ (2 * d) * ((bohr Γ (ρ₀ / 2)).card : ℝ) := by
        have hle := card_bohr_le_four_pow_mul Γ ρ₀
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul] at hle
        exact hle
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard0 h4
      rw [Real.logb_mul (by positivity) hcard1.ne', Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul,
        Nat.cast_ofNat] at hlog
      linarith only [hlog]
    obtain ⟨S, hSP, hScov, hno_sub, hno_triple⟩ := exists_minimal_interval_cover
      (P := fun q => -1 < q.fst ∧ q.fst < q.snd ∧ q.snd < 0 ∧
        25 * (d : ℝ) * (q.snd - q.fst) < f q.snd - f q.fst)
      (fun t ht => by
        obtain ⟨p, h1, h2, h3, h4, h5⟩ := log_jump_of_not_regular Γ hd_pos hρ₀0 hρ₀1 ht
          (hno _ (two_rpow_mul_mem_Icc t hρ₀0 (by linarith only [ht.left])
            (by linarith only [ht.right])))
        exact ⟨p, h2, h3, h1, lt_trans h2 h3, h4, h5⟩)
    have hupper := minimal_cover_sum_le_twice (logb_card_bohr_monotone Γ hρ₀0)
      (fun q hq => ⟨(hSP q hq).1, (hSP q hq).2.1, (hSP q hq).2.2.1⟩) hno_sub hno_triple
    have hcov := sub_le_sum_length_of_cover S Prod.fst Prod.snd
      (fun q hq => (hSP q hq).2.1.le) (-(5 / 6 : ℝ)) (-(1 / 6 : ℝ)) hScov
    obtain ⟨q₀, hq₀S, _, _⟩ := hScov (-(1 / 2 : ℝ)) (by norm_num)
    have hstrict : 25 * (d : ℝ) * ∑ q ∈ S, (q.snd - q.fst) < ∑ q ∈ S, (f q.snd - f q.fst) := by
      rw [mul_sum]
      exact sum_lt_sum_of_nonempty ⟨q₀, hq₀S⟩ fun q hq => (hSP q hq).2.2.2
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith only [hf_range, hupper, hcov, hstrict, hd_r]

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
  have hBin_sub_B : Bin ⊆ B := bohr_mono Γ (by nlinarith only [hη0, hreg.left])
  have hB_sub_Bout : B ⊆ Bout := bohr_mono Γ (by nlinarith only [hη0, hreg.left])
  have hpt : ∀ x : Vec n M,
      |(if x ∈ B then (1 : ℝ) else 0) - (if x - y ∈ B then (1 : ℝ) else 0)| ≤
        if x ∈ Bout \ Bin then (1 : ℝ) else 0 := by
    intro x
    by_cases hxB : x ∈ B <;> by_cases hxyB : x - y ∈ B
    · simp only [hxB, hxyB, ite_true, sub_self, abs_zero]; split_ifs <;> norm_num
    · have hxMem : x ∈ Bout \ Bin := mem_sdiff.mpr ⟨hB_sub_Bout hxB, fun hxIn => hxyB (by
        have h1 := sub_mem_bohr hxIn hy
        rwa [show (1 - η) * ρ + η * ρ = ρ by ring] at h1)⟩
      simp only [hxB, hxyB, hxMem, ite_true, ite_false, sub_zero, abs_one, le_refl]
    · have hxOut : x ∈ Bout := by
        have h1 := add_mem_bohr hxyB hy
        rwa [sub_add_cancel, show ρ + η * ρ = (1 + η) * ρ by ring] at h1
      have hxMem : x ∈ Bout \ Bin := mem_sdiff.mpr ⟨hxOut, fun hxIn => hxB (hBin_sub_B hxIn)⟩
      simp only [hxB, hxyB, hxMem, ite_true, ite_false, zero_sub, abs_neg, abs_one, le_refl]
    · simp only [hxB, hxyB, ite_false, sub_self, abs_zero]; split_ifs <;> norm_num
  have hsum_le : ∑ x : Vec n M,
      |(if x ∈ B then (1 : ℝ) else 0) - (if x - y ∈ B then (1 : ℝ) else 0)| ≤
        ((Bout.card : ℝ) - (Bin.card : ℝ)) := by
    calc _ ≤ ∑ x : Vec n M, if x ∈ Bout \ Bin then (1 : ℝ) else 0 := sum_le_sum fun x _ => hpt x
      _ = ((Bout \ Bin).card : ℝ) := by
          simp only [sum_ite, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      _ = (Bout.card : ℝ) - (Bin.card : ℝ) := by
          rw [card_sdiff_of_subset (hBin_sub_B.trans hB_sub_Bout),
            Nat.cast_sub (card_le_card (hBin_sub_B.trans hB_sub_Bout))]
  have hpos := hreg.2.2 η (by rwa [abs_of_nonneg hη0])
  have hneg := hreg.2.2 (-η) (by rwa [abs_neg, abs_of_nonneg hη0])
  rw [abs_of_nonneg hη0] at hpos
  rw [abs_neg, abs_of_nonneg hη0, show (1 + -η) * ρ = (1 - η) * ρ by ring] at hneg
  linarith only [hsum_le, (le_abs_self _).trans hpos, (neg_le_abs _).trans hneg]

/-- Boundary-escape count bound for a regular Bohr set shifted by `y ∈ B(Γ, η ρ)`. -/
public lemma card_bohr_sdiff_shift_le {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {y : Vec n M} (hy : y ∈ bohr Γ (η * ρ)) :
    ((bohr Γ ρ).filter (fun x => x - y ∉ bohr Γ ρ)).card ≤
      200 * (Γ.card : ℝ) * η * ((bohr Γ ρ).card : ℝ) := by
  have hsym := card_bohr_symmDiff_le hreg hη0 hη1 hy
  have hle : (((bohr Γ ρ).filter (fun x => x - y ∉ bohr Γ ρ)).card : ℝ) ≤
      ∑ x : Vec n M,
        |(if x ∈ bohr Γ ρ then (1 : ℝ) else 0) - (if x - y ∈ bohr Γ ρ then (1 : ℝ) else 0)| := by
    calc (((bohr Γ ρ).filter (fun x => x - y ∉ bohr Γ ρ)).card : ℝ)
        = ∑ x : Vec n M, if x ∈ bohr Γ ρ ∧ x - y ∉ bohr Γ ρ then (1 : ℝ) else 0 := by
          simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
          congr 1; exact_mod_cast (by congr 1; ext x; simp only [mem_filter, mem_univ, true_and])
      _ ≤ _ := sum_le_sum fun x _ => by
          by_cases h1 : x ∈ bohr Γ ρ <;> by_cases h2 : x - y ∈ bohr Γ ρ <;> simp [h1, h2]
  exact hle.trans hsym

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
  simp only [indSet, sum_ite, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]

private lemma sum_indSet_shift_ge {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)))
    (A : Finset (Vec n M)) {u : Vec n M} (hu : u ∈ bohr Γ (η * ρ)) :
    ((A ∩ bohr Γ ρ).card : ℝ) - 200 * (Γ.card : ℝ) * η * ((bohr Γ ρ).card : ℝ) ≤
      ∑ x ∈ bohr Γ ρ, indSet A (x + u) := by
  classical
  let B₀ := bohr Γ ρ
  have hA0 : ((A ∩ B₀).card : ℝ) = ∑ x : Vec n M, indSet A x * indSet B₀ x := by
    have : (A ∩ B₀).card = (univ.filter fun x => x ∈ A ∧ x ∈ B₀).card := by
      congr 1; ext x; simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [this]
    calc (((univ.filter fun x => x ∈ A ∧ x ∈ B₀).card : ℕ) : ℝ)
        = ∑ x : Vec n M, if x ∈ A ∧ x ∈ B₀ then (1 : ℝ) else 0 := by
          simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      _ = ∑ x : Vec n M, indSet A x * indSet B₀ x := sum_congr rfl fun x _ => by
          dsimp only [indSet]; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B₀ <;> simp [h1, h2]
  have hAu : ∑ x ∈ B₀, indSet A (x + u) = ∑ y : Vec n M, indSet A y * indSet B₀ (y - u) := by
    calc ∑ x ∈ B₀, indSet A (x + u)
        = ∑ x : Vec n M, indSet A (x + u) * indSet B₀ x := by
          have : ∀ x : Vec n M, indSet A (x + u) * indSet B₀ x =
              if x ∈ B₀ then indSet A (x + u) else 0 := fun x => by
            dsimp only [indSet]; split_ifs <;> ring
          simp_rw [this]; simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]
      _ = ∑ y : Vec n M, indSet A y * indSet B₀ (y - u) :=
          Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => by
            change indSet A (x + u) * indSet B₀ x = indSet A (x + u) * indSet B₀ ((x + u) - u)
            rw [add_sub_cancel_right]
  have hdiff : ((A ∩ B₀).card : ℝ) - ∑ x ∈ B₀, indSet A (x + u) ≤
      200 * (Γ.card : ℝ) * η * (B₀.card : ℝ) := by
    rw [hA0, hAu, ← sum_sub_distrib]
    calc ∑ y : Vec n M, (indSet A y * indSet B₀ y - indSet A y * indSet B₀ (y - u))
        ≤ ∑ y : Vec n M, |indSet B₀ y - indSet B₀ (y - u)| := sum_le_sum fun y _ => by
          rw [show indSet A y * indSet B₀ y - indSet A y * indSet B₀ (y - u) =
            indSet A y * (indSet B₀ y - indSet B₀ (y - u)) by ring]
          calc indSet A y * (indSet B₀ y - indSet B₀ (y - u))
              ≤ indSet A y * |indSet B₀ y - indSet B₀ (y - u)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (indSet_nonneg A y)
            _ ≤ 1 * |indSet B₀ y - indSet B₀ (y - u)| :=
                mul_le_mul_of_nonneg_right (indSet_le_one A y) (abs_nonneg _)
            _ = |indSet B₀ y - indSet B₀ (y - u)| := one_mul _
      _ ≤ 200 * (Γ.card : ℝ) * η * (B₀.card : ℝ) := by
          simpa only [indSet] using card_bohr_symmDiff_le hreg hη0 hη1 hu
  linarith only [hdiff]

/-- Regular Bohr averaging lower bound on shifted densities of `A` along `Bsub ⊆ B(Γ, η ρ)`. -/
public lemma avg_inter_shift_bohr {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)))
    {A Bsub : Finset (Vec n M)} (hBsub : Bsub.Nonempty) (hsub : Bsub ⊆ bohr Γ (η * ρ)) :
    ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ) - 200 * (Γ.card : ℝ) * η ≤
      (1 / ((bohr Γ ρ).card : ℝ)) *
        ∑ x₀ ∈ bohr Γ ρ, ((A ∩ Bsub.image (· + x₀)).card : ℝ) / (Bsub.card : ℝ) := by
  classical
  let B₀ := bohr Γ ρ
  have hB₀_pos : (0 : ℝ) < (B₀.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hreg.left.le).card_pos
  have hBsub_pos : (0 : ℝ) < (Bsub.card : ℝ) := Nat.cast_pos.mpr hBsub.card_pos
  have hdouble : ∑ x₀ ∈ B₀, ((A ∩ Bsub.image (· + x₀)).card : ℝ) =
      ∑ u ∈ Bsub, ∑ x ∈ B₀, indSet A (x + u) := by
    rw [sum_comm]
    refine sum_congr rfl fun x₀ _ => ?_
    have hbi : (A ∩ Bsub.image (· + x₀)).card = (Bsub.filter fun u => x₀ + u ∈ A).card := by
      refine Finset.card_bij (fun y _ => y - x₀) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
      · intro y hy
        obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
        obtain ⟨u, huB, rfl⟩ := mem_image.mp hyB
        rw [add_sub_cancel_right]
        exact mem_filter.mpr ⟨huB, by rwa [add_comm]⟩
      · intro u hu
        obtain ⟨huB, huA⟩ := mem_filter.mp hu
        exact ⟨u + x₀, mem_inter.mpr ⟨by rwa [add_comm], mem_image_of_mem _ huB⟩,
          add_sub_cancel_right u x₀⟩
    rw [hbi]
    simp only [indSet, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  have hsum_ge : (Bsub.card : ℝ) * (((A ∩ B₀).card : ℝ) - 200 * (Γ.card : ℝ) * η * (B₀.card : ℝ)) ≤
      ∑ x₀ ∈ B₀, ((A ∩ Bsub.image (· + x₀)).card : ℝ) := by
    rw [hdouble]
    calc _ = ∑ _u ∈ Bsub, (((A ∩ B₀).card : ℝ) - 200 * (Γ.card : ℝ) * η * (B₀.card : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Bsub, ∑ x ∈ B₀, indSet A (x + u) :=
            sum_le_sum fun u hu => sum_indSet_shift_ge hreg hη0 hη1 A (hsub hu)
  have hrhs_eq : (1 / (B₀.card : ℝ)) *
      ∑ x₀ ∈ B₀, ((A ∩ Bsub.image (· + x₀)).card : ℝ) / (Bsub.card : ℝ) =
      (∑ x₀ ∈ B₀, ((A ∩ Bsub.image (· + x₀)).card : ℝ)) / ((B₀.card : ℝ) * (Bsub.card : ℝ)) := by
    rw [← sum_div, one_div_mul_eq_div, div_div, mul_comm (Bsub.card : ℝ)]
  rw [hrhs_eq, le_div_iff₀ (mul_pos hB₀_pos hBsub_pos)]
  have hrew : (((A ∩ B₀).card : ℝ) / (B₀.card : ℝ) - 200 * (Γ.card : ℝ) * η) *
      ((B₀.card : ℝ) * (Bsub.card : ℝ)) =
      (Bsub.card : ℝ) * (((A ∩ B₀).card : ℝ) - 200 * (Γ.card : ℝ) * η * (B₀.card : ℝ)) := by
    rw [sub_mul, show ((A ∩ B₀).card : ℝ) / (B₀.card : ℝ) * ((B₀.card : ℝ) * (Bsub.card : ℝ)) =
      (Bsub.card : ℝ) * ((A ∩ B₀).card : ℝ) by
        rw [← mul_assoc, div_mul_cancel₀ _ hB₀_pos.ne', mul_comm]]
    ring
  rw [hrew]
  exact hsum_ge

end Cslib.Combinatorics.Additive.TorusBohr
