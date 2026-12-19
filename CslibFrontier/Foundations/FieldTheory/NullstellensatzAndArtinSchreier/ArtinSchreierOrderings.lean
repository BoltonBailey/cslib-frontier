/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.SumFourSquares

/-!
# Artin–Schreier Field Orderings and Artin Total Positivity

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of field preorderings, Zorn extension to orderings, Artin's total-positivity
sum-of-squares theorem, and concrete ordering/positivity results on `ℚ` and `RatFunc ℚ`.

## Main results

* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isFormallyReal_iff_isSemireal`: equivalence
  of `IsFormallyReal K` and `IsSemireal K` for every field `K`.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.exists_le_isOrdering_of_isPreordering`:
  Zorn extension of every field preordering to a field ordering.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.artin_schreier_exists_isOrdering_iff`:
  Artin–Schreier ordering criterion (`(∃ P, P.IsOrdering) ↔ IsSemireal K`).
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.mem_isPreordering_iff_forall_isOrdering`:
  a field preordering equals the intersection of all orderings extending it.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.artin_totally_positive_iff_isSumSq`:
  Artin's total-positivity theorem (`(∀ P, P.IsOrdering → a ∈ P) ↔ IsSumSq a`).
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.rat_and_ratFunc_artin_positivity`: unique
  ordering and Lagrange 4-squares characterization on `ℚ`, plus `IsSemireal (RatFunc ℚ)` and
  separating orderings on `RatFunc ℚ`.

## References

* E. Artin and O. Schreier (1926/1927), *Algebraische Konstruktion reeller Körper* /
  *Eine Kennzeichnung der reell abgeschlossenen Körper*, *Abh. Math. Sem. Univ. Hamburg* 5;
  E. Artin (1927), *Über die Zerlegung definiter Funktionen in Quadrate*,
  *Abh. Math. Sem. Univ. Hamburg* 5; T. Y. Lam, *Introduction to Quadratic Forms over Fields*.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.NullstellensatzAndArtinSchreier

universe u

/-- For any field `K`, being formally real (`¬ IsSumNonzeroSq 0`) is equivalent to being semireal
(`-1` is not a sum of squares). -/
theorem isFormallyReal_iff_isSemireal (K : Type u) [Field K] :
    IsFormallyReal K ↔ IsSemireal K := by
  refine ⟨fun _ => ⟨fun {s} hs h1s =>
      one_ne_zero (IsFormallyReal.eq_zero_of_add_right IsSumSq.one hs h1s)⟩,
    fun _ => IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs ha => ?_⟩
  by_contra ha0
  have hmul : 1 + s * (a⁻¹ * a⁻¹) = 0 := by
    field_simp [ha0]
    linear_combination ha
  exact IsSumSq.one_add_ne_zero (hs.mul (IsSumSq.mul_self a⁻¹)) hmul

private theorem isOrdering_of_isPreordering_of_isSpanning {K : Type u} [Field K]
    {P : Subsemiring K} (hP : P.IsPreordering) (hS : P.IsSpanning) : P.IsOrdering :=
  ⟨hS, hP.support_ne_top, fun h => by
    rcases mul_eq_zero.mp (Subsemiring.isPointed_def.mp hP.isPointed h.1 h.2) with rfl | rfl <;>
      simp⟩

private def adjoinNegSubsemiring {K : Type u} [Field K] {T : Subsemiring K}
    (hT : T.IsPreordering) (a : K) : Subsemiring K where
  carrier := {z : K | ∃ t₁ ∈ T, ∃ t₂ ∈ T, z = t₁ - a * t₂}
  zero_mem' := ⟨0, T.zero_mem, 0, T.zero_mem, by ring⟩
  one_mem' := ⟨1, T.one_mem, 0, T.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨t₁ + s₁, T.add_mem ht₁ hs₁, t₂ + s₂, T.add_mem ht₂ hs₂, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨t₁ * s₁ + a * a * (t₂ * s₂),
      T.add_mem (T.mul_mem ht₁ hs₁) (T.mul_mem (hT.mul_self_mem a) (T.mul_mem ht₂ hs₂)),
      t₁ * s₂ + t₂ * s₁, T.add_mem (T.mul_mem ht₁ hs₂) (T.mul_mem ht₂ hs₁), by ring⟩

private theorem isPreordering_adjoinNeg {K : Type u} [Field K] {T : Subsemiring K}
    (hT : T.IsPreordering) {a : K} (ha : a ∉ T) :
    (adjoinNegSubsemiring hT a).IsPreordering where
  mem_of_isSquare {_} hx := ⟨_, hT.mem_of_isSquare hx, 0, T.zero_mem, by ring⟩
  neg_one_notMem := by
    rintro ⟨t₁, ht₁, t₂, ht₂, hEq⟩
    by_cases ht₂0 : t₂ = 0
    · rw [ht₂0, mul_zero, sub_zero] at hEq
      exact hT.neg_one_notMem (hEq ▸ ht₁)
    · have ha_eq : a = (t₁ + 1) * t₂⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ ht₂0).mpr (by linear_combination hEq)
      exact ha (ha_eq ▸ T.mul_mem (T.add_mem ht₁ T.one_mem) (hT.inv_mem ht₂))

/-- **Artin–Schreier Preordering Extension Theorem (Zorn's Lemma):** every preordering `T` on a
field `K` extends to a field ordering `P ≥ T`. -/
theorem exists_le_isOrdering_of_isPreordering {K : Type u} [Field K]
    {T : Subsemiring K} (hT : T.IsPreordering) :
    ∃ P : Subsemiring K, T ≤ P ∧ P.IsOrdering := by
  let S : Set (Subsemiring K) := {U | T ≤ U ∧ U.IsPreordering}
  obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ S (fun c hcS hch y₀ hy₀ =>
    ⟨sSup c, ⟨le_sSup_of_le hy₀ (hcS hy₀).1,
      ⟨fun hx => le_sSup hy₀ ((hcS hy₀).2.mem_of_isSquare hx), fun h => by
        obtain ⟨U, hU, hmem⟩ :=
          (Subsemiring.mem_sSup_of_directedOn ⟨y₀, hy₀⟩ hch.directedOn).mp h
        exact (hcS hU).2.neg_one_notMem hmem⟩⟩, fun _ hz => le_sSup hz⟩) T ⟨le_rfl, hT⟩
  obtain ⟨hTP, hPpre⟩ := hPmax.prop
  have hPspan : P.IsSpanning := Subsemiring.isSpanning_def.mpr fun a =>
    (em (a ∈ P)).imp id fun ha =>
      let hPP' : P ≤ adjoinNegSubsemiring hPpre a := fun x hx => ⟨x, hx, 0, P.zero_mem, by ring⟩
      (hPmax.eq_of_le ⟨hTP.trans hPP', isPreordering_adjoinNeg hPpre ha⟩ hPP') ▸
        ⟨0, P.zero_mem, 1, P.one_mem, by ring⟩
  exact ⟨P, hTP, isOrdering_of_isPreordering_of_isSpanning hPpre hPspan⟩

/-- **Artin–Schreier Ordering Criterion (1926, `iff`):** a field `K` admits an ordering if and
only if `K` is semireal (`-1` is not a sum of squares). -/
theorem artin_schreier_exists_isOrdering_iff (K : Type u) [Field K] :
    (∃ P : Subsemiring K, P.IsOrdering) ↔ IsSemireal K := by
  refine ⟨fun ⟨P, hP⟩ => IsSemireal.of_not_isSumSq_neg_one fun h =>
      hP.isPreordering.neg_one_notMem (hP.isPreordering.mem_of_isSumSq h), fun _ => ?_⟩
  obtain ⟨P, _, hP⟩ := exists_le_isOrdering_of_isPreordering
    (Subsemiring.IsPreordering.of_sumSq_le (R := K) le_rfl
      (by simpa [Subsemiring.mem_sumSq] using IsSemireal.not_isSumSq_neg_one K))
  exact ⟨P, hP⟩

/-- **Preordering Intersection Theorem:** in a field `K`, any preordering `T` equals the
intersection of all field orderings `P ≥ T`. -/
theorem mem_isPreordering_iff_forall_isOrdering {K : Type u} [Field K]
    {T : Subsemiring K} (hT : T.IsPreordering) (a : K) :
    (∀ P : Subsemiring K, T ≤ P → P.IsOrdering → a ∈ P) ↔ a ∈ T := by
  refine ⟨fun hall => ?_, fun ha _ hTP _ => hTP ha⟩
  by_contra hnot
  obtain ⟨P, hsub, hP⟩ := exists_le_isOrdering_of_isPreordering (isPreordering_adjoinNeg hT hnot)
  have hTP : T ≤ P := fun x hx => hsub ⟨x, hx, 0, T.zero_mem, by ring⟩
  have hna : -a ∈ P := hsub ⟨0, T.zero_mem, 1, T.one_mem, by ring⟩
  exact hnot ((Subsemiring.isPointed_def.mp hP.isPreordering.isPointed (hall P hTP hP) hna) ▸
    T.zero_mem)

/-- **E. Artin's Exact Total-Positivity Theorem (1927, `iff`):** in a semireal field `K`, an
element `a : K` belongs to every ordering of `K` iff `a` is a sum of squares in `K`. -/
theorem artin_totally_positive_iff_isSumSq {K : Type u} [Field K] [IsSemireal K] (a : K) :
    (∀ P : Subsemiring K, P.IsOrdering → a ∈ P) ↔ IsSumSq a := by
  have hpre : (Subsemiring.sumSq K).IsPreordering :=
    Subsemiring.IsPreordering.of_sumSq_le le_rfl
      (by simpa [Subsemiring.mem_sumSq] using IsSemireal.not_isSumSq_neg_one K)
  rw [← Subsemiring.mem_sumSq, ← mem_isPreordering_iff_forall_isOrdering hpre]
  exact ⟨fun h P _ hP => h P hP, fun h P hP => h P hP.isPreordering.sumSq_le hP⟩

private theorem ratFunc_lc_sign_wellDefined {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : algebraMap (Polynomial ℚ) (RatFunc ℚ) p₁ / algebraMap (Polynomial ℚ) (RatFunc ℚ) q₁ =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p₂ / algebraMap (Polynomial ℚ) (RatFunc ℚ) q₂) :
    0 ≤ p₁.leadingCoeff * q₁.leadingCoeff ↔ 0 ≤ p₂.leadingCoeff * q₂.leadingCoeff := by
  let ι := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  have hcross : p₁ * q₂ = p₂ * q₁ :=
    hι_inj (by
      simpa only [map_mul] using (div_eq_div_iff
        (fun h0 => hq₁ (hι_inj (h0.trans (map_zero ι).symm)))
        (fun h0 => hq₂ (hι_inj (h0.trans (map_zero ι).symm)))).mp heq)
  have hlc : p₁.leadingCoeff * q₂.leadingCoeff = p₂.leadingCoeff * q₁.leadingCoeff := by
    simpa only [Polynomial.leadingCoeff_mul] using congrArg Polynomial.leadingCoeff hcross
  have hsq : (p₁.leadingCoeff * q₁.leadingCoeff) * q₂.leadingCoeff ^ 2 =
      (p₂.leadingCoeff * q₂.leadingCoeff) * q₁.leadingCoeff ^ 2 := by
    linear_combination (q₁.leadingCoeff * q₂.leadingCoeff) * hlc
  have hpos1 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₁)
  have hpos2 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₂)
  exact ⟨fun h => nonneg_of_mul_nonneg_left (hsq ▸ mul_nonneg h hpos2.le) hpos1,
    fun h => nonneg_of_mul_nonneg_left (hsq.symm ▸ mul_nonneg h hpos1.le) hpos2⟩

private theorem ratFunc_lc_sign_add {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hp₁ : 0 ≤ p₁.leadingCoeff * q₁.leadingCoeff) (hp₂ : 0 ≤ p₂.leadingCoeff * q₂.leadingCoeff) :
    0 ≤ (p₁ * q₂ + p₂ * q₁).leadingCoeff * (q₁ * q₂).leadingCoeff := by
  by_cases hp₁0 : p₁ = 0
  · subst hp₁0
    simp only [zero_mul, zero_add, Polynomial.leadingCoeff_mul]
    nlinarith [sq_nonneg q₁.leadingCoeff]
  · by_cases hp₂0 : p₂ = 0
    · subst hp₂0
      simp only [zero_mul, add_zero, Polynomial.leadingCoeff_mul]
      nlinarith [sq_nonneg q₂.leadingCoeff]
    · have hpos : ∀ {a b c : Polynomial ℚ}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
          0 ≤ a.leadingCoeff * b.leadingCoeff →
          0 < (a * c).leadingCoeff * (b * c).leadingCoeff := fun {a b c} ha hb hc hab => by
        have h1 := lt_of_le_of_ne hab (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
          (Polynomial.leadingCoeff_ne_zero.mpr hb)).symm
        have h2 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hc)
        simp only [Polynomial.leadingCoeff_mul]
        nlinarith
      have h1pos := hpos hp₁0 hq₁ hq₂ hp₁
      have h2pos := mul_comm q₂ q₁ ▸ hpos hp₂0 hq₂ hq₁ hp₂
      rcases lt_trichotomy (p₁ * q₂).degree (p₂ * q₁).degree with hlt | heq | hgt
      · exact (Polynomial.leadingCoeff_add_of_degree_lt hlt).symm ▸ h2pos.le
      · have hne : (p₁ * q₂).leadingCoeff + (p₂ * q₁).leadingCoeff ≠ 0 := fun h0 => by
          linarith [show ((p₁ * q₂).leadingCoeff + (p₂ * q₁).leadingCoeff) *
            (q₁ * q₂).leadingCoeff = 0 by rw [h0, zero_mul]]
        rw [Polynomial.leadingCoeff_add_of_degree_eq heq hne, add_mul]
        linarith
      · exact (Polynomial.leadingCoeff_add_of_degree_lt' hgt).symm ▸ h1pos.le

private theorem ratFunc_ordering_aux :
    ∃ P : Subsemiring (RatFunc ℚ), P.IsOrdering ∧
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X ∈ P := by
  let ι := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  let P : Subsemiring (RatFunc ℚ) :=
    { carrier := {r | ∃ p q : Polynomial ℚ, q ≠ 0 ∧ r = ι p / ι q ∧
        0 ≤ p.leadingCoeff * q.leadingCoeff}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl, hp₁⟩ ⟨p₂, q₂, hq₂, rfl, hp₂⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_,
          ratFunc_lc_sign_add hq₁ hq₂ hp₁ hp₂⟩
        rw [div_add_div _ _ (fun h0 => hq₁ (hι_inj (h0.trans (map_zero ι).symm)))
          (fun h0 => hq₂ (hι_inj (h0.trans (map_zero ι).symm))), map_add, map_mul, map_mul, map_mul]
        ring
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl, hp₁⟩ ⟨p₂, q₂, hq₂, rfl, hp₂⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂,
          by rw [div_mul_div_comm, map_mul, map_mul], ?_⟩
        simp only [Polynomial.leadingCoeff_mul]
        nlinarith }
  have hPspan : P.IsSpanning := Subsemiring.isSpanning_def.mpr fun r =>
    (le_total 0 (r.num.leadingCoeff * r.denom.leadingCoeff)).imp
      (fun h => ⟨r.num, r.denom, RatFunc.denom_ne_zero r, (RatFunc.num_div_denom r).symm, h⟩)
      (fun h => ⟨-r.num, r.denom, RatFunc.denom_ne_zero r,
        by rw [map_neg, neg_div, RatFunc.num_div_denom r], by
          rw [Polynomial.leadingCoeff_neg, neg_mul]
          linarith⟩)
  have hPneg1 : (-1 : RatFunc ℚ) ∉ P := fun ⟨_, _, hq, heq, hpq⟩ => by
    linarith [show (0 : ℚ) ≤ -1 by
      simpa using (ratFunc_lc_sign_wellDefined (p₁ := -1) (q₁ := 1) one_ne_zero hq
        (by simpa using heq)).mpr hpq]
  exact ⟨P, isOrdering_of_isPreordering_of_isSpanning
      (Subsemiring.IsPreordering.of_sumSq_le hPspan.sumSq_le hPneg1) hPspan,
    ⟨Polynomial.X, 1, one_ne_zero, by simp [ι], by simp⟩⟩

private theorem rat_nonneg_iff_sum_four_squares (q : ℚ) :
    0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  refine ⟨fun hq => ?_, fun ⟨a, b, c, d, h⟩ => h ▸ by positivity⟩
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  refine ⟨(a : ℚ) / q.den, (b : ℚ) / q.den, (c : ℚ) / q.den, (d : ℚ) / q.den, ?_⟩
  have hnat : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 = (q.num : ℚ) * q.den := by
    have h1 : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) = ((q.num.natAbs * q.den : ℕ) : ℚ) := by
      exact_mod_cast habcd
    push_cast at h1
    rwa [← Int.cast_natCast q.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)] at h1
  conv_lhs => rw [← Rat.num_div_den q]
  field_simp [Nat.cast_ne_zero.mpr q.den_nz]
  linarith

private theorem ratFunc_pullback_negX_ordering {P₁ : Subsemiring (RatFunc ℚ)} (hP₁ : P₁.IsOrdering)
    (hXP₁ : algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X ∈ P₁) :
    ∃ P₂ : Subsemiring (RatFunc ℚ), P₂.IsOrdering ∧
      -(algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) ∈ P₂ := by
  let ι := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  let negXPoly := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X : Polynomial ℚ)
  have hnegX_comp : negXPoly.comp negXPoly = RingHom.id (Polynomial ℚ) := by
    ext <;> simp [negXPoly]
  have hφ_inj : Function.Injective (ι.comp negXPoly) :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp <|
      Function.LeftInverse.injective (g := negXPoly) fun p => by
        simpa using RingHom.congr_fun hnegX_comp p
  let φ : RatFunc ℚ →+* RatFunc ℚ := IsFractionRing.lift hφ_inj
  have hφX : φ (ι Polynomial.X) = -(ι Polynomial.X) := by
    rw [IsFractionRing.lift_algebraMap hφ_inj]
    simp [negXPoly]
  let P₂ : Subsemiring (RatFunc ℚ) := P₁.comap φ
  have hP₂span : P₂.IsSpanning := Subsemiring.isSpanning_def.mpr fun r =>
    (Subsemiring.isSpanning_def.mp hP₁.isSpanning (φ r)).imp id fun h =>
      show φ (-r) ∈ P₁ by rwa [map_neg]
  have hP₂neg1 : (-1 : RatFunc ℚ) ∉ P₂ := fun h =>
    hP₁.isPreordering.neg_one_notMem (by simpa [P₂] using h)
  refine ⟨P₂, isOrdering_of_isPreordering_of_isSpanning
      (Subsemiring.IsPreordering.of_sumSq_le hP₂span.sumSq_le hP₂neg1) hP₂span, ?_⟩
  change φ (-(ι Polynomial.X)) ∈ P₁
  rwa [map_neg, hφX, neg_neg]

/-- **Concrete Orderings and Sum-of-Squares Positivity on `ℚ` and `ℚ(X)`:**
`ℚ` has the unique ordering `Subsemiring.nonneg ℚ` with Lagrange's 4-square characterization;
`RatFunc ℚ` is semireal and admits distinct orderings separating `X` and `-X`. -/
theorem rat_and_ratFunc_artin_positivity :
    (∀ P : Subsemiring ℚ, P.IsOrdering ↔ P = Subsemiring.nonneg ℚ) ∧
      (∀ q : ℚ, 0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ∧
      IsSemireal (RatFunc ℚ) ∧
      ∃ P₁ P₂ : Subsemiring (RatFunc ℚ),
        P₁.IsOrdering ∧ P₂.IsOrdering ∧
          algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X ∈ P₁ ∧
          -(algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) ∈ P₂ ∧ P₁ ≠ P₂ := by
  have hQord : (Subsemiring.nonneg ℚ).IsOrdering :=
    isOrdering_of_isPreordering_of_isSpanning
      ⟨fun hx => hx.nonneg, by simp⟩ (Subsemiring.IsSpanning.nonneg ℚ)
  have hQuniq : ∀ P : Subsemiring ℚ, P.IsOrdering ↔ P = Subsemiring.nonneg ℚ := fun P => by
    refine ⟨fun hP => ?_, fun h => h ▸ hQord⟩
    have h4mem : ∀ q : ℚ, 0 ≤ q → q ∈ P := fun q hq => by
      obtain ⟨a, b, c, d, rfl⟩ := (rat_nonneg_iff_sum_four_squares q).mp hq
      exact P.add_mem (P.add_mem (P.add_mem (hP.isPreordering.pow_two_mem a)
        (hP.isPreordering.pow_two_mem b)) (hP.isPreordering.pow_two_mem c))
        (hP.isPreordering.pow_two_mem d)
    ext q
    rw [Subsemiring.mem_nonneg]
    refine ⟨fun hq => ?_, h4mem q⟩
    by_contra hlt
    have hq0 :=
      Subsemiring.isPointed_def.mp hP.isPreordering.isPointed hq (h4mem (-q) (by linarith))
    linarith
  obtain ⟨P₁, hP₁, hXP₁⟩ := ratFunc_ordering_aux
  obtain ⟨P₂, hP₂, hnXP₂⟩ := ratFunc_pullback_negX_ordering hP₁ hXP₁
  have hne : P₁ ≠ P₂ := fun heq => Polynomial.X_ne_zero <|
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) <|
      (Subsemiring.isPointed_def.mp hP₁.isPreordering.isPointed hXP₁ (heq ▸ hnXP₂)).trans
        (map_zero _).symm
  exact ⟨hQuniq, rat_nonneg_iff_sum_four_squares,
    (artin_schreier_exists_isOrdering_iff (RatFunc ℚ)).mp ⟨P₁, hP₁⟩,
    P₁, P₂, hP₁, hP₂, hXP₁, hnXP₂, hne⟩

end Cslib.FieldTheory.NullstellensatzAndArtinSchreier
