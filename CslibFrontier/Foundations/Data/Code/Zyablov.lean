/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.FieldTheory.Finite.Extension

/-!
# The Zyablov bound

The inner code meets the Gilbert–Varshamov bound. Its messages belong to a field extension
whose degree is the inner dimension. The outer code is Reed–Solomon evaluated at all elements
of that extension field.

## Main definitions

* `Cslib.Code.concatenatedRateBound` optimizes the product of the inner and outer rates.

## Main results

* `Cslib.Code.exists_maximizer_concatenatedRateBound` gives a maximizing inner relative
  distance both for the Zyablov interval and for the shorter Justesen interval.
* `Cslib.Code.exists_linearConcatCode_zyablov` meets the Zyablov rate and distance bounds.
* `Cslib.Code.zyablov_bounds` and `Cslib.Code.tendsto_zyablov` give the finite-alphabet
  estimate and the large-alphabet limit of Problem 12.8.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§12.3–12.4][Roth2006]
-/

public section

namespace Cslib.Code

open Module Real

/-- Supremum of the product of the inner and outer rates over `δ ≤ θ ≤ b`.
Roth [Roth2006], (12.5) uses `b = 1 - 1/q`, and (12.12) uses the smaller endpoint where
normalized entropy reaches one half. For `δ = 0`, the factor `1 - δ / θ` is one
even at `θ = 0` by total division. -/
@[expose] noncomputable def concatenatedRateBound (q : ℕ) (δ b : ℝ) : ℝ :=
  sSup ((fun θ => (1 - qaryEntropy q θ / log q) * (1 - δ / θ)) '' Set.Icc δ b)

/-- The maximum in the concatenated rate bound is attained with both factors positive. -/
theorem exists_maximizer_concatenatedRateBound {q : ℕ} {δ b : ℝ}
    (hq : 2 ≤ q) (hδ : 0 < δ) (hδb : δ < b) (hb : b ≤ 1 - 1 / (q : ℝ)) :
    ∃ θ ∈ Set.Ioc δ b, 0 < 1 - qaryEntropy q θ / log q ∧
      concatenatedRateBound q δ b = (1 - qaryEntropy q θ / log q) * (1 - δ / θ) := by
  let f := fun θ => (1 - qaryEntropy q θ / log q) * (1 - δ / θ)
  have hc : ContinuousOn f (Set.Icc δ b) :=
    (continuous_const.sub (qaryEntropy_continuous.div_const _)).continuousOn.mul
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id
        fun _ hx => (hδ.trans_le hx.1).ne'))
  obtain ⟨θ, hθ, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hδb.le) hc
  obtain ⟨x, hδx, hxb⟩ := exists_between hδb
  have hx := hδ.trans hδx
  have hxH := qaryEntropy_strictMonoOn hq
    (show x ∈ Set.Icc 0 (1 - 1 / (q : ℝ)) from ⟨hx.le, hxb.le.trans hb⟩)
    ⟨hx.le.trans (hxb.le.trans hb), le_rfl⟩ (hxb.trans_le hb)
  have hlog := log_pos (show (1 : ℝ) < q by exact_mod_cast hq)
  have hxrate : 0 < 1 - qaryEntropy q x / log q :=
    sub_pos.mpr ((div_lt_one hlog).mpr (hxH.trans_eq (qaryEntropy_one_sub_one_div hq)))
  have hpos : 0 < f θ :=
    (mul_pos hxrate (sub_pos.mpr ((div_lt_one hx).mpr hδx))).trans_le
      (isMaxOn_iff.mp hmax x ⟨hδx.le, hxb.le⟩)
  have hθδ : δ < θ := hθ.1.lt_of_ne fun heq => by
    simp [f, ← heq, hδ.ne'] at hpos
  have hr := pos_of_mul_pos_left hpos
    (sub_nonneg.mpr ((div_le_one (hδ.trans hθδ)).mpr hθδ.le))
  refine ⟨θ, ⟨hθδ, hθ.2⟩, hr, IsGreatest.csSup_eq ⟨⟨θ, hθ, rfl⟩, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isMaxOn_iff.mp hmax y hy

/-- The Zyablov bound [Roth2006], §12.3, (12.3)–(12.5), pp. 372–373. Given a finite
field `F` of size `q` and designed relative distance `δ ∈ (0, 1 - 1/q)`, for **each**
positive inner length `n` there is a linear concatenation of length `n * N` with relative
distance strictly greater than `δ` and rate at least the real maximum (12.5). The outer
Reed–Solomon code evaluates at all `N = q ^ finrank F E` points of the extension `E`.
Thus lengths are unbounded. Rounding the inner dimension up using the stronger finite
Gilbert–Varshamov estimate avoids a limiting argument. The designed outer rate
`R = 1 - δ / θ` satisfies `θ(1 - R) = δ`, so the proof does not rely on the direction of
the inequality in the prose before (12.5). No construction time bound is claimed. -/
theorem exists_linearConcatCode_zyablov (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 - 1 / (Fintype.card F : ℝ)) {n : ℕ} (hn : 0 < n) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (enc : E →ₗ[F] (Fin n → F)) (K : ℕ),
      Function.Injective enc ∧ 0 < K ∧ K ≤ Fintype.card E ∧
      let N := Fintype.card E
      let q := Fintype.card F
      let C := linearConcatCode (fun _ => enc) (reedSolomon id K)
      concatenatedRateBound q δ (1 - 1 / q) * (n * N : ℝ) ≤ finrank F C ∧
      (⌊δ * (n * N : ℝ)⌋₊ : ℕ∞) < minDist (C : Set (E × Fin n → F)) := by
  classical
  let q := Fintype.card F
  obtain ⟨θ, ⟨hδθ, hθq⟩, hr, hmax⟩ :=
    exists_maximizer_concatenatedRateBound Fintype.one_lt_card hδ hδq le_rfl
  have hθ := hδ.trans hδθ
  let r := 1 - qaryEntropy q θ / log q
  let k := ⌈n * r⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) hr)
  obtain ⟨B, hB, hd⟩ := exists_linearCode_of_le_entropyRate F
    ⟨hθ.le, hθq⟩ (k := k) (n := n) (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hr.le))
  let : NeZero k := ⟨hk.ne'⟩
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let E := FiniteField.Extension F (ringChar F) k
  let := Fintype.ofFinite E
  have hE : finrank F E = k := FiniteField.finrank_extension F (ringChar F) k
  let e : E ≃ₗ[F] B := LinearEquiv.ofFinrankEq _ _ (hE.trans hB.symm)
  let enc := B.subtype.comp e.toLinearMap
  have hinj : Function.Injective enc := B.injective_subtype.comp e.injective
  let N := Fintype.card E
  let R := 1 - δ / θ
  let K := ⌈N * R⌉₊
  have hR : 0 < R := sub_pos.mpr ((div_lt_one hθ).mpr hδθ)
  have hNR : 0 < N * R := mul_pos (by positivity) hR
  have hK : K ≤ N := Nat.ceil_le.mpr
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  refine ⟨E, inferInstance, inferInstance, inferInstance, enc, K, hinj, Nat.ceil_pos.mpr hNR,
    hK, ?_, ?_⟩
  · rw [hmax, finrank_linearConcatCode (fun _ => hinj), hE, finrank_reedSolomon
      Function.injective_id hK, Nat.cast_mul, mul_comm _ ((n : ℝ) * _), mul_mul_mul_comm]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) hNR.le (by positivity)
  · have hdist : ∀ a b, a ≠ b → ⌊θ * n⌋₊ + 1 ≤ hammingDist (enc a) (enc b) :=
      fun a b hab => natCast_lt_minDist_iff.mp hd _ (e a).property _ (e b).property (hinj.ne hab)
    refine lt_of_lt_of_le ?_ (le_minDist_image_concat
      (le_minDist_reedSolomon (F := E) Function.injective_id K) hdist)
    rw [Nat.cast_lt, Nat.floor_lt (by positivity), Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hK,
      Nat.cast_succ]
    have hD : δ / θ * N < N - (K : ℝ) + 1 := by
      have hceil := Nat.ceil_lt_add_one hNR.le
      dsimp only [K, R] at hceil ⊢
      linarith only [hceil]
    calc δ * (n * N : ℝ)
      _ = δ / θ * N * (θ * n) := by field_simp
      _ < (N - (K : ℝ) + 1) * (θ * n) := mul_lt_mul_of_pos_right hD (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le
        (le_trans (by positivity) hD.le)

/-- Roth [Roth2006], Problem 12.8, p. 387. The finite-alphabet gap to the limiting
Zyablov rate is at most `1 / log₂ q`, written as a ratio of natural logarithms. -/
theorem zyablov_bounds {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ : 0 < δ)
    (hδq : δ ≤ 1 - 1 / (q : ℝ)) :
    concatenatedRateBound q δ (1 - 1 / q) ∈
      Set.Icc ((1 - √δ) ^ 2 - log 2 / log q) ((1 - √δ) ^ 2) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hlog := log_pos hq'
  have hb : 1 - 1 / (q : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hδ1 := hδq.trans hb
  let f := fun θ => (1 - qaryEntropy q θ / log q) * (1 - δ / θ)
  have hub : (1 - √δ) ^ 2 ∈ upperBounds (f '' Set.Icc δ (1 - 1 / q)) := by
    rintro _ ⟨θ, ⟨hδθ, hθq⟩, rfl⟩
    have hθ := hδ.trans_le hδθ
    have hθ1 := hθq.trans hb
    have hH : θ ≤ qaryEntropy q θ / log q := by
      have hprod : (q : ℝ) * θ ≤ q - 1 := by
        simpa only [mul_sub, mul_one, mul_one_div_cancel (by positivity : (q : ℝ) ≠ 0)] using
          (mul_le_mul_of_nonneg_left hθq (Nat.cast_nonneg q))
      have hl := log_le_log (by positivity) hprod
      rw [log_mul (by positivity) hθ.ne'] at hl
      rw [le_div_iff₀ hlog, qaryEntropy_eq q hθ.le hθ1,
        binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
      linarith only [mul_le_mul_of_nonneg_left hl hθ.le,
        negMulLog_nonneg (sub_nonneg.mpr hθ1) (sub_le_self 1 hθ.le)]
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hH 1)
      (sub_nonneg.mpr ((div_le_one hθ).mpr hδθ))).trans ?_
    field_simp
    nlinarith only [sq_nonneg (θ - √δ), sq_sqrt hδ.le, congrArg (θ * ·) (sq_sqrt hδ.le)]
  have hbd : BddAbove (f '' Set.Icc δ (1 - 1 / q)) := ⟨_, hub⟩
  refine ⟨?_, csSup_le (Set.Nonempty.image f (Set.nonempty_Icc.mpr hδq)) hub⟩
  have hH (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      qaryEntropy q x / log q ≤ x + log 2 / log q := by
    rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne', qaryEntropy_eq q hx hx1]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (log_le_log (sub_pos.mpr hq') (sub_le_self _ zero_le_one)) hx) binEntropy_le_log_two
  have hs := sqrt_le_one.mpr hδ1
  have hε : 0 ≤ log 2 / log q := div_nonneg (log_nonneg (by norm_num)) hlog.le
  -- Outside the allowed interval the proposed lower bound is nonpositive.
  by_cases hsq : √δ ≤ 1 - 1 / q
  · have hδs : δ ≤ √δ := le_sqrt_of_sq_le (by nlinarith)
    refine le_trans ?_ (le_csSup hbd ⟨√δ, ⟨hδs, hsq⟩, rfl⟩)
    dsimp only [f]
    rw [div_sqrt]
    nlinarith only [mul_le_mul_of_nonneg_right (hH _ (sqrt_nonneg δ) hs) (sub_nonneg.mpr hs),
      mul_nonneg (sqrt_nonneg δ) hε]
  · have h := hH _ (hδ.le.trans hδq) hb
    rw [qaryEntropy_one_sub_one_div hq, div_self hlog.ne'] at h
    refine le_trans ?_ (le_csSup hbd ⟨δ, ⟨le_rfl, hδq⟩, rfl⟩)
    simp only [div_self hδ.ne', sub_self, mul_zero]
    nlinarith [sqrt_nonneg δ]

open Filter Topology in
/-- The limiting Zyablov rate at fixed designed distance as the alphabet grows
[Roth2006], Problem 12.8, p. 387. -/
theorem tendsto_zyablov {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun q : ℕ => concatenatedRateBound q δ (1 - 1 / q)) atTop (𝓝 ((1 - √δ) ^ 2)) := by
  have hq := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hb : ∀ᶠ q : ℕ in atTop, concatenatedRateBound q δ (1 - 1 / q) ∈
      Set.Icc ((1 - √δ) ^ 2 - log 2 / log q) ((1 - √δ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2,
      hq.eventually (gt_mem_nhds (sub_pos.mpr hδ1))] with q hq' h
    exact zyablov_bounds hq' hδ (by linarith)
  have hε := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (log 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 - √δ) ^ 2)).sub hε)
    tendsto_const_nhds (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Cslib.Code
