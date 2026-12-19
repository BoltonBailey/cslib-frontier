/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.Internal
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.RestrictedAdjoint
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Hard Thresholding (IHT) and CoSaMP Geometric Contraction

Noncomputable specifications of Iterative Hard Thresholding (`hardThreshold`, `ihtStep`, `ihtIter`)
and Compressive Sampling Matching Pursuit (`cosampStep`, `cosampIter`, `cosampRho`,
`cosampNoiseStep`) with explicit finite-step geometric contraction bounds for strictly `s`-sparse
signals under bounded additive noise:

* `ihtIter_contraction`: contraction under `δ_{3s} < 1 / 2` ([BlumensathDavies2009],
  [FoucartRauhut2013]).
* `cosampIter_contraction`: contraction under `2 δ_{4s}² + 3 δ_{4s} < 1` ([NeedellTropp2009],
  [FoucartRauhut2013]).

## Main definitions

* `Cslib.CompressedSensing.hardThreshold`, `Cslib.CompressedSensing.ihtStep`,
  `Cslib.CompressedSensing.ihtIter`: hard thresholding and `IHT` iteration specification.
* `Cslib.CompressedSensing.cosampStep`, `Cslib.CompressedSensing.cosampIter`,
  `Cslib.CompressedSensing.cosampRho`, `Cslib.CompressedSensing.cosampNoiseStep`: `CoSaMP`
  iteration specification and contraction/noise parameters.

## Main results

* `Cslib.CompressedSensing.ihtIter_contraction`: `IHT` finite-step geometric contraction for
  strictly `s`-sparse signals under `δ_{3s} < 1 / 2` ([BlumensathDavies2009], [FoucartRauhut2013]).
* `Cslib.CompressedSensing.cosampIter_contraction`: `CoSaMP` finite-step geometric contraction for
  strictly `s`-sparse signals under `2 δ_{4s}² + 3 δ_{4s} < 1` ([NeedellTropp2009],
  [FoucartRauhut2013]).

## References

* [BlumensathDavies2009]
* [FoucartRauhut2013]
* [NeedellTropp2009]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset Cslib.CompressedSensing.SharpRIPInternal
open scoped BigOperators Cslib.CompressedSensing.SharpRIPInternal

/-- Hard thresholding operator `H_s(z)`: retains the canonical top-`s` coordinates of `z`. -/
@[expose] noncomputable def hardThreshold {N : ℕ} (s : ℕ) (z : Fin N → ℝ) : Fin N → ℝ :=
  restrictSupport (topSupport s z) z

/-- Single step `H_s(x + Aᵀ (y - A x))` of Iterative Hard Thresholding
([BlumensathDavies2009]). -/
@[expose] noncomputable def ihtStep {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s : ℕ) (x : Fin N → ℝ) : Fin N → ℝ :=
  hardThreshold s (x + A.transpose.mulVec (y - A.mulVec x))

/-- `t`-step `IHT` iterate starting from `0` ([BlumensathDavies2009]). -/
@[expose] noncomputable def ihtIter {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s t : ℕ) : Fin N → ℝ :=
  (ihtStep A y s)^[t] 0

private lemma restrictSupport_add {N : ℕ} (S : Finset (Fin N)) (x y : Fin N → ℝ) :
    restrictSupport S (x + y) = restrictSupport S x + restrictSupport S y := funext fun j => by
  by_cases hj : j ∈ S <;> grind [Pi.add_apply]

private lemma restrictSupport_sub {N : ℕ} (S : Finset (Fin N)) (x y : Fin N → ℝ) :
    restrictSupport S (x - y) = restrictSupport S x - restrictSupport S y := funext fun j => by
  by_cases hj : j ∈ S <;> grind [Pi.sub_apply]

private lemma restrictSupport_eq_self {N : ℕ} {S : Finset (Fin N)} {x : Fin N → ℝ}
    (hx : ∀ j, j ∉ S → x j = 0) : restrictSupport S x = x := funext fun j => by
  by_cases hj : j ∈ S <;> grind

private lemma l2Norm_sub_comm {N : ℕ} (x y : Fin N → ℝ) : l2Norm (x - y) = l2Norm (y - x) := by
  rw [← l2Norm_neg (y - x), neg_sub]

private lemma topSupport_card_le {N : ℕ} (s : ℕ) (z : Fin N → ℝ) : (topSupport s z).card ≤ s := by
  have h := (topSupport_spec s z).1
  omega

private lemma isSparse_hardThreshold {N : ℕ} (s : ℕ) (z : Fin N → ℝ) :
    IsSparse s (hardThreshold s z) :=
  isSparse_restrictSupport (topSupport_card_le s z) z

private lemma l2Norm_hardThreshold_sub_le {N s : ℕ} (z x : Fin N → ℝ)
    {S W : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hTW : topSupport s z ⊆ W) (hSW : S ⊆ W) :
    l2Norm (hardThreshold s z - x) ≤ 2 * l2Norm (restrictSupport W (z - x)) := by
  set T := topSupport s z
  have htop_sq : ∑ j ∈ S, z j ^ 2 ≤ ∑ j ∈ T, z j ^ 2 := by
    rw [← l2NormSq_restrictSupport_eq, ← l2NormSq_restrictSupport_eq, ← l2Norm_sq, ← l2Norm_sq]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) ((topSupport_spec s z).2.2.2 S hS) 2
  have hsq1 : l2NormSq (hardThreshold s z - restrictSupport W z) = ∑ j ∈ W \ T, z j ^ 2 := by
    have h := restrictSupport_union_of_disjoint (Finset.disjoint_sdiff (s := T) (t := W)) z
    rw [Finset.union_sdiff_of_subset hTW] at h
    rw [show hardThreshold s z - restrictSupport W z = -restrictSupport (W \ T) z by
        rw [hardThreshold, ← h]
        abel,
      show l2NormSq (-restrictSupport (W \ T) z) = l2NormSq (restrictSupport (W \ T) z) by
        simp only [l2NormSq, Pi.neg_apply, neg_sq],
      l2NormSq_restrictSupport_eq]
  have hsq2 : ∑ j ∈ W \ S, z j ^ 2 ≤ l2NormSq (x - restrictSupport W z) := by
    rw [Finset.sum_congr (g := fun j => (x j - restrictSupport W z j) ^ 2) rfl fun j hj => by
      obtain ⟨hjW, hjS⟩ := Finset.mem_sdiff.mp hj
      rw [hxS j hjS, restrictSupport_of_mem hjW, zero_sub, neg_sq]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hdist : l2Norm (hardThreshold s z - restrictSupport W z) ≤
      l2Norm (x - restrictSupport W z) :=
    Real.sqrt_le_sqrt (by
      linarith [Finset.sum_sdiff (f := fun j => z j ^ 2) hTW,
        Finset.sum_sdiff (f := fun j => z j ^ 2) hSW])
  have hrew : x - restrictSupport W z = -restrictSupport W (z - x) := by
    rw [restrictSupport_sub, restrictSupport_eq_self fun j hj => hxS j fun h => hj (hSW h)]
    abel
  have htri := l2Norm_add_le (hardThreshold s z - restrictSupport W z) (restrictSupport W z - x)
  rw [sub_add_sub_cancel, l2Norm_sub_comm (restrictSupport W z) x] at htri
  rw [hrew, l2Norm_neg] at hdist htri
  linarith

private lemma geom_contraction_iter {N s : ℕ} {step : (Fin N → ℝ) → Fin N → ℝ}
    {x : Fin N → ℝ} {ρ C ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C) (hε0 : 0 ≤ ε)
    (hstep : ∀ z : Fin N → ℝ, IsSparse s z →
      IsSparse s (step z) ∧ l2Norm (step z - x) ≤ ρ * l2Norm (z - x) + C * ε)
    (t : ℕ) :
    IsSparse s (step^[t] 0) ∧
      l2Norm (step^[t] 0 - x) ≤ ρ ^ t * l2Norm x + C / (1 - ρ) * ε := by
  induction t with
  | zero =>
    refine ⟨isSparse_zero, ?_⟩
    simp only [Function.iterate_zero_apply, zero_sub, l2Norm_neg, pow_zero, one_mul]
    linarith [mul_nonneg (div_nonneg hC0 (by linarith : 0 ≤ 1 - ρ)) hε0]
  | succ t ih =>
    obtain ⟨hsp, herr⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨hsp', h1⟩ := hstep (step^[t] 0) hsp
    have halg : ρ * (ρ ^ t * l2Norm x + C / (1 - ρ) * ε) + C * ε =
        ρ ^ (t + 1) * l2Norm x + C / (1 - ρ) * ε := by
      rw [pow_succ']
      field_simp [(show 1 - ρ ≠ 0 by linarith)]
      ring
    exact ⟨hsp', by nlinarith [mul_le_mul_of_nonneg_left herr hρ0]⟩

private lemma ihtStep_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (3 * s) δ) {x xCur : Fin N → ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hxCur : IsSparse s xCur) (he : l2Norm (y - A.mulVec x) ≤ ε) :
    IsSparse s (ihtStep A y s xCur) ∧
      l2Norm (ihtStep A y s xCur - x) ≤ 2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε := by
  obtain ⟨Scur, hScur, hxCurS⟩ := hxCur
  set e := y - A.mulVec x
  set z := xCur + A.transpose.mulVec (y - A.mulVec xCur)
  let W := topSupport s z ∪ S
  have hT_card : (topSupport s z).card ≤ s := topSupport_card_le s z
  have hW'_card : (W ∪ Scur).card ≤ 3 * s := by
    dsimp only [W]
    finset_card
  have hW_card : W.card ≤ 3 * s := (Finset.card_le_card Finset.subset_union_left).trans hW'_card
  have hres_split : restrictSupport W (z - x) =
      restrictSupport W ((xCur - x) - A.transpose.mulVec (A.mulVec (xCur - x))) +
        restrictSupport W (A.transpose.mulVec e) := by
    rw [← restrictSupport_add]
    congr 1
    dsimp only [z]
    rw [show y - A.mulVec xCur = e - A.mulVec (xCur - x) by
      simp only [e, Matrix.mulVec_sub]
      abel]
    simp only [Matrix.mulVec_sub]
    abel
  have h1 := l2Norm_hardThreshold_sub_le z x hS hxS Finset.subset_union_left
    Finset.subset_union_right
  have h2 := hrip.restricted_adj_sub_le W (xCur - x) ⟨W ∪ Scur, hW'_card, Finset.subset_union_left,
    fun j hj => by
      simp only [Pi.sub_apply, hxCurS j fun h => hj (Finset.mem_union_right _ h),
        hxS j fun h => hj (Finset.mem_union_left _ (Finset.mem_union_right _ h)), sub_self]⟩
  have h3 := (hrip.restricted_adj_noise_le hW_card e).trans
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  refine ⟨isSparse_hardThreshold s z, ?_⟩
  rw [ihtStep]
  linarith [hres_split ▸ l2Norm_add_le
    (restrictSupport W ((xCur - x) - A.transpose.mulVec (A.mulVec (xCur - x))))
    (restrictSupport W (A.transpose.mulVec e))]

/-- **IHT finite-step geometric contraction for strictly `s`-sparse signals (`δ_{3s} < 1 / 2`)**
([BlumensathDavies2009], [FoucartRauhut2013]): if `HasRIP A (3 * s) δ` with `δ < 1 / 2` and `x` is
strictly `s`-sparse with `‖y - A x‖₂ ≤ ε`, then each `ihtIter A y s t` is `s`-sparse and satisfies
`‖xᵗ - x‖₂ ≤ (2 δ)ᵗ ‖x‖₂ + (2 √(1 + δ) / (1 - 2 δ)) ε`. -/
theorem ihtIter_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (3 * s) δ) (hδ : δ < 1 / 2)
    {x : Fin N → ℝ} {y : Fin m → ℝ} (hx : IsSparse s x) (he : l2Norm (y - A.mulVec x) ≤ ε)
    (t : ℕ) :
    IsSparse s (ihtIter A y s t) ∧
      l2Norm (ihtIter A y s t - x) ≤
        (2 * δ) ^ t * l2Norm x + 2 * Real.sqrt (1 + δ) / (1 - 2 * δ) * ε := by
  obtain ⟨S, hS, hxS⟩ := hx
  have hδ0 : 0 ≤ δ := hrip.1
  exact geom_contraction_iter (step := ihtStep A y s) (x := x) (ρ := 2 * δ)
    (C := 2 * Real.sqrt (1 + δ)) (ε := ε)
    (by linarith) (by linarith) (by positivity) ((l2Norm_nonneg _).trans he)
    (fun _ hxCur => ihtStep_contraction hrip hS hxS hxCur he) t

open scoped Classical in
/-- Single step of `CoSaMP` ([NeedellTropp2009]): proxy support identification (`topSupport (2*s)`),
support merge, support-restricted least squares (`leastSquaresOnSupport`), and hard-threshold
pruning (`hardThreshold s`). -/
@[expose] noncomputable def cosampStep {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s : ℕ) (x : Fin N → ℝ) : Fin N → ℝ :=
  let Ω := topSupport (2 * s) (A.transpose.mulVec (y - A.mulVec x))
  let U := supportSet x ∪ Ω
  hardThreshold s (leastSquaresOnSupport A U y)

/-- `t`-step `CoSaMP` iterate starting from `0` ([NeedellTropp2009]). -/
@[expose] noncomputable def cosampIter {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s t : ℕ) : Fin N → ℝ :=
  (cosampStep A y s)^[t] 0

/-- Explicit `CoSaMP` geometric contraction rate `ρ = 2 δ (1 + δ) / (1 - δ)`. -/
@[expose] noncomputable def cosampRho (δ : ℝ) : ℝ :=
  2 * δ * (1 + δ) / (1 - δ)

/-- Explicit `CoSaMP` per-step noise factor `2 (2 + δ) √(1 + δ) / (1 - δ)`. -/
@[expose] noncomputable def cosampNoiseStep (δ : ℝ) : ℝ :=
  2 * (2 + δ) * Real.sqrt (1 + δ) / (1 - δ)

private lemma l2Norm_sdiff_topSupport_le {N k : ℕ} (g : Fin N → ℝ)
    {R : Finset (Fin N)} (hR : R.card ≤ k) :
    l2Norm (restrictSupport (R \ topSupport k g) g) ≤
      l2Norm (restrictSupport (topSupport k g \ R) g) := by
  classical
  set Ω := topSupport k g
  have hsq : ∑ j ∈ R, g j ^ 2 ≤ ∑ j ∈ Ω, g j ^ 2 := by
    rw [← l2NormSq_restrictSupport_eq, ← l2NormSq_restrictSupport_eq, ← l2Norm_sq, ← l2Norm_sq]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) ((topSupport_spec k g).2.2.2 R hR) 2
  have hs1 := Finset.sum_sdiff (f := fun j => g j ^ 2)
    (Finset.inter_subset_left (s₁ := R) (s₂ := Ω))
  have hs2 := Finset.sum_sdiff (f := fun j => g j ^ 2)
    (Finset.inter_subset_right (s₁ := R) (s₂ := Ω))
  rw [Finset.sdiff_inter_self_left] at hs1
  rw [Finset.sdiff_inter_self_right] at hs2
  rw [l2Norm, l2Norm, l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma cosamp_restrict_compl_le {N : ℕ} {x xCur : Fin N → ℝ} {S Ω : Finset (Fin N)}
    (hxS : ∀ j, j ∉ S → x j = 0) :
    l2Norm (restrictSupport (supportSet xCur ∪ Ω)ᶜ x) ≤
      l2Norm (restrictSupport ((S ∪ supportSet xCur) \ Ω) (x - xCur)) := by
  classical
  set U := supportSet xCur ∪ Ω
  have heq : restrictSupport Uᶜ x = restrictSupport (S \ U) (x - xCur) := funext fun j => by
    by_cases hjU : j ∈ U
    · grind [Finset.mem_compl]
    · have hjx : xCur j = 0 := of_not_not fun hne =>
        hjU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      by_cases hjS : j ∈ S <;> grind [Finset.mem_compl, Pi.sub_apply]
  rw [heq, l2Norm, l2Norm, l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq]
  exact Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => by grind) fun _ _ _ => sq_nonneg _

private lemma cosamp_support_ident_bound {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) {x xCur : Fin N → ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hxCur : IsSparse s xCur) (he : l2Norm (y - A.mulVec x) ≤ ε) :
    let Ω := topSupport (2 * s) (A.transpose.mulVec (y - A.mulVec xCur))
    let U := supportSet xCur ∪ Ω
    l2Norm (restrictSupport Uᶜ x) ≤ 2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε := by
  classical
  intro Ω U
  set e := y - A.mulVec x
  set v := x - xCur
  set g := A.transpose.mulVec (y - A.mulVec xCur)
  set r := v - A.transpose.mulVec (A.mulVec v)
  set η := A.transpose.mulVec e
  have hxCur_card : (supportSet xCur).card ≤ s := (isSparse_iff_card_supportSet_le xCur).mp hxCur
  have hΩ_card : Ω.card ≤ 2 * s := topSupport_card_le (2 * s) g
  let R := S ∪ supportSet xCur
  have hR_card : R.card ≤ 2 * s := by
    dsimp only [R]
    finset_card
  have hRΩ_card : (R ∪ Ω).card ≤ 4 * s := by finset_card
  have hv_R : ∀ j : Fin N, j ∉ R → v j = 0 := fun j hj => by
    have hjx : xCur j = 0 := of_not_not fun h =>
      hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    simp only [v, Pi.sub_apply, hxS j fun h => hj (Finset.mem_union_left _ h), hjx, sub_self]
  have hg_sub : ∀ S' : Finset (Fin N),
      restrictSupport S' g = restrictSupport S' v - restrictSupport S' r + restrictSupport S' η :=
    fun S' => by
      have hg_eq : g = A.transpose.mulVec (A.mulVec v) + η := by
        dsimp only [g, η]
        rw [show y - A.mulVec xCur = A.mulVec v + e by
          simp only [v, e, Matrix.mulVec_sub]
          abel]
        exact Matrix.mulVec_add _ _ _
      rw [hg_eq, restrictSupport_add, show restrictSupport S' r =
          restrictSupport S' v - restrictSupport S' (A.transpose.mulVec (A.mulVec v)) from
        restrictSupport_sub _ v _]
      abel
  have hrip_pair : ∀ S' : Finset (Fin N), S' ⊆ R ∪ Ω →
      l2Norm (restrictSupport S' r) ≤ δ * l2Norm v ∧
      l2Norm (restrictSupport S' η) ≤ Real.sqrt (1 + δ) * ε := fun S' hS' =>
    ⟨hrip.restricted_adj_sub_le S' v
      ⟨R ∪ Ω, hRΩ_card, hS', fun j hj => hv_R j fun h => hj (Finset.mem_union_left _ h)⟩,
     (hrip.restricted_adj_noise_le (S := S') ((Finset.card_le_card hS').trans hRΩ_card) e).trans
      (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))⟩
  have hΩR_g : l2Norm (restrictSupport (Ω \ R) g) ≤ δ * l2Norm v + Real.sqrt (1 + δ) * ε := by
    have hv0 : restrictSupport (Ω \ R) v = 0 := funext fun j => by
      rw [Pi.zero_apply]
      by_cases hj : j ∈ Ω \ R <;> grind
    obtain ⟨h1, h2⟩ := hrip_pair (Ω \ R) (Finset.sdiff_subset.trans Finset.subset_union_right)
    rw [hg_sub, hv0, zero_sub]
    linarith [l2Norm_add_le (-restrictSupport (Ω \ R) r) (restrictSupport (Ω \ R) η),
      l2Norm_neg (restrictSupport (Ω \ R) r)]
  have hRΩ_v : l2Norm (restrictSupport (R \ Ω) v) ≤
      2 * δ * l2Norm v + 2 * Real.sqrt (1 + δ) * ε := by
    obtain ⟨h1, h2⟩ := hrip_pair (R \ Ω) (Finset.sdiff_subset.trans Finset.subset_union_left)
    rw [show restrictSupport (R \ Ω) v =
        restrictSupport (R \ Ω) r + (restrictSupport (R \ Ω) g - restrictSupport (R \ Ω) η) by
      rw [hg_sub]
      abel]
    linarith [l2Norm_sdiff_topSupport_le g hR_card,
      l2Norm_add_le (restrictSupport (R \ Ω) r)
        (restrictSupport (R \ Ω) g - restrictSupport (R \ Ω) η),
      l2Norm_sub_le_add (restrictSupport (R \ Ω) g) (restrictSupport (R \ Ω) η)]
  rw [← l2Norm_sub_comm x xCur]
  exact (cosamp_restrict_compl_le hxS).trans hRΩ_v

private lemma cosamp_least_squares_bound {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) {x : Fin N → ℝ} {y : Fin m → ℝ}
    {S U : Finset (Fin N)} (hxS : ∀ j, j ∉ S → x j = 0)
    (hU_card : U.card ≤ 3 * s) (hUS_card : (U ∪ S).card ≤ 4 * s)
    (he : l2Norm (y - A.mulVec x) ≤ ε) :
    (1 - δ) * l2Norm (leastSquaresOnSupport A U y - restrictSupport U x) ≤
      δ * l2Norm (restrictSupport Uᶜ x) + Real.sqrt (1 + δ) * ε := by
  set e := y - A.mulVec x
  set b := leastSquaresOnSupport A U y
  set w := b - restrictSupport U x
  set xUc := restrictSupport Uᶜ x
  set rw_ := w - A.transpose.mulVec (A.mulVec w)
  set rx := xUc - A.transpose.mulVec (A.mulVec xUc)
  set η := A.transpose.mulVec e
  have hb_spec := leastSquaresOnSupport_spec A U y
  have hwU : ∀ j : Fin N, j ∉ U → w j = 0 := fun j hj => by
    simp only [w, b, Pi.sub_apply, hb_spec.1 j hj, restrictSupport_of_notMem hj, sub_self]
  have hw_id : w = restrictSupport U rw_ - restrictSupport U rx + restrictSupport U η := by
    have hyb : y - A.mulVec b = A.mulVec xUc - A.mulVec w + e := by
      have hx_split : x - b = xUc - w := by
        simp only [w, xUc]
        conv_lhs => rw [← restrictSupport_add_compl U x]
        abel
      rw [show y - A.mulVec b = A.mulVec (x - b) + e by
          simp only [e, Matrix.mulVec_sub]
          abel,
        hx_split, Matrix.mulVec_sub]
    funext j
    by_cases hj : j ∈ U
    · have h0 : A.transpose.mulVec (y - A.mulVec b) j = 0 := by
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply] using
          hb_spec.2 j hj
      rw [hyb, Matrix.mulVec_add, Matrix.mulVec_sub] at h0
      simp only [rw_, rx, η, xUc, Pi.add_apply, Pi.sub_apply, restrictSupport_of_mem hj,
        restrictSupport_of_notMem (Finset.notMem_compl.mpr hj)] at h0 ⊢
      linarith
    · grind [Pi.add_apply, Pi.sub_apply]
  have h1 := hrip.restricted_adj_sub_le U w ⟨U, by omega, Finset.Subset.refl U, hwU⟩
  have h2 := hrip.restricted_adj_sub_le U xUc
    ⟨U ∪ S, hUS_card, Finset.subset_union_left, fun j hj => by
      by_cases hjU : j ∈ Uᶜ <;> grind⟩
  have h3 := (hrip.restricted_adj_noise_le (by omega : U.card ≤ 4 * s) e).trans
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  linarith [hw_id ▸ l2Norm_add_le (restrictSupport U rw_ - restrictSupport U rx)
      (restrictSupport U η),
    l2Norm_sub_le_add (restrictSupport U rw_) (restrictSupport U rx)]

private lemma cosampStep_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) (h1mδ : 0 < 1 - δ) {x xCur : Fin N → ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hxCur : IsSparse s xCur) (he : l2Norm (y - A.mulVec x) ≤ ε) :
    IsSparse s (cosampStep A y s xCur) ∧
      l2Norm (cosampStep A y s xCur - x) ≤
        cosampRho δ * l2Norm (xCur - x) + cosampNoiseStep δ * ε := by
  classical
  have hδ0 : 0 ≤ δ := hrip.1
  set Ω := topSupport (2 * s) (A.transpose.mulVec (y - A.mulVec xCur))
  set U := supportSet xCur ∪ Ω
  set b := leastSquaresOnSupport A U y
  set w := b - restrictSupport U x
  have hxCur_card : (supportSet xCur).card ≤ s := (isSparse_iff_card_supportSet_le xCur).mp hxCur
  have hΩ_card : Ω.card ≤ 2 * s := topSupport_card_le (2 * s) _
  have hU_card : U.card ≤ 3 * s := by
    dsimp only [U]
    finset_card
  have hUS_card : (U ∪ S).card ≤ 4 * s := by finset_card
  have hxUc_le := cosamp_support_ident_bound hrip hS hxS hxCur he
  have hw_bound := cosamp_least_squares_bound hrip hxS hU_card hUS_card he
  refine ⟨isSparse_hardThreshold s b, ?_⟩
  change l2Norm (hardThreshold s b - x) ≤ _
  have hht : l2Norm (hardThreshold s b - restrictSupport U x) ≤ 2 * l2Norm w := by
    have h := l2Norm_hardThreshold_sub_le (S := S ∩ U) (W := Finset.univ) b (restrictSupport U x)
      ((Finset.card_le_card Finset.inter_subset_left).trans hS)
      (fun j hj => by by_cases hjU : j ∈ U <;> grind)
      (Finset.subset_univ _) (Finset.subset_univ _)
    rwa [restrictSupport_eq_self fun _ h => absurd (Finset.mem_univ _) h] at h
  have hfinal_tri : l2Norm (hardThreshold s b - x) ≤
      2 * l2Norm w + l2Norm (restrictSupport Uᶜ x) := by
    have hsplit : hardThreshold s b - x =
        (hardThreshold s b - restrictSupport U x) - restrictSupport Uᶜ x := by
      conv_lhs => rw [← restrictSupport_add_compl U x]
      abel
    rw [hsplit]
    linarith [l2Norm_sub_le_add (hardThreshold s b - restrictSupport U x) (restrictSupport Uᶜ x)]
  have hrhs : (1 - δ) * (cosampRho δ * l2Norm (xCur - x) + cosampNoiseStep δ * ε) =
      (1 + δ) * (2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε) +
        2 * Real.sqrt (1 + δ) * ε := by
    simp only [cosampRho, cosampNoiseStep]
    field_simp [h1mδ.ne']
    ring
  nlinarith [mul_le_mul_of_nonneg_left hxUc_le (by linarith : 0 ≤ 1 + δ)]

/-- **CoSaMP finite-step geometric contraction for strictly `s`-sparse signals
(`2 δ_{4s}² + 3 δ_{4s} < 1`)** ([NeedellTropp2009], [FoucartRauhut2013]): if `HasRIP A (4 * s) δ`
with `2 δ² + 3 δ < 1` and `x` is strictly `s`-sparse with `‖y - A x‖₂ ≤ ε`, then
`cosampRho δ ∈ [0, 1)` and each `cosampIter A y s t` is `s`-sparse and satisfies
`‖xᵗ - x‖₂ ≤ (cosampRho δ)ᵗ ‖x‖₂ + (cosampNoiseStep δ / (1 - cosampRho δ)) ε`. -/
theorem cosampIter_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) (hδ : 2 * δ ^ 2 + 3 * δ < 1)
    {x : Fin N → ℝ} {y : Fin m → ℝ} (hx : IsSparse s x) (he : l2Norm (y - A.mulVec x) ≤ ε)
    (t : ℕ) :
    IsSparse s (cosampIter A y s t) ∧
      0 ≤ cosampRho δ ∧ cosampRho δ < 1 ∧
      l2Norm (cosampIter A y s t - x) ≤
        (cosampRho δ) ^ t * l2Norm x +
          cosampNoiseStep δ / (1 - cosampRho δ) * ε := by
  obtain ⟨S, hS, hxS⟩ := hx
  have hδ0 : 0 ≤ δ := hrip.1
  have h1mδ : 0 < 1 - δ := by nlinarith
  have hρ0 : 0 ≤ cosampRho δ := div_nonneg (by positivity) h1mδ.le
  have hρ1 : cosampRho δ < 1 := by
    rw [cosampRho, div_lt_one h1mδ]
    nlinarith
  have hmain := geom_contraction_iter (s := s) (step := cosampStep A y s) (x := x)
    (ρ := cosampRho δ) (C := cosampNoiseStep δ) (ε := ε) hρ0 hρ1
    (div_nonneg (by positivity) h1mδ.le) ((l2Norm_nonneg _).trans he)
    (fun _ hxCur => cosampStep_contraction hrip h1mδ hS hxS hxCur he) t
  exact ⟨hmain.1, hρ0, hρ1, hmain.2⟩

end Cslib.CompressedSensing
