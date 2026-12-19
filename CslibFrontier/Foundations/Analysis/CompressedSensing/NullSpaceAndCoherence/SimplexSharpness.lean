/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.CoherenceAndOMP
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing

/-!
# Regular-Simplex Frame and Sharpness of the `2 s < 1 + μ(A)⁻¹` Threshold

Orthonormal Helmert rows (`helmertRows`) spanning `𝟏⊥ ⊂ ℝ^k` and the `(2s - 1) × (2s)`
regular-simplex equiangular tight frame (`simplexSensingMatrix s`), establishing unit column norms,
exact mutual coherence `μ = 1 / (2s - 1)`, and simultaneous failure of NSP, Basis Pursuit
uniqueness, and `s`-step OMP at `2 s = 1 + μ(A)⁻¹` for every `s ≥ 1` ([DonohoElad2003],
[Tropp2004], [FoucartRauhut2013]).

## References

* [DonohoElad2003]
* [FoucartRauhut2013]
* [Tropp2004]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators ENNReal

/-- Orthonormal Helmert rows spanning `𝟏⊥ ⊂ ℝ^k`. -/
@[expose] noncomputable def helmertRows (k : ℕ) : Matrix (Fin (k - 1)) (Fin k) ℝ :=
  Matrix.of fun i j =>
    let d := Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((i.val + 2 : ℕ) : ℝ))
    if j.val ≤ i.val then 1 / d
    else if j.val = i.val + 1 then -((i.val + 1 : ℕ) : ℝ) / d
    else 0

/-- Regular-simplex equiangular tight frame of size `(2s - 1) × (2s)` (`s ≥ 1`). -/
@[expose] noncomputable def simplexSensingMatrix (s : ℕ) :
    Matrix (Fin (2 * s - 1)) (Fin (2 * s)) ℝ :=
  Real.sqrt ((2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) • helmertRows (2 * s)

private lemma colInner_helmertRows_le {k : ℕ} (hk : 1 ≤ k) {a b : Fin k} (hab : a.val ≤ b.val) :
    colInner (helmertRows k) a b =
      if a = b then 1 - 1 / (k : ℝ) else -(1 / (k : ℝ)) := by
  let F : ℕ → ℝ := fun i =>
    if i < b.val then 0 else (if a.val = b.val then 1 else 0) - 1 / ((i + 1 : ℕ) : ℝ)
  have hterm : ∀ i : Fin (k - 1),
      helmertRows k i a * helmertRows k i b = F (i.val + 1) - F i.val := fun i => by
    simp only [helmertRows, Matrix.of_apply, F]
    have h1 : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have hsq : Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((i.val + 2 : ℕ) : ℝ)) *
        Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((i.val + 2 : ℕ) : ℝ)) =
        ((i.val + 1 : ℕ) : ℝ) * ((i.val + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    have hcast : ((i.val + 2 : ℕ) : ℝ) = ((i.val + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    split_ifs
    all_goals first
      | omega
      | (rw [div_mul_div_comm, hsq, hcast]
         field_simp [h1.ne', (show ((i.val + 1 : ℕ) : ℝ) + 1 ≠ 0 by positivity)]
         ring)
      | ring
  have hsum : colInner (helmertRows k) a b = ∑ i ∈ Finset.range (k - 1), (F (i + 1) - F i) := by
    simp only [colInner, hterm, Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i)]
  rw [hsum, Finset.sum_range_sub F (k - 1)]
  have hF0 : F 0 = 0 := by
    simp only [F]
    split_ifs <;> first | omega | norm_num
  have hFk : F (k - 1) = if a = b then 1 - 1 / (k : ℝ) else -(1 / (k : ℝ)) := by
    simp only [F, show ¬ k - 1 < b.val by omega, ↓reduceIte, show k - 1 + 1 = k by omega,
      Fin.ext_iff]
    split_ifs <;> ring
  rw [hF0, sub_zero, hFk]

private lemma colInner_helmertRows_eq {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin k) :
    colInner (helmertRows k) j₁ j₂ =
      if j₁ = j₂ then 1 - 1 / (k : ℝ) else -(1 / (k : ℝ)) := by
  rcases le_total j₁.val j₂.val with hle | hge
  · exact colInner_helmertRows_le hk hle
  · have hcomm : colInner (helmertRows k) j₁ j₂ = colInner (helmertRows k) j₂ j₁ := by
      simp only [colInner, mul_comm]
    rw [hcomm, colInner_helmertRows_le hk hge]
    simp only [eq_comm]

/-- Squared Euclidean norm of `helmertRows k * u`: `‖H_k u‖₂² = ∑ u_j² - (∑ u_j)² / k`
(`k ≥ 1`). -/
theorem l2NormSq_helmertRows_mulVec {k : ℕ} (hk : 1 ≤ k) (u : Fin k → ℝ) :
    l2NormSq ((helmertRows k).mulVec u) =
      (∑ j : Fin k, u j ^ 2) - (∑ j : Fin k, u j) ^ 2 / (k : ℝ) := by
  rw [l2NormSq_mulVec_eq_sum_colInner]
  have hterm : ∀ j₁ j₂ : Fin k,
      colInner (helmertRows k) j₁ j₂ * (u j₁ * u j₂) =
        (if j₁ = j₂ then u j₁ ^ 2 else 0) - (1 / (k : ℝ)) * (u j₁ * u j₂) := fun j₁ j₂ => by
    rw [colInner_helmertRows_eq hk]
    split_ifs with h
    · subst h
      ring
    · ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, ← Finset.sum_mul, sq]
  ring

private lemma colInner_simplexSensingMatrix {s : ℕ} (hs : 1 ≤ s) (j₁ j₂ : Fin (2 * s)) :
    colInner (simplexSensingMatrix s) j₁ j₂ =
      if j₁ = j₂ then 1 else -(1 / (2 * (s : ℝ) - 1)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  have hscale : colInner (simplexSensingMatrix s) j₁ j₂ =
      Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) ^ 2 * colInner (helmertRows (2 * s)) j₁ j₂ := by
    sum_ring [colInner, simplexSensingMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [hscale, Real.sq_sqrt (div_nonneg (by positivity) h2s1_pos.le),
    colInner_helmertRows_eq (by omega : 1 ≤ 2 * s)]
  split_ifs
  all_goals
    push_cast
    field_simp [hs_pos.ne', h2s1_pos.ne']

/-- Every column of `simplexSensingMatrix s` (`s ≥ 1`) has unit Euclidean norm. -/
theorem simplexSensingMatrix_hasUnitCols {s : ℕ} (hs : 1 ≤ s) :
    HasUnitCols (simplexSensingMatrix s) := fun j => by
  rw [← colInner_self_eq_sum_sq, colInner_simplexSensingMatrix hs, ite_eq_left rfl]

/-- Exact mutual coherence of `simplexSensingMatrix s` (`s ≥ 1`): `μ = 1 / (2s - 1)`. -/
theorem mutualCoherence_simplexSensingMatrix {s : ℕ} (hs : 1 ≤ s) :
    mutualCoherence (simplexSensingMatrix s) = (1 : ℝ≥0∞) / ((2 * s - 1 : ℕ) : ℝ≥0∞) := by
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  have hnat : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hoff : ∀ j k : Fin (2 * s), j ≠ k →
      ENNReal.ofReal |colInner (simplexSensingMatrix s) j k| =
        (1 : ℝ≥0∞) / ((2 * s - 1 : ℕ) : ℝ≥0∞) := fun j k hjk => by
    rw [colInner_simplexSensingMatrix hs j k, ite_eq_right hjk, abs_neg,
      abs_of_pos (div_pos zero_lt_one h2s1_pos)]
    simpa only [hnat, Nat.cast_one] using ENNReal.ofReal_div_natCast 1 (2 * s - 1) (by omega)
  refine le_antisymm (mutualCoherence_le_of_unit (simplexSensingMatrix_hasUnitCols hs)
    fun j k hjk => (hoff j k hjk).le) ?_
  have hne : (⟨0, by omega⟩ : Fin (2 * s)) ≠ ⟨1, by omega⟩ :=
    fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [← hoff ⟨0, by omega⟩ ⟨1, by omega⟩ hne]
  exact abs_colInner_le_mutualCoherence (simplexSensingMatrix_hasUnitCols hs) hne

private lemma l2NormSq_mulVec_simplexSensingMatrix {s : ℕ} (hs : 1 ≤ s) (v : Fin (2 * s) → ℝ) :
    l2NormSq ((simplexSensingMatrix s).mulVec v) =
      (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) *
        (∑ j : Fin (2 * s), (v j - (∑ k : Fin (2 * s), v k) / (2 * (s : ℝ))) ^ 2) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  have hscale : l2NormSq ((simplexSensingMatrix s).mulVec v) =
      Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) ^ 2 *
        l2NormSq ((helmertRows (2 * s)).mulVec v) := by
    sum_ring [simplexSensingMatrix, Matrix.smul_mulVec, l2NormSq, Pi.smul_apply, smul_eq_mul]
  rw [hscale, Real.sq_sqrt (div_nonneg (by positivity) h2s1_pos.le),
    l2NormSq_helmertRows_mulVec (by omega : 1 ≤ 2 * s)]
  set c := (∑ k : Fin (2 * s), v k) / (2 * (s : ℝ))
  have hvar : ∑ j : Fin (2 * s), (v j - c) ^ 2 =
      (∑ j : Fin (2 * s), v j ^ 2) - 2 * c * (∑ j : Fin (2 * s), v j) +
        ∑ _j : Fin (2 * s), c ^ 2 := by sum_ring
  rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [c]
  push_cast
  field_simp [hs_pos.ne']
  ring

private lemma simplexSensingMatrix_ker_iff {s : ℕ} (hs : 1 ≤ s) :
    (simplexSensingMatrix s).mulVec (fun _ => (1 : ℝ)) = 0 ∧
      ∀ v : Fin (2 * s) → ℝ, (simplexSensingMatrix s).mulVec v = 0 →
        ∃ c : ℝ, ∀ j : Fin (2 * s), v j = c := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  refine ⟨?_, fun v hv => ?_⟩
  · rw [← l2NormSq_eq_zero_iff, l2NormSq_mulVec_simplexSensingMatrix hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat, div_self (by positivity : (2 * (s : ℝ)) ≠ 0), sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  · have h0 := l2NormSq_mulVec_simplexSensingMatrix hs v ▸ (l2NormSq_eq_zero_iff _).mpr hv
    have hsum0 := (mul_eq_zero.mp h0).resolve_left (div_pos (by positivity) h2s1_pos).ne'
    refine ⟨(∑ k : Fin (2 * s), v k) / (2 * (s : ℝ)),
      fun j => sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)

private lemma simplexSensingMatrix_corr_abs {s : ℕ} (hs : 1 ≤ s)
    {T : Finset (Fin (2 * s))} (hTcard : T.card = s) :
    let A := simplexSensingMatrix s
    let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
    ∀ j : Fin (2 * s),
      |∑ i : Fin (2 * s - 1), A i j * A.mulVec x i| = (s : ℝ) / (2 * (s : ℝ) - 1) := by
  dsimp only
  set A := simplexSensingMatrix s
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  intro j
  rw [colInner_mulVec]
  have hsum : ∑ k : Fin (2 * s), colInner A j k * (if k ∈ T then (1 : ℝ) else 0) =
      ∑ k ∈ T, ((if j = k then 2 * (s : ℝ) / (2 * (s : ℝ) - 1) else 0) -
        1 / (2 * (s : ℝ) - 1)) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [colInner_simplexSensingMatrix hs j k]
    split_ifs
    · field_simp [h2s1_pos.ne']
    · ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul, hTcard]
  split_ifs
  · rw [show 2 * (s : ℝ) / (2 * (s : ℝ) - 1) - (s : ℝ) * (1 / (2 * (s : ℝ) - 1)) =
        (s : ℝ) / (2 * (s : ℝ) - 1) by ring, abs_of_pos (div_pos hs_pos h2s1_pos)]
  · rw [show (0 : ℝ) - (s : ℝ) * (1 / (2 * (s : ℝ) - 1)) = -((s : ℝ) / (2 * (s : ℝ) - 1)) by ring,
      abs_neg, abs_of_pos (div_pos hs_pos h2s1_pos)]

private lemma simplexSensingMatrix_bp_min {s : ℕ} (hs : 1 ≤ s)
    {T : Finset (Fin (2 * s))} (hTcard : T.card = s) (hTccard : Tᶜ.card = s) :
    let A := simplexSensingMatrix s
    let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
    let z : Fin (2 * s) → ℝ := fun j => if j ∈ T then 0 else -1
    IsBasisPursuitSol A (A.mulVec x) x ∧ IsBasisPursuitSol A (A.mulVec x) z := by
  dsimp only
  set A := simplexSensingMatrix s
  let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
  let z : Fin (2 * s) → ℝ := fun j => if j ∈ T then 0 else -1
  obtain ⟨hones_ker, hker_const⟩ := simplexSensingMatrix_ker_iff hs
  have hAz : A.mulVec z = A.mulVec x := by
    have hdiff : x - z = fun _ => (1 : ℝ) := funext fun j => by
      simp only [x, z, Pi.sub_apply]
      by_cases hj : j ∈ T <;> simp only [hj, ↓reduceIte, sub_zero, zero_sub, neg_neg]
    exact (sub_eq_zero.mp (by rw [← Matrix.mulVec_sub, hdiff, hones_ker])).symm
  have hl1_ite : ∀ a b : ℝ,
      l1Norm (fun j : Fin (2 * s) => if j ∈ T then a else b) = (s : ℝ) * (|a| + |b|) := by
    intro a b
    rw [l1Norm, ← Finset.sum_add_sum_compl T]
    simp_rw [apply_ite abs]
    rw [Finset.sum_ite_of_true (fun _ h => h),
      Finset.sum_ite_of_false (fun _ h => Finset.mem_compl.mp h)]
    simp only [Finset.sum_const, nsmul_eq_mul, hTcard, hTccard]
    ring
  have hl1_x : l1Norm x = s := by
    rw [hl1_ite]
    norm_num
  have hl1_z : l1Norm z = s := by
    rw [hl1_ite]
    norm_num
  have hl1_min : ∀ w : Fin (2 * s) → ℝ, A.mulVec w = A.mulVec x → (s : ℝ) ≤ l1Norm w := by
    intro w hw
    obtain ⟨c, hc⟩ := hker_const (w - x) (Matrix.mulVec_sub A w x ▸ sub_eq_zero.mpr hw)
    have hw_eq : w = fun j => if j ∈ T then 1 + c else c := funext fun j => by
      have hcj := hc j
      simp only [Pi.sub_apply, x] at hcj
      split_ifs at hcj ⊢ <;> linarith
    rw [hw_eq, hl1_ite]
    have htri : (1 : ℝ) ≤ |1 + c| + |c| := by
      have h := abs_add_le (1 + c) (-c)
      rwa [show (1 + c) + -c = 1 by ring, abs_one, abs_neg] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact ⟨⟨rfl, fun w hw => hl1_x.symm ▸ hl1_min w hw⟩,
    ⟨hAz, fun w hw => hl1_z.symm ▸ hl1_min w hw⟩⟩

/-- **Sharpness of `2 s < 1 + μ(A)⁻¹` for both Basis Pursuit and OMP** (`s ≥ 1`)
([DonohoElad2003], [Tropp2004], [FoucartRauhut2013]). -/
theorem simplexSensingMatrix_sharp_failure {s : ℕ} (hs : 1 ≤ s) :
    let A := simplexSensingMatrix s
    HasUnitCols A ∧
      mutualCoherence A = (1 : ℝ≥0∞) / ((2 * s - 1 : ℕ) : ℝ≥0∞) ∧
      2 * (s : ℝ≥0∞) = 1 + (mutualCoherence A)⁻¹ ∧
      ¬ HasNullSpaceProperty A s ∧
      ∃ x z : Fin (2 * s) → ℝ,
        IsSparse s x ∧ IsSparse s z ∧ x ≠ z ∧
          IsBasisPursuitSol A (A.mulVec x) x ∧
          IsBasisPursuitSol A (A.mulVec x) z ∧
          (∃ jBad : Fin (2 * s), x jBad = 0 ∧
            (∀ j : Fin (2 * s),
              |∑ i, A i j * A.mulVec x i| ≤ |∑ i, A i jBad * A.mulVec x i|) ∧
            ∀ S : Finset (Fin (2 * s)), jBad ∈ S → S.card ≤ s →
              leastSquaresOnSupport A S (A.mulVec x) ≠ x) := by
  dsimp only
  set A := simplexSensingMatrix s
  have hμ_eq := mutualCoherence_simplexSensingMatrix hs
  have hthresh : 2 * (s : ℝ≥0∞) = 1 + (mutualCoherence A)⁻¹ := by
    rw [hμ_eq, one_div, inv_inv]
    exact_mod_cast (show 2 * s = 1 + (2 * s - 1) by omega)
  let T : Finset (Fin (2 * s)) := (Finset.univ : Finset (Fin s)).map
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hTcard : T.card = s := by
    simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hTccard : Tᶜ.card = s := by finset_card [hTcard]
  have hnotNSP : ¬ HasNullSpaceProperty A s := fun hnsp => by
    have hlt := hnsp (fun _ => 1) (simplexSensingMatrix_ker_iff hs).1
      (fun h0 => one_ne_zero (congrFun h0 ⟨0, by omega⟩)) T hTcard.le
    rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq] at hlt
    simp only [abs_one, Finset.sum_const, nsmul_eq_mul, mul_one, hTcard, hTccard] at hlt
    exact lt_irrefl _ hlt
  let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
  let z : Fin (2 * s) → ℝ := fun j => if j ∈ T then 0 else -1
  obtain ⟨hx_sol, hz_sol⟩ := simplexSensingMatrix_bp_min hs hTcard hTccard
  have hcorr_abs := simplexSensingMatrix_corr_abs hs hTcard
  let jBad : Fin (2 * s) := ⟨s, by omega⟩
  have hjBad_notT : jBad ∉ T := fun h => by
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hval : i.val = s := congrArg Fin.val hi
    omega
  refine ⟨simplexSensingMatrix_hasUnitCols hs, hμ_eq, hthresh, hnotNSP, x, z,
    ⟨T, hTcard.le, fun j hj => by simp only [x, hj, ↓reduceIte]⟩,
    ⟨Tᶜ, hTccard.le, fun j hj => by simp only [z, Finset.notMem_compl.mp hj, ↓reduceIte]⟩,
    fun heq => by
      have h0 := congrFun heq ⟨0, by omega⟩
      have hmem : (⟨0, by omega⟩ : Fin (2 * s)) ∈ T :=
        Finset.mem_map.mpr ⟨⟨0, hs⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp only [x, z, hmem, ↓reduceIte] at h0
      norm_num at h0,
    hx_sol, hz_sol, jBad, by simp only [x, hjBad_notT, ↓reduceIte],
    fun j => by rw [hcorr_abs j, hcorr_abs jBad], fun S hjBadS hScard heq => ?_⟩
  have hTsub : T ⊆ S := fun j hj => by_contra fun hnot => by
    have h0 := (leastSquaresOnSupport_spec A S (A.mulVec x)).1 j hnot
    rw [heq] at h0
    simp only [x, hj, ↓reduceIte, one_ne_zero] at h0
  finset_card

end Cslib.CompressedSensing
