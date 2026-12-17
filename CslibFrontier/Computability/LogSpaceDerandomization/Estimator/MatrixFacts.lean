/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Facts
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchySampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The matrices of the tasks

The matrices of the tasks are nonnegative, with bounded rows and entries, and the columns of the
narrow tasks have few large entries where the multiplier is not zero.

## Main results

* `detMax_succ`, `detMax_last`: the maxima of the detectors.
* `matrix_bounds`: the rows and the entries of the matrices.
* `resid_dominates`: the unsigned terms of a residual are dominated by it.
* `narrowLaw`, `narrow_value`: the means of the narrow tasks and their values.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {Hz : Horizon P} {l : ℕ}

theorem detMax_zero : B.detMax P l 0 = 0 := pilotMax_zero

theorem detMax_succ (i : ℕ) (y : ZMod P) :
    B.detMax P l (i + 1) y = max (B.detMax P l i y) (B.detVec P l i y) := by
  rw [HierarchyBase.detMax, pilotMax_succ]
  rfl

open Classical in
theorem detMax_last : B.detMax P l HP.k = B.pilotVec P l := by
  rw [HierarchyBase.pilotVec, pilot_eq]
  rfl

/-- The parent of a vertex, as a number. -/
theorem parent_val (x : ZMod P) : (HierarchyBase.parent HP x).val = x.val / (HP.m + 1) := by
  unfold HierarchyBase.parent
  exact ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt x))

/-- The child of `y` with the symbol `j` is `z` iff `z` has the symbol `j` and the parent `y`. -/
theorem child_eq_some {j : Fin (HP.m + 1)} {y z : ZMod P} :
    HierarchyBase.child HP j y = some z ↔
      (if HierarchyBase.symbol HP z = j then some (HierarchyBase.parent HP z) else none) =
        some y := by
  have hm : 0 < HP.m + 1 := Nat.succ_pos _
  have hz : z = ((HierarchyBase.parent HP z).val * (HP.m + 1) + (HierarchyBase.symbol HP z).val :
      ℕ) := by
    rw [parent_val]
    simp only [HierarchyBase.symbol]
    rw [mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
  unfold HierarchyBase.child
  constructor
  · intro h
    split_ifs at h with hlt
    obtain rfl := Option.some.inj h
    have hval : (((y.val * (HP.m + 1) + j.val : ℕ) : ZMod P)).val =
        y.val * (HP.m + 1) + j.val := ZMod.val_natCast_of_lt hlt
    have hs : HierarchyBase.symbol HP ((y.val * (HP.m + 1) + j.val : ℕ) : ZMod P) = j := by
      refine Fin.ext ?_
      simp only [HierarchyBase.symbol, hval]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [ite_eq_left hs, Option.some.injEq]
    refine ZMod.val_injective P ?_
    rw [parent_val, hval, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
  · intro h
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    subst hs
    have hlt : (HierarchyBase.parent HP z).val * (HP.m + 1) + (HierarchyBase.symbol HP z).val <
        P := by
      rw [parent_val]
      simp only [HierarchyBase.symbol]
      rw [mul_comm, Nat.div_add_mod]
      exact ZMod.val_lt z
    rw [ite_eq_left hlt, ← hz]

/-- The parent of a vertex that is not in the next stage is not in the stage. -/
theorem size_le_parent {x : ZMod P} (hx : B.size (l + 1) ≤ x.val) :
    B.size l ≤ (HierarchyBase.parent HP x).val := by
  rw [parent_val, Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  refine le_trans (le_of_eq ?_) hx
  simp only [HierarchyBase.size, pow_succ, Nat.succ_eq_add_one]
  ring

theorem pilotE_zero : B.pilotE P l 0 = 0 := pilotCorrection_zero

theorem pilotE_succ (i : ℕ) (x y : ZMod P) : B.pilotE P l (i + 1) x y =
    rate l * HP.Q (B.pilotIn P l i x y / rate l) * HP.γ (B.detMax P l (i + 1) y) := by
  rw [HierarchyBase.pilotE, pilotCorrection_succ_apply, cutoff_apply]
  rfl

theorem corrE_zero : B.corrE P l 0 = 0 := rfl

open Classical in
theorem corrE_succ (i : ℕ) (x y : ZMod P) : B.corrE P l (i + 1) x y =
    rate l * HP.Q (B.corrIn P l i x y / rate l) * HP.γ (B.detMax P l HP.k y) := by
  rw [detMax_last]
  exact HP.correctionIter_succ_apply _ _ _ _ i x y

open Classical in
theorem resid_eq : B.resid P l =
    B.stage P l - B.corrE P l HP.k + B.corrE P l HP.k * B.stage P l := by
  rw [HierarchyBase.resid, residual_eq, ← correctionIter_last]
  rfl

section Bounds

variable (h : B.Fits Hz l)
include h

theorem isCorrectionSeq_pilotE : IsCorrectionSeq (B.stage P l) (B.pilotE P l) := by
  have hf := rate_pos l
  refine isCorrectionSeq_pilotCorrection (HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)).1 (HP.cutoff_nonneg hf)
    (fun t ht => ?_) HP.γ_nonneg HP.γ_le_one
  exact (HP.cutoff_le hf t).trans (max_le (by nlinarith [HP.θ_pos]) ht)

open Classical in
theorem isCorrectionSeq_corrE : IsCorrectionSeq (B.stage P l) (B.corrE P l) :=
  HP.isCorrectionSeq_correctionIter (rate_pos l) (HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)).1

/-- The rows and the entries of the inputs of a correction sequence. -/
private theorem input_bounds {F : ℕ → Matrix (ZMod P) (ZMod P) ℝ}
    (hF : IsCorrectionSeq (B.stage P l) F) (i : ℕ) :
    (∀ x y, 0 ≤ (B.stage P l + F i * B.stage P l) x y) ∧
      (∀ x, ∑ y, (B.stage P l + F i * B.stage P l) x y ≤ i + 1) ∧
      ∀ x y, (B.stage P l + F i * B.stage P l) x y ≤ (i + 1) * rate l := by
  obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)
  exact ⟨hF.input_nonneg h0 i, fun x => (hF.sum_input_le h1 i x).1,
    hF.input_le_mul h2 (rate_pos l).le h1 i⟩

open Classical in
theorem resid_bounds : (∀ x y, 0 ≤ B.resid P l x y) ∧ (∀ x, ∑ y, B.resid P l x y ≤ 1) ∧
    ∀ x y, B.resid P l x y ≤ (HP.k + 1) * rate l := by
  obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)
  exact ⟨HP.residual_nonneg (rate_pos l) h0, HP.residual_sum_le_one _ _ (rate_pos l) h1,
    HP.residual_le_mul _ _ (rate_pos l) h0 h2 h1⟩

open Classical in
/-- The unsigned terms of a residual are dominated by the residual. -/
theorem resid_dominates (x y : ZMod P) : HP.θ / (2 * HP.k) * (B.stage P l + B.corrE P l HP.k +
    B.corrE P l HP.k * B.stage P l) x y ≤ B.resid P l x y := by
  obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)
  have hf := rate_pos l
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero HP.k_pos.ne'
  have hθ1 : HP.θ ≤ 1 := by
    have := HP.θ_lt_θ₂
    have := HP.θ₂_lt
    norm_num at this
    linarith
  have hd := cutoffCorrection_residual_dominates (C := B.stage P l) (f := rate l) (θ := HP.θ)
    (φ := fun y t => HP.cutoff (rate l) t *
      HP.γ (HP.pilot (frameMask P l) (frameMask P l) (rate l) (B.stage P l) y)) h0
    (fun y t => mul_nonneg (HP.cutoff_nonneg hf t) (HP.γ_nonneg _))
    (fun y t => (mul_le_of_le_one_right (HP.cutoff_nonneg hf t) (HP.γ_le_one _)).trans
      (HP.cutoff_le hf t)) (mul_pos HP.θ_pos hf).le h2 hf.le h1
    (fun y => (HP.cutoff_mono hf).mul_const (HP.γ_nonneg _)) HP.θ_pos.le hθ1 k x y
  have hkR : ((HP.k : ℕ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
  rw [hkR, resid_eq]
  have he : B.corrE P l HP.k = cutoffCorrectionIter (fun y t => HP.cutoff (rate l) t *
      HP.γ (HP.pilot (frameMask P l) (frameMask P l) (rate l) (B.stage P l) y)) (B.stage P l)
        (k + 1) := by rw [hk]; rfl
  rw [he]
  exact hd

end Bounds

/-! ### The matrices of the tasks -/

/-- The index of a kind is in range. -/
@[expose] def RowKind.Valid {S : Type} (T : ℕ) : RowKind S → Prop
  | .pilotCorr i => i < T
  | .corr i => i < T
  | .score i => i < T
  | _ => True

/-- **The rows and the entries of the matrix of a task.** -/
theorem matrix_bounds {τ : RowTask P HP} (h : B.Fits Hz τ.stage) (hv : τ.kind.Valid HP.k) :
    (∀ x y, 0 ≤ τ.matrix B x y) ∧ (∀ x, ∑ y, τ.matrix B x y ≤ HP.k) ∧
      ∀ x y, τ.matrix B x y ≤ entryCap HP * rate τ.stage := by
  have hf := rate_pos τ.stage
  have hk1 : (1 : ℝ) ≤ HP.k := by exact_mod_cast HP.k_pos
  have hin {F : ℕ → Matrix (ZMod P) (ZMod P) ℝ} (hF : IsCorrectionSeq (B.stage P τ.stage) F)
      {i : ℕ} (hi : i < HP.k) : (∀ x y, 0 ≤ (B.stage P τ.stage + F i * B.stage P τ.stage) x y) ∧
      (∀ x, ∑ y, (B.stage P τ.stage + F i * B.stage P τ.stage) x y ≤ HP.k) ∧
      ∀ x y, (B.stage P τ.stage + F i * B.stage P τ.stage) x y ≤ entryCap HP * rate τ.stage := by
    have hi' : (i : ℝ) + 1 ≤ HP.k := by exact_mod_cast hi
    obtain ⟨h0, h1, h2⟩ := input_bounds h hF i
    refine ⟨h0, fun x => (h1 x).trans hi', fun x y => (h2 x y).trans
      (mul_le_mul_of_nonneg_right ?_ hf.le)⟩
    unfold entryCap
    linarith
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ with
  | bin =>
    obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds h.size_le
      (Nat.le_succ_of_le h.le_exponent)
    refine ⟨h0, fun x => ?_, fun x y => (h2 x y).trans (le_mul_of_one_le_left hf.le
      (one_le_entryCap HP))⟩
    have := h1 x
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at this
    exact this.trans hk1
  | copyBin j =>
    obtain ⟨h0, h1, h2⟩ := resid_bounds h
    exact ⟨h0, fun x => (h1 x).trans hk1, h2⟩
  | pilotCorr i => exact hin (isCorrectionSeq_pilotE h) hv
  | corr i => exact hin (isCorrectionSeq_corrE h) hv
  | score i => exact hin (isCorrectionSeq_pilotE h) hv

private theorem gate_le {c : ℝ} (hc : c ≤ 160) : c * (1 + 32 * (HP.k : ℝ) / HP.η) ≤ HP.K := by
  have hq : 0 ≤ 1 + 32 * (HP.k : ℝ) / HP.η := by
    have := HP.η_pos
    positivity
  exact (mul_le_mul_of_nonneg_right hc hq).trans HP.gate

/-- The gate is full for the rows of any matrix of a dense task. -/
theorem dense_gate : 2 * (1 + 32 * (HP.k : ℝ) / HP.η) ≤ HP.K :=
  gate_le (by norm_num)

open Classical in
/-- **The means of the narrow tasks.** -/
theorem narrowLaw {τ : RowTask P HP} (h : B.Fits Hz τ.stage) (hv : τ.kind.Valid HP.k) {n : ℕ}
    (hn : τ.detectors = some n) (ha : τ.frame.a = τ.stage) :
    NarrowLaw τ.frame HP.K HP.incomingCap (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.toHierarchyParams.atomCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ
      (fun y => HP.γ (B.detMax P τ.stage n y)) (τ.matrix B) HP.k := by
  obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)
  have hf := rate_pos τ.stage
  obtain ⟨hm0, hm1, hm2⟩ := matrix_bounds h hv
  have hcount (y : ZMod P) (hy : HP.γ (B.detMax P τ.stage n y) ≠ 0) :
      (#({w | HP.δ₁ * rate τ.stage ≤ τ.matrix B w y} : Finset (ZMod P)) : ℝ) ≤
        HP.R / rate τ.stage := by
    have hch := HierarchyBase.frameChannels (P := P) (Hz := Hz) h.le_exponent
    obtain ⟨F, l, κ, b⟩ := τ
    cases κ with
    | pilotCorr i =>
      obtain rfl : i + 1 = n := by simpa [RowTask.detectors] using hn
      exact HP.pilotInput_count_le _ _ hch hf (by norm_num) (by norm_num) h0 h1 hv hy
    | corr i =>
      obtain rfl : HP.k = n := by simpa [RowTask.detectors] using hn
      rw [detMax_last] at hy
      exact HP.correctionInput_count_le _ _ hch hf (by norm_num) h0 h1 hv hy
    | bin => simp [RowTask.detectors] at hn
    | copyBin j => simp [RowTask.detectors] at hn
    | score i => simp [RowTask.detectors] at hn
  refine ⟨fun v hQ => ?_, HP.ρ_nonneg, HP.ρ_le_one, HP.incomingCutoff_nonneg,
    HP.incomingCutoff_le_one, ⟨HP.η, HP.η_pos, HP.ρ_one, gate_le (by norm_num)⟩,
    ⟨HP.δ₁, HP.τ₀, 32 * HP.R, ?_, fun r hr => HP.incomingCutoff_one hr,
      fun v r hv' => HP.aux_zero_on_detector hv', fun y hy => ?_, Nat.le_ceil _⟩, hm0, hm1⟩
  · exact HP.prep_full_on_Q fun h0 =>
      hQ (HP.toHierarchyParams.atomCutoff_eq_zero_of_Q_eq_zero h0)
  · rw [HP.τ₀_eq]; norm_num
  · rw [ha]
    have hc := hcount y hy
    have hsub : #({w | HP.δ₁ < τ.matrix B w y / rate τ.stage} : Finset (ZMod P)) ≤
        #({w | HP.δ₁ * rate τ.stage ≤ τ.matrix B w y} : Finset (ZMod P)) :=
      card_le_card fun w hw => mem_filter.2 ⟨mem_univ _,
        ((lt_div_iff₀ hf).1 (mem_filter.1 hw).2).le⟩
    have hsub' : (#({w | HP.δ₁ < τ.matrix B w y / rate τ.stage} : Finset (ZMod P)) : ℝ) ≤
        HP.R / rate τ.stage := (Nat.cast_le.2 hsub).trans hc
    calc _ ≤ 32 * rate τ.stage * (HP.R / rate τ.stage) :=
          mul_le_mul_of_nonneg_left hsub' (by positivity)
      _ = 32 * HP.R := by rw [mul_assoc, mul_div_cancel₀ _ hf.ne']

/-- **The value of a narrow task**: it is the next correction. -/
theorem narrow_value {τ : RowTask P HP} (h : B.Fits Hz τ.stage) (hv : τ.kind.Valid HP.k) {n : ℕ}
    (hn : τ.detectors = some n) (x z : ZMod P) :
    rate τ.stage * HP.toHierarchyParams.atomCutoff (τ.matrix B x z / rate τ.stage) *
      HP.γ (B.detMax P τ.stage n z) = τ.kind.leftMatrix B τ.stage x z := by
  have hf := rate_pos τ.stage
  obtain ⟨h0, -, h2⟩ := matrix_bounds (B := B) h hv
  rw [HP.toHierarchyParams.atomCutoff_eq (div_nonneg (h0 x z) hf.le)
    ((div_le_iff₀ hf).2 (h2 x z))]
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ with
  | pilotCorr i =>
    obtain rfl : i + 1 = n := by simpa [RowTask.detectors] using hn
    exact (pilotE_succ i x z).symm
  | corr i =>
    obtain rfl : HP.k = n := by simpa [RowTask.detectors] using hn
    exact (corrE_succ i x z).symm
  | bin => simp [RowTask.detectors] at hn
  | copyBin j => simp [RowTask.detectors] at hn
  | score i => simp [RowTask.detectors] at hn

/-- The value of the final correction task is the final correction `B.corrE P τ.stage HP.k`. -/
theorem narrow_value_corr_last {τ : RowTask P HP} (h : B.Fits Hz τ.stage)
    (hk : τ.kind = .corr (HP.k - 1)) (x z : ZMod P) :
    rate τ.stage * HP.toHierarchyParams.atomCutoff (τ.matrix B x z / rate τ.stage) *
      HP.γ (B.detMax P τ.stage HP.k z) = B.corrE P τ.stage HP.k x z := by
  have hv : τ.kind.Valid HP.k := hk ▸ Nat.sub_lt HP.k_pos one_pos
  have hm : τ.detectors = some HP.k := by simp [RowTask.detectors, hk]
  refine (narrow_value h hv hm x z).trans ?_
  simp only [hk, RowKind.leftMatrix, Nat.sub_add_cancel HP.k_pos]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
