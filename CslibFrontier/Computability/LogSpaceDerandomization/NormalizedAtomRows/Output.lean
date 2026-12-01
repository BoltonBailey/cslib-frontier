/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.DenseRowRecipes
public import CslibFrontier.Computability.LogSpaceDerandomization.FourthRootHierarchyParams
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyAtomCutoff
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Reference
public import CslibFrontier.Computability.LogSpaceDerandomization.RowEntry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual uncentered normalized atom outputs

The scalar output uses the hierarchy's bounded atom cutoff and core row gate, divided by
`clip (second / ζ)`. The recipe identity retains the actual usage mask and full terminal
rank domain. No state, default or raw increment is translated or capped. Fourth-root
regularity is the fourth-moment adaptation of the normalization in §8.1 (printed p. 43)
of [OpenAI2026LogSpace], revision 7ef5c0cc. These deterministic scalar and support laws
do not establish recursive input moments or the integrated compression theorem.

The scalar normalization is Christian Reitwiessner's; the support/rank proof pattern
is adapted from Samuel Schlesinger's polynomial atom rows.
-/

public section
namespace Matrix.FourthRootHierarchyParams.NormalizedRow
open Finset Cslib Matrix Cslib.RowCompression
open scoped BigOperators
variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- Clip the uncentered denominator to the interval [1/2, 1]. -/
@[expose] noncomputable def clip (v : ℝ) : ℝ := max (1/2) (min 1 v)
/-- The clipped denominator stays in its required positive range. -/
lemma clip_bounds (v : ℝ) : (1/2 : ℝ) ≤ clip v ∧ clip v ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma clip_dist (v w : ℝ) : |clip v - clip w| ≤ |v-w| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

private noncomputable def denominatorRoot (v : ℝ) : ℝ := (clip v) ^ (-(4⁻¹ : ℝ))
private lemma denominatorRoot_pow (v : ℝ) : denominatorRoot v ^ 4 = (clip v)⁻¹ := by
  rw [denominatorRoot, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [clip_bounds v] : 0 ≤
    clip v)]
  norm_num [Real.rpow_neg_one]
private lemma denominatorRoot_bounds (v : ℝ) : 1 ≤ denominatorRoot v ∧ denominatorRoot v ≤ 2 := by
  have hc := clip_bounds v
  have hpos : 0 < clip v := by linarith
  have hr0 : 0 ≤ denominatorRoot v := Real.rpow_nonneg hpos.le _
  have hp := denominatorRoot_pow v
  have hi1 : 1 ≤ (clip v)⁻¹ := (one_le_inv₀ hpos).mpr hc.2
  have hi2 : (clip v)⁻¹ ≤ 2 := (inv_le_comm₀ hpos (by norm_num : (0:ℝ)<2)).mpr (by simpa using hc.1)
  refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
  · nlinarith [pow_lt_pow_left₀ (not_le.mp h) hr0 four_ne_zero]
  · nlinarith [pow_lt_pow_left₀ (not_le.mp h) (by norm_num) four_ne_zero]
private lemma denominatorRoot_dist (v w : ℝ) :
    |denominatorRoot v - denominatorRoot w| ≤ 4 * |v-w| := by
  have hv := denominatorRoot_bounds v
  have hw := denominatorRoot_bounds w
  have hpoly : |denominatorRoot v - denominatorRoot w| ≤
      |denominatorRoot v ^ 4 - denominatorRoot w ^ 4| := by
    have hfac : denominatorRoot v ^ 4 - denominatorRoot w ^ 4 =
        (denominatorRoot v-denominatorRoot w)*
          ((denominatorRoot v+denominatorRoot w)*
            (denominatorRoot v^2+denominatorRoot w^2)) := by ring
    have hf : 1 ≤ (denominatorRoot v+denominatorRoot w)*
        (denominatorRoot v^2+denominatorRoot w^2) := by
      nlinarith [sq_nonneg (denominatorRoot v-1), sq_nonneg (denominatorRoot w-1)]
    rw [hfac, abs_mul, abs_of_nonneg (by linarith :
      0 ≤ (denominatorRoot v+denominatorRoot w)*(denominatorRoot v^2+denominatorRoot w^2))]
    exact le_mul_of_one_le_right (abs_nonneg _) hf
  rw [denominatorRoot_pow, denominatorRoot_pow] at hpoly
  have hcv := clip_bounds v
  have hcw := clip_bounds w
  have hc0 : 0 < clip v * clip w := mul_pos (by linarith) (by linarith)
  have hid : |(clip v)⁻¹-(clip w)⁻¹| = |clip w-clip v|/(clip v*clip w) := by
    rw [← abs_of_pos hc0, ← abs_div]
    congr 1
    field_simp [ne_of_gt (show 0 < clip v by linarith), ne_of_gt (show 0 < clip w by linarith)]
  refine hpoly.trans ?_
  rw [hid, abs_sub_comm, div_le_iff₀ hc0]
  nlinarith [clip_dist v w, abs_nonneg (v - w), show 1 / 4 ≤ clip v * clip w by nlinarith]

/-- The decoder for a general entry function: the entry, the core rank gate and the clipped
second signal. -/
@[expose] noncomputable def entryOutput (φ : ℝ → ℝ) (scale x v q : ℝ) : ℝ :=
  φ x * HP.ρ q / clip (v / scale)

/-- Actual uncentered decoder: bounded atom cutoff, core rank gate and clipped second signal. -/
@[expose] noncomputable def output (scale x v q : ℝ) : ℝ :=
  entryOutput HP HP.toHierarchyParams.atomCutoff scale x v q

/-- The actual scalar normalized output is nonnegative on arbitrary real signals. -/
lemma output_nonneg (ζ d v r : ℝ) : 0 ≤ output HP ζ d v r :=
  div_nonneg (by positivity) (by linarith [clip_bounds (v / ζ)])

/-- Scalar range is uniform in both signals and the raw padded rank. -/
lemma output_le (ζ d v r : ℝ) :
    output HP ζ d v r ≤ 2 * HP.Q HP.toHierarchyParams.atomCap := by
  rw [output, entryOutput, div_le_iff₀ (by linarith [clip_bounds (v / ζ)])]
  nlinarith [clip_bounds (v / ζ), HP.Q_nonneg HP.toHierarchyParams.atomCap,
    mul_le_mul (HP.toHierarchyParams.atomCutoff_le d) (HP.ρ_le_one r)
      (HP.ρ_nonneg r) (HP.Q_nonneg HP.toHierarchyParams.atomCap)]

/-- The atom output vanishes below the entry threshold. -/
lemma entry_zero {scale x v q : ℝ} (hx : x ≤ HP.θ) : output HP scale x v q = 0 := by
  have hQ : HP.Q x = 0 := le_antisymm
    (by simpa only [max_eq_right (sub_nonpos.mpr hx)] using HP.Q_le x) (HP.Q_nonneg x)
  simp only [output, entryOutput, HP.toHierarchyParams.atomCutoff_eq_zero_of_Q_eq_zero hQ, zero_mul,
    zero_div]
/-- The actual closed rank gate annihilates the output. -/
lemma gate_zero {scale x v q : ℝ} (hq : HP.η₂ ≤ q) : output HP scale x v q = 0 := by
  simp only [output, entryOutput, HP.ρ_zero _ hq, mul_zero, zero_div]
/-- Ranks in the full-gate region give the same scalar output. -/
lemma gate_flat {scale x v q q' : ℝ} (hq : q ≤ HP.η) (hq' : q' ≤ HP.η) :
    output HP scale x v q = output HP scale x v q' := by
  simp only [output, entryOutput, HP.ρ_one _ hq, HP.ρ_one _ hq']

private lemma cutoff_root_dist : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x',
    |HP.toHierarchyParams.atomCutoff x ^ (4⁻¹ : ℝ) -
      HP.toHierarchyParams.atomCutoff x' ^ (4⁻¹ : ℝ)| ≤ L * |x-x'| := by
  obtain ⟨L, hL⟩ := HP.Q_root
  refine ⟨L, L.coe_nonneg, fun x x' => ?_⟩
  have h := hL.dist_le_mul (min HP.toHierarchyParams.atomCap (max 0 x))
    (min HP.toHierarchyParams.atomCap (max 0 x'))
  rw [Real.dist_eq, Real.dist_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)

section EntryOutput

variable {φ : ℝ → ℝ} {e T B Lq : ℝ} (hφ : RowEntry φ e T B Lq)
include hφ

private lemma entryOutput_root (scale x v q : ℝ) :
    entryOutput HP φ scale x v q ^ (4⁻¹ : ℝ) =
      φ x ^ (4⁻¹ : ℝ) * HP.ρ q ^ (4⁻¹ : ℝ) *
        denominatorRoot (v/scale) := by
  have hc : 0 ≤ clip (v / scale) := by linarith [clip_bounds (v / scale)]
  rw [entryOutput, Real.div_rpow (mul_nonneg (hφ.nonneg _) (HP.ρ_nonneg _)) hc,
    Real.mul_rpow (hφ.nonneg _) (HP.ρ_nonneg _),
    denominatorRoot, Real.rpow_neg hc, div_eq_mul_inv]

/-- Fourth-root regularity in the entry, second signal and raw rank, with the constant explicit in
those of the entry function and of the gate. -/
lemma entryOutput_root_dist {scale : ℝ} (hs : 0 < scale) {Lr : NNReal}
    (hr : LipschitzWith Lr fun t => HP.ρ t ^ (4⁻¹ : ℝ)) (x v q x' v' q' : ℝ) :
    |entryOutput HP φ scale x v q ^ (4⁻¹ : ℝ) - entryOutput HP φ scale x' v' q' ^ (4⁻¹ : ℝ)| ≤
      (2*Lq + 4*B/scale + 2*B*Lr) * (|x-x'| + |v-v'| + |q-q'|) := by
  have hq := hφ.root_dist
  have hLq : 0 ≤ Lq := by
    have := (abs_nonneg _).trans (hq 0 1)
    simpa using this
  have hB : 0 ≤ B := (Real.rpow_nonneg (hφ.nonneg 0) _).trans (hφ.root_le 0)
  have hbound (x : ℝ) : |φ x ^ (4⁻¹ : ℝ)| ≤ B := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hφ.nonneg _) _)]
    exact hφ.root_le _
  have hrbound (q : ℝ) : |HP.ρ q ^ (4⁻¹ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (HP.ρ_nonneg _) _)]
    exact Real.rpow_le_one (HP.ρ_nonneg _) (HP.ρ_le_one _) (by norm_num)
  have hc (v : ℝ) : |denominatorRoot (v/scale)| ≤ 2 :=
    (abs_of_nonneg (by linarith [denominatorRoot_bounds (v/scale)])).trans_le
      (denominatorRoot_bounds _).2
  rw [entryOutput_root HP hφ, entryOutput_root HP hφ]
  let a := φ x ^ (4⁻¹ : ℝ)
  let a' := φ x' ^ (4⁻¹ : ℝ)
  let b := HP.ρ q ^ (4⁻¹ : ℝ)
  let b' := HP.ρ q' ^ (4⁻¹ : ℝ)
  let c := denominatorRoot (v/scale)
  let c' := denominatorRoot (v'/scale)
  have hsplit : a*b*c-a'*b'*c' = (a-a')*b*c + a'*(b-b')*c + a'*b'*(c-c') := by ring
  change |a*b*c-a'*b'*c'| ≤ _
  rw [hsplit]
  have h1 : |(a-a')*b*c| ≤ 2*Lq*|x-x'| := by
    rw [abs_mul, abs_mul]
    calc _ ≤ (Lq*|x-x'|)*1*2 := mul_le_mul (mul_le_mul (hq x x') (hrbound q) (abs_nonneg _) (by
      positivity)) (hc v) (abs_nonneg _) (by positivity)
         _ = _ := by ring
  have h2 : |a'*(b-b')*c| ≤ 2*B*Lr*|q-q'| := by
    rw [abs_mul, abs_mul]
    calc _ ≤ B*(Lr*|q-q'|)*2 :=
           mul_le_mul (mul_le_mul (hbound x') (Real.dist_eq b b' ▸ hr.dist_le_mul q q')
             (abs_nonneg _) hB) (hc v) (abs_nonneg _) (by positivity)
         _ = _ := by ring
  have h3 : |a'*b'*(c-c')| ≤ (4*B/scale)*|v-v'| := by
    rw [abs_mul, abs_mul]
    have hh := denominatorRoot_dist (v/scale) (v'/scale)
    rw [← sub_div, abs_div, abs_of_pos hs] at hh
    calc _ ≤ B*1*(4*(|v-v'|/scale)) := mul_le_mul (mul_le_mul (hbound x') (hrbound q')
      (abs_nonneg _) hB) hh (abs_nonneg _) (by positivity)
         _ = _ := by ring
  have hnn : 0 ≤ 2 * Lq * (|v - v'| + |q - q'|) +
      4 * B / scale * (|x - x'| + |q - q'|) + 2 * B * Lr * (|x - x'| + |v - v'|) := by positivity
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith [h1, h2, h3, hnn]

/-- The decoder is nonnegative. -/
lemma entryOutput_nonneg (scale x v q : ℝ) : 0 ≤ entryOutput HP φ scale x v q :=
  div_nonneg (mul_nonneg (hφ.nonneg _) (HP.ρ_nonneg _)) (by linarith [clip_bounds (v / scale)])

/-- The fourth root has a uniform range. -/
lemma entryOutput_root_range (scale x v q : ℝ) :
    0 ≤ entryOutput HP φ scale x v q ^ (4⁻¹ : ℝ) ∧
    entryOutput HP φ scale x v q ^ (4⁻¹ : ℝ) ≤ 2 * B := by
  have hc := denominatorRoot_bounds (v / scale)
  have ha := Real.rpow_nonneg (hφ.nonneg x) (4⁻¹ : ℝ)
  have hb := Real.rpow_nonneg (HP.ρ_nonneg q) (4⁻¹ : ℝ)
  have hb1 := Real.rpow_le_one (HP.ρ_nonneg q) (HP.ρ_le_one q) (by norm_num : (0 : ℝ) ≤ 4⁻¹)
  rw [entryOutput_root HP hφ]
  have hab := mul_nonneg ha hb
  refine ⟨mul_nonneg hab (by linarith), ?_⟩
  have h₁ := (mul_le_of_le_one_right ha hb1).trans (hφ.root_le x)
  nlinarith

end EntryOutput

/-- The atom cutoff of the hierarchy is an entry function. -/
lemma exists_rowEntry_atomCutoff : ∃ L : ℝ,
    RowEntry HP.toHierarchyParams.atomCutoff HP.θ HP.toHierarchyParams.atomCap
      (HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) L := by
  obtain ⟨L, hL, h⟩ := cutoff_root_dist HP
  refine ⟨L, ⟨HP.toHierarchyParams.atomCutoff_nonneg, fun d hd => ?_, fun d d' hd hd' => ?_,
    fun d => ?_, h⟩⟩
  · exact HP.toHierarchyParams.atomCutoff_eq_zero_of_Q_eq_zero (le_antisymm
      (by simpa only [max_eq_right (sub_nonpos.mpr hd)] using HP.Q_le d) (HP.Q_nonneg d))
  · grind [HierarchyParams.atomCutoff]
  · exact Real.rpow_le_rpow (HP.toHierarchyParams.atomCutoff_nonneg _)
      (HP.toHierarchyParams.atomCutoff_le _) (by norm_num)

/-- Global fourth-root regularity in the entry, second signal and raw rank. -/
lemma root_dist {scale : ℝ} (hs : 0 < scale) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x v q x' v' q',
      |output HP scale x v q ^ (4⁻¹ : ℝ) - output HP scale x' v' q' ^ (4⁻¹ : ℝ)| ≤
        L * (|x-x'| + |v-v'| + |q-q'|) := by
  obtain ⟨L, h⟩ := exists_rowEntry_atomCutoff HP
  obtain ⟨⟨Lr, hr⟩, _⟩ := HP.cutoff_roots HP.ρ (by simp)
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (h.root_dist 0 1)
    simpa using this
  have hB : 0 ≤ HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (HP.Q_nonneg _) _
  exact ⟨_, by positivity, entryOutput_root_dist HP h hs hr⟩

/-- The actual hierarchy rank is positive. -/
lemma rank_pos : 0 < HP.K := by
  have hh : 0 ≤ 32 * (HP.k : ℝ) / HP.η := by positivity
  exact_mod_cast (by linarith [HP.gate] : (0 : ℝ) < HP.K)

/-- The fourth root has a uniform range independent of input magnitudes. -/
lemma root_range (scale x v q : ℝ) :
    0 ≤ output HP scale x v q ^ (4⁻¹ : ℝ) ∧
    output HP scale x v q ^ (4⁻¹ : ℝ) ≤
      2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ) := by
  obtain ⟨_, h⟩ := exists_rowEntry_atomCutoff HP
  exact entryOutput_root_range HP h scale x v q

/-- The actual entry threshold is separated from the closed rank gate. -/
lemma threshold_margin : 3*HP.η₂ < HP.θ := by
  linarith [HP.θ_pos, HP.η₂_lt, HP.δ₁_lt, HP.δ₀_lt_δ₁]


/-- The actual hierarchy rank exceeds the singleton domain. -/
lemma rank_gt_one : 1 < HP.K := by
  have hh : 0 ≤ 32 * (HP.k : ℝ) / HP.η := by positivity
  exact_mod_cast (by linarith [HP.gate] : (1 : ℝ) < HP.K)

/-- Only the denominator signal is masked; the raw first signal and its rank are intact. -/
lemma recipe_identity {V Γ Ω : Type*} [Fintype V] [Fintype Γ] [Fintype Ω]
    (X : Γ → V → Prop) (Y Yt : Ω → V → Prop)
    [∀ σ x, Decidable (X σ x)] [∀ σ x, Decidable (Y σ x)] [∀ σ x, Decidable (Yt σ x)]
    (raw : Matrix V V ℝ) (prep : Γ × Ω → Matrix V V ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) (b : ℝ) (σ : Γ × Ω) (x y : V) :
    DenseRowRecipe.normalized HP.toHierarchyParams.atomCutoff HP.ρ HP.K b X Y Yt raw prep σ x y =
      if Yt σ.2 y then output HP ζ (raw x y/b)
        (CorrectionRowRecipe.secondChannel X Yt ζ prep σ x y)
        (firstRank {z | Y σ.2 z} HP.K 0 (fun z ν => if ν=0 then raw x z/b else 0)) else 0 := by
  by_cases hy : Yt σ.2 y <;>
    simp only [DenseRowRecipe.normalized, CorrectionRowRecipe.secondChannel, hy, ↓reduceIte,
      output, entryOutput, clip, mul_div_cancel_left₀ _ hζ.ne', firstRank,
      max_eq_right kthLargest_nonneg, rowGate]


/-- Core scalar reduction, valid also where the preparatory mean is zero. -/
lemma entrySize_eq_first {d ζ q hstart : ℝ} {mask : Prop} [Decidable mask]
    (hd : 0 ≤ d) (hζ : 0 ≤ ζ) (hζh : ζ ≤ hstart)
    (hq : q ∈ Set.Icc 0 1) (hzero : d ≤ hstart → q = 0) :
    entrySize (fun ν : Fin 2 => if ν=0 then d else ζ*(if mask then q else 0)) = d := by
  simp only [entrySize, Fin.isValue, ↓reduceIte, one_ne_zero, abs_of_nonneg hd]
  split_ifs
  · by_cases hs : d ≤ hstart
    · simp [hzero hs, hd]
    · rw [max_eq_left_iff, abs_of_nonneg (mul_nonneg hζ hq.1)]
      exact (mul_le_of_le_one_right hζ hq.2).trans (hζh.trans (not_le.mp hs).le)
  · simp [hd]

/-- Dummy default entries contribute zero, for every sign and size of the default. -/
lemma default_zero {ι : Type*} (s : Finset ι) (a : State ι) (scale : ℝ) :
    output HP scale a.defaultValue 0 (firstRank s HP.K a.defaultValue a.row) = 0 := by
  by_cases hz : a.defaultValue ≤ HP.θ
  · exact entry_zero HP hz
  · exact gate_zero HP (by
      linarith [threshold_margin HP, HP.η_pos, HP.η_lt_η₂,
        default_le_firstRank (s := s) (K := HP.K) (z := a.defaultValue) (w := a.row)])



end Matrix.FourthRootHierarchyParams.NormalizedRow
