/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.MetaTree
public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import Mathlib.Tactic.Linarith

/-!
# Post-Segment Memory Difference Code

Three-piece prefix-free difference code `(I_AB, Δ_set, C_A|_{Δ_set})` recovering post-segment
memory `C_A` from `(mixMem C_bef C_A mask, ops_B)` ([LiLiangYuZhou2023], Sections 5.1 and 8.1).

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.postMemDiffCode`

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.postMemDiffCode_prefix_imp`
* `Cslib.DataStructure.Dictionary.CellProbe.length_postMemDiffCode_le`

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 5.1 and 8.1 (`arXiv:2306.02253v3`).
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.BitString

open Classical in
/-- Three-piece prefix-free difference code `(I_AB, Δ_set, C_A|_{Δ_set})` recovering the true
post-segment memory `C_A` from `(mixMem C_bef C_A mask, ops_B)`. -/
@[expose] noncomputable def postMemDiffCode {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ) (C_bef : Mem cells w)
    (mask : Finset (Fin cells)) (ops_A ops_B : List Op) : List Bool :=
  let C_A := (D.runInterval step₀ C_bef ops_A).2
  let C_mix := mixMem C_bef C_A mask
  let SB_sim := D.probedCellsInterval step₀ C_mix ops_B
  let CB_sim := (D.runInterval step₀ C_mix ops_B).2
  let I_AB := D.probedCellsInterval step₀ C_bef ops_A ∩ SB_sim
  let Δ_set := I_AB.filter fun j => C_A j ≠ CB_sim j
  encodeRestr SB_sim (fun j => decide (j ∈ I_AB)) ++
    (encodeRestr I_AB (fun j => decide (j ∈ Δ_set)) ++ encodeRestr Δ_set C_A)

open Classical in
/-- Given matching mixed memories `C_mix` and candidate operations `ops_B`, a prefix relation on
`postMemDiffCode ... ++ tail` equates the difference codes, preserves the tail prefix, equates
`S_B`, and recovers `C_A`. -/
theorem postMemDiffCode_prefix_imp {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ)
    {C_bef₁ C_bef₂ : Mem cells w} {mask₁ mask₂ : Finset (Fin cells)}
    {ops_A₁ ops_A₂ ops_B₁ ops_B₂ : List Op} {tail₁ tail₂ : List Bool}
    (hcm : mixMem C_bef₁ (D.runInterval step₀ C_bef₁ ops_A₁).2 mask₁ =
      mixMem C_bef₂ (D.runInterval step₀ C_bef₂ ops_A₂).2 mask₂)
    (hopsB : ops_B₁ = ops_B₂)
    (hsub₁ : D.probedCellsInterval step₀ C_bef₁ ops_B₁ ⊆ mask₁)
    (hsub₂ : D.probedCellsInterval step₀ C_bef₂ ops_B₂ ⊆ mask₂)
    (hdisj₁ : Disjoint (D.probedCellsInterval step₀ C_bef₁ ops_A₁ \
      D.probedCellsInterval step₀ C_bef₁ ops_B₁) mask₁)
    (hdisj₂ : Disjoint (D.probedCellsInterval step₀ C_bef₂ ops_A₂ \
      D.probedCellsInterval step₀ C_bef₂ ops_B₂) mask₂)
    (hpref : postMemDiffCode D step₀ C_bef₁ mask₁ ops_A₁ ops_B₁ ++ tail₁ <+:
      postMemDiffCode D step₀ C_bef₂ mask₂ ops_A₂ ops_B₂ ++ tail₂) :
    postMemDiffCode D step₀ C_bef₁ mask₁ ops_A₁ ops_B₁ =
      postMemDiffCode D step₀ C_bef₂ mask₂ ops_A₂ ops_B₂ ∧
      tail₁ <+: tail₂ ∧
      D.probedCellsInterval step₀ C_bef₁ ops_B₁ = D.probedCellsInterval step₀ C_bef₂ ops_B₂ ∧
      (D.runInterval step₀ C_bef₁ ops_A₁).2 = (D.runInterval step₀ C_bef₂ ops_A₂).2 := by
  set C_A₁ := (D.runInterval step₀ C_bef₁ ops_A₁).2
  set C_A₂ := (D.runInterval step₀ C_bef₂ ops_A₂).2
  set SB₁ := D.probedCellsInterval step₀ (mixMem C_bef₁ C_A₁ mask₁) ops_B₁
  set SB₂ := D.probedCellsInterval step₀ (mixMem C_bef₂ C_A₂ mask₂) ops_B₂
  set I₁ := D.probedCellsInterval step₀ C_bef₁ ops_A₁ ∩ SB₁
  set I₂ := D.probedCellsInterval step₀ C_bef₂ ops_A₂ ∩ SB₂
  set Δ₁ := I₁.filter fun j => C_A₁ j ≠ (D.runInterval step₀ (mixMem C_bef₁ C_A₁ mask₁) ops_B₁).2 j
  set Δ₂ := I₂.filter fun j => C_A₂ j ≠ (D.runInterval step₀ (mixMem C_bef₂ C_A₂ mask₂) ops_B₂).2 j
  have hSB_sim : SB₁ = SB₂ := by simp only [SB₁, SB₂, hcm, hopsB]
  obtain ⟨_, _, hSB_eq₁, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef₁ C_A₁ mask₁ ops_B₁ hsub₁
  obtain ⟨_, _, hSB_eq₂, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef₂ C_A₂ mask₂ ops_B₂ hsub₂
  change encodeRestr SB₁ (fun j => decide (j ∈ I₁)) ++
      (encodeRestr I₁ (fun j => decide (j ∈ Δ₁)) ++ encodeRestr Δ₁ C_A₁) ++ tail₁ <+:
    encodeRestr SB₂ (fun j => decide (j ∈ I₂)) ++
      (encodeRestr I₂ (fun j => decide (j ∈ Δ₂)) ++ encodeRestr Δ₂ C_A₂) ++ tail₂ at hpref
  simp only [List.append_assoc] at hpref
  obtain ⟨hm₁, hp2⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hSB_sim]) hpref
  have hI : I₁ = I₂ :=
    encodeRestr_subset_inj Finset.inter_subset_right Finset.inter_subset_right hSB_sim hm₁
  obtain ⟨hm₂, hp3⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hI]) hp2
  have hΔ : Δ₁ = Δ₂ :=
    encodeRestr_subset_inj (Finset.filter_subset _ _) (Finset.filter_subset _ _) hI hm₂
  obtain ⟨hm₃, htail⟩ := prefix_append_of_length_eq (by simp [length_encodeRestr, hΔ]) hp3
  have hout {C : Mem cells w} {ms : Finset (Fin cells)} {oA oB : List Op} {j : Fin cells}
      (hSB : D.probedCellsInterval step₀ (mixMem C (D.runInterval step₀ C oA).2 ms) oB =
        D.probedCellsInterval step₀ C oB)
      (hd : Disjoint (D.probedCellsInterval step₀ C oA \ D.probedCellsInterval step₀ C oB) ms)
      (hn : j ∉ D.probedCellsInterval step₀ C oA ∩
        D.probedCellsInterval step₀ (mixMem C (D.runInterval step₀ C oA).2 ms) oB) :
      (D.runInterval step₀ C oA).2 j = mixMem C (D.runInterval step₀ C oA).2 ms j :=
    (mixMem_eq_postMem_of_notMem_inter D step₀ C oA ms _ (fun x hx => by
      obtain ⟨hxm, hxA⟩ := Finset.mem_inter.mp hx
      exact not_not.mp fun hnxB =>
        Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hxA, hnxB⟩) hxm)
      (by rwa [hSB] at hn)).symm
  refine ⟨congrArg₂ (· ++ ·) hm₁ (congrArg₂ (· ++ ·) hm₂ hm₃),
    htail, hSB_eq₁.symm.trans (hSB_sim.trans hSB_eq₂), funext fun j => ?_⟩
  by_cases hjΔ : j ∈ Δ₁
  · exact encodeRestr_inj hΔ hm₃ j hjΔ
  · by_cases hjI : j ∈ I₁
    · have h1 := of_not_not fun h => hjΔ (Finset.mem_filter.mpr ⟨hjI, h⟩)
      have h2 := of_not_not fun h => (hΔ ▸ hjΔ) (Finset.mem_filter.mpr ⟨hI ▸ hjI, h⟩)
      simp only [h1, h2, hcm, hopsB]
    · exact (hout hSB_eq₁ hdisj₁ hjI).trans
        ((congrFun hcm j).trans (hout hSB_eq₂ hdisj₂ (show j ∉ I₂ from hI ▸ hjI)).symm)

open Classical in
/-- Under a disagreement bound `|(S_A ∩ S_B) ∩ {j | C_A j ≠ C_B j}| ≤ γ * m`, probe cap
`|S_B| ≤ m * t`, and `S_B ⊆ mask`, the 3-piece post-memory difference code has length at most
`2 * m * t + γ * m * w`. -/
theorem length_postMemDiffCode_le {Op : Type*} {Result : Op → Type} {cells w m : ℕ} {γ t : ℝ}
    (D : IndexedScheme Op Result cells w) (step₀ : ℕ) (C_bef : Mem cells w)
    (mask : Finset (Fin cells)) (ops_A ops_B : List Op)
    (hΔ_le :
      ((((D.probedCellsInterval step₀ C_bef ops_A ∩
          D.probedCellsInterval step₀ C_bef ops_B).filter fun j =>
          (D.runInterval step₀ C_bef ops_A).2 j ≠
            (D.runInterval step₀ C_bef ops_B).2 j).card : ℕ) : ℝ) ≤ γ * (m : ℝ))
    (hSB_cap : ((D.probedCellsInterval step₀ C_bef ops_B).card : ℝ) ≤ (m : ℝ) * t)
    (hsub : D.probedCellsInterval step₀ C_bef ops_B ⊆ mask) :
    ((postMemDiffCode D step₀ C_bef mask ops_A ops_B).length : ℝ) ≤
      2 * (m : ℝ) * t + γ * (m : ℝ) * (w : ℝ) := by
  set C_A := (D.runInterval step₀ C_bef ops_A).2
  set S_A := D.probedCellsInterval step₀ C_bef ops_A
  set SB_sim := D.probedCellsInterval step₀ (mixMem C_bef C_A mask) ops_B
  obtain ⟨_, _, hSB_eq, hCB_on⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D step₀ C_bef C_A mask ops_B hsub
  have hΔ_eq : ((S_A ∩ SB_sim).filter fun j =>
        C_A j ≠ (D.runInterval step₀ (mixMem C_bef C_A mask) ops_B).2 j).card =
      ((S_A ∩ D.probedCellsInterval step₀ C_bef ops_B).filter fun j =>
        C_A j ≠ (D.runInterval step₀ C_bef ops_B).2 j).card := by
    rw [show SB_sim = D.probedCellsInterval step₀ C_bef ops_B from hSB_eq]
    exact congrArg Finset.card <|
      Finset.filter_congr fun j hj => by rw [hCB_on j (Finset.inter_subset_right hj)]
  have hSB_cap' : (SB_sim.card : ℝ) ≤ (m : ℝ) * t := by
    rwa [show SB_sim = D.probedCellsInterval step₀ C_bef ops_B from hSB_eq]
  have hI_le : ((S_A ∩ SB_sim).card : ℝ) ≤ (m : ℝ) * t :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hSB_cap'
  have hΔ_w : ((w * ((S_A ∩ SB_sim).filter fun j =>
      C_A j ≠ (D.runInterval step₀ (mixMem C_bef C_A mask) ops_B).2 j).card : ℕ) : ℝ) ≤
      γ * (m : ℝ) * (w : ℝ) := by
    rw [hΔ_eq, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg w)
  have hlenΔ (S : Finset (Fin cells)) (f : Mem cells w) :
      (encodeRestr S f).length = w * S.card := by
    rw [length_encodeRestr, card_bitVec, ← pow_mul, Nat.clog_pow _ _ Nat.one_lt_two]
  simp only [postMemDiffCode, List.length_append, length_encodeRestr_bool, hlenΔ, Nat.cast_add]
  linarith [hSB_cap']

end Cslib.DataStructure.Dictionary.CellProbe
