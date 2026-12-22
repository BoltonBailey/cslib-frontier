/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.Potential
public import CslibFrontier.Algorithms.LatticeReduction.SlideReductionBlocks

import CslibFrontier.Foundations.Analysis.Lattice.Sublattice

/-!
# Unimodular block lifts and prefix Gram-determinant invariants

This module proves the equivalence between `gramPrefixDet` and squared prefix `latticeDet`,
defines the unimodular block-lift operator `blockLift` and its specification `IsBlockUpdate`, and
establishes determinant-invariance, determinant-potential (`slideDetPotential`), and polynomial
dual-swap step bounds (`slideSwapCount_le`) used by blockwise slide reduction.

## Main definitions

* `Cslib.Algorithms.LatticeReduction.blockLift`: unimodular lift of a projected block basis.
* `Cslib.Algorithms.LatticeReduction.IsBlockUpdate`: invariant specification for in-place block
  updates on `[a .. a + l)`.
* `Cslib.Algorithms.LatticeReduction.slideDetPotential`: determinant potential (§2.3).
* `Cslib.Algorithms.LatticeReduction.IsDualSwapStep`,
  `Cslib.Algorithms.LatticeReduction.slideSwapCount`: dual swap steps and step counter.

## Main results

* `Cslib.Algorithms.LatticeReduction.IsBlockUpdate.gramPrefixDet_eq_of_le`,
  `Cslib.Algorithms.LatticeReduction.IsBlockUpdate.gramPrefixDet_eq_of_ge`: prefix Gram-determinant
  preservation outside `[a .. a + l)`.
* `Cslib.Algorithms.LatticeReduction.slideDetPotential_ge_minNormalizedDet`: arbitrary-lattice
  positive lower bound via `minNormalizedDet`.
* `Cslib.Algorithms.LatticeReduction.dualSwapStep_of_gramSchmidt_lt`,
  `Cslib.Algorithms.LatticeReduction.isDualSVPReduced_of_gramSchmidt_le`,
  `Cslib.Algorithms.LatticeReduction.dualSwapStep_of_blockUpdate`,
  `Cslib.Algorithms.LatticeReduction.IsDualSwapStep.slideDetPotential_lt`,
  `Cslib.Algorithms.LatticeReduction.slideSwapCount_le`: strict potential decrease and polynomial
  dual-swap step bound (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8).

## References

* [D. Aggarwal, J. Li, P. Q. Nguyen, and N. Stephens-Davidowitz, *Slide Reduction,
  Revisited—Filling the Gaps in SVP Approximation*][AggarwalLiNguyenStephensDavidowitz2019]
-/

public section

open InnerProductSpace Module ZLattice Cslib.ForMathlib.ZLattice Cslib.ForMathlib.InnerProductSpace
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.LatticeReduction

section BlockLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Prefix Gram determinant equals squared lattice determinant of the prefix sublattice. -/
theorem gramPrefixDet_eq_latticeDet_sq {n m : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) (hm : m ≤ n) :
    gramPrefixDet b m =
      latticeDet (Submodule.span ℤ (Set.range fun j : Fin m => b ⟨j, by omega⟩)) ^ 2 := by
  have hcongr : (fun j : Fin m => b ⟨j, by omega⟩) = projBlock b 0 m (by omega) :=
    (projBlock_zero b (show 0 + m ≤ n by omega)).symm
  rw [hcongr, latticeDet_span_projBlock hb, ← Finset.prod_pow, gramPrefixDet]
  refine Finset.prod_bij (fun (j : Fin n) hj => ⟨(j : ℕ), (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun j _ => ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    fun j _ => congrArg (fun x => ‖gramSchmidt ℝ b x‖ ^ 2) (Fin.ext (by simp))

private theorem sqrt_gramPrefixDet_eq_latticeDet {n m : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) (hm : m ≤ n) :
    Real.sqrt (gramPrefixDet b m) =
      latticeDet (Submodule.span ℤ (Set.range fun j : Fin m => b ⟨j, by omega⟩)) := by
  rw [gramPrefixDet_eq_latticeDet_sq hb hm, Real.sqrt_sq (latticeDet_nonneg _)]

open Classical in
private noncomputable def blockLiftVec {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) (j : Fin l) : E :=
  if hm : c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)) then
    let z := Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm)
    ∑ t : Fin l, z t • b ⟨a + t, by omega⟩
  else b ⟨a + j, by omega⟩

/-- Lifts a basis `c_proj` of the projected block `B_{[a..a+l)}` back to the ambient `Fin n → E`
by keeping indices outside `[a .. a + l)` fixed and rewriting `b_[a..a+l)` using the integer
coefficients expressing `c_proj` in terms of `projBlock b a l ha`. -/
noncomputable def blockLift {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) : Fin n → E :=
  fun idx =>
    if _ : a ≤ (idx : ℕ) ∧ (idx : ℕ) < a + l then
      blockLiftVec b a l ha c_proj ⟨(idx : ℕ) - a, by omega⟩
    else b idx

/-- Specification of an in-place unimodular block update on `[a .. a + l)`: indices outside
`[a .. a + l)` stay fixed, the `(a + l)`-prefix `ℤ`-span stays invariant, and linear independence is
preserved. -/
structure IsBlockUpdate (a l : ℕ) {n : ℕ} (b c : Fin n → E) : Prop where
  /-- Bounds check for the updated slice. -/
  ha : a + l ≤ n
  /-- Updated ambient basis remains `ℝ`-linearly independent. -/
  li : LinearIndependent ℝ c
  /-- Entries outside `[a .. a + l)` are untouched. -/
  outside : ∀ j : Fin n, (j : ℕ) < a ∨ a + l ≤ (j : ℕ) → c j = b j
  /-- The prefix integer span `span ℤ (c_[0..a+l))` equals `span ℤ (b_[0..a+l))`. -/
  span_prefix_eq :
    Submodule.span ℤ (Set.range fun j : Fin (a + l) => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩)

theorem blockLift_outside {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) {j : Fin n} (hj : (j : ℕ) < a ∨ a + l ≤ (j : ℕ)) :
    blockLift b a l ha c_proj j = b j := by
  have hnot : ¬ (a ≤ (j : ℕ) ∧ (j : ℕ) < a + l) := by omega
  simp [blockLift, hnot]

private theorem blockLift_add_eq {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) (j : Fin l)
    (hm : c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    blockLift b a l ha c_proj ⟨a + j, by omega⟩ =
      ∑ t : Fin l,
        (Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm) t) •
          b ⟨a + t, by omega⟩ := by
  classical
  have h1 : a ≤ a + (j : ℕ) ∧ a + (j : ℕ) < a + l := by omega
  have hj' : (⟨a + (j : ℕ) - a, by omega⟩ : Fin l) = j := Fin.ext (by simp)
  dsimp only [blockLift]
  rw [dite_eq_left h1, hj']
  dsimp only [blockLiftVec]
  rw [dite_eq_left hm]

private theorem span_prefix_blockLift_eq {n : ℕ} (b : Fin n → E) (a l : ℕ)
    (ha : a + l ≤ n) (c_proj : Fin l → E) :
    Submodule.span ℤ (Set.range fun j : Fin a => blockLift b a l ha c_proj ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩) := by
  have hpre : (fun j : Fin a => blockLift b a l ha c_proj ⟨j, by omega⟩) =
      fun j : Fin a => b ⟨j, by omega⟩ :=
    funext fun j => blockLift_outside b a l ha c_proj (Or.inl j.isLt)
  rw [hpre]

/-- Projecting `blockLift b a l ha c_proj` onto `[a .. a + l)` recovers `c_proj` exactly. -/
theorem projBlock_blockLift {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E)
    (hmem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    projBlock (blockLift b a l ha c_proj) a l ha = c_proj := by
  classical
  ext j
  have hm := hmem j
  rw [projBlock_eq_projVec, blockLift_add_eq b a l ha c_proj j hm,
    projVec_congr_span (by omega) (span_prefix_blockLift_eq b a l ha c_proj), map_sum]
  calc ∑ t : Fin l, projVec b a
          (Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm) t •
            b ⟨a + t, by omega⟩)
      = ∑ t : Fin l,
          Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm) t •
            projBlock b a l ha t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_zsmul, projBlock_eq_projVec]
    _ = c_proj j := Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm)

private theorem blockLift_block_span_eq {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E)
    (hspan : Submodule.span ℤ (Set.range c_proj) =
      Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    Submodule.span ℤ (Set.range fun j : Fin l => blockLift b a l ha c_proj ⟨a + j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin l => b ⟨a + j, by omega⟩) := by
  classical
  have hmem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)) := fun j =>
    hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hz (j : Fin l) : ∃ zj : Fin l → ℤ,
      c_proj j = ∑ t : Fin l, zj t • projBlock b a l ha t ∧
      blockLift b a l ha c_proj ⟨a + j, by omega⟩ = ∑ t : Fin l, zj t • b ⟨a + t, by omega⟩ :=
    ⟨_, (Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℤ).1 (hmem j))).symm,
      blockLift_add_eq b a l ha c_proj j (hmem j)⟩
  choose z hz_eq hbl_eq using hz
  have swapSum (f : Fin l → E) (w : Fin l → ℤ) :
      ∑ j : Fin l, w j • ∑ t : Fin l, z j t • f t =
        ∑ t : Fin l, (∑ j : Fin l, w j * z j t) • f t := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
    (Submodule.span_le.2 fun _ ⟨m, hm⟩ => ?_)
  · rw [← hj]
    dsimp only
    rw [hbl_eq j]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rw [← hm]
    dsimp only
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (hspan.symm ▸ Submodule.subset_span ⟨m, rfl⟩ :
        projBlock b a l ha m ∈ Submodule.span ℤ (Set.range c_proj))
    have hlin : ∑ t : Fin l, ((∑ j : Fin l, w j * z j t) - if t = m then (1 : ℤ) else 0) •
        projBlock b a l ha t = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero, ← swapSum,
        Finset.sum_congr rfl fun j _ => congrArg (w j • ·) (hz_eq j).symm, hw]
      simp [ite_smul]
    have hcoef : ∀ t : Fin l, (∑ j : Fin l, w j * z j t) = if t = m then 1 else 0 := fun t =>
      sub_eq_zero.1 <| Fintype.linearIndependent_iff.1
        ((linearIndependent_projBlock hli ha).restrict_scalars' ℤ) _ hlin t
    have hsum_b : ∑ j : Fin l, w j • blockLift b a l ha c_proj ⟨a + j, by omega⟩ =
        b ⟨a + m, by omega⟩ := by
      calc ∑ j : Fin l, w j • blockLift b a l ha c_proj ⟨a + j, by omega⟩
          = ∑ j : Fin l, w j • ∑ t : Fin l, z j t • b ⟨a + t, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => by rw [hbl_eq j]
        _ = ∑ t : Fin l, (∑ j : Fin l, w j * z j t) • b ⟨a + t, by omega⟩ :=
            swapSum (fun t => b ⟨a + t, by omega⟩) w
        _ = ∑ t : Fin l, (if t = m then (1 : ℤ) else 0) • b ⟨a + t, by omega⟩ :=
            Finset.sum_congr rfl fun t _ => by rw [hcoef t]
        _ = b ⟨a + m, by omega⟩ := by simp [ite_smul]
    have hsum_mem : ∑ j : Fin l, w j • blockLift b a l ha c_proj ⟨a + j, by omega⟩ ∈
        Submodule.span ℤ
          (Set.range fun j : Fin l => blockLift b a l ha c_proj ⟨a + j, by omega⟩) :=
      Submodule.sum_mem (p := Submodule.span ℤ
          (Set.range fun j : Fin l => blockLift b a l ha c_proj ⟨a + j, by omega⟩)) fun j _ =>
        Submodule.smul_mem _ _
          (Submodule.subset_span (s := Set.range fun j : Fin l =>
            blockLift b a l ha c_proj ⟨a + j, by omega⟩) ⟨j, rfl⟩)
    exact hsum_b ▸ hsum_mem

omit [InnerProductSpace ℝ E] in
private theorem span_slice_le_of_eq_of_le {n m₁ m₂ : ℕ} {f g : Fin n → E}
    (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ n)
    (hpre : Submodule.span ℤ (Set.range fun t : Fin m₁ => f ⟨t, by omega⟩) ≤
      Submodule.span ℤ (Set.range fun t : Fin m₁ => g ⟨t, by omega⟩))
    (hout : ∀ j : Fin m₂, m₁ ≤ (j : ℕ) → f ⟨j, by omega⟩ = g ⟨j, by omega⟩) :
    Submodule.span ℤ (Set.range fun j : Fin m₂ => f ⟨j, by omega⟩) ≤
      Submodule.span ℤ (Set.range fun j : Fin m₂ => g ⟨j, by omega⟩) := by
  refine Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_
  rw [← hj]
  dsimp only
  by_cases hlt : (j : ℕ) < m₁
  · have hsub : Submodule.span ℤ (Set.range fun t : Fin m₁ => g ⟨t, by omega⟩) ≤
        Submodule.span ℤ (Set.range fun t : Fin m₂ => g ⟨t, by omega⟩) :=
      Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨t, by omega⟩, rfl⟩
    exact hsub (hpre (Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩))
  · rw [hout j (not_lt.1 hlt)]
    exact Submodule.subset_span ⟨j, rfl⟩

/-- Lifting any `ℤ`-basis `c_proj` of `B_{[a..a+l)}` yields a valid `IsBlockUpdate a l`. -/
theorem isBlockUpdate_blockLift {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E)
    (hc_span : Submodule.span ℤ (Set.range c_proj) =
      Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    IsBlockUpdate a l b (blockLift b a l ha c_proj) := by
  let c := blockLift b a l ha c_proj
  have hblk := blockLift_block_span_eq hli a l ha c_proj hc_span
  have hdir (f g : Fin n → E)
      (hout : ∀ j : Fin a, f ⟨j, by omega⟩ = g ⟨j, by omega⟩)
      (hblk' : Submodule.span ℤ (Set.range fun t : Fin l => f ⟨a + t, by omega⟩) ≤
        Submodule.span ℤ (Set.range fun t : Fin l => g ⟨a + t, by omega⟩)) :
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => f ⟨j, by omega⟩) ≤
        Submodule.span ℤ (Set.range fun j : Fin (a + l) => g ⟨j, by omega⟩) := by
    refine Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_
    rw [← hj]
    dsimp only
    by_cases hlt : (j : ℕ) < a
    · rw [hout ⟨j, hlt⟩]
      exact Submodule.subset_span ⟨j, rfl⟩
    · have hj' : (⟨(j : ℕ), by omega⟩ : Fin n) = ⟨a + ((j : ℕ) - a), by omega⟩ :=
        Fin.ext (Nat.add_sub_of_le (not_lt.1 hlt)).symm
      have hsub : Submodule.span ℤ (Set.range fun t : Fin l => g ⟨a + t, by omega⟩) ≤
          Submodule.span ℤ (Set.range fun t : Fin (a + l) => g ⟨t, by omega⟩) :=
        Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨a + t, by omega⟩, rfl⟩
      rw [show f ⟨(j : ℕ), by omega⟩ = f ⟨a + ((j : ℕ) - a), by omega⟩ from congrArg f hj']
      exact hsub (hblk' (Submodule.subset_span ⟨⟨(j : ℕ) - a, by omega⟩, rfl⟩))
  have hpre : Submodule.span ℤ (Set.range fun j : Fin (a + l) => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩) :=
    le_antisymm
      (hdir c b (fun j => blockLift_outside b a l ha c_proj (Or.inl j.isLt)) hblk.le)
      (hdir b c (fun j => (blockLift_outside b a l ha c_proj (Or.inl j.isLt)).symm) hblk.ge)
  have hfull : Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) := by
    have hsp (f g : Fin n → E)
        (hp : Submodule.span ℤ (Set.range fun j : Fin (a + l) => f ⟨j, by omega⟩) ≤
          Submodule.span ℤ (Set.range fun j : Fin (a + l) => g ⟨j, by omega⟩))
        (ho : ∀ j : Fin n, a + l ≤ (j : ℕ) → f j = g j) :
        Submodule.span ℤ (Set.range f) ≤ Submodule.span ℤ (Set.range g) :=
      span_slice_le_of_eq_of_le ha le_rfl hp ho
    exact le_antisymm
      (hsp c b hpre.le fun j hj => blockLift_outside b a l ha c_proj (Or.inr hj))
      (hsp b c hpre.ge fun j hj => (blockLift_outside b a l ha c_proj (Or.inr hj)).symm)
  have hli_c : LinearIndependent ℝ c := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hV : Submodule.span ℝ (Set.range c) = Submodule.span ℝ (Set.range b) := by
      rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range c), hfull,
        Submodule.span_span_of_tower ℤ ℝ]
    dsimp only [Set.finrank]
    rw [hV, finrank_span_eq_card hli]
  exact ⟨ha, hli_c, fun j hj => blockLift_outside b a l ha c_proj hj, hpre⟩

/-- A block update preserves the integer span of the full basis. -/
theorem IsBlockUpdate.span_eq {a l n : ℕ} {b c : Fin n → E} (h : IsBlockUpdate a l b c) :
    Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) :=
  le_antisymm
    (span_slice_le_of_eq_of_le h.ha le_rfl h.span_prefix_eq.le
      fun j hj => h.outside j (Or.inr hj))
    (span_slice_le_of_eq_of_le h.ha le_rfl h.span_prefix_eq.ge
      fun j hj => (h.outside j (Or.inr hj)).symm)

private theorem IsBlockUpdate.li_left {a l n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate a l b c) : LinearIndependent ℝ b := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  have hV : Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range c) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b), ← h.span_eq,
      Submodule.span_span_of_tower ℤ ℝ]
  dsimp only [Set.finrank]
  rw [hV, finrank_span_eq_card h.li]

/-- A block update preserves integral inner products. -/
theorem HasIntegralGram.of_isBlockUpdate {a l n : ℕ} {b c : Fin n → E}
    (hb : HasIntegralGram b) (h : IsBlockUpdate a l b c) : HasIntegralGram c :=
  hb.of_span_le fun j => h.span_eq ▸ Submodule.subset_span ⟨j, rfl⟩

/-- A block update leaves prefix Gram determinants `dₘ` unchanged for `m ≤ a`. -/
theorem IsBlockUpdate.gramPrefixDet_eq_of_le {a l n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate a l b c) {m : ℕ} (hm : m ≤ a) :
    gramPrefixDet c m = gramPrefixDet b m := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hgs : gramSchmidt ℝ c j = gramSchmidt ℝ b j :=
    gramSchmidt_congr_Iic fun i hi => h.outside i
      (Or.inl (lt_of_le_of_lt (Fin.le_def.1 hi) ((Finset.mem_filter.1 hj).2.trans_le hm)))
  rw [hgs]

/-- A block update leaves prefix Gram determinants `dₘ` unchanged for `a + l ≤ m ≤ n`. -/
theorem IsBlockUpdate.gramPrefixDet_eq_of_ge {a l n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate a l b c) {m : ℕ} (hma : a + l ≤ m) (hmn : m ≤ n) :
    gramPrefixDet c m = gramPrefixDet b m := by
  rw [gramPrefixDet_eq_latticeDet_sq h.li hmn, gramPrefixDet_eq_latticeDet_sq h.li_left hmn]
  congr 2
  exact le_antisymm
    (span_slice_le_of_eq_of_le hma hmn h.span_prefix_eq.le
      fun j hj => h.outside ⟨(j : ℕ), by omega⟩ (Or.inr hj))
    (span_slice_le_of_eq_of_le hma hmn h.span_prefix_eq.ge
      fun j hj => (h.outside ⟨(j : ℕ), by omega⟩ (Or.inr hj)).symm)

/-- A primal block update at `i * k` leaves all earlier primal projected blocks `j < i`
unchanged. -/
theorem IsBlockUpdate.projBlock_eq_of_primal_before {k i j n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate (i * k) k b c) (hji : j < i) :
    projBlock c (j * k) k (by
        have h1 : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k hji
        rw [Nat.add_one_mul] at h1; exact le_trans h1 (by have := h.ha; omega)) =
      projBlock b (j * k) k (by
        have h1 : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k hji
        rw [Nat.add_one_mul] at h1; exact le_trans h1 (by have := h.ha; omega)) := by
  have hjk : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k hji
  rw [Nat.add_one_mul] at hjk
  have hha := h.ha
  refine projBlock_congr_of_span (le_trans hjk (by omega)) ?_ fun t =>
    h.outside _ (Or.inl (by simp; omega))
  have hpre : (fun r : Fin (j * k) => c ⟨(r : ℕ), by have := r.isLt; omega⟩) =
      fun r : Fin (j * k) => b ⟨(r : ℕ), by have := r.isLt; omega⟩ :=
    funext fun r => h.outside ⟨(r : ℕ), by have := r.isLt; omega⟩
      (Or.inl (by dsimp; have := r.isLt; omega))
  rw [hpre]

/-- A block update on `[a .. a + l)` preserves the `ℤ`-span of the projected block
`B_{[a .. a + l)}`. -/
theorem IsBlockUpdate.span_projBlock_eq {a l n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate a l b c) :
    Submodule.span ℤ (Set.range (projBlock c a l h.ha)) =
      Submodule.span ℤ (Set.range (projBlock b a l h.ha)) := by
  have ha := h.ha
  have hproj (f : Fin n → E) (hf : ∀ j : Fin n, (j : ℕ) < a → f j = b j) :
      (Submodule.span ℤ (Set.range fun j : Fin (a + l) => f ⟨j, by omega⟩)).map
          ((projVec b a : E →ₗ[ℝ] E).restrictScalars ℤ) =
        Submodule.span ℤ (Set.range (projBlock f a l h.ha)) := by
    have hfpre : Submodule.span ℤ (Set.range fun j : Fin a => f ⟨j, by omega⟩) =
        Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩) := by
      rw [show (fun j : Fin a => f ⟨j, by omega⟩) = fun j : Fin a => b ⟨j, by omega⟩ from
        funext fun j => hf _ j.isLt]
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 fun _ ⟨_, ⟨j, rfl⟩, hy⟩ => ?_)
      (Submodule.span_le.2 fun _ ⟨t, ht⟩ => ?_)
    · rw [← hy]
      dsimp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
      by_cases hja : (j : ℕ) < a
      · rw [hf ⟨j, by omega⟩ hja, projVec_eq_zero_of_lt b hja]
        exact Submodule.zero_mem _
      · rw [show projVec b a (f ⟨j, by omega⟩) =
            projBlock f a l h.ha ⟨(j : ℕ) - a, by omega⟩ by
          rw [projBlock_eq_projVec, projVec_congr_span (by omega) hfpre]
          congr 2; exact Fin.ext (by dsimp; omega)]
        exact Submodule.subset_span ⟨_, rfl⟩
    · rw [← ht, projBlock_eq_projVec, projVec_congr_span (by omega) hfpre]
      exact Submodule.subset_span ⟨_, ⟨⟨a + t, by omega⟩, rfl⟩, rfl⟩
  have hmap := congrArg
    (Submodule.map ((projVec b a : E →ₗ[ℝ] E).restrictScalars ℤ)) h.span_prefix_eq
  rw [hproj c (fun j hj => h.outside j (Or.inl hj)), hproj b (fun _ _ => rfl)] at hmap
  exact hmap

end BlockLift

/-! ### Determinant potentials and dual-swap step bounds -/

section SlideReductionPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Determinant potential `Π_{i=1}^{⌊n/k⌋} det(B_{[0..i*k)})`
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8). -/
@[expose] noncomputable def slideDetPotential (k : ℕ) {n : ℕ} (b : Fin n → E) : ℝ :=
  ∏ i ∈ Finset.Icc 1 (n / k), Real.sqrt (gramPrefixDet b (i * k))

/-- The determinant potential is positive for any linearly independent basis. -/
theorem slideDetPotential_pos (k : ℕ) {n : ℕ} {b : Fin n → E} (hb : LinearIndependent ℝ b) :
    0 < slideDetPotential k b :=
  Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (gramPrefixDet_pos hb _)

/-- Squaring `slideDetPotential` yields the product of prefix Gram determinants `d_{i*k}`. -/
theorem slideDetPotential_sq (k : ℕ) {n : ℕ} (b : Fin n → E) :
    slideDetPotential k b ^ 2 = ∏ i ∈ Finset.Icc 1 (n / k), gramPrefixDet b (i * k) := by
  rw [slideDetPotential, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt ?_
  exact Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- For an integral-Gram linearly independent basis, `1 ≤ slideDetPotential k b`. -/
theorem one_le_slideDetPotential (k : ℕ) {n : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b) :
    1 ≤ slideDetPotential k b := by
  refine Finset.one_le_prod₀ fun i hi => Real.one_le_sqrt.2 ?_
  have hik : i * k ≤ n :=
    (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hi).2).trans (Nat.div_mul_le_self n k)
  exact one_le_gramPrefixDet hli hint hik

/-- Norm upper bound on the squared determinant potential:
`(slideDetPotential k b)² ≤ B^{k · (⌊n/k⌋(⌊n/k⌋ + 1)/2)}`. -/
theorem slideDetPotential_sq_le (k : ℕ) {n : ℕ} {b : Fin n → E} {B : ℝ}
    (hB : ∀ j : Fin n, ‖b j‖ ^ 2 ≤ B) :
    slideDetPotential k b ^ 2 ≤ B ^ (k * ((n / k) * (n / k + 1) / 2)) := by
  rw [slideDetPotential_sq]
  have hsum : ∑ i ∈ Finset.Icc 1 (n / k), i = (n / k) * (n / k + 1) / 2 := by
    have hr : ∑ i ∈ Finset.Icc 1 (n / k), i = ∑ i ∈ Finset.range (n / k + 1), i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), zero_add]
      rfl
    rw [hr, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  calc ∏ i ∈ Finset.Icc 1 (n / k), gramPrefixDet b (i * k)
      ≤ ∏ i ∈ Finset.Icc 1 (n / k), B ^ (i * k) := by
        refine Finset.prod_le_prod₀
          (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) fun i hi => ?_
        have hik : i * k ≤ n :=
          (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hi).2).trans (Nat.div_mul_le_self n k)
        exact gramPrefixDet_le hB hik
    _ = B ^ ∑ i ∈ Finset.Icc 1 (n / k), i * k := by rw [Finset.prod_pow_eq_pow_sum]
    _ = B ^ (k * ((n / k) * (n / k + 1) / 2)) := by rw [← Finset.sum_mul, hsum, mul_comm]

/-- Arbitrary-lattice positive lower bound on `slideDetPotential` via `minNormalizedDet L`. -/
theorem slideDetPotential_ge_minNormalizedDet (k : ℕ) {n : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) {L : Submodule ℤ E}
    (hsub : Submodule.span ℤ (Set.range b) ≤ L) :
    ∏ i ∈ Finset.Icc 1 (n / k), minNormalizedDet L ^ (i * k) ≤ slideDetPotential k b := by
  refine Finset.prod_le_prod₀
    (fun i _ => pow_nonneg (minNormalizedDet_nonneg L) (i * k)) fun i hi => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exfalso; simp only [Nat.div_zero, Finset.mem_Icc] at hi; omega
  · have hi0 : 0 < i * k := Nat.mul_pos (Finset.mem_Icc.1 hi).1 hk0
    have hik : i * k ≤ n :=
      (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hi).2).trans (Nat.div_mul_le_self n k)
    let U := Submodule.span ℤ (Set.range fun j : Fin (i * k) => b ⟨j, by omega⟩)
    have hUle : U ≤ L := Submodule.span_le.2 fun _ ⟨j, hj⟩ =>
      hj ▸ hsub (Submodule.subset_span ⟨⟨(j : ℕ), by omega⟩, rfl⟩)
    have hUne : U ≠ ⊥ := fun hbot => by
      have hmem0 : b ⟨0, by omega⟩ ∈ (⊥ : Submodule ℤ E) := by
        rw [← hbot]
        exact Submodule.subset_span ⟨⟨0, hi0⟩, rfl⟩
      exact hb.ne_zero ⟨0, by omega⟩ ((Submodule.mem_bot ℤ).1 hmem0)
    have hU_li : LinearIndependent ℝ (fun j : Fin (i * k) => b ⟨j, by omega⟩) :=
      hb.comp (Fin.castLE hik) (Fin.castLE_injective hik)
    have hrk : Module.finrank ℤ U = i * k := by
      rw [Module.finrank_eq_card_basis (Basis.span (hU_li.restrict_scalars' ℤ)), Fintype.card_fin]
    have hpow := pow_le_pow_left₀ (minNormalizedDet_nonneg L)
      (minNormalizedDet_le_normalizedDet hUle hUne) (i * k)
    have hnd_pow : normalizedDet U ^ (i * k) = latticeDet U := by
      rw [← hrk]; exact normalizedDet_pow_finrank (hrk ▸ hi0)
    rw [hnd_pow] at hpow
    rwa [sqrt_gramPrefixDet_eq_latticeDet hb hik]

/-- Positivity of the `minNormalizedDet` product lower bound. -/
theorem prod_minNormalizedDet_pos (k : ℕ) {n : ℕ} {b₀ : Fin n → E}
    (hb₀ : LinearIndependent ℝ b₀) :
    0 < ∏ i ∈ Finset.Icc 1 (n / k),
      minNormalizedDet (Submodule.span ℤ (Set.range b₀)) ^ (i * k) := by
  refine Finset.prod_pos fun i hi => pow_pos ?_ _
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp at hi
  · let L := Submodule.span ℤ (Set.range b₀)
    let V := Submodule.span ℝ (L : Set E)
    have hV : V = Submodule.span ℝ (Set.range b₀) := Submodule.span_span_of_tower ℤ ℝ _
    have : FiniteDimensional ℝ V := hV ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range b₀)
    let ΛR := ZLattice.restrictToSpan L
    have : DiscreteTopology L := ZLattice.discreteTopology_span_int hb₀
    have : DiscreteTopology ΛR := ZLattice.discreteTopology_restrictToSpan L
    have : IsZLattice ℝ ΛR := ZLattice.isZLattice_restrictToSpan L
    have : Nontrivial V := ⟨⟨⟨b₀ ⟨0, hn0⟩,
      Submodule.subset_span (Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩)⟩, 0, by simp [hb₀.ne_zero]⟩⟩
    rw [← minNormalizedDet_restrictToSpan L]
    exact minNormalizedDet_pos (ZLattice.ne_bot ΛR)

/-- A primal block update leaves `slideDetPotential k` invariant. -/
theorem IsBlockUpdate.slideDetPotential_eq_of_primal {k i n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate (i * k) k b c) :
    slideDetPotential k c = slideDetPotential k b := by
  refine Finset.prod_congr rfl fun j hj => congrArg Real.sqrt ?_
  have hjn : j * k ≤ n :=
    (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hj).2).trans (Nat.div_mul_le_self n k)
  rcases le_or_gt j i with hle | hlt
  · exact h.gramPrefixDet_eq_of_le (Nat.mul_le_mul_right k hle)
  · have hge : i * k + k ≤ j * k := by
      have : i + 1 ≤ j := hlt
      simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k this
    exact h.gramPrefixDet_eq_of_ge hge hjn

/-- A dual swap step with slack factor `θ`: a dual block update on `[i*k+1 .. (i+1)*k+1)` that
strictly shrinks `det(B_{[0..(i+1)*k)})` by a factor `< θ⁻¹`. -/
@[expose] def IsDualSwapStep (k : ℕ) (θ : ℝ) {n : ℕ} (b c : Fin n → E) : Prop :=
  ∃ i : ℕ, ∃ _ : (i + 1) * k + 1 ≤ n,
    IsBlockUpdate (i * k + 1) k b c ∧
    Real.sqrt (gramPrefixDet c ((i + 1) * k)) <
      θ⁻¹ * Real.sqrt (gramPrefixDet b ((i + 1) * k))

/-- A dual swap step strictly decreases `slideDetPotential k` by a factor `< θ⁻¹`. -/
theorem IsDualSwapStep.slideDetPotential_lt {k n : ℕ} {θ : ℝ} {b c : Fin n → E}
    (h : IsDualSwapStep k θ b c) (hk : 0 < k) :
    slideDetPotential k c < θ⁻¹ * slideDetPotential k b := by
  obtain ⟨i, hi, hupd, hlt⟩ := h
  have hb := hupd.li_left
  have himem : i + 1 ∈ Finset.Icc 1 (n / k) := Finset.mem_Icc.2
    ⟨Nat.succ_pos i, (Nat.le_div_iff_mul_le hk).2 (by omega)⟩
  have hrest :
      ∏ j ∈ (Finset.Icc 1 (n / k)).erase (i + 1), Real.sqrt (gramPrefixDet c (j * k)) =
        ∏ j ∈ (Finset.Icc 1 (n / k)).erase (i + 1), Real.sqrt (gramPrefixDet b (j * k)) := by
    refine Finset.prod_congr rfl fun j hj => congrArg Real.sqrt ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hj
    have hjn : j * k ≤ n :=
      (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hmem).2).trans (Nat.div_mul_le_self n k)
    rcases lt_or_gt_of_ne hne with hlt_j | hgt_j
    · have hle : j * k ≤ i * k + 1 :=
        (Nat.mul_le_mul_right k (Nat.lt_succ_iff.1 hlt_j)).trans (Nat.le_succ _)
      exact hupd.gramPrefixDet_eq_of_le hle
    · have hge : i * k + 1 + k ≤ j * k := by
        have h2 : (i + 2) * k ≤ j * k := Nat.mul_le_mul_right k hgt_j
        have h3 : i * k + 2 * k = (i + 2) * k := by ring
        omega
      exact hupd.gramPrefixDet_eq_of_ge hge hjn
  rw [slideDetPotential, slideDetPotential, ← Finset.mul_prod_erase _ _ himem,
    ← Finset.mul_prod_erase _ _ himem, hrest, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hlt
    (Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (gramPrefixDet_pos hb _))

/-- A dual block update `c` over `b` satisfying `θ * ‖b*_{(i+1)k}‖ < ‖c*_{(i+1)k}‖` (`0 < θ`) is
an `IsDualSwapStep k θ`. -/
theorem dualSwapStep_of_gramSchmidt_lt {k i n : ℕ} {θ : ℝ} {b c : Fin n → E}
    (hθ : 0 < θ) (hi : (i + 1) * k + 1 ≤ n) (hc : IsBlockUpdate (i * k + 1) k b c)
    (hlt : θ * ‖gramSchmidt ℝ b ⟨(i + 1) * k, by omega⟩‖ <
      ‖gramSchmidt ℝ c ⟨(i + 1) * k, by omega⟩‖) :
    IsDualSwapStep k θ b c := by
  refine ⟨i, hi, hc, ?_⟩
  let idx : Fin n := ⟨(i + 1) * k, by omega⟩
  have hb := hc.li_left
  have hgs_b : 0 < ‖gramSchmidt ℝ b idx‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have hgs_c : 0 < ‖gramSchmidt ℝ c idx‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hc.li)
  have hd_eq : gramPrefixDet c ((i + 1) * k + 1) = gramPrefixDet b ((i + 1) * k + 1) :=
    hc.gramPrefixDet_eq_of_ge (by rw [Nat.add_one_mul]; omega) hi
  have hsq_eq :
      Real.sqrt (gramPrefixDet c ((i + 1) * k)) * ‖gramSchmidt ℝ c idx‖ =
        Real.sqrt (gramPrefixDet b ((i + 1) * k)) * ‖gramSchmidt ℝ b idx‖ := by
    have hsqrt := congrArg Real.sqrt hd_eq
    rwa [gramPrefixDet_succ c idx, gramPrefixDet_succ b idx,
      Real.sqrt_mul (gramPrefixDet_pos hc.li _).le, Real.sqrt_sq hgs_c.le,
      Real.sqrt_mul (gramPrefixDet_pos hb _).le, Real.sqrt_sq hgs_b.le] at hsqrt
  calc Real.sqrt (gramPrefixDet c ((i + 1) * k))
      = Real.sqrt (gramPrefixDet b ((i + 1) * k)) * ‖gramSchmidt ℝ b idx‖ /
          ‖gramSchmidt ℝ c idx‖ := eq_div_of_mul_eq hgs_c.ne' hsq_eq
    _ < Real.sqrt (gramPrefixDet b ((i + 1) * k)) * ‖gramSchmidt ℝ b idx‖ /
          (θ * ‖gramSchmidt ℝ b idx‖) :=
        div_lt_div_of_pos_left (mul_pos (Real.sqrt_pos.2 (gramPrefixDet_pos hb _)) hgs_b)
          (mul_pos hθ hgs_b) hlt
    _ = θ⁻¹ * Real.sqrt (gramPrefixDet b ((i + 1) * k)) := by field_simp [hθ.ne', hgs_b.ne']

/-- If a `δ`-DSVP-reduced dual block update `c` over `b` does not satisfy
`θ * ‖b*_{(i+1)k}‖ < ‖c*_{(i+1)k}‖`, then the dual block of `b` is `(θ * δ)`-DSVP-reduced. -/
theorem isDualSVPReduced_of_gramSchmidt_le {k i n : ℕ} {θ δ : ℝ} {b c : Fin n → E}
    (hθ : 0 < θ) (hc : IsBlockUpdate (i * k + 1) k b c)
    (hdual_c : IsDualSVPReduced δ (projBlock c (i * k + 1) k hc.ha))
    (hle : ‖gramSchmidt ℝ c ⟨(i + 1) * k, by have := hc.ha; rw [Nat.add_one_mul]; omega⟩‖ ≤
      θ * ‖gramSchmidt ℝ b ⟨(i + 1) * k, by have := hc.ha; rw [Nat.add_one_mul]; omega⟩‖) :
    IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k hc.ha) := by
  have hha := hc.ha
  have hb := hc.li_left
  obtain ⟨hli_c, hk, hc_svp⟩ := hdual_c
  have hli_b := linearIndependent_projBlock hb hc.ha
  have hlam_eq : ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_c))) =
      ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_b))) := by
    rw [span_revDualFamily_eq_of_span_eq hli_c hli_b hc.span_projBlock_eq]
  let idx : Fin n := ⟨(i + 1) * k, by rw [Nat.add_one_mul]; omega⟩
  have hnorm_eq (f : Fin n → E) (hli_f : LinearIndependent ℝ f) :
      ‖revDualFamily (linearIndependent_projBlock hli_f hc.ha) ⟨0, hk⟩‖ =
        ‖gramSchmidt ℝ f idx‖⁻¹ := by
    rw [norm_revDualFamily_zero hk, gramSchmidt_projBlock]
    exact congrArg (fun j : Fin n => ‖gramSchmidt ℝ f j‖⁻¹)
      (Fin.ext (by simp [idx, Nat.add_one_mul]; omega))
  have hgs_b : 0 < ‖gramSchmidt ℝ b idx‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have hgs_c : 0 < ‖gramSchmidt ℝ c idx‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hc.li)
  have hinv_le : ‖gramSchmidt ℝ b idx‖⁻¹ ≤ θ * ‖gramSchmidt ℝ c idx‖⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hgs_c, inv_mul_le_iff₀ hgs_b]
    exact hle.trans (le_of_eq (mul_comm _ _))
  refine ⟨hli_b, hk, ?_⟩
  rw [hnorm_eq b hb]
  calc ‖gramSchmidt ℝ b idx‖⁻¹
      ≤ θ * ‖gramSchmidt ℝ c idx‖⁻¹ := hinv_le
    _ = θ * ‖revDualFamily hli_c ⟨0, hk⟩‖ := by rw [hnorm_eq c hc.li]
    _ ≤ θ * (δ * ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_c)))) :=
        mul_le_mul_of_nonneg_left hc_svp hθ.le
    _ = (θ * δ) * ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_b))) := by
        rw [hlam_eq, mul_assoc]

/-- A dual block update that replaces a `(θ * δ)`-DSVP-violating dual block with a `δ`-DSVP-reduced
dual block is an `IsDualSwapStep k θ`. -/
theorem dualSwapStep_of_blockUpdate {k i n : ℕ} {θ δ : ℝ} {b c : Fin n → E}
    (hθ : 0 < θ) (hc : IsBlockUpdate (i * k + 1) k b c)
    (hdual_c : IsDualSVPReduced δ (projBlock c (i * k + 1) k hc.ha))
    (hnot_b : ¬ IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k hc.ha)) :
    IsDualSwapStep k θ b c := by
  have hi : (i + 1) * k + 1 ≤ n := by have := hc.ha; rw [Nat.add_one_mul]; omega
  refine dualSwapStep_of_gramSchmidt_lt hθ hi hc ?_
  by_contra! hle
  exact hnot_b (isDualSVPReduced_of_gramSchmidt_le hθ hc hdual_c hle)

/-- A single step of a slide-reduction run: either a strict dual swap step `IsDualSwapStep k θ`
or a span- and linear-independence-preserving step that does not increase `slideDetPotential k`. -/
@[expose] def IsSlideStep (k : ℕ) (θ : ℝ) {n : ℕ} (b c : Fin n → E) : Prop :=
  IsDualSwapStep k θ b c ∨
    (LinearIndependent ℝ c ∧ Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      slideDetPotential k c ≤ slideDetPotential k b)

open Classical in
/-- The number of dual swap steps among the first `T` steps of a slide-reduction run `b`. -/
noncomputable def slideSwapCount (k : ℕ) (θ : ℝ) {n : ℕ} (b : ℕ → Fin n → E) (T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => IsDualSwapStep k θ (b t) (b (t + 1))).card

@[simp]
theorem slideSwapCount_zero (k : ℕ) (θ : ℝ) {n : ℕ} (b : ℕ → Fin n → E) :
    slideSwapCount k θ b 0 = 0 := by
  simp [slideSwapCount]

theorem slideSwapCount_succ (k : ℕ) (θ : ℝ) {n : ℕ} (b : ℕ → Fin n → E) (T : ℕ)
    [Decidable (IsDualSwapStep k θ (b T) (b (T + 1)))] :
    slideSwapCount k θ b (T + 1) =
      slideSwapCount k θ b T + if IsDualSwapStep k θ (b T) (b (T + 1)) then 1 else 0 := by
  classical
  simp only [slideSwapCount, Finset.card_filter, Finset.sum_range_succ]
  split_ifs <;> rfl

private theorem slide_run_invariant {k n : ℕ} (hk : 0 < k) {θ : ℝ} (hθ : 0 < θ)
    {b : ℕ → Fin n → E} (hli : LinearIndependent ℝ (b 0))
    (T : ℕ) (hstep : ∀ t < T, IsSlideStep k θ (b t) (b (t + 1))) :
    LinearIndependent ℝ (b T) ∧
      Submodule.span ℤ (Set.range (b T)) = Submodule.span ℤ (Set.range (b 0)) ∧
      slideDetPotential k (b T) * θ ^ slideSwapCount k θ b T ≤ slideDetPotential k (b 0) := by
  classical
  induction T with
  | zero => exact ⟨hli, rfl, by simp⟩
  | succ T ih =>
    obtain ⟨hliT, hspT, hpotT⟩ := ih fun t ht => hstep t (Nat.lt_succ_of_lt ht)
    rw [slideSwapCount_succ]
    by_cases hs : IsDualSwapStep k θ (b T) (b (T + 1))
    · simp only [hs, ↓reduceIte, pow_succ]
      have hp := hs.slideDetPotential_lt hk
      obtain ⟨_, _, hupd, _⟩ := hs
      refine ⟨hupd.li, hupd.span_eq.trans hspT, ?_⟩
      have hlt : slideDetPotential k (b (T + 1)) * θ ≤ slideDetPotential k (b T) := by
        rw [inv_mul_eq_div, lt_div_iff₀ hθ] at hp
        exact hp.le
      calc slideDetPotential k (b (T + 1)) * (θ ^ slideSwapCount k θ b T * θ)
          = slideDetPotential k (b (T + 1)) * θ * θ ^ slideSwapCount k θ b T := by ring
        _ ≤ slideDetPotential k (b T) * θ ^ slideSwapCount k θ b T :=
            mul_le_mul_of_nonneg_right hlt (pow_nonneg hθ.le _)
        _ ≤ slideDetPotential k (b 0) := hpotT
    · obtain ⟨hlic, hspc, hle⟩ := (hstep T (Nat.lt_succ_self T)).resolve_left hs
      simp only [hs, ↓reduceIte, add_zero]
      refine ⟨hlic, hspc.trans hspT, ?_⟩
      calc slideDetPotential k (b (T + 1)) * θ ^ slideSwapCount k θ b T
          ≤ slideDetPotential k (b T) * θ ^ slideSwapCount k θ b T :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg hθ.le _)
        _ ≤ slideDetPotential k (b 0) := hpotT

/-- Polynomial exponential-form bound on dual swap steps: along any run of `T` slide-reduction steps
from an integral-Gram linearly independent `b 0` with `‖b 0 j‖² ≤ B`,
`θ ^ (2 * slideSwapCount k θ b T) ≤ B ^ (k * ((n / k) * (n / k + 1) / 2))`. -/
theorem theta_pow_slideSwapCount_le {k n : ℕ} (hk : 0 < k) {θ B : ℝ} (hθ : 0 < θ)
    {b : ℕ → Fin n → E} (hli : LinearIndependent ℝ (b 0)) (hint : HasIntegralGram (b 0))
    (hB : ∀ j : Fin n, ‖b 0 j‖ ^ 2 ≤ B) (T : ℕ)
    (hstep : ∀ t < T, IsSlideStep k θ (b t) (b (t + 1))) :
    θ ^ (2 * slideSwapCount k θ b T) ≤ B ^ (k * ((n / k) * (n / k + 1) / 2)) := by
  obtain ⟨hliT, hspT, hpotT⟩ := slide_run_invariant hk hθ hli T hstep
  have hintT : HasIntegralGram (b T) :=
    hint.of_span_le fun j => hspT ▸ Submodule.subset_span ⟨j, rfl⟩
  have hpow : θ ^ slideSwapCount k θ b T ≤ slideDetPotential k (b 0) :=
    (le_mul_of_one_le_left (pow_nonneg hθ.le _) (one_le_slideDetPotential k hliT hintT)).trans hpotT
  have hsq := pow_le_pow_left₀ (pow_nonneg hθ.le _) hpow 2
  rw [← pow_mul, mul_comm _ 2] at hsq
  exact hsq.trans (slideDetPotential_sq_le k hB)

/-- Polynomial bound on the number of dual swap steps (`[AggarwalLiNguyenStephensDavidowitz2019]`,
§2.3, p. 8): at most `(k · (⌊n/k⌋(⌊n/k⌋ + 1)/2)) * log B / (2 * log θ)` dual swap steps occur
along any slide-reduction run from an integral-Gram basis `b 0` with `‖b 0 j‖² ≤ B`. -/
theorem slideSwapCount_le {k n : ℕ} (hk : 0 < k) {θ B : ℝ} (hθ : 1 < θ)
    {b : ℕ → Fin n → E} (hli : LinearIndependent ℝ (b 0)) (hint : HasIntegralGram (b 0))
    (hB : ∀ j : Fin n, ‖b 0 j‖ ^ 2 ≤ B) (T : ℕ)
    (hstep : ∀ t < T, IsSlideStep k θ (b t) (b (t + 1))) :
    (slideSwapCount k θ b T : ℝ) ≤
      ((k * ((n / k) * (n / k + 1) / 2) : ℕ) : ℝ) * Real.log B / (2 * Real.log θ) := by
  have hlog := Real.log_le_log (pow_pos (by linarith : 0 < θ) _)
    (theta_pow_slideSwapCount_le hk (by linarith : 0 < θ) hli hint hB T hstep)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow] at hlog
  rw [show (2 : ℝ) * (slideSwapCount k θ b T : ℝ) * Real.log θ =
    (slideSwapCount k θ b T : ℝ) * (2 * Real.log θ) by ring] at hlog
  exact (le_div_iff₀ (mul_pos zero_lt_two (Real.log_pos hθ))).2 hlog

end SlideReductionPotential

end Cslib.Algorithms.LatticeReduction
