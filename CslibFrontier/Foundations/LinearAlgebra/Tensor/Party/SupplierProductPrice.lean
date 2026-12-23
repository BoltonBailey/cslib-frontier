/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCopyLimit
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductTensor
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierOrder
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism

/-!
# Additivity of exterior supplier values on complementary summands

The nonzero fixed-copy sectors for a direct sum correspond to independent nonzero sectors of
its summands. Their log prices and bias credits add. Optimizing at each copy count and taking
the common limit gives the direct-sum rule, including empty summands and arbitrary finite
supplier index types.

## Main results

* `supplierExteriorValue_productSummands` gives additivity for consecutive blocks of parties.
* `finiteSupplierExteriorValue_productSummands` expresses the same law on a disjoint union
  of arbitrary finite party types.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Filter
open scoped Topology

namespace Cslib.PartyTensor
variable {K E H : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {n m : ℕ}

private abbrev nz {J : Type} (T : PartyTensor K J) := ∃ x, T.entry x ≠ 0

private theorem nz_pair {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [DecidableEq κ] (f : ι → κ) (g : ι' → κ)
    (S : PartyTensor K ι) (T : PartyTensor K ι') :
    nz (push f S * push g T) ↔ nz S ∧ nz T := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨_, left_ne_zero_of_mul hx⟩, ⟨_, right_ne_zero_of_mul hx⟩⟩
  · rintro ⟨⟨x, hx⟩, y, hy⟩
    exact ⟨fun _ => (fun j => x j.val, fun j => y j.val), mul_ne_zero hx hy⟩

private noncomputable abbrev tensorAt {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    {l : ℕ} (A : Fin l → Submodule K V) (k : ℕ) (p : Fin l → ℕ) :=
  supplierSector A k p (topVolume K (Fin k → V))

private theorem summand_sector_nz [Nonempty (Fin (n + m))]
    (A : Fin n → Submodule K E) (B : Fin m → Submodule K H) (k : ℕ) (p : Fin (n + m) → ℕ) :
    nz (tensorAt (summandSuppliers A B) k p) ↔
      nz (tensorAt A k (fun i => p (i.castAdd m))) ∧
      nz (tensorAt B k (fun i => p (i.natAdd n))) := by
  have h := supplierSector_productSummands A B k p
    (topVolume K (Fin k → E × H)) (topVolume K (Fin k → E)) (topVolume K (Fin k → H))
  have mono {S T : PartyTensor K (Fin (n + m))} (h : S ≤ T) : nz S → nz T :=
    fun ⟨_, hx⟩ => ((CoveredBy.single h).exists_entry_ne_zero hx).choose_spec
  exact (Iff.intro (mono h.1) (mono h.2)).trans (nz_pair _ _ _ _)

private noncomputable def rawScore {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {l : ℕ}
    (A : Fin l → Submodule K V) (F : SpectralPoint K (Fin l)) (r : ℝ) (θ : Fin l → ℝ)
    (k : ℕ) (p : Fin l → ℕ) : ℝ :=
  (r * Real.log (F (tensorAt A k p)) + ∑ i, θ i * (p i : ℝ)) / k

private theorem summand_rawScore [Nonempty (Fin (n + m))]
    (A : Fin n → Submodule K E) (B : Fin m → Submodule K H) (F : SpectralPoint K (Fin (n + m)))
    (r : ℝ) (θ : Fin (n + m) → ℝ) (k : ℕ) (p : Fin (n + m) → ℕ)
    (hn : nz (tensorAt (summandSuppliers A B) k p)) :
    rawScore (summandSuppliers A B) F r θ k p =
      rawScore A (F.pull (Fin.castAdd m)) r (θ ∘ Fin.castAdd m) k (p ∘ Fin.castAdd m) +
      rawScore B (F.pull (Fin.natAdd n)) r (θ ∘ Fin.natAdd n) k (p ∘ Fin.natAdd n) := by
  let S := tensorAt A k (p ∘ Fin.castAdd m)
  let T := tensorAt B k (p ∘ Fin.natAdd n)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (summand_sector_nz A B k p).mp hn
  have hf : 0 < F (push (Fin.castAdd m) S) :=
    zero_lt_one.trans_le (F.one_le (push_entry_ne_zero (Fin.castAdd m) hx))
  have hg : 0 < F (push (Fin.natAdd n) T) :=
    zero_lt_one.trans_le (F.one_le (push_entry_ne_zero (Fin.natAdd n) hy))
  have he : F (tensorAt (summandSuppliers A B) k p) =
      F (push (Fin.castAdd m) S) * F (push (Fin.natAdd n) T) :=
    (F.congr (supplierSector_productSummands A B k p _ _ _)).trans (F.map_mul _ _)
  simp only [rawScore, he, Real.log_mul hf.ne' hg.ne', SpectralPoint.pull_apply,
    Function.comp_apply, Fin.sum_univ_add (fun i => θ i * (p i : ℝ))]
  dsimp only [S, T, Function.comp_def]
  ring

omit [FiniteDimensional K E] [FiniteDimensional K H] in
private theorem spanning_summands (A : Fin n → Submodule K E) (B : Fin m → Submodule K H)
    (hA : ⨆ i, A i = ⊤) (hB : ⨆ i, B i = ⊤) : ⨆ i, summandSuppliers A B i = ⊤ := by
  let D := summandSuppliers A B
  have hl : (⨆ i, A i).map (LinearMap.inl K E H) ≤ ⨆ i, D i := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    simpa only [D, summandSuppliers, Fin.append_left] using le_iSup D (i.castAdd m)
  have hr : (⨆ i, B i).map (LinearMap.inr K E H) ≤ ⨆ i, D i := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    simpa only [D, summandSuppliers, Fin.append_right] using le_iSup D (i.natAdd n)
  rw [hA, Submodule.map_top, LinearMap.range_inl] at hl
  rw [hB, Submodule.map_top, LinearMap.range_inr] at hr
  apply top_unique
  exact (Submodule.fst_sup_snd K E H) ▸ sup_le hl hr

private theorem exists_rawScore_eq_copyPrice {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {l : ℕ} (A : Fin l → Submodule K V) (F : SpectralPoint K (Fin l))
    (r : ℝ) (θ : Fin l → ℝ) (hA : ⨆ i, A i = ⊤) {k : ℕ} (hk : 0 < k) :
    ∃ p, nz (tensorAt A k p) ∧ rawScore A F r θ k p = supplierCopyPrice A F r θ k := by
  obtain ⟨w, hw, hm⟩ := exists_score_eq_supplierCopyPrice A F r θ hA hk
  subst k
  exact ⟨w.degree, w.nonzero, hm⟩

private theorem rawScore_le_copyPrice {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {l : ℕ} (A : Fin l → Submodule K V) (F : SpectralPoint K (Fin l))
    (r : ℝ) (θ : Fin l → ℝ) {k : ℕ} (hk : 0 < k) (p : Fin l → ℕ) (hn : nz (tensorAt A k p)) :
    rawScore A F r θ k p ≤ supplierCopyPrice A F r θ k :=
  (⟨k, hk, p, hn⟩ : SupplierSectorIndex A).score_le_copyPrice A F r θ

/-- The largest normalized score of a direct sum at a fixed positive copy count is the sum
of the largest normalized scores of the two summands at that same copy count. -/
private theorem supplierCopyPrice_productSummands [Nonempty (Fin (n + m))]
    (A : Fin n → Submodule K E) (B : Fin m → Submodule K H) (F : SpectralPoint K (Fin (n + m)))
    (r : ℝ) (θ : Fin (n + m) → ℝ) (hA : ⨆ i, A i = ⊤) (hB : ⨆ i, B i = ⊤) {k : ℕ} (hk : 0 < k) :
    supplierCopyPrice (summandSuppliers A B) F r θ k =
      supplierCopyPrice A (F.pull (Fin.castAdd m)) r (θ ∘ Fin.castAdd m) k +
      supplierCopyPrice B (F.pull (Fin.natAdd n)) r (θ ∘ Fin.natAdd n) k := by
  let D := summandSuppliers A B
  let L := F.pull (Fin.castAdd m)
  let R := F.pull (Fin.natAdd n)
  let u := θ ∘ Fin.castAdd m
  let v := θ ∘ Fin.natAdd n
  apply le_antisymm
  · obtain ⟨p, hn, hp⟩ := exists_rawScore_eq_copyPrice D F r θ (spanning_summands A B hA hB) hk
    obtain ⟨hl, hr⟩ := (summand_sector_nz A B k p).1 hn
    rw [← hp, summand_rawScore A B F r θ k p hn]
    exact add_le_add (rawScore_le_copyPrice A L r u hk _ hl) (rawScore_le_copyPrice B R r v hk _ hr)
  · obtain ⟨p, hl, hp⟩ := exists_rawScore_eq_copyPrice A L r u hA hk
    obtain ⟨q, hr, hq⟩ := exists_rawScore_eq_copyPrice B R r v hB hk
    let pq := Fin.append p q
    have hn : nz (tensorAt D k pq) := (summand_sector_nz A B k pq).2
      (by simpa only [pq, Fin.append_left, Fin.append_right] using And.intro hl hr)
    have he := summand_rawScore A B F r θ k pq hn
    simp only [pq, Function.comp_def, Fin.append_left, Fin.append_right] at he
    rw [← hp, ← hq]
    exact he ▸ rawScore_le_copyPrice D F r θ hk pq hn

/-- Complementary direct sums of spanning supplier families add exterior values. The spectral
point and biases on each summand are the pullbacks from its parties in the combined system.
The claim includes the empty combined family. -/
theorem supplierExteriorValue_productSummands
    (A : Fin n → Submodule K E) (B : Fin m → Submodule K H) (F : SpectralPoint K (Fin (n + m)))
    {r : ℝ} (hr : 0 ≤ r) (θ : Fin (n + m) → ℝ)
    (hA : ⨆ i, A i = ⊤) (hB : ⨆ i, B i = ⊤) :
    supplierExteriorValue (summandSuppliers A B) F r θ =
      supplierExteriorValue A (F.pull (Fin.castAdd m)) r (θ ∘ Fin.castAdd m) +
      supplierExteriorValue B (F.pull (Fin.natAdd n)) r (θ ∘ Fin.natAdd n) := by
  by_cases he : n + m = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp he
    simp [supplierExteriorValue_fin_zero]
  have : Nonempty (Fin (n + m)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero he)
  have hD := tendsto_supplierCopyPrice (summandSuppliers A B) F θ
    (spanning_summands A B hA hB) hr
  have hL := tendsto_supplierCopyPrice A (F.pull (Fin.castAdd m)) (θ ∘ Fin.castAdd m) hA hr
  have hR := tendsto_supplierCopyPrice B (F.pull (Fin.natAdd n)) (θ ∘ Fin.natAdd n) hB hr
  apply tendsto_nhds_unique hD ((hL.add hR).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (supplierCopyPrice_productSummands A B F r θ hA hB hk).symm

/-- Direct-sum additivity for arbitrary finite supplier families with their induced spectral
points and biases, independent of both enumerations. -/
theorem finiteSupplierExteriorValue_productSummands {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : I → Submodule K E) (B : J → Submodule K H)
    (F : SpectralPoint K (I ⊕ J)) {r : ℝ} (hr : 0 ≤ r)
    (θ : I ⊕ J → ℝ)
    (hA : ⨆ i, A i = ⊤) (hB : ⨆ j, B j = ⊤) :
    finiteSupplierExteriorValue (Sum.elim (fun i => (A i).map (LinearMap.inl K E H))
        (fun j => (B j).map (LinearMap.inr K E H))) F r θ =
      finiteSupplierExteriorValue A (F.pull Sum.inl) r (θ ∘ Sum.inl) +
      finiteSupplierExteriorValue B (F.pull Sum.inr) r (θ ∘ Sum.inr) := by
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let g := finSumFinEquiv.symm.trans (Equiv.sumCongr e f)
  have hgl : g ∘ Fin.castAdd (Fintype.card J) = Sum.inl ∘ e := by
    funext i
    simp [g]
  have hgr : g ∘ Fin.natAdd (Fintype.card I) = Sum.inr ∘ f := by
    funext i
    simp [g]
  let D := Sum.elim (fun i => (A i).map (LinearMap.inl K E H))
    (fun j => (B j).map (LinearMap.inr K E H))
  have hD : D ∘ g = summandSuppliers (A ∘ e) (B ∘ f) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    all_goals simp [D, g, summandSuppliers]
  rw [finiteSupplierExteriorValue_eq_enumeration g D,
    finiteSupplierExteriorValue_eq_enumeration e A, finiteSupplierExteriorValue_eq_enumeration f B,
    hD, supplierExteriorValue_productSummands (A ∘ e) (B ∘ f) _ hr _
      ((e.surjective.iSup_comp A).trans hA) ((f.surjective.iSup_comp B).trans hB)]
  simp only [SpectralPoint.pull_comp, Function.comp_assoc, hgl, hgr]

end Cslib.PartyTensor
