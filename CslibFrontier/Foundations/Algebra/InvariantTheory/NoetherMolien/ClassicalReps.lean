/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.NoetherBound
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Interval.Finset.Defs

import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.SymmetricDiscriminant
import Mathlib.Tactic.Ring

/-!
# Classical Representations (`S_n`, `A_n`, `C_m`) and Exact Hilbert-Series Dimensions

Defines the coordinate permutation representation `permRep K n` of `S_n`, its restriction
`altRep K n` to `A_n`, and the diagonal cyclic representation `cyclicDiagRep hζ w` of `C_m`, and
computes exact `Module.finrank` formulas for their homogeneous invariant spaces `homogInvariants`.

## Main results

- `Cslib.Algebra.InvariantTheory.polyAct_permRep_X` and
  `Cslib.Algebra.InvariantTheory.polyAct_cyclicDiagRep_X`: generator actions for `permRep` and
  `cyclicDiagRep`.
- `Cslib.Algebra.InvariantTheory.finrank_homogInvariants_permRep`: degree-`d` symmetric invariants
  have dimension equal to the number of partitions of `d` with all parts at most `n`.
- `Cslib.Algebra.InvariantTheory.finrank_homogInvariants_altRep`: when `(2 : K) ≠ 0`, degree-`d`
  `A_n`-invariants decompose into symmetric plus Vandermonde-multiple skew-symmetric invariants.
- `Cslib.Algebra.InvariantTheory.finrank_homogInvariants_cyclicDiagRep`: for a primitive `m`-th
  root of unity `ζ`, degree-`d` diagonal `C_m`-invariants are spanned by monomials `α` with
  `∑ α i = d` and `m ∣ ∑ w i * α i`.

## Implementation notes

The `A_n` dimension proof separates the two conceptual linear equivalences:
`homogInvariants_altRep_equiv_prod` splits `A_n`-invariants into `S_n`-invariants plus
`skewHomogSubmodule K n d` when `2 ≤ n` and `(2 : K) ≠ 0`, and `mulVandermonde_equiv_skewHomog`
identifies `skewHomogSubmodule K n d` with `vandermondePoly K n * S_n[d - n.choose 2]`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.InvariantTheory

open scoped BigOperators

universe v

section PermutationReps

variable (K : Type v) [Field K]

private theorem permMat_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    (Matrix.of fun j i : Fin n => if j = τ₁ i then (1 : K) else 0) *
      (Matrix.of fun j i : Fin n => if j = τ₂ i then (1 : K) else 0) =
    Matrix.of fun j i : Fin n => if j = (τ₁ * τ₂) i then (1 : K) else 0 := by
  ext k i
  simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  have hterm : ∀ j : Fin n,
      (if k = τ₁ j then (1 : K) else 0) * (if j = τ₂ i then 1 else 0) =
      if j = τ₂ i then (if k = τ₁ j then 1 else 0) else 0 := by
    intro j
    split_ifs <;> simp
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem permMat_one (n : ℕ) :
    (Matrix.of fun j i : Fin n => if j = (1 : Equiv.Perm (Fin n)) i then (1 : K) else 0) = 1 := by
  ext j i
  simp only [Matrix.of_apply, Matrix.one_apply, Equiv.Perm.coe_one, id_eq]
  rfl

/-- Coordinate permutation representation of `Equiv.Perm (Fin n)` over `K`. -/
@[expose] noncomputable def permRep (n : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun σ :=
    { val := Matrix.of fun j i => if j = σ i then 1 else 0
      inv := Matrix.of fun j i => if j = σ⁻¹ i then 1 else 0
      val_inv := by rw [permMat_mul, mul_inv_cancel, permMat_one]
      inv_val := by rw [permMat_mul, inv_mul_cancel, permMat_one] }
  map_one' := by
    apply Units.ext
    simpa only [Units.val_one] using permMat_one K n
  map_mul' τ₁ τ₂ := by
    apply Units.ext
    simpa only [Units.val_mul] using (permMat_mul K τ₁ τ₂).symm

/-- Action of `permRep K n` on coordinate generators `X i`. -/
theorem polyAct_permRep_X {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    polyAct (permRep K n) σ (MvPolynomial.X i) = MvPolynomial.X (σ i) := by
  simp only [polyAct, MvPolynomial.aeval_X, permRep, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply]
  have hterm : ∀ j : Fin n,
      MvPolynomial.C (if j = σ i then (1 : K) else 0) * MvPolynomial.X j =
      if j = σ i then MvPolynomial.X j else 0 := by
    intro j
    split_ifs <;> simp
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Restriction of `permRep K n` to the alternating group `alternatingGroup (Fin n)`. -/
@[expose] noncomputable def altRep (n : ℕ) :
    alternatingGroup (Fin n) →* Matrix.GeneralLinearGroup (Fin n) K :=
  (permRep K n).comp (alternatingGroup (Fin n)).subtype

private theorem polyAct_permRep_eq_rename {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) K) :
    polyAct (permRep K n) σ f = MvPolynomial.rename σ f := by
  have hhom : polyAct (permRep K n) σ = MvPolynomial.rename σ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [polyAct_permRep_X, MvPolynomial.rename_X]
  exact AlgHom.congr_fun hhom f

private theorem invariantSubalgebra_permRep_eq_symSubalgebra (n : ℕ) :
    invariantSubalgebra (permRep K n) = MvPolynomial.symmetricSubalgebra (Fin n) K := by
  ext f
  rw [mem_invariantSubalgebra_iff]
  change (∀ σ : Equiv.Perm (Fin n), polyAct (permRep K n) σ f = f) ↔ f.IsSymmetric
  simp_rw [polyAct_permRep_eq_rename]
  rfl

private theorem monomSubmodule_sum_mem {K : Type v} [Field K] {n : ℕ}
    (M : Submodule K (MvPolynomial (Fin n) K)) (S : Finset (Fin n → ℕ))
    (hmon : ∀ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : K) ∈ M)
    (c : S → K) :
    (∑ α : S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (c α)) ∈ M := by
  refine Submodule.sum_mem M fun α _ => ?_
  have hsmul : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (c α) =
      c α • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul]
  exact M.smul_mem (c α) (hmon α.val α.property)

private theorem monomSubmodule_left_inv {K : Type v} [Field K] {n : ℕ}
    (M : Submodule K (MvPolynomial (Fin n) K)) (S : Finset (Fin n → ℕ))
    (hsupp : ∀ f ∈ M, ∀ m : Fin n →₀ ℕ, f.coeff m ≠ 0 → (m : Fin n → ℕ) ∈ S) (f : M) :
    (∑ α : S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val)
      (f.val.coeff (Finsupp.equivFunOnFinite.symm α.val))) = f.val := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hmem : (m : Fin n → ℕ) ∈ S
  · let α₀ : S := ⟨(m : Fin n → ℕ), hmem⟩
    rw [Finset.sum_eq_single α₀]
    · have hm : Finsupp.equivFunOnFinite.symm α₀.val = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rw [hm, ite_eq_left rfl]
    · intro α _ hne
      refine ite_eq_right fun heq => hne (Subtype.ext ?_)
      have h1 := congrArg Finsupp.equivFunOnFinite heq
      rw [Finsupp.equivFunOnFinite.apply_symm_apply] at h1
      exact h1.symm
    · intro hnot
      exact absurd (Finset.mem_univ α₀) hnot
  · have h0 : f.val.coeff m = 0 := by
      by_contra hne
      exact hmem (hsupp f.val f.property m hne)
    rw [h0]
    refine Finset.sum_eq_zero fun α _ => ?_
    refine ite_eq_right fun heq => hmem ?_
    have h1 : (m : Fin n → ℕ) = α.val := funext fun i => by
      rw [heq, Finsupp.coe_equivFunOnFinite_symm]
    exact h1 ▸ α.property

private theorem monomSubmodule_right_inv {K : Type v} [Field K] {n : ℕ}
    (S : Finset (Fin n → ℕ)) (c : S → K) :
    (fun α : S => (∑ β : S,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.val) (c β)).coeff
        (Finsupp.equivFunOnFinite.symm α.val)) = c := by
  funext α
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · rw [ite_eq_left rfl]
  · intro β _ hne
    exact ite_eq_right fun heq =>
        hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq.symm))
  · intro hnot
    exact absurd (Finset.mem_univ α) hnot

/-- Coordinate equivalence for any submodule of `MvPolynomial (Fin n) K` spanned by the unit
monomials indexed by `S : Finset (Fin n → ℕ)`. -/
private noncomputable def monomSubmoduleEquivFun {K : Type v} [Field K] {n : ℕ}
    (M : Submodule K (MvPolynomial (Fin n) K)) (S : Finset (Fin n → ℕ))
    (hmon : ∀ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : K) ∈ M)
    (hsupp : ∀ f ∈ M, ∀ m : Fin n →₀ ℕ, f.coeff m ≠ 0 → (m : Fin n → ℕ) ∈ S) :
    M ≃ₗ[K] (S → K) where
  toFun f α := f.val.coeff (Finsupp.equivFunOnFinite.symm α.val)
  map_add' f g := funext fun _ => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f.val g.val) _
  map_smul' r f := funext fun _ => DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul r f.val) _
  invFun c := ⟨∑ α : S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (c α),
    monomSubmodule_sum_mem M S hmon c⟩
  left_inv f := Subtype.ext (monomSubmodule_left_inv M S hsupp f)
  right_inv := monomSubmodule_right_inv S

private theorem mem_weightedIdx_iff {n d : ℕ} (β : Fin n → ℕ) :
    β ∈ ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      fun β => ∑ i : Fin n, (i.val + 1) * β i = d) ↔
    ∑ i : Fin n, (i.val + 1) * β i = d := by
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · intro h
    exact h.right
  · intro hsum
    refine ⟨fun i => Finset.mem_range.mpr ?_, hsum⟩
    have hle := Finset.single_le_sum (f := fun i : Fin n => (i.val + 1) * β i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h1 : β i ≤ (i.val + 1) * β i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

private theorem partition_parts_eq_sum_replicate {n d : ℕ} (p : Nat.Partition d)
    (hpart_le : ∀ x ∈ p.parts, x ≤ n) :
    p.parts = ∑ i : Fin n, Multiset.replicate (p.parts.count (i.val + 1)) (i.val + 1) := by
  ext x
  rw [Multiset.count_sum']
  by_cases hx : 1 ≤ x ∧ x ≤ n
  · let i₀ : Fin n := ⟨x - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hi0 : i₀.val + 1 = x := by
        dsimp only [i₀]
        omega
      rw [hi0, Multiset.count_replicate_self]
    · intro i _ hne
      have hne' : i.val + 1 ≠ x := fun h => hne <| Fin.ext <| by
        dsimp only [i₀]
        omega
      rw [Multiset.count_replicate, ite_eq_right hne']
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  · have hc0 : p.parts.count x = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      have hpos := p.parts_pos hmem
      have hle := hpart_le x hmem
      omega
    rw [hc0]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Multiset.count_replicate, ite_eq_right (by omega)]

private theorem weightedIndices_toPartition_props {n d : ℕ}
    (β : {β : Fin n → ℕ // β ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      fun β => ∑ i : Fin n, (i.val + 1) * β i = d}) :
    (∀ x ∈ ∑ i : Fin n, Multiset.replicate (β.val i) (i.val + 1), 0 < x ∧ x ≤ n) ∧
    (∑ i : Fin n, Multiset.replicate (β.val i) (i.val + 1)).sum = d := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Multiset.mem_sum] at hx
    rcases hx with ⟨i, _, hi⟩
    rw [Multiset.mem_replicate] at hi
    omega
  · rw [Multiset.sum_sum]
    simp only [Multiset.sum_replicate, smul_eq_mul]
    simpa only [mul_comm] using (mem_weightedIdx_iff β.val).mp β.property

private theorem partition_count_mem_weightedIdx {n d : ℕ} (p : Nat.Partition d)
    (hpart_le : ∀ x ∈ p.parts, x ≤ n) :
    (fun i : Fin n => p.parts.count (i.val + 1)) ∈
      (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
        fun β => ∑ i : Fin n, (i.val + 1) * β i = d := by
  refine (mem_weightedIdx_iff _).mpr ?_
  have hsum := congrArg Multiset.sum (partition_parts_eq_sum_replicate p hpart_le)
  rw [p.parts_sum, Multiset.sum_sum] at hsum
  simp only [Multiset.sum_replicate, smul_eq_mul] at hsum
  simpa only [mul_comm] using hsum.symm

private theorem weightedIndices_count_replicate {n : ℕ} (β : Fin n → ℕ) (i : Fin n) :
    (∑ j : Fin n, Multiset.replicate (β j) (j.val + 1)).count (i.val + 1) = β i := by
  rw [Multiset.count_sum', Finset.sum_eq_single i]
  · exact Multiset.count_replicate_self _ _
  · intro j _ hne
    have hne' : j.val + 1 ≠ i.val + 1 := fun h => hne (Fin.ext (by omega))
    rw [Multiset.count_replicate, ite_eq_right hne']
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- Bijection between weight-`d` exponent vectors for `esymmWeight n` and partitions of `d` with
all parts at most `n`. -/
private def weightedIndicesEquivPartition (n d : ℕ) :
    {β : Fin n → ℕ // β ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      fun β => ∑ i : Fin n, (i.val + 1) * β i = d} ≃
    {p : Nat.Partition d // p ∈ (Finset.univ : Finset (Nat.Partition d)).filter
      fun p => ∀ x ∈ p.parts, x ≤ n} where
  toFun β :=
    ⟨{ parts := ∑ i : Fin n, Multiset.replicate (β.val i) (i.val + 1)
       parts_pos := fun hx => ((weightedIndices_toPartition_props β).left _ hx).left
       parts_sum := (weightedIndices_toPartition_props β).right },
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x hx => ((weightedIndices_toPartition_props β).left x hx).right⟩⟩
  invFun p :=
    ⟨fun i => p.val.parts.count (i.val + 1),
      partition_count_mem_weightedIdx p.val (Finset.mem_filter.mp p.property).right⟩
  left_inv β := Subtype.ext (funext fun i => weightedIndices_count_replicate β.val i)
  right_inv p := Subtype.ext (Nat.Partition.ext
    (partition_parts_eq_sum_replicate p.val (Finset.mem_filter.mp p.property).right).symm)

/-- Hilbert-series dimension of degree-`d` symmetric polynomials (`S_n`-invariants): partitions of
`d` with all parts at most `n`. -/
theorem finrank_homogInvariants_permRep (n d : ℕ) :
    Module.finrank K (homogInvariants (permRep K n) d) =
      ((Finset.univ : Finset (Nat.Partition d)).filter fun p => ∀ x ∈ p.parts, x ≤ n).card := by
  let W := MvPolynomial.weightedHomogeneousSubmodule K (esymmWeight n) d
  let esymmEquiv := MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)
  have hinv_eq := invariantSubalgebra_permRep_eq_symSubalgebra K n
  -- Step 1: Identify degree-`d` symmetric invariants with weight-`d` polynomials.
  let e₁ : homogInvariants (permRep K n) d ≃ₗ[K] W :=
    { toFun := fun f =>
        ⟨esymmEquiv.symm ⟨f.val, hinv_eq ▸ f.property.right⟩,
          (MvPolynomial.mem_weightedHomogeneousSubmodule ..).mpr
            ((isHomogeneous_iff_isWeightedHomogeneous_equiv
              ⟨f.val, hinv_eq ▸ f.property.right⟩).mp f.property.left)⟩
      map_add' := fun f g => Subtype.ext (map_add esymmEquiv.symm
        ⟨f.val, hinv_eq ▸ f.property.right⟩ ⟨g.val, hinv_eq ▸ g.property.right⟩)
      map_smul' := fun r f => Subtype.ext (map_smul esymmEquiv.symm r
        ⟨f.val, hinv_eq ▸ f.property.right⟩)
      invFun := fun P =>
        ⟨(esymmEquiv P.val).val,
          (isHomogeneous_iff_isWeightedHomogeneous_equiv (esymmEquiv P.val)).mpr (by
            simpa only [esymmEquiv, AlgEquiv.symm_apply_apply] using
              (MvPolynomial.mem_weightedHomogeneousSubmodule K (esymmWeight n) d P.val).mp
                P.property),
          hinv_eq.symm ▸ (esymmEquiv P.val).property⟩
      left_inv := fun f => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          (esymmEquiv.apply_symm_apply ⟨f.val, hinv_eq ▸ f.property.right⟩)
      right_inv := fun P => Subtype.ext (esymmEquiv.symm_apply_apply P.val) }
  -- Step 2: Identify `W` with the coordinate space indexed by weight-`d` exponent vectors `SIdx`.
  let SIdx : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      fun β => ∑ i : Fin n, (i.val + 1) * β i = d
  let e₂ : W ≃ₗ[K] (SIdx → K) := monomSubmoduleEquivFun W SIdx
    (fun β hβ => by
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      refine MvPolynomial.isWeightedHomogeneous_monomial (esymmWeight n) _ (1 : K) ?_
      rw [Finsupp.weight_apply]
      simp only [esymmWeight, smul_eq_mul]
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      simpa only [mul_comm] using (mem_weightedIdx_iff β).mp hβ)
    (fun P hP m hne => by
      refine (mem_weightedIdx_iff _).mpr ?_
      have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule K (esymmWeight n) d P).mp hP hne
      rw [Finsupp.weight_apply] at hw
      simp only [esymmWeight, smul_eq_mul] at hw
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hw
      simpa only [mul_comm] using hw)
  -- Step 3: Transport cardinality from `SIdx` to partitions of `d` with parts `≤ n`.
  rw [(e₁.trans e₂).finrank_eq, Module.finrank_fintype_fun_eq_card]
  let SPart : Finset (Nat.Partition d) :=
    (Finset.univ : Finset (Nat.Partition d)).filter fun p => ∀ x ∈ p.parts, x ≤ n
  rw [← Fintype.card_coe SPart]
  exact Fintype.card_congr (weightedIndicesEquivPartition n d)

end PermutationReps

section AlternatingInvariants

variable {K : Type v} [Field K]

private theorem sub_X_dvd_of_aeval_update_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {f : MvPolynomial (Fin n) K}
    (hf : MvPolynomial.aeval (Function.update
        (fun k : Fin n => (MvPolynomial.X k : MvPolynomial (Fin n) K)) j (MvPolynomial.X i)) f =
      0) :
    (MvPolynomial.X j - MvPolynomial.X i) ∣ f := by
  -- View `MvPolynomial (Fin n) K` as a univariate polynomial in `X j` over the remaining variables.
  let S := {k : Fin n // k ≠ j}
  let e : Fin n ≃ Option S :=
    { toFun := fun k => if hk : k = j then none else some ⟨k, hk⟩
      invFun := fun o => Option.elim o j Subtype.val
      left_inv := fun k => by
        by_cases hk : k = j
        · simp only [hk, ↓reduceDIte, Option.elim_none]
        · simp only [hk, ↓reduceDIte, Option.elim_some]
      right_inv := fun o => by
        cases o with
        | none => simp only [Option.elim_none, ↓reduceDIte]
        | some k =>
          simp only [Option.elim_some, k.property, ↓reduceDIte]
          rfl }
  let Ψ : MvPolynomial (Fin n) K ≃ₐ[K] Polynomial (MvPolynomial S K) :=
    (MvPolynomial.renameEquiv K e).trans (MvPolynomial.optionEquivLeft K S)
  let iS : S := ⟨i, hij⟩
  have hΨ_j : Ψ (MvPolynomial.X j) = Polynomial.X := by
    simp only [Ψ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hej : e j = none := by simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
    rw [hej, MvPolynomial.optionEquivLeft_X_none]
  have hΨ_ne : ∀ (k : S), Ψ (MvPolynomial.X k.val) = Polynomial.C (MvPolynomial.X k) := by
    intro k
    simp only [Ψ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hek : e k.val = some k := by
      simp only [e, Equiv.coe_fn_mk]
      rw [dite_eq_right k.property]
    rw [hek, MvPolynomial.optionEquivLeft_X_some]
  -- `X iS` is a root of `Ψ f`, so `(Polynomial.X - C (X iS)) ∣ Ψ f`.
  have hroot : (Ψ f).IsRoot (MvPolynomial.X iS) := by
    rw [Polynomial.IsRoot]
    have hcomp : ∀ g : MvPolynomial (Fin n) K,
        (MvPolynomial.rename Subtype.val) ((Ψ g).eval (MvPolynomial.X iS)) =
          MvPolynomial.aeval (Function.update
            (fun k : Fin n => (MvPolynomial.X k : MvPolynomial (Fin n) K)) j
            (MvPolynomial.X i)) g := by
      have hhom : ((MvPolynomial.rename (R := K) Subtype.val).comp
          (((Polynomial.aeval (MvPolynomial.X iS)).restrictScalars K).comp Ψ.toAlgHom)) =
          MvPolynomial.aeval (Function.update
            (fun k : Fin n => (MvPolynomial.X k : MvPolynomial (Fin n) K)) j
            (MvPolynomial.X i)) := by
        apply MvPolynomial.algHom_ext
        intro k
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
          MvPolynomial.aeval_X]
        by_cases hkj : k = j
        · subst hkj
          rw [hΨ_j, Polynomial.aeval_X, MvPolynomial.rename_X, Function.update_self]
        · have hkS := hΨ_ne ⟨k, hkj⟩
          rw [hkS, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
            MvPolynomial.rename_X, Function.update_of_ne hkj]
      intro g
      have hg := AlgHom.congr_fun hhom g
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
        Polynomial.aeval_def, Algebra.algebraMap_self] at hg
      exact hg
    apply MvPolynomial.rename_injective (R := K) (Subtype.val : S → Fin n) Subtype.val_injective
    rw [hcomp f, hf, map_zero]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨Ψ.symm q, ?_⟩
  apply Ψ.injective
  rw [map_mul, map_sub, hΨ_j, hΨ_ne iS, AlgEquiv.apply_symm_apply]
  exact hq

private theorem vandermondePoly_ne_zero (K : Type v) [Field K] (n : ℕ) :
    vandermondePoly K n ≠ 0 := by
  rw [vandermondePoly]
  refine Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).right
  exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij.ne.symm)

private theorem vandermondePoly_dvd_of_skew (h2 : (2 : K) ≠ 0) {n : ℕ}
    {f : MvPolynomial (Fin n) K}
    (hf : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ f = (Equiv.Perm.sign σ : ℤ) • f) :
    vandermondePoly K n ∣ f := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  -- Rewrite `vandermondePoly K n` as a flat product over ordered pairs `i < j`.
  have hv_eq : vandermondePoly K n =
      ∏ p ∈ pairs, (MvPolynomial.X p.snd - MvPolynomial.X p.fst) := by
    rw [vandermondePoly]
    have hsigma : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) K)) =
        ∏ p ∈ Finset.univ.sigma (fun i : Fin n => Finset.univ.filter (fun j : Fin n => i < j)),
          (MvPolynomial.X p.snd - MvPolynomial.X p.fst) :=
      Finset.prod_sigma' Finset.univ _ (fun i j => MvPolynomial.X j - MvPolynomial.X i)
    rw [hsigma]
    refine Finset.prod_bij (fun p _ => (p.fst, p.snd)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).right).right⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      have h1 := congrArg Prod.fst heq
      have h2' := congrArg Prod.snd heq
      exact Sigma.ext h1 (heq_of_eq h2')
    · rintro ⟨i, j⟩ hp
      have hij := (Finset.mem_filter.mp hp).right
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩, rfl⟩
  rw [hv_eq]
  -- Induct on subsets `s ⊆ pairs`, dividing out `(X j - X i)` one pair at a time.
  have haux : ∀ s : Finset (Fin n × Fin n), s ⊆ pairs →
      (∏ p ∈ s, (MvPolynomial.X p.snd - MvPolynomial.X p.fst)) ∣ f := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact one_dvd f
    | @insert p s hp ih =>
      rcases p with ⟨i, j⟩
      have hij : i < j := (Finset.mem_filter.mp (hs (Finset.mem_insert_self _ s))).right
      obtain ⟨g, hg⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      rw [Finset.prod_insert hp]
      let ev : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
        MvPolynomial.aeval (Function.update
          (fun k : Fin n => (MvPolynomial.X k : MvPolynomial (Fin n) K)) j (MvPolynomial.X i))
      have hev_f : ev f = 0 := by
        have hcomp : ev (MvPolynomial.rename (Equiv.swap i j) f) = ev f := by
          have hhom : ev.comp (MvPolynomial.rename (Equiv.swap i j)) = ev := by
            apply MvPolynomial.algHom_ext
            intro k
            simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ev, MvPolynomial.aeval_X]
            by_cases hki : k = i
            · subst hki
              rw [Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hij.ne]
            · by_cases hkj : k = j
              · subst hkj
                rw [Equiv.swap_apply_right, Function.update_of_ne hij.ne, Function.update_self]
              · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact AlgHom.congr_fun hhom f
        have hswap := hf (Equiv.swap i j)
        rw [Equiv.Perm.sign_swap hij.ne] at hswap
        have hneg : ev f = -(ev f) := by
          calc ev f = ev (MvPolynomial.rename (Equiv.swap i j) f) := hcomp.symm
            _ = ev ((-1 : ℤ) • f) := by rw [hswap, Units.val_neg, Units.val_one]
            _ = -(ev f) := by simp only [neg_smul, one_smul, map_neg]
        have h2ev : (MvPolynomial.C (2 : K)) * ev f = 0 := by
          have h2eq : (MvPolynomial.C (2 : K) : MvPolynomial (Fin n) K) = 1 + 1 := by
            rw [← map_one MvPolynomial.C, ← map_add]
            norm_num
          rw [h2eq, add_mul, one_mul]
          conv_rhs => rw [← add_neg_cancel (ev f)]
          congr 1
        rcases mul_eq_zero.mp h2ev with hc | he
        · exact absurd (by simpa only [map_eq_zero] using hc) h2
        · exact he
      have hev_prod : ev (∏ q ∈ s, (MvPolynomial.X q.snd - MvPolynomial.X q.fst)) ≠ 0 := by
        rw [map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
        have hqlt : q.fst < q.snd := (Finset.mem_filter.mp (hs (Finset.mem_insert_of_mem hq))).right
        have hqne : q ≠ (i, j) := fun h => hp (h ▸ hq)
        simp only [ev, map_sub, MvPolynomial.aeval_X]
        let u : Fin n → Fin n := fun k => if k = j then i else k
        have hu : ∀ k : Fin n, Function.update
            (fun k : Fin n => (MvPolynomial.X k : MvPolynomial (Fin n) K)) j (MvPolynomial.X i) k =
            MvPolynomial.X (u k) := by
          intro k
          by_cases hkj : k = j
          · subst hkj
            simp only [Function.update_self, u, ↓reduceIte]
          · simp only [Function.update_of_ne hkj, u, ite_eq_right hkj]
        rw [hu q.snd, hu q.fst]
        have hune : u q.snd ≠ u q.fst := by
          simp only [u]
          by_cases h1 : q.snd = j <;> by_cases h2' : q.fst = j
          · omega
          · rw [ite_eq_left h1, ite_eq_right h2']
            intro heq
            exact hqne (Prod.ext heq.symm h1)
          · rw [ite_eq_right h1, ite_eq_left h2']
            omega
          · rw [ite_eq_right h1, ite_eq_right h2']
            exact hqlt.ne.symm
        exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hune)
      have hev_g : ev g = 0 := by
        have hmul0 : ev (∏ q ∈ s, (MvPolynomial.X q.snd - MvPolynomial.X q.fst)) * ev g = 0 := by
          rw [← map_mul, ← hg, hev_f]
        rcases mul_eq_zero.mp hmul0 with h1 | h2'
        · exact absurd h1 hev_prod
        · exact h2'
      obtain ⟨r, hr⟩ := sub_X_dvd_of_aeval_update_eq_zero hij.ne hev_g
      refine ⟨r, ?_⟩
      rw [hg, hr]
      ring
  exact haux pairs Finset.Subset.rfl

/-- Submodule of degree-`d` skew-symmetric polynomials `rename σ f = sign σ • f`. -/
private def skewHomogSubmodule (K : Type v) [Field K] (n d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := {f | f.IsHomogeneous d ∧
    ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ f = (Equiv.Perm.sign σ : ℤ) • f}
  add_mem' := fun {f g} hf hg =>
    ⟨hf.left.add hg.left, fun σ => by rw [map_add, hf.right σ, hg.right σ, smul_add]⟩
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ d, fun σ => by rw [map_zero, smul_zero]⟩
  smul_mem' := fun r {f} hf =>
    ⟨by simpa only [MvPolynomial.C_mul', zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin n) r).mul hf.left,
      fun σ => by rw [map_smul, hf.right σ, smul_comm]⟩

private theorem mem_invariantSubalgebra_altRep_iff {n : ℕ} (f : MvPolynomial (Fin n) K) :
    f ∈ invariantSubalgebra (altRep K n) ↔
      ∀ σ ∈ alternatingGroup (Fin n), MvPolynomial.rename σ f = f := by
  rw [mem_invariantSubalgebra_iff]
  constructor
  · intro h σ hσ
    exact (polyAct_permRep_eq_rename K σ f).symm.trans (h ⟨σ, hσ⟩)
  · intro h ⟨σ, hσ⟩
    exact (polyAct_permRep_eq_rename K σ f).trans (h σ hσ)

private theorem rename_eq_ite_of_mem_altRep {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_sq : τ * τ = 1)
    {f : MvPolynomial (Fin n) K} (hf : f ∈ invariantSubalgebra (altRep K n))
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ f =
      if Equiv.Perm.sign σ = 1 then f else MvPolynomial.rename τ f := by
  have hf_alt := (mem_invariantSubalgebra_altRep_iff f).mp hf
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
  · rw [ite_eq_left h1]
    exact hf_alt σ (Equiv.Perm.mem_alternatingGroup.mpr h1)
  · have hne1 : Equiv.Perm.sign σ ≠ 1 := by
      rw [hm1]
      decide
    rw [ite_eq_right hne1]
    have hmem : τ * σ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hτ_sign, hm1]
      decide
    have h2' : MvPolynomial.rename τ (MvPolynomial.rename σ f) = f := by
      rw [MvPolynomial.rename_rename]
      exact hf_alt (τ * σ) hmem
    calc MvPolynomial.rename σ f
        = MvPolynomial.rename (τ * τ) (MvPolynomial.rename σ f) := by
          rw [hτ_sq, Equiv.Perm.coe_one, MvPolynomial.rename_id, AlgHom.id_apply]
      _ = MvPolynomial.rename τ (MvPolynomial.rename τ (MvPolynomial.rename σ f)) := by
          rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename]
      _ = MvPolynomial.rename τ f := by rw [h2']

private theorem altRep_symm_skew_parts_mem {n d : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_sq : τ * τ = 1)
    (f : homogInvariants (altRep K n) d) :
    ((2 : K)⁻¹ • (f.val + MvPolynomial.rename τ f.val)) ∈ homogInvariants (permRep K n) d ∧
    ((2 : K)⁻¹ • (f.val - MvPolynomial.rename τ f.val)) ∈ skewHomogSubmodule K n d := by
  have hτ_hom : (MvPolynomial.rename τ f.val).IsHomogeneous d :=
    f.property.left.rename_isHomogeneous
  have hστf : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.rename σ (MvPolynomial.rename τ f.val) = MvPolynomial.rename (σ * τ) f.val :=
    fun σ => MvPolynomial.rename_rename τ σ f.val
  have hact_f := rename_eq_ite_of_mem_altRep hτ_sign hτ_sq f.property.right
  refine ⟨⟨?_, fun σ => ?_⟩, ⟨?_, fun σ => ?_⟩⟩
  · rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule]
    simpa only [MvPolynomial.C_mul', zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin n) (2 : K)⁻¹).mul (f.property.left.add hτ_hom)
  · rw [polyAct_permRep_eq_rename, map_smul, map_add, hστf, hact_f (σ * τ), hact_f σ, map_mul,
      hτ_sign]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1, ite_eq_left rfl, ite_eq_right (by decide)]
    · rw [hm1, ite_eq_right (by decide), ite_eq_left (by decide), add_comm]
  · simpa only [MvPolynomial.C_mul', zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin n) (2 : K)⁻¹).mul (f.property.left.sub hτ_hom)
  · rw [map_smul, map_sub, hστf, hact_f (σ * τ), hact_f σ, map_mul, hτ_sign]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1, ite_eq_left rfl, ite_eq_right (by decide), Units.val_one, one_smul]
    · rw [hm1, ite_eq_right (by decide), ite_eq_left (by decide), Units.val_neg, Units.val_one,
        neg_smul, one_smul, ← smul_neg, neg_sub]

private theorem altRep_equiv_right_inv (h2 : (2 : K) ≠ 0) {n d : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ_sign : Equiv.Perm.sign τ = -1)
    (p : homogInvariants (permRep K n) d × skewHomogSubmodule K n d) :
    (2 : K)⁻¹ • ((p.fst.val + p.snd.val) + MvPolynomial.rename τ (p.fst.val + p.snd.val)) =
        p.fst.val ∧
    (2 : K)⁻¹ • ((p.fst.val + p.snd.val) - MvPolynomial.rename τ (p.fst.val + p.snd.val)) =
        p.snd.val := by
  have hp_τ : MvPolynomial.rename τ p.fst.val = p.fst.val := by
    rw [← polyAct_permRep_eq_rename]
    exact (mem_invariantSubalgebra_iff _ _).mp p.fst.property.right τ
  have hq_τ : MvPolynomial.rename τ p.snd.val = -p.snd.val := by
    rw [p.snd.property.right τ, hτ_sign, Units.val_neg, Units.val_one, neg_smul, one_smul]
  constructor
  · rw [map_add, hp_τ, hq_τ]
    have hsimp : (p.fst.val + p.snd.val) + (p.fst.val + -p.snd.val) = (2 : K) • p.fst.val := by
      rw [two_smul]
      abel
    rw [hsimp, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rw [map_add, hp_τ, hq_τ]
    have hsimp : (p.fst.val + p.snd.val) - (p.fst.val + -p.snd.val) = (2 : K) • p.snd.val := by
      rw [two_smul]
      abel
    rw [hsimp, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- When `2 ≤ n` and `(2 : K) ≠ 0`, degree-`d` `A_n`-invariants split into symmetric plus
skew-symmetric polynomials via the involution `τ = swap 0 1`. -/
private noncomputable def homogInvariants_altRep_equiv_prod (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn2 : 2 ≤ n) (d : ℕ) :
    homogInvariants (altRep K n) d ≃ₗ[K]
      homogInvariants (permRep K n) d × skewHomogSubmodule K n d :=
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self _ _
  { toFun := fun f =>
      (⟨(2 : K)⁻¹ • (f.val + MvPolynomial.rename τ f.val),
        (altRep_symm_skew_parts_mem hτ_sign hτ_sq f).left⟩,
       ⟨(2 : K)⁻¹ • (f.val - MvPolynomial.rename τ f.val),
        (altRep_symm_skew_parts_mem hτ_sign hτ_sq f).right⟩)
    map_add' := fun f g => by
      apply Prod.ext <;> apply Subtype.ext <;>
        simp only [Submodule.coe_add, map_add, Prod.fst_add, Prod.snd_add] <;>
        rw [← smul_add] <;> congr 1 <;> ring
    map_smul' := fun r f => by
      apply Prod.ext <;> apply Subtype.ext <;>
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
      · rw [← smul_add, smul_comm (2 : K)⁻¹ r]
      · rw [← smul_sub, smul_comm (2 : K)⁻¹ r]
    invFun := fun p =>
      ⟨p.fst.val + p.snd.val, p.fst.property.left.add p.snd.property.left,
        (mem_invariantSubalgebra_altRep_iff _).mpr fun σ hσ => by
          rw [map_add, ← polyAct_permRep_eq_rename,
            (mem_invariantSubalgebra_iff _ _).mp p.fst.property.right σ,
            p.snd.property.right σ, Equiv.Perm.mem_alternatingGroup.mp hσ,
            Units.val_one, one_smul]⟩
    left_inv := fun f => Subtype.ext <| by
      change (2 : K)⁻¹ • (f.val + MvPolynomial.rename τ f.val) +
        (2 : K)⁻¹ • (f.val - MvPolynomial.rename τ f.val) = f.val
      rw [← smul_add, add_add_sub_cancel, ← two_smul K f.val, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    right_inv := fun p => Prod.ext
      (Subtype.ext (altRep_equiv_right_inv h2 hτ_sign p).left)
      (Subtype.ext (altRep_equiv_right_inv h2 hτ_sign p).right) }

private theorem exists_symm_mul_vandermonde_eq_of_skew (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (hd : n.choose 2 ≤ d) (f : skewHomogSubmodule K n d) :
    ∃ g : homogInvariants (permRep K n) (d - n.choose 2), vandermondePoly K n * g.val = f.val := by
  have hv_hom := vandermondePoly_isHomogeneous K n
  have hv_ne := vandermondePoly_ne_zero K n
  obtain ⟨g, hg⟩ := vandermondePoly_dvd_of_skew h2 f.property.right
  have hg_hom : g.IsHomogeneous (d - n.choose 2) := by
    have hcomp : f.val = vandermondePoly K n *
        MvPolynomial.homogeneousComponent (d - n.choose 2) g := by
      have hmul : MvPolynomial.homogeneousComponent d (g * vandermondePoly K n) =
          MvPolynomial.homogeneousComponent (d - n.choose 2) g * vandermondePoly K n :=
        MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hv_hom hd
      rw [← MvPolynomial.homogeneousComponent_eq_self f.property.left, hg, mul_comm, hmul,
        mul_comm]
    rw [mul_left_cancel₀ hv_ne (hg.symm.trans hcomp)]
    exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hg_inv : g ∈ invariantSubalgebra (permRep K n) := by
    intro σ
    rw [polyAct_permRep_eq_rename]
    have h1 : (Equiv.Perm.sign σ : ℤ) • (vandermondePoly K n * g) =
        (Equiv.Perm.sign σ : ℤ) • (vandermondePoly K n * MvPolynomial.rename σ g) := by
      calc (Equiv.Perm.sign σ : ℤ) • (vandermondePoly K n * g)
          = (Equiv.Perm.sign σ : ℤ) • f.val := by rw [hg]
        _ = MvPolynomial.rename σ f.val := (f.property.right σ).symm
        _ = MvPolynomial.rename σ (vandermondePoly K n * g) := by rw [hg]
        _ = ((Equiv.Perm.sign σ : ℤ) • vandermondePoly K n) *
              MvPolynomial.rename σ g := by rw [map_mul, rename_vandermondePoly]
        _ = (Equiv.Perm.sign σ : ℤ) • (vandermondePoly K n * MvPolynomial.rename σ g) :=
              smul_mul_assoc _ _ _
    have h2' : vandermondePoly K n * g = vandermondePoly K n * MvPolynomial.rename σ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simpa only [h, Units.val_one, one_smul] using h1
      · simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
        exact neg_injective h1
    exact (mul_left_cancel₀ hv_ne h2').symm
  exact ⟨⟨g, hg_hom, hg_inv⟩, hg.symm⟩

/-- Multiplication by `vandermondePoly K n` identifies degree-`(d - n.choose 2)` symmetric
invariants with degree-`d` skew-symmetric polynomials whenever `n.choose 2 ≤ d` and `(2 : K) ≠ 0`.
-/
private noncomputable def mulVandermonde_equiv_skewHomog (h2 : (2 : K) ≠ 0) {n d : ℕ}
    (hd : n.choose 2 ≤ d) :
    homogInvariants (permRep K n) (d - n.choose 2) ≃ₗ[K] skewHomogSubmodule K n d :=
  let mulV : homogInvariants (permRep K n) (d - n.choose 2) →ₗ[K] skewHomogSubmodule K n d :=
    { toFun := fun g =>
        ⟨vandermondePoly K n * g.val, by
          have hhom := (vandermondePoly_isHomogeneous K n).mul g.property.left
          rwa [Nat.add_sub_of_le hd] at hhom,
         fun σ => by
          rw [map_mul, rename_vandermondePoly, ← polyAct_permRep_eq_rename,
            (mem_invariantSubalgebra_iff _ _).mp g.property.right σ, smul_mul_assoc]⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r g => Subtype.ext (mul_smul_comm r (vandermondePoly K n) g.val) }
  LinearEquiv.ofBijective mulV
    ⟨fun _ _ h =>
      Subtype.ext (mul_left_cancel₀ (vandermondePoly_ne_zero K n) (congrArg Subtype.val h)),
     fun f =>
       let ⟨g, hg⟩ := exists_symm_mul_vandermonde_eq_of_skew h2 hd f
       ⟨g, Subtype.ext hg⟩⟩

/-- Hilbert-series dimension of degree-`d` alternating invariants (`A_n`) over any field with
`(2 : K) ≠ 0`. -/
theorem finrank_homogInvariants_altRep (h2 : (2 : K) ≠ 0) (n d : ℕ) :
    Module.finrank K (homogInvariants (altRep K n) d) =
      ((Finset.univ : Finset (Nat.Partition d)).filter fun p => ∀ x ∈ p.parts, x ≤ n).card +
        if 2 ≤ n ∧ n.choose 2 ≤ d then
          ((Finset.univ : Finset (Nat.Partition (d - n.choose 2))).filter
            fun p => ∀ x ∈ p.parts, x ≤ n).card
        else 0 := by
  rw [← finrank_homogInvariants_permRep K n d]
  by_cases hn2 : 2 ≤ n
  · -- For `n ≥ 2`, split `A_n`-invariants into `S_n`-invariants and skew-symmetric polynomials.
    have hhom_fin : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) K d)
    have hSkew_fin : Module.Finite K (skewHomogSubmodule K n d) :=
      @Submodule.finiteDimensional_of_le K (MvPolynomial (Fin n) K) _ _ _
        (skewHomogSubmodule K n d) (MvPolynomial.homogeneousSubmodule (Fin n) K d) hhom_fin
        (fun _ hf => hf.left)
    rw [(homogInvariants_altRep_equiv_prod h2 hn2 d).finrank_eq, Module.finrank_prod]
    congr 1
    by_cases hd : n.choose 2 ≤ d
    · rw [ite_eq_left ⟨hn2, hd⟩, ← finrank_homogInvariants_permRep K n (d - n.choose 2)]
      exact (mulVandermonde_equiv_skewHomog h2 hd).finrank_eq.symm
    · -- Below degree `n.choose 2`, divisibility by `vandermondePoly K n` forces `Skew = 0`.
      rw [ite_eq_right (fun h => hd h.right)]
      have hv_hom := vandermondePoly_isHomogeneous K n
      have hbot : ∀ f : skewHomogSubmodule K n d, f = 0 := by
        intro f
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        obtain ⟨g, hg⟩ := vandermondePoly_dvd_of_skew h2 f.property.right
        by_contra hne
        have hcomp : MvPolynomial.homogeneousComponent d (vandermondePoly K n * g) = 0 := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [MvPolynomial.homogeneousComponent_of_mem
            (hv_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous k g))]
          exact ite_eq_right (by omega)
        rw [← hg, MvPolynomial.homogeneousComponent_eq_self f.property.left] at hcomp
        exact hne hcomp
      have : Subsingleton (skewHomogSubmodule K n d) := ⟨fun a b => (hbot a).trans (hbot b).symm⟩
      exact Module.finrank_zero_of_subsingleton
  · -- For `n < 2`, `S_n` is trivial, so `altRep` and `permRep` have the same invariants.
    rw [ite_eq_right (fun h => hn2 h.left), add_zero]
    have hsub : Subsingleton (Equiv.Perm (Fin n)) := by
      have : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
      infer_instance
    have heq : homogInvariants (altRep K n) d = homogInvariants (permRep K n) d := by
      ext f
      simp only [homogInvariants, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
        mem_invariantSubalgebra_iff]
      constructor
      · rintro ⟨hf_hom, hf_alt⟩
        refine ⟨hf_hom, fun σ => ?_⟩
        rw [Subsingleton.elim σ 1]
        exact hf_alt 1
      · rintro ⟨hf_hom, hf_perm⟩
        exact ⟨hf_hom, fun σ => hf_perm σ.val⟩
    rw [heq]

end AlternatingInvariants

section CyclicDiagonalReps

variable {K : Type v} [Field K]

private theorem cyclicDiagMat_mul {m n : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (w : Fin n → ℕ) (g₁ g₂ : Multiplicative (ZMod m)) :
    (Matrix.diagonal fun i => ζ ^ (ZMod.val (Multiplicative.toAdd g₁) * w i)) *
      (Matrix.diagonal fun i => ζ ^ (ZMod.val (Multiplicative.toAdd g₂) * w i)) =
    Matrix.diagonal fun i => ζ ^ (ZMod.val (Multiplicative.toAdd (g₁ * g₂)) * w i) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [toAdd_mul, ← pow_add, ← add_mul, ZMod.val_add]
  have hdiv := Nat.mod_add_div
    ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) m
  conv_lhs => rw [← hdiv]
  rw [add_mul, pow_add, mul_assoc m, pow_mul ζ m, hζ, one_pow, mul_one]

private theorem cyclicDiagMat_one {m n : ℕ} (ζ : K) (w : Fin n → ℕ) :
    (Matrix.diagonal fun i =>
      ζ ^ (ZMod.val (Multiplicative.toAdd (1 : Multiplicative (ZMod m))) * w i)) = 1 := by
  simp only [toAdd_one, ZMod.val_zero, zero_mul, pow_zero]
  exact Matrix.diagonal_one

/-- Diagonal cyclic representation of `Multiplicative (ZMod m)` with weights `w` and `m`-th root
of unity `ζ`. -/
@[expose] noncomputable def cyclicDiagRep {m n : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (w : Fin n → ℕ) :
    Multiplicative (ZMod m) →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun g :=
    { val := Matrix.diagonal fun i => ζ ^ (ZMod.val (Multiplicative.toAdd g) * w i)
      inv := Matrix.diagonal fun i => ζ ^ (ZMod.val (Multiplicative.toAdd g⁻¹) * w i)
      val_inv := by rw [cyclicDiagMat_mul hζ w, mul_inv_cancel, cyclicDiagMat_one]
      inv_val := by rw [cyclicDiagMat_mul hζ w, inv_mul_cancel, cyclicDiagMat_one] }
  map_one' := by
    apply Units.ext
    exact cyclicDiagMat_one ζ w
  map_mul' g₁ g₂ := by
    apply Units.ext
    exact (cyclicDiagMat_mul hζ w g₁ g₂).symm

/-- Action of `cyclicDiagRep hζ w` on coordinate generators `X i`. -/
theorem polyAct_cyclicDiagRep_X {m n : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (w : Fin n → ℕ) (g : Multiplicative (ZMod m)) (i : Fin n) :
    polyAct (cyclicDiagRep hζ w) g (MvPolynomial.X i) =
      MvPolynomial.C (ζ ^ (ZMod.val (Multiplicative.toAdd g) * w i)) * MvPolynomial.X i := by
  have hval : (cyclicDiagRep hζ w g).val =
      Matrix.diagonal fun j => ζ ^ (ZMod.val (Multiplicative.toAdd g) * w j) := rfl
  simp only [polyAct, MvPolynomial.aeval_X, hval, Matrix.diagonal_apply]
  have hterm : ∀ j : Fin n,
      MvPolynomial.C (if j = i then ζ ^ (ZMod.val (Multiplicative.toAdd g) * w j) else 0) *
        MvPolynomial.X j =
      if j = i then
        MvPolynomial.C (ζ ^ (ZMod.val (Multiplicative.toAdd g) * w j)) * MvPolynomial.X j
      else 0 := by
    intro j
    split_ifs <;> simp
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem polyAct_cyclicDiagRep_monomial {m n : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (w : Fin n → ℕ) (g : Multiplicative (ZMod m)) (α : Fin n →₀ ℕ) (c : K) :
    polyAct (cyclicDiagRep hζ w) g (MvPolynomial.monomial α c) =
      MvPolynomial.monomial α
        (c * ζ ^ (ZMod.val (Multiplicative.toAdd g) * ∑ i : Fin n, w i * α i)) := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hterm : ∀ i : Fin n,
      polyAct (cyclicDiagRep hζ w) g (MvPolynomial.X i ^ α i) =
        MvPolynomial.C (ζ ^ (ZMod.val (Multiplicative.toAdd g) * (w i * α i))) *
          MvPolynomial.X i ^ α i := by
    intro i
    rw [map_pow, polyAct_cyclicDiagRep_X, mul_pow, ← map_pow, ← pow_mul, mul_assoc]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem coeff_polyAct_cyclicDiagRep {m n : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (w : Fin n → ℕ) (g : Multiplicative (ZMod m)) (f : MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ) :
    (polyAct (cyclicDiagRep hζ w) g f).coeff α =
      f.coeff α * ζ ^ (ZMod.val (Multiplicative.toAdd g) * ∑ i : Fin n, w i * α i) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [polyAct_cyclicDiagRep_monomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]

private theorem pow_mul_zmod_eq_one_iff_dvd {m : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (hprim : ∀ k ∈ Finset.Icc 1 (m - 1), ζ ^ k ≠ 1) (k : ℕ) :
    (∀ g : Multiplicative (ZMod m), ζ ^ (ZMod.val (Multiplicative.toAdd g) * k) = 1) ↔ m ∣ k := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro hall
    by_cases hm1 : m = 1
    · rw [hm1]
      exact one_dvd k
    · have h1 := hall (Multiplicative.ofAdd (1 : ZMod m))
      have hval1 : ZMod.val (1 : ZMod m) = 1 := by
        have : Fact (1 < m) := ⟨by omega⟩
        exact ZMod.val_one m
      rw [toAdd_ofAdd, hval1, one_mul] at h1
      have hmod : ζ ^ (k % m) = 1 := by
        have hdiv := Nat.mod_add_div k m
        rw [← hdiv, pow_add, pow_mul, hζ, one_pow, mul_one] at h1
        exact h1
      have hrem0 : k % m = 0 := by
        by_contra hne
        have hlt : k % m < m := Nat.mod_lt k hm_pos
        exact hprim (k % m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmod
      exact Nat.dvd_of_mod_eq_zero hrem0
  · rintro ⟨q, rfl⟩ g
    rw [mul_left_comm, pow_mul, hζ, one_pow]

/-- Hilbert-series dimension of degree-`d` invariants under a primitive cyclic diagonal action. -/
theorem finrank_homogInvariants_cyclicDiagRep {m n : ℕ} [NeZero m] {ζ : K} (hζ : ζ ^ m = 1)
    (hprim : ∀ k ∈ Finset.Icc 1 (m - 1), ζ ^ k ≠ 1) (w : Fin n → ℕ) (d : ℕ) :
    Module.finrank K (homogInvariants (cyclicDiagRep hζ w) d) =
      (((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
        fun α => (∑ i : Fin n, α i = d) ∧ m ∣ ∑ i : Fin n, w i * α i)).card := by
  let SIdx : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      fun α => (∑ i : Fin n, α i = d) ∧ m ∣ ∑ i : Fin n, w i * α i
  have hIdx_iff : ∀ α : Fin n → ℕ,
      α ∈ SIdx ↔ (∑ i : Fin n, α i = d) ∧ m ∣ ∑ i : Fin n, w i * α i := by
    intro α
    simp only [SIdx, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h
      exact h.right
    · rintro ⟨hsum, hdvd⟩
      refine ⟨fun i => Finset.mem_range.mpr ?_, hsum, hdvd⟩
      have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  -- Construct a linear equivalence between degree-`d` diagonal invariants and `SIdx → K`.
  let e : homogInvariants (cyclicDiagRep hζ w) d ≃ₗ[K] (SIdx → K) :=
    monomSubmoduleEquivFun (homogInvariants (cyclicDiagRep hζ w) d) SIdx
      (fun α hα => ⟨by
        rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.isHomogeneous_monomial (1 : K) ?_
        change ∑ i ∈ (Finsupp.equivFunOnFinite.symm α).support,
            (Finsupp.equivFunOnFinite.symm α) i = d
        rw [Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        exact ((hIdx_iff α).mp hα).left,
       fun g => by
        rw [polyAct_cyclicDiagRep_monomial]
        have hdvd : m ∣ ∑ i : Fin n, w i * (Finsupp.equivFunOnFinite.symm α) i := by
          simp only [Finsupp.coe_equivFunOnFinite_symm]
          exact ((hIdx_iff α).mp hα).right
        rw [(pow_mul_zmod_eq_one_iff_dvd hζ hprim _).mpr hdvd g, mul_one]⟩)
      (fun f hf β hne => by
        refine (hIdx_iff _).mpr ⟨?_, ?_⟩
        · have hw := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf.left hne
          rw [Finsupp.weight_apply] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hw
          exact hw
        · rw [← pow_mul_zmod_eq_one_iff_dvd hζ hprim]
          intro g
          have hinv_g := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff β)
            ((mem_invariantSubalgebra_iff _ _).mp hf.right g)
          rw [coeff_polyAct_cyclicDiagRep] at hinv_g
          exact mul_left_cancel₀ hne (hinv_g.trans (mul_one _).symm))
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_coe SIdx

end CyclicDiagonalReps

end Cslib.Algebra.InvariantTheory
