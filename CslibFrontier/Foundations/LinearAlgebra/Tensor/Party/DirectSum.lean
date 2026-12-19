/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Block direct sums of party tensors

Each party receives the direct sum of the two local spaces. The two old arrays occupy the
all-left and all-right blocks. Mixed blocks are zero. Spectral points in the sense of
[OpenAI2026EuclideanSpectrum, §2.1] are additive on these sums on sets of at least two sites.

A restriction of a block direct sum is precisely a sum of restrictions of the summands
(`le_directSum_iff`). Grouping legs gives a restriction of the sum of the grouped tensors.
When every site receives a leg the two tensors are mutually restricting, so additivity of a
spectral point pulls back along any surjection (`SpectralPoint.IsAdditive.pull`).
-/

public section

namespace Cslib.PartyTensor

variable {K : Type*} {I : Type} [Fintype I]

/-- The block direct sum at every party. With no parties both blocks contribute to the scalar. -/
@[expose] def directSum [AddZeroClass K] (s t : PartyTensor K I) : PartyTensor K I where
  Index i := s.Index i ⊕ t.Index i
  entry x :=
    (if h : ∀ i, (x i).isLeft then s.entry (fun i => (x i).getLeft (h i)) else 0) +
    (if h : ∀ i, (x i).isRight then t.entry (fun i => (x i).getRight (h i)) else 0)

/-- The all-left block of a direct sum contains the first tensor. -/
@[simp] theorem directSum_entry_inl [AddZeroClass K] [Nonempty I] (s t : PartyTensor K I)
    (x : ∀ i, s.Index i) : (s.directSum t).entry (fun i => Sum.inl (x i)) = s.entry x := by
  simp [directSum]

/-- The all-right block of a direct sum contains the second tensor. -/
@[simp] theorem directSum_entry_inr [AddZeroClass K] [Nonempty I] (s t : PartyTensor K I)
    (x : ∀ i, t.Index i) : (s.directSum t).entry (fun i => Sum.inr (x i)) = t.entry x := by
  simp [directSum]

/-- A tuple with both left and right indices lies outside the two occupied blocks. -/
theorem directSum_entry_mixed [AddZeroClass K] (s t : PartyTensor K I)
    (x : ∀ i, s.Index i ⊕ t.Index i) {a b : I} (ha : (x a).isLeft) (hb : (x b).isRight) :
    (s.directSum t).entry x = 0 := by
  simp [directSum, show ¬ ∀ i, (x i).isLeft from fun h => Sum.not_isLeft.mpr hb (h b),
    show ¬ ∀ i, (x i).isRight from fun h => Sum.not_isRight.mpr ha (h a)]

/-- A spectral point is additive when it adds values on block direct sums. -/
@[expose] def SpectralPoint.IsAdditive [CommSemiring K] [DecidableEq I]
    (F : SpectralPoint K I) : Prop :=
  ∀ s t, F (s.directSum t) = F s + F t


section Restriction

variable [CommSemiring K] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]

/-- Dispatch on the local block tag. On a direct sum, every party sees the same tag. -/
def LocalMap.copair {X Y Z : I → Type} (f : LocalMap K X Z) (g : LocalMap K Y Z) :
    LocalMap K (fun p => X p ⊕ Y p) Z :=
  ⟨fun p => Matrix.fromCols (f.matrix p) (g.matrix p)⟩

omit [Fintype I] [CommSemiring K] [DecidableEq I] in
/-- Left-block entries of a copaired local map come from its first component. -/
@[simp] theorem LocalMap.copair_matrix_inl {X Y Z : I → Type} (f : LocalMap K X Z)
    (g : LocalMap K Y Z) (p : I) (z : Z p) (x : X p) :
    (f.copair g).matrix p z (.inl x) = f.matrix p z x := by
  simp [LocalMap.copair]

omit [Fintype I] [CommSemiring K] [DecidableEq I] in
/-- Right-block entries of a copaired local map come from its second component. -/
@[simp] theorem LocalMap.copair_matrix_inr {X Y Z : I → Type} (f : LocalMap K X Z)
    (g : LocalMap K Y Z) (p : I) (z : Z p) (y : Y p) :
    (f.copair g).matrix p z (.inr y) = g.matrix p z y := by
  simp [LocalMap.copair]

/-- Splitting the columns at the block boundary gives two independent programs. -/
theorem LocalMap.eval_directSum {Z : I → Type} (s t : PartyTensor K I)
    (f : LocalMap K (s.directSum t).Index Z) (x : ∀ i, Z i) :
    f.eval (s.directSum t).entry x =
      LocalMap.eval (X := s.Index)
        ⟨fun i => (f.matrix i).submatrix (fun a => a) Sum.inl⟩ s.entry x +
      LocalMap.eval (X := t.Index)
        ⟨fun i => (f.matrix i).submatrix (fun a => a) Sum.inr⟩ t.entry x := by
  classical
  simp only [LocalMap.eval, directSum, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Finset.sum_of_injOn (fun y i => Sum.inl (y i))
      (fun _ _ _ _ h => funext fun i => Sum.inl.inj (congrFun h i))
      (fun _ _ => Finset.mem_univ _) (fun y _ hy => ?_) (fun _ _ => by simp)
    have hn : ¬ ∀ i, (y i).isLeft := fun h => hy ⟨fun i => (y i).getLeft (h i),
      Finset.mem_univ _, funext fun i => Sum.inl_getLeft _ _⟩
    simp [hn]
  · symm
    refine Finset.sum_of_injOn (fun y i => Sum.inr (y i))
      (fun _ _ _ _ h => funext fun i => Sum.inr.inj (congrFun h i))
      (fun _ _ => Finset.mem_univ _) (fun y _ hy => ?_) (fun _ _ => by simp)
    have hn : ¬ ∀ i, (y i).isRight := fun h => hy ⟨fun i => (y i).getRight (h i),
      Finset.mem_univ _, funext fun i => Sum.inr_getRight _ _⟩
    simp [hn]

/-- A copair on a block sum adds the two output arrays. -/
@[simp] theorem LocalMap.eval_copair {Z : I → Type} (s t : PartyTensor K I)
    (f : LocalMap K s.Index Z) (g : LocalMap K t.Index Z) :
    (f.copair g).eval (s.directSum t).entry = f.eval s.entry + g.eval t.entry :=
  funext (LocalMap.eval_directSum s t (f.copair g))

/-- A tensor is a restriction of a block direct sum precisely when it is a sum of one
restriction from each summand. -/
theorem le_directSum_iff {u s t : PartyTensor K I} :
    u ≤ s.directSum t ↔ u.CoveredBy ![s, t] := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨Fin.cons ⟨fun i => (f.matrix i).submatrix id Sum.inl⟩
      (Fin.cons ⟨fun i => (f.matrix i).submatrix id Sum.inr⟩ (fun j => j.elim0)), fun x => ?_⟩
    rw [← hf, f.eval_directSum, Fin.sum_univ_two]
    rfl
  · rintro ⟨g, hg⟩
    refine ⟨_, (LocalMap.eval_copair s t (g 0) (g 1)).trans ?_⟩
    funext x
    rw [Pi.add_apply, hg, Fin.sum_univ_two]
    rfl

/-- Grouping legs of a block sum always gives a restriction of the sum of the grouped
tensors. A party with no legs can discard its block tag. -/
theorem push_directSum_le (π : J → I) (s t : PartyTensor K J) :
    push π (s.directSum t) ≤ (push π s).directSum (push π t) := by
  have h := (le_directSum_iff.mp (le_refl (s.directSum t))).push π
  have hv : (fun k : Fin 2 => push π (![s, t] k)) = ![push π s, push π t] := by
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  exact le_directSum_iff.mpr (hv ▸ h)

/-- Grouping by a surjection preserves a direct sum up to mutual restriction. Each occupied
site sends its block tag to every leg at that site. The other local tuples are zero padding.
This is the occupied-site grouping argument in [OpenAI2026EuclideanSpectrum, §2.2]. -/
theorem antisymmRel_push_directSum (π : J → I) (hπ : Function.Surjective π)
    (s t : PartyTensor K J) :
    AntisymmRel (· ≤ ·) (push π (s.directSum t)) ((push π s).directSum (push π t)) := by
  classical
  refine ⟨push_directSum_le π s t, ?_⟩
  let f (i : I) (u : ((push π s).directSum (push π t)).Index i) :
      (push π (s.directSum t)).Index i := fun j => u.map (· j) (· j)
  refine le_of_entry_eq f fun x => ?_
  simp only [directSum, push_entry]
  congr 1
  · refine dite_congr (propext (hπ.forall.trans (forall_congr' fun j => ?_)))
      (fun h => ?_) (fun _ => rfl)
    · exact (congrArg (· = true)
        (Sum.isLeft_map (· ⟨j, rfl⟩) (· ⟨j, rfl⟩) (x (π j)))).symm.to_iff
    · apply congrArg s.entry
      funext j
      symm
      apply (Sum.getLeft_eq_iff _).mpr
      exact congrArg (Sum.map (· ⟨j, rfl⟩) (· ⟨j, rfl⟩)) (Sum.inl_getLeft (x (π j)) _).symm
  · refine dite_congr (propext (hπ.forall.trans (forall_congr' fun j => ?_)))
      (fun h => ?_) (fun _ => rfl)
    · exact (congrArg (· = true)
        (Sum.isRight_map (· ⟨j, rfl⟩) (· ⟨j, rfl⟩) (x (π j)))).symm.to_iff
    · apply congrArg t.entry
      funext j
      symm
      apply (Sum.getRight_eq_iff _).mpr
      exact congrArg (Sum.map (· ⟨j, rfl⟩) (· ⟨j, rfl⟩)) (Sum.inr_getRight (x (π j)) _).symm

/-- An additive spectral point remains additive when pulled back along a surjection of parties. -/
theorem SpectralPoint.IsAdditive.pull {F : SpectralPoint K I} (hF : F.IsAdditive)
    {π : J → I} (hπ : Function.Surjective π) : (F.pull π).IsAdditive :=
  fun s t => (F.congr (antisymmRel_push_directSum π hπ s t)).trans (hF _ _)

end Restriction

end Cslib.PartyTensor
