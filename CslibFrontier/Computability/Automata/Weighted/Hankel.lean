/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hankel matrices and Fliess's theorem for weighted automata

The *Hankel matrix* of a series `f` on words has its rows and columns indexed by words, with the
entry `f (u ++ v)` at `(u, v)`. For the series of a linear representation with state type `Q`, every
column is the image of a vector indexed by `Q` under one linear map, so the matrix has rank at most
`|Q|` (`Rep.cRank_hankel_le`, `Rep.hankelRank_le`).

Conversely, over any field `K`, whenever the Hankel matrix has finite rank `n`, the Hankel row
space `f.hankelRowSpace` (spanned by all left shifts `fun v => f (u ++ v)`) is finite-dimensional
of dimension `n` and closed under single-letter left shifts. Choosing a basis yields a minimal
`n`-state linear representation realizing `f` (`Series.exists_minimal_rep`) whose state suffix
series all belong to `f.hankelRowSpace`.

## Main definitions

* `Cslib.Automata.Weighted.Series.hankelMatrix`: the bi-infinite Hankel matrix `f (u ++ v)`.
* `Cslib.Automata.Weighted.Series.hankelRank`: the Hankel rank in `ℕ∞` (`Matrix.eRank`).
* `Cslib.Automata.Weighted.Series.hankelRowSpace`: the subspace spanned by all left shifts
  `fun v => f (u ++ v)`.

## Main results

* `Cslib.Automata.Weighted.Rep.cRank_hankel_le`, `Cslib.Automata.Weighted.Rep.hankelRank_le`:
  the lower bound of Fliess's theorem.
* `Cslib.Automata.Weighted.Series.hankelRank_eq_finrank_hankelRowSpace`: for finite Hankel rank
  over a field, `f.hankelRank` equals the dimension of the Hankel row space.
* `Cslib.Automata.Weighted.Series.exists_minimal_rep`: Fliess's minimal linear representation
  theorem with exact state count `f.hankelRank` and suffix series in `f.hankelRowSpace`.
* `Cslib.Automata.Weighted.Series.hankelRank_ne_top_iff_exists_rep`: a series over a field has
  finite Hankel rank if and only if it is realized by a finite-state linear representation.

## References

* [M. Fliess, *Matrices de Hankel*][Fliess1974], *Journal de Mathématiques Pures et Appliquées*,
  Neuvième Série, 53 (1974), 197–222.
* [N. Fijalkow, G. Lagarde and P. Ohlmann, *Tight bounds using Hankel matrix for arithmetic
  circuits with unique parse trees*][FijalkowLagardeOhlmann2018], §2, Theorem 7.
-/

public section

namespace Cslib.Automata.Weighted

open Matrix

section Defs

variable {F Ω : Type*} [Semiring F]

/-- The Hankel matrix of a series `f : List Ω → F`, with entry `f (u ++ v)` at `(u, v)`. -/
@[expose] def Series.hankelMatrix (f : Series F Ω) : Matrix (List Ω) (List Ω) F :=
  Matrix.of fun u v => f (u ++ v)

/-- The Hankel rank of a series `f` in `ℕ∞` (the `eRank` of its Hankel matrix, equal to `⊤` when
infinite). -/
@[expose] noncomputable def Series.hankelRank (f : Series F Ω) : ℕ∞ :=
  f.hankelMatrix.eRank

/-- The Hankel row space of `f`, spanned by all left word shifts `fun v => f (u ++ v)`. -/
@[expose] def Series.hankelRowSpace (f : Series F Ω) : Submodule F (Series F Ω) :=
  Submodule.span F (Set.range fun u : List Ω => fun v => f (u ++ v))

/-- Pulling back a series along a bijection of alphabets preserves its Hankel rank. -/
theorem Series.hankelRank_comp_map_equiv {Ω' : Type*} (e : Ω' ≃ Ω) (f : Series F Ω) :
    Series.hankelRank (fun w : List Ω' => f (w.map e)) = f.hankelRank := by
  let el : List Ω' ≃ List Ω :=
    { toFun := List.map e
      invFun := List.map e.symm
      left_inv := fun w => by simp [List.map_map]
      right_inv := fun w => by simp [List.map_map] }
  have hm : Series.hankelMatrix (fun w : List Ω' => f (w.map e)) =
      f.hankelMatrix.submatrix el el := by
    ext u v
    simp [Series.hankelMatrix, el, List.map_append]
  rw [Series.hankelRank, Series.hankelRank, hm]
  exact Matrix.eRank_submatrix f.hankelMatrix el el

end Defs

namespace Rep

variable {F Ω Q : Type*} [CommRing F] [Fintype Q]

/-- **Fliess's lower bound** ([FijalkowLagardeOhlmann2018], Theorem 7, first part). The Hankel
matrix of the series of a linear representation, whose entry at the words `u` and `v` is the value
at `u ++ v`, has rank at most the number of states. -/
theorem cRank_hankel_le [StrongRankCondition F] (r : Rep F Ω Q) :
    (Matrix.of fun u v : List Ω => r.series (u ++ v)).cRank ≤ Fintype.card Q := by
  classical
  -- every column is the image of a column vector of the representation under one linear map
  let φ : (Q → F) →ₗ[F] (List Ω → F) :=
    (Matrix.of fun (u : List Ω) q => (r.lam ᵥ* (u.map r.mu).prod) q).mulVecLin
  have h : Submodule.span F (Set.range (Matrix.of fun u v : List Ω => r.series (u ++ v)).col) ≤
      LinearMap.range φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨r.tail v, funext fun u => ?_⟩
    change (r.lam ᵥ* (u.map r.mu).prod) ⬝ᵥ r.tail v = r.series (u ++ v)
    rw [series, tail_append, dotProduct_mulVec]
  refine (Submodule.rank_mono h).trans (Cardinal.lift_le_natCast_iff.mp ?_)
  exact (lift_rank_range_le φ).trans_eq (by rw [rank_fun', Cardinal.lift_natCast])

/-- **Fliess's lower bound in `ℕ∞`**: the Hankel rank of `r.series` is at most the state count
`Fintype.card Q`. -/
theorem hankelRank_le [StrongRankCondition F] (r : Rep F Ω Q) :
    r.series.hankelRank ≤ Fintype.card Q := by
  rw [Series.hankelRank, ← Matrix.toENat_cRank, Cardinal.toENat_le_natCast]
  exact r.cRank_hankel_le

end Rep

section FliessConverse

variable {K Ω : Type*} [Field K]

/-- Single-letter left-shift linear endomorphism `g ↦ (fun w => g (a :: w))` on series. -/
private def leftShiftLin (a : Ω) : Series K Ω →ₗ[K] Series K Ω where
  toFun g w := g (a :: w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem leftShiftLin_mem_hankelRowSpace (f : Series K Ω) (a : Ω) {g : Series K Ω}
    (hg : g ∈ f.hankelRowSpace) : leftShiftLin a g ∈ f.hankelRowSpace := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u, rfl⟩
    refine Submodule.subset_span ⟨u ++ [a], funext fun v => ?_⟩
    simp [leftShiftLin]
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- Construct a linear representation on the coordinates of a finite basis of `f.hankelRowSpace`. -/
private noncomputable def repOfFiniteHankelRowSpace (f : Series K Ω)
    [FiniteDimensional K f.hankelRowSpace] :
    Rep K Ω (Fin (Module.finrank K f.hankelRowSpace)) :=
  let b := Module.finBasis K f.hankelRowSpace
  have hf : f ∈ f.hankelRowSpace := Submodule.subset_span ⟨[], rfl⟩
  { lam := b.repr ⟨f, hf⟩
    mu := fun a => Matrix.of fun i j =>
      b.repr ⟨leftShiftLin a (b i).val, leftShiftLin_mem_hankelRowSpace f a (b i).property⟩ j
    gam := fun i => (b i).val [] }

private theorem repOfFiniteHankelRowSpace_tail (f : Series K Ω)
    [FiniteDimensional K f.hankelRowSpace] (w : List Ω)
    (i : Fin (Module.finrank K f.hankelRowSpace)) :
    (repOfFiniteHankelRowSpace f).tail w i = (Module.finBasis K f.hankelRowSpace i).val w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, ih]
    set b := Module.finBasis K f.hankelRowSpace
    have hsum := congrArg (fun x : f.hankelRowSpace => x.val w)
      (b.sum_repr ⟨leftShiftLin a (b i).val, leftShiftLin_mem_hankelRowSpace f a (b i).property⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul] at hsum
    exact hsum

private theorem repOfFiniteHankelRowSpace_series (f : Series K Ω)
    [FiniteDimensional K f.hankelRowSpace] :
    (repOfFiniteHankelRowSpace f).series = f := by
  funext w
  rw [Rep.series]
  simp only [dotProduct, repOfFiniteHankelRowSpace_tail]
  set b := Module.finBasis K f.hankelRowSpace
  have hf : f ∈ f.hankelRowSpace := Submodule.subset_span ⟨[], rfl⟩
  have hsum := congrArg (fun x : f.hankelRowSpace => x.val w) (b.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul] at hsum
  simpa only [repOfFiniteHankelRowSpace, b] using hsum

private theorem finiteDimensional_and_finrank_hankelRowSpace_le {f : Series K Ω} {n : ℕ}
    (hrank : f.hankelRank = n) :
    FiniteDimensional K f.hankelRowSpace ∧ Module.finrank K f.hankelRowSpace ≤ n := by
  let V := Submodule.span K (Set.range f.hankelMatrix.col)
  have hVrank : Module.rank K V = n := by
    simpa [Series.hankelRank, Matrix.cRank, ← Matrix.toENat_cRank, Cardinal.toENat_eq_natCast]
      using hrank
  have : FiniteDimensional K V := Module.finite_of_rank_eq_nat hVrank
  have hVfin : Module.finrank K V = n := by
    rw [Module.finrank, hVrank, Cardinal.toNat_natCast]
  let bV : Module.Basis (Fin n) K V := Module.finBasisOfFinrankEq K V hVfin
  let Φ : (Fin n → K) →ₗ[K] Series K Ω :=
    { toFun := fun c v =>
        ∑ i : Fin n, bV.repr ⟨f.hankelMatrix.col v, Submodule.subset_span ⟨v, rfl⟩⟩ i * c i
      map_add' := fun c₁ c₂ => funext fun v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => funext fun v => by simp [Finset.mul_sum, mul_left_comm] }
  have hle : f.hankelRowSpace ≤ LinearMap.range Φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨fun i => (bV i).val u, funext fun v => ?_⟩
    have hsum := congrArg (fun x : V => x.val u)
      (bV.sum_repr ⟨f.hankelMatrix.col v, Submodule.subset_span ⟨v, rfl⟩⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul] at hsum
    exact hsum
  have : FiniteDimensional K (LinearMap.range Φ) := Module.Finite.range Φ
  have : FiniteDimensional K f.hankelRowSpace :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank K f.hankelRowSpace
      ≤ Module.finrank K (LinearMap.range Φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (Fin n → K) := LinearMap.finrank_range_le Φ
    _ = n := Module.finrank_fin_fun K

/-- When a series over a field has finite Hankel rank, its Hankel row space is finite-dimensional
and its dimension equals `f.hankelRank`. -/
theorem Series.hankelRank_eq_finrank_hankelRowSpace {f : Series K Ω} (hfin : f.hankelRank ≠ ⊤) :
    FiniteDimensional K f.hankelRowSpace ∧
      f.hankelRank = (Module.finrank K f.hankelRowSpace : ℕ∞) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have hrank : f.hankelRank = n := hn.symm
  obtain ⟨hfd, hle⟩ := finiteDimensional_and_finrank_hankelRowSpace_le hrank
  have := hfd
  have hge : n ≤ Module.finrank K f.hankelRowSpace := by
    have h1 := (repOfFiniteHankelRowSpace f).hankelRank_le
    rw [repOfFiniteHankelRowSpace_series, hrank, Fintype.card_fin] at h1
    exact Nat.cast_le.mp h1
  have heq : Module.finrank K f.hankelRowSpace = n := le_antisymm hle hge
  exact ⟨hfd, by rw [hrank, heq]⟩

/-- Conversely, whenever `f.hankelRowSpace` is finite-dimensional over a field `K`, its dimension
equals `f.hankelRank`. -/
theorem Series.hankelRank_eq_finrank_of_finiteDimensional (f : Series K Ω)
    [FiniteDimensional K f.hankelRowSpace] :
    f.hankelRank = (Module.finrank K f.hankelRowSpace : ℕ∞) := by
  have hle : f.hankelRank ≤ Module.finrank K f.hankelRowSpace := by
    simpa [repOfFiniteHankelRowSpace_series, Fintype.card_fin] using
      (repOfFiniteHankelRowSpace f).hankelRank_le
  have hfin : f.hankelRank ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact (Series.hankelRank_eq_finrank_hankelRowSpace hfin).2

/-- **Fliess's theorem (minimal linear representation)** ([Fliess1974]; see also
[FijalkowLagardeOhlmann2018], Theorem 7): if `f : Series K Ω` over a field `K` has finite Hankel
rank `n`, then there exists an `n`-state linear representation `r : Rep K Ω (Fin n)` realizing `f`
whose state count is minimal among all finite-state linear representations of `f`, and whose state
suffix series `fun w => r.tail w i` all belong to `f.hankelRowSpace`. -/
theorem Series.exists_minimal_rep {f : Series K Ω} {n : ℕ} (hrank : f.hankelRank = n) :
    ∃ r : Rep K Ω (Fin n),
      r.series = f ∧
      (∀ i : Fin n, (fun w => r.tail w i) ∈ f.hankelRowSpace) ∧
      ∀ (Q : Type*) [Fintype Q] (r' : Rep K Ω Q), r'.series = f → n ≤ Fintype.card Q := by
  have hfin : f.hankelRank ≠ ⊤ := by
    rw [hrank]
    exact ENat.natCast_ne_top n
  obtain ⟨hfd, hdim⟩ := Series.hankelRank_eq_finrank_hankelRowSpace hfin
  have := hfd
  have hcard : Module.finrank K f.hankelRowSpace = n := Nat.cast_injective (hdim.symm.trans hrank)
  let r := (repOfFiniteHankelRowSpace f).reindex (finCongr hcard)
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [Rep.reindex_series, repOfFiniteHankelRowSpace_series]
  · intro i
    let j := (finCongr hcard).symm i
    have htail : (fun w => r.tail w i) = (Module.finBasis K f.hankelRowSpace j).val := by
      funext w
      rw [Rep.reindex_tail, repOfFiniteHankelRowSpace_tail]
    rw [htail]
    exact (Module.finBasis K f.hankelRowSpace j).property
  · intro Q _ r' hr'
    have h1 := r'.hankelRank_le
    rw [hr', hrank] at h1
    exact Nat.cast_le.mp h1

/-- **Fliess's finite-rank characterization**: a series over a field `K` has finite Hankel rank
if and only if it is realized by some finite-state linear representation. -/
theorem Series.hankelRank_ne_top_iff_exists_rep (f : Series K Ω) :
    f.hankelRank ≠ ⊤ ↔ ∃ (n : ℕ) (r : Rep K Ω (Fin n)), r.series = f := by
  constructor
  · intro hfin
    obtain ⟨hfd, _⟩ := Series.hankelRank_eq_finrank_hankelRowSpace hfin
    have := hfd
    exact ⟨Module.finrank K f.hankelRowSpace, repOfFiniteHankelRowSpace f,
      repOfFiniteHankelRowSpace_series f⟩
  · rintro ⟨n, r, rfl⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card (Fin n))) r.hankelRank_le

end FliessConverse

end Cslib.Automata.Weighted
