/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet

import CslibFrontier.Foundations.Analysis.Lattice.Sublattice

/-!
# Hermite's constant and shortest-vector attainment

This module defines Hermite's constant `γ_k` (`Cslib.ForMathlib.ZLattice.hermiteConstant`) as the
supremum of `λ₁(L)² / covolume(L)^{2/k}` over full-rank discrete lattices `L` in
`EuclideanSpace ℝ (Fin k)` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §1, p. 1), establishes its
basic bounds (`1 ≤ γ_k ≤ k`, `γ_0 = 0`, `γ_1 = 1`), proves the rank-`k` Hermite transfer bound
`λ₁(span ℤ (range b)) ≤ √(γ_k) · det(span ℤ (range b))^{1/k}` in arbitrary real inner product
spaces (`Cslib.ForMathlib.ZLattice.minimum_le_sqrt_hermiteConstant_mul_latticeDet`), and provides
attainment of `λ₁` on the integer span of an `ℝ`-linearly independent family
(`Cslib.ForMathlib.ZLattice.exists_shortest_vector_span`).

## Main definitions

* `Cslib.ForMathlib.ZLattice.hermiteConstant`: Hermite's constant `γ_k` (`0` when `k = 0`).

## Main results

* `Cslib.ForMathlib.ZLattice.one_le_hermiteConstant`,
  `Cslib.ForMathlib.ZLattice.hermiteConstant_le`,
  `Cslib.ForMathlib.ZLattice.hermiteConstant_one`,
  `Cslib.ForMathlib.ZLattice.hermiteConstant_le_of_forall`: `1 ≤ γ_k ≤ k`, `γ_1 = 1`, and
  universal upper bound characterization.
* `Cslib.ForMathlib.ZLattice.minimum_le_sqrt_hermiteConstant_mul_latticeDet`: rank-`k` Hermite
  transfer `λ₁(Λ) ≤ √(γ_k) · det(Λ)^{1/k}`.
* `Cslib.ForMathlib.ZLattice.exists_shortest_vector_span`: shortest nonzero vector attainment in
  `span ℤ (range b)`.

## References

* [D. Aggarwal, J. Li, P. Q. Nguyen, and N. Stephens-Davidowitz, *Slide Reduction,
  Revisited—Filling the Gaps in SVP Approximation*][AggarwalLiNguyenStephensDavidowitz2019]
-/

public section

open InnerProductSpace MeasureTheory Module ZLattice
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

section HermiteConstant

/-- The set of normalized squared-minimum ratios `λ₁(L)² / covolume(L)^{2/k}` over full-rank
discrete lattices `L` in `EuclideanSpace ℝ (Fin k)`. -/
private def hermiteRatioSet (k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    r = ZLattice.minimum L ^ 2 / ZLattice.covolume L volume ^ ((2 : ℝ) / k) }

/-- Hermite's constant `γ_k = sup (λ₁(L)² / det(L)^{2/k})` over full-rank discrete lattices `L`
in `EuclideanSpace ℝ (Fin k)` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §1, p. 1). Returns `0`
when `k = 0`. -/
noncomputable def hermiteConstant (k : ℕ) : ℝ :=
  if 0 < k then sSup (hermiteRatioSet k) else 0

@[simp]
theorem hermiteConstant_zero : hermiteConstant 0 = 0 := by
  simp [hermiteConstant]

private theorem le_of_mem_hermiteRatioSet {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr : r ∈ hermiteRatioSet k) : r ≤ k := by
  obtain ⟨L, _, _, rfl⟩ := hr
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hmin := ZLattice.minimum_le_sqrt_mul_covolume_rpow L
  have hsq : ZLattice.minimum L ^ 2 ≤
      (k : ℝ) * ZLattice.covolume L volume ^ ((2 : ℝ) / k) := by
    have hpow := pow_le_pow_left₀ (ZLattice.minimum_nonneg L) hmin 2
    rwa [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hcov.le, Nat.cast_ofNat,
      inv_mul_eq_div] at hpow
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hcov _)).2 hsq

private theorem hermiteRatioSet_bddAbove {k : ℕ} (hk : 0 < k) :
    BddAbove (hermiteRatioSet k) :=
  ⟨k, fun _ hr => le_of_mem_hermiteRatioSet hk hr⟩

/-- Every nonzero integer linear combination of an orthonormal family has norm at least `1`. -/
theorem orthonormal_norm_ge_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℕ} {u : Fin l → E} (hu : Orthonormal ℝ u) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range u)) (hv0 : v ≠ 0) : (1 : ℝ) ≤ ‖v‖ := by
  obtain ⟨i, hi⟩ := exists_norm_gramSchmidt_le_of_mem_span_int (𝕜 := ℝ) hv hv0
  rwa [gramSchmidt_of_orthogonal ℝ (fun _ _ h => hu.2 h), hu.1 i] at hi

/-- The determinant of the integer span of an `ℝ`-linearly independent family is positive. -/
theorem latticeDet_span_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b) :
    0 < latticeDet (Submodule.span ℤ (Set.range b)) := by
  let bZ : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range b)) :=
    Basis.span (hli.restrict_scalars' ℤ)
  rw [latticeDet_eq_prod_norm_gramSchmidt bZ]
  refine Finset.prod_pos fun i _ => norm_pos_iff.2 ?_
  have hbZ : (fun t : Fin n => (bZ t : E)) = b :=
    funext fun t => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) t)
  rw [hbZ]
  exact gramSchmidt_ne_zero i hli

private theorem minimum_euclidean_basisFun {k : ℕ} (hk : 0 < k) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin k) ℝ))) = 1 := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range e)
  have hli : LinearIndependent ℝ e := e.orthonormal.linearIndependent
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : DiscreteTopology L := ZLattice.discreteTopology_span_int hli
  have : IsZLattice ℝ L := ⟨by rw [Submodule.span_span_of_tower ℤ ℝ]; exact e.toBasis.span_eq⟩
  refine le_antisymm
    ((ZLattice.minimum_le_norm (L := L) (Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
      (e.orthonormal.ne_zero ⟨0, hk⟩)).trans_eq (e.orthonormal.1 ⟨0, hk⟩))
    ((ZLattice.le_minimum_iff (ZLattice.ne_bot L)).2 fun _ hv hv0 =>
      orthonormal_norm_ge_one e.orthonormal hv hv0)

private theorem one_mem_hermiteRatioSet {k : ℕ} (hk : 0 < k) :
    (1 : ℝ) ∈ hermiteRatioSet k := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range e)
  have hli : LinearIndependent ℝ e := e.orthonormal.linearIndependent
  have hdisc : DiscreteTopology L := ZLattice.discreteTopology_span_int hli
  have hlat : IsZLattice ℝ L := ⟨by rw [Submodule.span_span_of_tower ℤ ℝ]; exact e.toBasis.span_eq⟩
  have hcov : ZLattice.covolume L volume = 1 := by
    let bZ : Basis (Fin k) ℤ L := Basis.span (hli.restrict_scalars' ℤ)
    have hbZ : (fun i : Fin k => (bZ i : EuclideanSpace ℝ (Fin k))) = e :=
      funext fun i => congrArg Subtype.val (Basis.span_apply (hli.restrict_scalars' ℤ) i)
    rw [← latticeDet_eq_covolume L, latticeDet_eq_prod_norm_gramSchmidt bZ,
      hbZ, gramSchmidt_of_orthogonal ℝ (fun _ _ hij => e.orthonormal.2 hij)]
    exact Finset.prod_eq_one fun i _ => e.orthonormal.1 i
  refine ⟨L, hdisc, hlat, ?_⟩
  rw [minimum_euclidean_basisFun hk, hcov, one_pow, Real.one_rpow, div_one]

/-- For `k ≥ 1`, Hermite's constant satisfies `1 ≤ γ_k`. -/
theorem one_le_hermiteConstant {k : ℕ} (hk : 0 < k) : 1 ≤ hermiteConstant k := by
  simp only [hermiteConstant, hk, ↓reduceIte]
  exact le_csSup (hermiteRatioSet_bddAbove hk) (one_mem_hermiteRatioSet hk)

/-- For `k ≥ 1`, Hermite's constant is positive. -/
theorem hermiteConstant_pos {k : ℕ} (hk : 0 < k) : 0 < hermiteConstant k :=
  lt_of_lt_of_le zero_lt_one (one_le_hermiteConstant hk)

/-- Minkowski's upper bound: `γ_k ≤ k` for `k ≥ 1`. -/
theorem hermiteConstant_le {k : ℕ} (hk : 0 < k) : hermiteConstant k ≤ k := by
  simp only [hermiteConstant, hk, ↓reduceIte]
  exact csSup_le ⟨1, one_mem_hermiteRatioSet hk⟩ fun _ hr => le_of_mem_hermiteRatioSet hk hr

/-- Upper-bounding `γ_k` from a uniform Hermite-factor bound on all full-rank discrete lattices
in `EuclideanSpace ℝ (Fin k)`. -/
theorem hermiteConstant_le_of_forall {k : ℕ} (hk : 0 < k) {c : ℝ}
    (hc : ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.minimum L ^ 2 / ZLattice.covolume L volume ^ ((2 : ℝ) / k) ≤ c) :
    hermiteConstant k ≤ c := by
  simp only [hermiteConstant, hk, ↓reduceIte]
  exact csSup_le ⟨1, one_mem_hermiteRatioSet hk⟩ fun _ ⟨L, _, _, hr⟩ => hr ▸ hc L

/-- In dimension `1`, Hermite's constant equals `1`. -/
@[simp]
theorem hermiteConstant_one : hermiteConstant 1 = 1 :=
  le_antisymm (by simpa using hermiteConstant_le zero_lt_one) (one_le_hermiteConstant zero_lt_one)

private theorem minimum_restrictToSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Λ : Submodule ℤ E) (hΛ : Λ ≠ ⊥) (hΛR : restrictToSpan Λ ≠ ⊥) :
    ZLattice.minimum (restrictToSpan Λ) = ZLattice.minimum Λ :=
  le_antisymm
    ((ZLattice.le_minimum_iff hΛ).2 fun x hx hx0 =>
      ZLattice.minimum_le_norm (L := restrictToSpan Λ) (v := ⟨x, Submodule.subset_span hx⟩)
        hx (fun h => hx0 (congrArg Subtype.val h)))
    ((ZLattice.le_minimum_iff hΛR).2 fun x hx hx0 =>
      ZLattice.minimum_le_norm (L := Λ) (v := (x : E)) hx (fun h => hx0 (Subtype.ext h)))

/-- Every nonempty linearly independent span lattice attains its minimum at a nonzero vector. -/
theorem exists_shortest_vector_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b) (hn0 : 0 < n) :
    ∃ u ∈ Submodule.span ℤ (Set.range b),
      u ≠ 0 ∧ ‖u‖ = ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  let Λ := Submodule.span ℤ (Set.range b)
  let V := Submodule.span ℝ (Λ : Set E)
  have hV : V = Submodule.span ℝ (Set.range b) := Submodule.span_span_of_tower ℤ ℝ (Set.range b)
  have : FiniteDimensional ℝ V := hV ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let ΛR := restrictToSpan Λ
  have : DiscreteTopology Λ := ZLattice.discreteTopology_span_int hli
  have : DiscreteTopology ΛR := ZLattice.discreteTopology_restrictToSpan Λ
  have : IsZLattice ℝ ΛR := ZLattice.isZLattice_restrictToSpan Λ
  have : Nontrivial V := ⟨⟨⟨b ⟨0, hn0⟩,
    Submodule.subset_span (Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩)⟩, 0, by simp [hli.ne_zero]⟩⟩
  have hΛR : ΛR ≠ ⊥ := ZLattice.ne_bot ΛR
  have hΛ : Λ ≠ ⊥ := fun h0 => hli.ne_zero ⟨0, hn0⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hn0⟩, rfl⟩)
  obtain ⟨uR, huR_mem, huR0, huR_norm⟩ := ZLattice.exists_norm_eq_minimum hΛR
  exact ⟨uR, huR_mem, fun h => huR0 (Subtype.ext h),
    huR_norm.trans (minimum_restrictToSpan Λ hΛ hΛR)⟩

private theorem hermiteConstant_isometric_transfer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) {b : Fin k → E} (hli : LinearIndependent ℝ b) :
    ZLattice.minimum (Submodule.span ℤ (Set.range b)) ^ 2 /
        latticeDet (Submodule.span ℤ (Set.range b)) ^ ((2 : ℝ) / k) ∈
      hermiteRatioSet k := by
  let Λ := Submodule.span ℤ (Set.range b)
  let V := Submodule.span ℝ (Λ : Set E)
  have hV_eq : V = Submodule.span ℝ (Set.range b) := Submodule.span_span_of_tower ℤ ℝ (Set.range b)
  have : FiniteDimensional ℝ V := hV_eq ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hdim : finrank ℝ V = k := by rw [hV_eq, finrank_span_eq_card hli, Fintype.card_fin]
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
  let ΛR := restrictToSpan Λ
  have : DiscreteTopology Λ := ZLattice.discreteTopology_span_int hli
  have : DiscreteTopology ΛR := ZLattice.discreteTopology_restrictToSpan Λ
  have : IsZLattice ℝ ΛR := ZLattice.isZLattice_restrictToSpan Λ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
    ZLattice.comap ℝ ΛR e.symm.toLinearEquiv.toLinearMap
  have hΛ'disc : DiscreteTopology Λ' :=
    ZLattice.comap_discreteTopology ℝ ΛR e.symm.continuous e.symm.injective
  have hΛ'lat : IsZLattice ℝ Λ' :=
    ⟨ZLattice.comap_span_top ℝ ΛR IsZLattice.span_top (by simp)⟩
  have hΛne : Λ ≠ ⊥ := fun h0 => hli.ne_zero ⟨0, hk⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)
  have : Nontrivial V := ⟨⟨⟨b ⟨0, hk⟩,
    Submodule.subset_span (Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩)⟩, 0, by simp [hli.ne_zero]⟩⟩
  have hmin : ZLattice.minimum Λ' = ZLattice.minimum Λ := by
    rw [← minimum_restrictToSpan Λ hΛne (ZLattice.ne_bot ΛR)]
    refine le_antisymm
      ((ZLattice.le_minimum_iff (ZLattice.ne_bot ΛR)).2 fun x hx hx0 =>
        (ZLattice.minimum_le_norm (L := Λ') (v := e x) (by simpa [Λ', ZLattice.comap] using hx)
          (by simpa using hx0)).trans_eq (e.norm_map x))
      ((ZLattice.le_minimum_iff (ZLattice.ne_bot Λ')).2 fun y hy hy0 =>
        (ZLattice.minimum_le_norm (L := ΛR) (v := e.symm y) hy
          (by simpa using hy0)).trans_eq (e.symm.norm_map y))
  have hmap : Λ'.map (e.symm.toLinearIsometry.toLinearMap.restrictScalars ℤ) = ΛR := by
    ext x
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, Λ', ZLattice.comap, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨e x, by simpa using hx, e.symm_apply_apply x⟩⟩
  have hdet : ZLattice.covolume Λ' volume = latticeDet Λ := by
    rw [← latticeDet_eq_covolume Λ',
      ← latticeDet_map_isometry e.symm.toLinearIsometry Λ', hmap, latticeDet_restrictToSpan Λ]
  exact ⟨Λ', hΛ'disc, hΛ'lat, by rw [hmin, hdet]⟩

/-- By definition of Hermite's constant, every rank-`k` discrete lattice `Λ = span ℤ (range b)`
(`k ≥ 1`) in a real inner product space satisfies `λ₁(Λ) ≤ √(γ_k) · det(Λ)^{1/k}`. -/
theorem minimum_le_sqrt_hermiteConstant_mul_latticeDet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) {b : Fin k → E} (hli : LinearIndependent ℝ b) :
    ZLattice.minimum (Submodule.span ℤ (Set.range b)) ≤
      Real.sqrt (hermiteConstant k) *
        latticeDet (Submodule.span ℤ (Set.range b)) ^ ((k : ℝ)⁻¹) := by
  let Λ := Submodule.span ℤ (Set.range b)
  have hsup : ZLattice.minimum Λ ^ 2 / latticeDet Λ ^ ((2 : ℝ) / k) ≤ hermiteConstant k := by
    simp only [hermiteConstant, hk, ↓reduceIte]
    exact le_csSup (hermiteRatioSet_bddAbove hk) (hermiteConstant_isometric_transfer hk hli)
  have hdet_pos : 0 < latticeDet Λ := latticeDet_span_pos hli
  have hsq : ZLattice.minimum Λ ^ 2 ≤
      (Real.sqrt (hermiteConstant k) * latticeDet Λ ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have hr := (div_le_iff₀ (Real.rpow_pos_of_pos hdet_pos _)).1 hsup
    rwa [mul_pow, Real.sq_sqrt (hermiteConstant_pos hk).le, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hdet_pos.le, Nat.cast_ofNat, inv_mul_eq_div]
  exact (pow_le_pow_iff_left₀ (ZLattice.minimum_nonneg Λ) (by positivity) two_ne_zero).1 hsq

end HermiteConstant

end Cslib.ForMathlib.ZLattice
