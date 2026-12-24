/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `d`-Dimensional Point–Hyperplane Incidence Geometry

`d`-dimensional affine hyperplanes, point–hyperplane incidence counts, and biclique dichotomies
underlying the Hopcroft, range-searching, and monotone-circuit lower bounds in
`CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound`.

The pure planar incidence theorems (`AffineLine2`, `beck_two_extremes_r2`,
`elekesLattice_incidenceCount_eq`, `reiman_pointLine_all_fields`, `ag2_reiman_eq`,
`ag2_violates_real_szemerediTrotter_at_47`) live in canonical
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter` and are re-exported here via
`public import`.

## Main definitions

* `Cslib.Incidence.AffineHyperplane`, `Cslib.Incidence.AffineHyperplane.Contains`,
  `Cslib.Incidence.toR2Vec`, `Cslib.Incidence.AffineLineR2.toHyperplane`,
  `Cslib.Incidence.incidenceCountHd`, `Cslib.Incidence.incidenceIdxCount`,
  `Cslib.Incidence.SatisfiesIncidenceBound`: `d`-dimensional affine hyperplanes and the pure-math
  incidence bound predicate.

## Main results

* `Cslib.Incidence.satisfiesIncidenceBound_r2_of_szemerediTrotter`: unconditional `d = 2` discharge
  of `SatisfiesIncidenceBound` from `szemerediTrotter_incidences_le`.
* `Cslib.Incidence.biclique_card_le_of_satisfiesIncidenceBound`: biclique size dichotomy for any
  hyperplane family satisfying `SatisfiesIncidenceBound`.

## Implementation notes

* `satisfiesIncidenceBound_r2_of_szemerediTrotter` takes `[DecidableEq (AffineHyperplane 2)]` as
  an explicit typeclass parameter rather than embedding `letI` in the statement, keeping callers
  polymorphic over classical or constructive decidability.

## References

* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
-/

open scoped BigOperators

public section

namespace Cslib.Incidence

/-! ### `d`-dimensional affine hyperplanes and pure-math `SatisfiesIncidenceBound` -/

/-- Affine hyperplane `{x : Fin d → ℝ | ∑ c, normal c * x c = rhs}` in `ℝ^d`
(note: this raw pair representation permits degenerate `normal = 0` tuples and does not identify
nonzero scalar multiples `(c • normal, c * rhs)` defining the same geometric hyperplane). -/
structure AffineHyperplane (d : ℕ) where
  /-- Normal vector in `ℝ^d`. -/
  normal : Fin d → ℝ
  /-- Right-hand-side scalar offset. -/
  rhs : ℝ

/-- Point–hyperplane incidence predicate in `ℝ^d`. -/
@[expose] def AffineHyperplane.Contains {d : ℕ} (h : AffineHyperplane d) (x : Fin d → ℝ) : Prop :=
  ∑ c : Fin d, h.normal c * x c = h.rhs

/-- Embed a point in `ℝ × ℝ` into `Fin 2 → ℝ`. -/
@[expose] def toR2Vec (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.fst, p.snd]

/-- Embed an `AffineLineR2` into `AffineHyperplane 2`:
`nonvert m c ↦ (-m) * x₀ + 1 * x₁ = c`, `vert x₀ ↦ 1 * x₀ + 0 * x₁ = x₀`. -/
@[expose] def AffineLineR2.toHyperplane : AffineLineR2 → AffineHyperplane 2
  | .nonvert m c => ⟨![-m, 1], c⟩
  | .vert x₀ => ⟨![1, 0], x₀⟩

/-- `toR2Vec` is injective. -/
theorem toR2Vec_injective : Function.Injective toR2Vec := fun _ _ h =>
  Prod.ext (by simpa [toR2Vec] using congrFun h 0) (by simpa [toR2Vec] using congrFun h 1)

/-- `AffineLineR2.toHyperplane` is injective. -/
theorem AffineLineR2.toHyperplane_injective : Function.Injective AffineLineR2.toHyperplane := by
  rintro (⟨m₁, c₁⟩ | x₁) (⟨m₂, c₂⟩ | x₂) h
  · have h0 : -m₁ = -m₂ := by
      simpa [toHyperplane] using congrFun (congrArg AffineHyperplane.normal h) 0
    exact congrArg₂ AffineLineR2.nonvert (neg_inj.mp h0) (congrArg AffineHyperplane.rhs h)
  · have h1 : (1 : ℝ) = 0 := by
      simpa [toHyperplane] using congrFun (congrArg AffineHyperplane.normal h) 1
    exact absurd h1 one_ne_zero
  · have h1 : (0 : ℝ) = 1 := by
      simpa [toHyperplane] using congrFun (congrArg AffineHyperplane.normal h) 1
    exact absurd h1 zero_ne_one
  · exact congrArg AffineLineR2.vert (congrArg AffineHyperplane.rhs h)

/-- Every embedded `AffineLineR2` has a nonzero hyperplane normal vector. -/
theorem AffineLineR2.toHyperplane_normal_ne_zero (ℓ : AffineLineR2) :
    ℓ.toHyperplane.normal ≠ 0 := by
  cases ℓ with
  | nonvert m c =>
    intro h
    exact one_ne_zero (by
      simpa only [toHyperplane, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] using
        congrFun h 1)
  | vert x₀ =>
    intro h
    exact one_ne_zero (by
      simpa only [toHyperplane, Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0)

/-- Hyperplane containment under `toHyperplane` and `toR2Vec` matches `AffineLineR2.Contains`. -/
theorem AffineLineR2.toHyperplane_contains_iff (ℓ : AffineLineR2) (p : ℝ × ℝ) :
    ℓ.toHyperplane.Contains (toR2Vec p) ↔ ℓ.Contains p := by
  cases ℓ with
  | nonvert m c =>
    simp only [AffineHyperplane.Contains, toHyperplane, toR2Vec, contains_nonvert_iff,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linarith
  | vert x₀ =>
    simp only [AffineHyperplane.Contains, toHyperplane, toR2Vec, contains_vert_iff,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]

section HyperplaneIncidences

variable {d n m : ℕ}

/-- Point–hyperplane incidence count on finite sets `P ⊆ ℝ^d` and `H ⊆ AffineHyperplane d`. -/
@[expose] noncomputable def incidenceCountHd
    (P : Finset (Fin d → ℝ)) (H : Finset (AffineHyperplane d)) : ℕ :=
  letI := Classical.propDecidable
  ((P ×ˢ H).filter fun ph => ph.snd.Contains ph.fst).card

/-- Indexed point–hyperplane incidence count on `P : Fin n → Fin d → ℝ` and
`H : Fin m → AffineHyperplane d`. -/
@[expose] noncomputable def incidenceIdxCount
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin m)).filter
    fun ij => (H ij.snd).Contains (P ij.fst)).card

/-- For injective `P` and `H`, `incidenceIdxCount P H` equals `incidenceCountHd` of their images. -/
theorem incidenceIdxCount_eq_incidenceCountHd
    (P : Fin n ↪ Fin d → ℝ) (H : Fin m ↪ AffineHyperplane d) :
    incidenceIdxCount P H = incidenceCountHd (Finset.univ.map P) (Finset.univ.map H) := by
  classical
  refine Finset.card_bij (fun (ij : Fin n × Fin m) _ => (P ij.1, H ij.2)) (fun ij hij => ?_)
    (fun _ _ _ _ h => Prod.ext (P.injective (Prod.ext_iff.mp h).1)
      (H.injective (Prod.ext_iff.mp h).2)) (fun ph hph => ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_univ,
      true_and] at hij ⊢
    exact ⟨⟨⟨ij.1, rfl⟩, ⟨ij.2, rfl⟩⟩, hij⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_univ,
      true_and] at hph
    rcases hph with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hc⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, hi ▸ hj ▸ hc⟩, Prod.ext hi hj⟩

/-- Pure-math `d`-dimensional point–hyperplane incidence bound (zero circuit, tree, or complexity
words): every sub-pair `U ⊆ P`, `V ⊆ H` has
`incidenceCountHd U V ≤ C₀ * (|U|^α * |V|^β + |U| + |V|)`. -/
@[expose] def SatisfiesIncidenceBound (P : Finset (Fin d → ℝ))
    (H : Finset (AffineHyperplane d)) (α β C₀ : ℝ) : Prop :=
  ∀ U ⊆ P, ∀ V ⊆ H,
    (incidenceCountHd U V : ℝ) ≤
      C₀ * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β + U.card + V.card)

/-- In `ℝ²`, `Cslib.Incidence.szemerediTrotter_incidences_le` unconditionally discharges
`SatisfiesIncidenceBound` with `α = 2 / 3`, `β = 2 / 3`, `C₀ = 4` for every finite point set `P`
and line set `L`. -/
theorem satisfiesIncidenceBound_r2_of_szemerediTrotter
    [DecidableEq (AffineHyperplane 2)]
    (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) :
    SatisfiesIncidenceBound (P.image toR2Vec) (L.image AffineLineR2.toHyperplane)
      (2 / 3 : ℝ) (2 / 3 : ℝ) 4 := by
  classical
  intro U hU V hV
  have himg {α β : Type} [DecidableEq β] (f : α → β) {S : Finset α} {T : Finset β}
      (hT : T ⊆ S.image f) : T = (S.filter fun a => f a ∈ T).image f := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (hT hb)
      exact ⟨a, ⟨ha, hab ▸ hb⟩, hab⟩
    · rintro ⟨_, ⟨_, hb⟩, hab⟩
      exact hab ▸ hb
  let P' : Finset (ℝ × ℝ) := P.filter fun p => toR2Vec p ∈ U
  let L' : Finset AffineLineR2 := L.filter fun ℓ => ℓ.toHyperplane ∈ V
  have hU_eq : U = P'.image toR2Vec := himg toR2Vec hU
  have hV_eq : V = L'.image AffineLineR2.toHyperplane := himg AffineLineR2.toHyperplane hV
  have hinc_eq : incidenceCountHd U V = incidenceCount P' L' := by
    rw [hU_eq, hV_eq, incidenceCount_eq_sum_lines, incidenceCountHd, Finset.card_filter,
      Finset.sum_product_right,
      Finset.sum_image fun _ _ _ _ h => AffineLineR2.toHyperplane_injective h]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.card_filter]
    symm
    refine Finset.card_bij (fun p _ => toR2Vec p) (fun p hp => ?_)
      (fun _ _ _ _ h => toR2Vec_injective h) (fun x hx => ?_)
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_image_of_mem _ hp.1, (AffineLineR2.toHyperplane_contains_iff ℓ p).mpr hp.2⟩
    · rw [Finset.mem_filter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr
        ⟨hp, (AffineLineR2.toHyperplane_contains_iff ℓ p).mp hx.2⟩, rfl⟩
  rw [hinc_eq, hU_eq, hV_eq, Finset.card_image_of_injective _ toR2Vec_injective,
    Finset.card_image_of_injective _ AffineLineR2.toHyperplane_injective]
  have hst := szemerediTrotter_incidences_le P' L'
  have h32 : (32 : ℝ) ^ (1 / 3 : ℝ) ≤ 4 := by
    calc (32 : ℝ) ^ (1 / 3 : ℝ)
        ≤ ((4 : ℝ) ^ (3 : ℕ)) ^ (((3 : ℕ) : ℝ)⁻¹) := by
          rw [show (((3 : ℕ) : ℝ)⁻¹) = (1 / 3 : ℝ) by norm_num]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 4 := Real.pow_rpow_inv_natCast (by norm_num) (by decide)
  have hprod_nn : (0 : ℝ) ≤ (L'.card : ℝ) ^ (2 / 3 : ℝ) * (P'.card : ℝ) ^ (2 / 3 : ℝ) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right h32 hprod_nn, Nat.cast_nonneg (α := ℝ) L'.card]

/-- Biclique size dichotomy from `SatisfiesIncidenceBound`: any complete bipartite subgraph
`U × V ⊆ I(P, H)` satisfies either `|U| ≤ max (4 * C₀) ((2 * C₀)^(1 / (1 - α)))` or
`|V| ≤ 4 * C₀`. -/
theorem biclique_card_le_of_satisfiesIncidenceBound
    {P : Finset (Fin d → ℝ)} {H : Finset (AffineHyperplane d)} {α β C₀ : ℝ}
    (hα : α < 1) (hβ : β < 1) (hC₀ : 0 < C₀)
    (hinc : SatisfiesIncidenceBound P H α β C₀)
    {U : Finset (Fin d → ℝ)} {V : Finset (AffineHyperplane d)}
    (hU : U ⊆ P) (hV : V ⊆ H)
    (hbic : ∀ p ∈ U, ∀ h ∈ V, h.Contains p) :
    (U.card : ℝ) ≤ max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α))) ∨ (V.card : ℝ) ≤ 4 * C₀ := by
  classical
  by_cases hu : (U.card : ℝ) ≤ 4 * C₀
  · exact Or.inl (hu.trans (le_max_left _ _))
  by_cases hv : (V.card : ℝ) ≤ 4 * C₀
  · exact Or.inr hv
  left
  have hu_gt : 4 * C₀ < (U.card : ℝ) := lt_of_not_ge hu
  have hv_gt : 4 * C₀ < (V.card : ℝ) := lt_of_not_ge hv
  have hu_pos : (0 : ℝ) < U.card := lt_trans (by positivity) hu_gt
  have hv_pos : (0 : ℝ) < V.card := lt_trans (by positivity) hv_gt
  have hv_ge1 : (1 : ℝ) ≤ V.card := by
    have : 0 < V.card := by exact_mod_cast hv_pos
    exact_mod_cast this
  have hcount : incidenceCountHd U V = U.card * V.card := by
    rw [incidenceCountHd, Finset.filter_eq_self.mpr fun ph hph => by
      obtain ⟨hp, hh⟩ := Finset.mem_product.mp hph
      exact hbic ph.1 hp ph.2 hh, Finset.card_product]
  have hbound := hinc U hU V hV
  rw [hcount, Nat.cast_mul] at hbound
  have hmid : (U.card : ℝ) * (V.card : ℝ) ≤
      (2 * C₀) * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) := by nlinarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hfactor : ((U.card : ℝ) ^ (1 - α) * (V.card : ℝ) ^ (1 - β)) *
      ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) ≤
      (2 * C₀) * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) := by
    have hu_split : (U.card : ℝ) ^ (1 - α) * (U.card : ℝ) ^ α = U.card := by
      rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
    have hv_split : (V.card : ℝ) ^ (1 - β) * (V.card : ℝ) ^ β = V.card := by
      rw [← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one]
    calc _ = ((U.card : ℝ) ^ (1 - α) * (U.card : ℝ) ^ α) *
              ((V.card : ℝ) ^ (1 - β) * (V.card : ℝ) ^ β) := by ring
      _ = (U.card : ℝ) * (V.card : ℝ) := by rw [hu_split, hv_split]
      _ ≤ _ := hmid
  have hprod_le : (U.card : ℝ) ^ (1 - α) * (V.card : ℝ) ^ (1 - β) ≤ 2 * C₀ :=
    le_of_mul_le_mul_right hfactor (by positivity)
  have hu_rpow_le : (U.card : ℝ) ^ (1 - α) ≤ 2 * C₀ := by
    nlinarith [Real.one_le_rpow hv_ge1 (sub_nonneg.mpr hβ.le),
      Real.rpow_nonneg hu_pos.le (1 - α)]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hu_rpow_le
    (by positivity : 0 ≤ 1 / (1 - α))
  rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel h1α.ne', Real.rpow_one] at hrpow
  exact hrpow.trans (le_max_right _ _)

end HyperplaneIncidences

end Cslib.Incidence
