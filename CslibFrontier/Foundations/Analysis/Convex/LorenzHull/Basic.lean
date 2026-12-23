/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.FinDist
import Mathlib.Tactic.Positivity

/-!
# Probability Lorenz Polygons, Support Functions, and Lorenz Products

General convex-geometric and finite-distribution foundations for probability Lorenz polygons
(`LorenzPolygon`), Minkowski-sum hulls, nonexpansive Euclidean projections, Hahn–Banach
support-function containment in error boxes, distribution Lorenz hulls (`distLorenzPolygon`), and
coordinate-wise Lorenz products (`lorenzProd`, `lorenzProdList`), motivated by Steinberger and Zhang
([SteinbergerZhang2026], Sections 2, 3, and 9, pp. 2–3, 7).

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.dot2`, `l1Norm`, `euclidDistSq`, `euclidDist`, `hadamard`,
  `det2`, `slopeLe`, `errBox`: planar Euclidean, determinant, slope-ordering, and `ℓ₁`/`ℓ_∞`
  primitives on `ℝ × ℝ`.
* `Cslib.Analysis.Convex.LorenzHull.LorenzPolygon`, `LorenzPolygon.hull`,
  `LorenzPolygon.supportFn`, `LorenzPolygon.euclidProj`: probability Lorenz polygons, their
  Minkowski-sum hulls, support functions, and Euclidean projections.
* `Cslib.Analysis.Convex.LorenzHull.distLorenzPolygon`: Lorenz hull `LH(P, Q)` of two finite
  distributions.
* `Cslib.Analysis.Convex.LorenzHull.lorenzProd`, `lorenzProdList`: binary and finite-list
  coordinate-wise Lorenz products.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.LorenzPolygon.mem_hull_add_errBox_iff_forall_dot2_le`,
  `LorenzPolygon.hull_subset_add_errBox_iff`: support-function characterization of containment in
  `L.hull + errBox δ`.
* `Cslib.Analysis.Convex.LorenzHull.mem_hull_lorenzProd_iff`, `hull_lorenzProd_comm`,
  `hull_lorenzProd_assoc`, `hull_lorenzProd_mono`, `hull_distLorenzPolygon_prod`: algebraic and
  order properties of the Lorenz product (Sections 2–3, Eq. (2), pp. 2–3).
* `Cslib.Analysis.Convex.LorenzHull.mem_lorenzProd_of_factorization`: polygon factorization
  building block (Lemma 2, p. 3).
* `Cslib.Analysis.Convex.LorenzHull.lorenzProd_subset_add_errBox`,
  `lorenzProdList_subset_add_errBox`: error-box stability of Lorenz products (Lemma 7, p. 7).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Sections 2, 3, and 9, pp. 2–3, 7.
-/

public section

open scoped BigOperators Pointwise
open Cslib.Probability

namespace Cslib.Analysis.Convex.LorenzHull

/-! ### Planar geometry and error boxes -/

/-- Planar Euclidean inner product `u.1 * v.1 + u.2 * v.2` on `ℝ × ℝ`. -/
@[expose] def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Planar `ℓ₁` norm `|u.1| + |u.2|` on `ℝ × ℝ`. -/
@[expose] def l1Norm (u : ℝ × ℝ) : ℝ := |u.1| + |u.2|

/-- Squared planar Euclidean distance `(p.1 - q.1)^2 + (p.2 - q.2)^2` on `ℝ × ℝ`. -/
@[expose] def euclidDistSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Planar Euclidean distance `√((p.1 - q.1)^2 + (p.2 - q.2)^2)` on `ℝ × ℝ`. -/
@[expose] noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ := Real.sqrt (euclidDistSq p q)

/-- Coordinate-wise (Hadamard) product `(u.1 * v.1, u.2 * v.2)` on `ℝ × ℝ`. -/
@[expose] def hadamard (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 * v.1, u.2 * v.2)

/-- Closed planar `ℓ_∞` error box `E_δ = [-δ, δ]²` ([SteinbergerZhang2026], Section 2, p. 2). -/
@[expose] def errBox (δ : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ δ ∧ |p.2| ≤ δ}

@[scoped simp, scoped grind =]
theorem dot2_def (u v : ℝ × ℝ) : dot2 u v = u.1 * v.1 + u.2 * v.2 := rfl

@[simp, scoped grind =]
theorem l1Norm_def (u : ℝ × ℝ) : l1Norm u = |u.1| + |u.2| := rfl

@[simp, scoped grind =]
theorem euclidDistSq_def (p q : ℝ × ℝ) : euclidDistSq p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := rfl

@[simp, scoped grind =]
theorem hadamard_fst (u v : ℝ × ℝ) : (hadamard u v).1 = u.1 * v.1 := rfl

@[simp, scoped grind =]
theorem hadamard_snd (u v : ℝ × ℝ) : (hadamard u v).2 = u.2 * v.2 := rfl

@[simp, scoped grind =]
theorem mem_errBox {δ : ℝ} {p : ℝ × ℝ} : p ∈ errBox δ ↔ |p.1| ≤ δ ∧ |p.2| ≤ δ := Iff.rfl

/-- Planar 2D determinant `a.1 * b.2 - a.2 * b.1`. -/
@[expose] def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

@[scoped simp, scoped grind =]
theorem det2_def (a b : ℝ × ℝ) : det2 a b = a.1 * b.2 - a.2 * b.1 := rfl

/-- The 2D determinant of a vector with itself vanishes. -/
theorem det2_self (v : ℝ × ℝ) : det2 v v = 0 := by
  simp only [det2_def]
  ring

/-- Slope preorder `a.2 / a.1 ≤ b.2 / b.1` written division-free as `a.2 * b.1 ≤ b.2 * a.1`. -/
@[expose] def slopeLe (a b : ℝ × ℝ) : Prop := a.2 * b.1 ≤ b.2 * a.1

/-- `dot2` is additive in the right argument. -/
theorem dot2_add_right (u v w : ℝ × ℝ) : dot2 u (v + w) = dot2 u v + dot2 u w := by
  simp only [dot2_def, Prod.fst_add, Prod.snd_add]
  ring

/-- `dot2` pulls out scalar multiplication on the left. -/
theorem dot2_smul_left (c : ℝ) (u v : ℝ × ℝ) : dot2 (c • u) v = c * dot2 u v := by
  simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `dot2` pulls out scalar multiplication on the right. -/
theorem dot2_smul_right (u v : ℝ × ℝ) (c : ℝ) : dot2 u (c • v) = c * dot2 u v := by
  simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `dot2` distributes over finite sums in the right argument. -/
theorem dot2_sum_right {ι : Type*} (u : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    dot2 u (∑ i ∈ s, f i) = ∑ i ∈ s, dot2 u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, dot2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot2_add_right, ih, Finset.sum_insert ha]

/-- If a planar vector `u` takes both strictly positive and strictly negative inner products
against nonnegative vectors `v, w ∈ ℝ≥0²`, then `u` has strictly opposite-signed coordinates. -/
theorem opp_sign_of_dot2_pos_neg {u v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2)
    (hvpos : 0 < dot2 u v) (hwneg : dot2 u w < 0) :
    (u.1 < 0 ∧ 0 < u.2) ∨ (0 < u.1 ∧ u.2 < 0) := by
  simp only [dot2_def] at hvpos hwneg
  rcases lt_or_ge u.1 0 with hu1 | hu1 <;> rcases lt_or_ge u.2 0 with hu2 | hu2
  · nlinarith [hv.1, hv.2]
  · exact Or.inl ⟨hu1, lt_of_le_of_ne hu2 fun h => by rw [← h] at hvpos; nlinarith [hv.1]⟩
  · exact Or.inr ⟨lt_of_le_of_ne hu1 fun h => by rw [← h] at hvpos; nlinarith [hv.2], hu2⟩
  · nlinarith [hw.1, hw.2]

/-- `hadamard` is commutative. -/
theorem hadamard_comm (u v : ℝ × ℝ) : hadamard u v = hadamard v u := by
  ext <;> simp only [hadamard_fst, hadamard_snd, mul_comm]

/-- `hadamard` is associative. -/
theorem hadamard_assoc (u v w : ℝ × ℝ) : hadamard (hadamard u v) w = hadamard u (hadamard v w) := by
  ext <;> simp only [hadamard_fst, hadamard_snd, mul_assoc]

/-- Adjointness of `dot2` and `hadamard`: `dot2 u (hadamard a b) = dot2 (hadamard u b) a`. -/
theorem dot2_hadamard (u a b : ℝ × ℝ) : dot2 u (hadamard a b) = dot2 (hadamard u b) a := by
  simp only [dot2_def, hadamard_fst, hadamard_snd]
  ring

/-- `euclidDistSq` is nonnegative. -/
theorem euclidDistSq_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDistSq p q := by
  simp only [euclidDistSq_def]
  positivity

/-- `euclidDist` is nonnegative. -/
theorem euclidDist_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

/-- `euclidDist p p = 0`. -/
@[simp, scoped grind =]
theorem euclidDist_self (p : ℝ × ℝ) : euclidDist p p = 0 := by
  simp only [euclidDist, euclidDistSq_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_zero]

/-- Squaring `euclidDist` recovers `euclidDistSq`. -/
theorem sq_euclidDist (p q : ℝ × ℝ) : euclidDist p q ^ 2 = euclidDistSq p q :=
  Real.sq_sqrt (euclidDistSq_nonneg p q)

/-- Cauchy–Schwarz inequality in `ℝ²`. -/
theorem dot2_le_euclid_mul (a b : ℝ × ℝ) :
    dot2 a b ≤ Real.sqrt (a.1 ^ 2 + a.2 ^ 2) * Real.sqrt (b.1 ^ 2 + b.2 ^ 2) := by
  have ha : 0 ≤ a.1 ^ 2 + a.2 ^ 2 := by positivity
  have hb : 0 ≤ b.1 ^ 2 + b.2 ^ 2 := by positivity
  rw [← Real.sqrt_mul ha]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [dot2_def]
  nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]

/-- The error box `errBox δ` is convex for every `δ : ℝ`. -/
theorem convex_errBox (δ : ℝ) : Convex ℝ (errBox δ) := by
  intro x hx y hy a b ha hb hab
  have hcoord : ∀ {u v : ℝ}, |u| ≤ δ → |v| ≤ δ → |a * u + b * v| ≤ δ := fun {u v} hu hv =>
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * δ + b * δ := by gcongr
      _ = δ := by rw [← add_mul, hab, one_mul]
  exact ⟨hcoord hx.1 hy.1, hcoord hx.2 hy.2⟩

/-- Zero lies in `errBox δ` whenever `0 ≤ δ`. -/
theorem zero_mem_errBox {δ : ℝ} (hδ : 0 ≤ δ) : (0, 0) ∈ errBox δ := by
  simp only [mem_errBox, abs_zero, hδ, and_self]

/-- Minkowski sum of two error boxes: `errBox δ₁ + errBox δ₂ = errBox (δ₁ + δ₂)`. -/
theorem errBox_add_errBox {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    errBox δ₁ + errBox δ₂ = errBox (δ₁ + δ₂) := by
  ext p
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [mem_errBox, Prod.fst_add, Prod.snd_add]
    exact ⟨(abs_add_le a.1 b.1).trans (add_le_add ha.1 hb.1),
      (abs_add_le a.2 b.2).trans (add_le_add ha.2 hb.2)⟩
  · intro hp
    by_cases hsum : δ₁ + δ₂ = 0
    · have hp1 : p.1 = 0 := abs_nonpos_iff.mp (by simpa [hsum] using hp.1)
      have hp2 : p.2 = 0 := abs_nonpos_iff.mp (by simpa [hsum] using hp.2)
      refine ⟨(0, 0), zero_mem_errBox h₁, (0, 0), zero_mem_errBox h₂, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, hp1, hp2]
    · have hpos : 0 < δ₁ + δ₂ := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum)
      set t₁ : ℝ := δ₁ / (δ₁ + δ₂)
      set t₂ : ℝ := δ₂ / (δ₁ + δ₂)
      have hscaled : ∀ {d : ℝ}, 0 ≤ d → (d / (δ₁ + δ₂)) • p ∈ errBox d := fun {d} hd => by
        have ht : 0 ≤ d / (δ₁ + δ₂) := div_nonneg hd hpos.le
        simp only [mem_errBox, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
          abs_of_nonneg ht]
        exact ⟨(mul_le_mul_of_nonneg_left hp.1 ht).trans_eq (div_mul_cancel₀ d hpos.ne'),
          (mul_le_mul_of_nonneg_left hp.2 ht).trans_eq (div_mul_cancel₀ d hpos.ne')⟩
      refine ⟨t₁ • p, hscaled h₁, t₂ • p, hscaled h₂, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        ← add_mul, t₁, t₂, ← add_div, div_self hpos.ne', one_mul]

/-- Support bound on `errBox δ`: `dot2 u e ≤ δ * l1Norm u`. -/
theorem dot2_le_of_mem_errBox {δ : ℝ} {e : ℝ × ℝ} (he : e ∈ errBox δ) (u : ℝ × ℝ) :
    dot2 u e ≤ δ * l1Norm u := by
  simp only [dot2_def, l1Norm_def]
  have hmul : ∀ x y : ℝ, |y| ≤ δ → x * y ≤ |x| * δ := fun x y hy =>
    (le_abs_self (x * y)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  linarith [hmul u.1 e.1 he.1, hmul u.2 e.2 he.2]

private theorem strongDual_eq_dot2 (f : StrongDual ℝ (ℝ × ℝ)) (q : ℝ × ℝ) :
    f q = dot2 (f (1, 0), f (0, 1)) q := by
  have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  conv_lhs => rw [hq]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, dot2_def]
  ring

private theorem isCompact_errBox (δ : ℝ) : IsCompact (errBox δ) := by
  have heq : errBox δ = Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ := by
    ext p
    simp only [mem_errBox, Set.mem_prod, Set.mem_Icc, abs_le]
  rw [heq]
  exact isCompact_Icc.prod isCompact_Icc

/-! ### Probability Lorenz polygons -/

/-- A probability Lorenz polygon specified by a finite list of nonnegative planar edge generators
summing to `(1, 1)` ([SteinbergerZhang2026], Sections 2–3, pp. 2–3). -/
structure LorenzPolygon where
  /-- Nonnegative edge generator vectors `v₁, …, vᵣ ∈ ℝ≥0²`. -/
  gens : List (ℝ × ℝ)
  /-- Every generator has nonnegative coordinates. -/
  nonneg : ∀ v ∈ gens, 0 ≤ v.1 ∧ 0 ≤ v.2
  /-- The generators sum to `(1, 1)`. -/
  sum_eq : gens.sum = (1, 1)

namespace LorenzPolygon

/-- The trivial diagonal probability Lorenz polygon with single generator `[(1, 1)]`. -/
@[expose] def one : LorenzPolygon where
  gens := [(1, 1)]
  nonneg := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨zero_le_one, zero_le_one⟩
  sum_eq := by simp only [List.sum_cons, List.sum_nil, add_zero]

/-- Sum of `L.gens` written as an indexed `Fin` sum equals `(1, 1)`. -/
theorem sum_fin_gens (L : LorenzPolygon) :
    ∑ i : Fin L.gens.length, L.gens[i] = (1, 1) := by
  simp only [Fin.getElem_fin]
  rw [← List.sum_ofFn, List.ofFn_getElem, L.sum_eq]

/-- First coordinates of `L.gens` sum to `1`. -/
theorem sum_gens_fst (L : LorenzPolygon) :
    ∑ i : Fin L.gens.length, (L.gens[i]).1 = 1 := by
  simpa only [Prod.fst_sum] using congrArg Prod.fst L.sum_fin_gens

/-- Second coordinates of `L.gens` sum to `1`. -/
theorem sum_gens_snd (L : LorenzPolygon) :
    ∑ i : Fin L.gens.length, (L.gens[i]).2 = 1 := by
  simpa only [Prod.snd_sum] using congrArg Prod.snd L.sum_fin_gens

/-- Every indexed generator has nonnegative first coordinate. -/
theorem gen_fst_nonneg (L : LorenzPolygon) (i : Fin L.gens.length) : 0 ≤ (L.gens[i]).1 :=
  (L.nonneg _ (List.getElem_mem i.isLt)).1

/-- Every indexed generator has nonnegative second coordinate. -/
theorem gen_snd_nonneg (L : LorenzPolygon) (i : Fin L.gens.length) : 0 ≤ (L.gens[i]).2 :=
  (L.nonneg _ (List.getElem_mem i.isLt)).2

/-- Every probability Lorenz polygon has at least one generator. -/
theorem one_le_gens_length (L : LorenzPolygon) : 1 ≤ L.gens.length := by
  by_contra h
  have hnil : L.gens = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hsum := L.sum_eq
  rw [hnil, List.sum_nil] at hsum
  exact zero_ne_one (congrArg Prod.fst hsum)

/-- The Minkowski-sum zonotope `∑ᵢ [0, vᵢ]` of a probability Lorenz polygon. -/
@[expose] def hull (L : LorenzPolygon) : Set (ℝ × ℝ) :=
  { p | ∃ c : Fin L.gens.length → ℝ,
      (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ p = ∑ i, c i • L.gens[i] }

/-- Any `[0, 1]`-weighted combination of generators lies in `L.hull`. -/
theorem sum_smul_mem_hull (L : LorenzPolygon) {c : Fin L.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    ∑ i, c i • L.gens[i] ∈ L.hull :=
  ⟨c, hc, rfl⟩

/-- `(0, 0)` belongs to `L.hull`. -/
theorem zero_mem_hull (L : LorenzPolygon) : (0, 0) ∈ L.hull :=
  ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, Finset.sum_const_zero]; rfl⟩

/-- `(1, 1)` belongs to `L.hull`. -/
theorem one_mem_hull (L : LorenzPolygon) : (1, 1) ∈ L.hull :=
  ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, by simp only [one_smul, sum_fin_gens]⟩

/-- Every point of `L.hull` lies in the unit square `[0, 1]²`. -/
theorem mem_unitSquare_of_mem_hull {L : LorenzPolygon} {p : ℝ × ℝ} (hp : p ∈ L.hull) :
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rcases hp with ⟨c, hc, rfl⟩
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hle : ∀ g : Fin L.gens.length → ℝ, (∀ i, 0 ≤ g i) → (∑ i, g i) = 1 →
      (∑ i, c i * g i) ≤ 1 := fun g hg hsum =>
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).2 (hg i)).trans (by
      simpa only [one_mul] using hsum.le)
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (L.gen_fst_nonneg i),
    hle _ L.gen_fst_nonneg L.sum_gens_fst,
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (L.gen_snd_nonneg i),
    hle _ L.gen_snd_nonneg L.sum_gens_snd⟩

/-- Central symmetry of `L.hull` about `(1/2, 1/2)`. -/
theorem mem_hull_symm_iff (L : LorenzPolygon) (p : ℝ × ℝ) :
    p ∈ L.hull ↔ (1 - p.1, 1 - p.2) ∈ L.hull := by
  have hsymm : ∀ q : ℝ × ℝ, q ∈ L.hull → (1 - q.1, 1 - q.2) ∈ L.hull := by
    rintro q ⟨c, hc, rfl⟩
    refine ⟨fun i => 1 - c i, fun i => ⟨by linarith [(hc i).2], by linarith [(hc i).1]⟩, ?_⟩
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, sub_mul, one_mul, Finset.sum_sub_distrib,
        sum_gens_fst]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, sub_mul, one_mul, Finset.sum_sub_distrib,
        sum_gens_snd]
  refine ⟨hsymm p, fun h => ?_⟩
  have h2 := hsymm (1 - p.1, 1 - p.2) h
  have heq : (1 - (1 - p.1), 1 - (1 - p.2)) = p := by ext <;> ring
  rwa [heq] at h2

/-- `L.hull` is convex. -/
theorem convex_hull (L : LorenzPolygon) : Convex ℝ L.hull := by
  rintro x ⟨cx, hcx, rfl⟩ y ⟨cy, hcy, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * cx i + b * cy i, fun i => ?_, ?_⟩
  · exact ⟨by nlinarith [(hcx i).1, (hcy i).1], by nlinarith [(hcx i).2, (hcy i).2]⟩
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul]

/-- `L.hull` is compact in `ℝ × ℝ`. -/
theorem isCompact_hull (L : LorenzPolygon) : IsCompact L.hull := by
  let box : Set (Fin L.gens.length → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let f : (Fin L.gens.length → ℝ) → ℝ × ℝ := fun c => ∑ i, c i • L.gens[i]
  have himg : f '' box = L.hull := by
    ext p
    simp only [Set.mem_image, box, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, hull,
      Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨c, hc, hcp⟩ => ⟨c, hc, hcp.symm⟩, fun ⟨c, hc, hcp⟩ => ⟨c, hc, hcp.symm⟩⟩
  rw [← himg]
  exact hbox.image (by unfold f; fun_prop)

/-! ### Euclidean projection onto convex sets and Lorenz polygons -/

/-- Variational inequality characterizing Euclidean projection onto a convex set `S ⊆ ℝ²`. -/
theorem isMin_euclidDistSq_iff_dot2_le {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {t p : ℝ × ℝ}
    (hp : p ∈ S) :
    (∀ r ∈ S, euclidDistSq t p ≤ euclidDistSq t r) ↔ ∀ r ∈ S, dot2 (t - p) (r - p) ≤ 0 := by
  constructor
  · intro hmin r hr
    by_contra hpos
    push Not at hpos
    have hneq : 0 < euclidDistSq r p := by
      rcases (euclidDistSq_nonneg r p).eq_or_lt with hEq | hLt
      · exfalso
        simp only [euclidDistSq_def] at hEq
        have h1 : r.1 - p.1 = 0 := by nlinarith [sq_nonneg (r.1 - p.1), sq_nonneg (r.2 - p.2)]
        have h2 : r.2 - p.2 = 0 := by nlinarith [sq_nonneg (r.1 - p.1), sq_nonneg (r.2 - p.2)]
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, h1, h2, mul_zero, add_zero] at hpos
        exact lt_irrefl 0 hpos
      · exact hLt
    set ε : ℝ := min 1 (dot2 (t - p) (r - p) / euclidDistSq r p)
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hpos hneq)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * euclidDistSq r p ≤ dot2 (t - p) (r - p) :=
      (le_div_iff₀ hneq).mp (min_le_right _ _)
    have hmem : (1 - ε) • p + ε • r ∈ S := hS hp hr (by linarith) hε0.le (by ring)
    have hle := hmin _ hmem
    have hexp : euclidDistSq t ((1 - ε) • p + ε • r) =
        euclidDistSq t p - 2 * ε * dot2 (t - p) (r - p) + ε ^ 2 * euclidDistSq r p := by
      simp only [euclidDistSq_def, dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hexp] at hle
    nlinarith
  · intro hdot r hr
    have hd := hdot r hr
    have hexp : euclidDistSq t r =
        euclidDistSq t p + euclidDistSq r p - 2 * dot2 (t - p) (r - p) := by
      simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hexp]
    nlinarith [euclidDistSq_nonneg r p]

/-- Uniqueness of Euclidean projection onto a convex set `S ⊆ ℝ²`. -/
theorem eq_of_isMin_euclidDistSq {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {t p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (h₁ : ∀ r ∈ S, euclidDistSq t p₁ ≤ euclidDistSq t r)
    (h₂ : ∀ r ∈ S, euclidDistSq t p₂ ≤ euclidDistSq t r) : p₁ = p₂ := by
  have hd1 := (isMin_euclidDistSq_iff_dot2_le hS hp₁).mp h₁ p₂ hp₂
  have hd2 := (isMin_euclidDistSq_iff_dot2_le hS hp₂).mp h₂ p₁ hp₁
  have hsum : euclidDistSq p₁ p₂ = dot2 (t - p₁) (p₂ - p₁) + dot2 (t - p₂) (p₁ - p₂) := by
    simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have hzero : euclidDistSq p₁ p₂ = 0 := le_antisymm (by linarith) (euclidDistSq_nonneg p₁ p₂)
  simp only [euclidDistSq_def] at hzero
  ext <;> nlinarith [sq_nonneg (p₁.1 - p₂.1), sq_nonneg (p₁.2 - p₂.2)]

/-- Nonexpansiveness of Euclidean projection onto any convex set `S ⊆ ℝ²`. -/
theorem euclidDist_le_of_isMin {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {t₁ t₂ p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (h₁ : ∀ r ∈ S, euclidDistSq t₁ p₁ ≤ euclidDistSq t₁ r)
    (h₂ : ∀ r ∈ S, euclidDistSq t₂ p₂ ≤ euclidDistSq t₂ r) :
    euclidDist p₁ p₂ ≤ euclidDist t₁ t₂ := by
  have hd1 := (isMin_euclidDistSq_iff_dot2_le hS hp₁).mp h₁ p₂ hp₂
  have hd2 := (isMin_euclidDistSq_iff_dot2_le hS hp₂).mp h₂ p₁ hp₁
  have hineq : euclidDistSq p₁ p₂ ≤ dot2 (t₁ - t₂) (p₁ - p₂) := by
    simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub] at hd1 hd2 ⊢
    linarith
  have hcs := dot2_le_euclid_mul (t₁ - t₂) (p₁ - p₂)
  have hsq : euclidDist p₁ p₂ ^ 2 ≤ euclidDist t₁ t₂ * euclidDist p₁ p₂ := by
    rw [sq_euclidDist]
    exact hineq.trans (by simpa only [euclidDist, euclidDistSq_def, Prod.fst_sub, Prod.snd_sub]
      using hcs)
  by_cases h0 : euclidDist p₁ p₂ = 0
  · rw [h0]; exact euclidDist_nonneg t₁ t₂
  · have hpos : 0 < euclidDist p₁ p₂ := lt_of_le_of_ne (euclidDist_nonneg p₁ p₂) (Ne.symm h0)
    nlinarith

private theorem exists_dist_min_lorenzPolygon (L : LorenzPolygon) (t : ℝ × ℝ) :
    ∃ p ∈ L.hull, ∀ r ∈ L.hull, euclidDistSq t p ≤ euclidDistSq t r := by
  have hcont : ContinuousOn (fun r => euclidDistSq t r) L.hull := by
    unfold euclidDistSq; fun_prop
  obtain ⟨p, hp, hmin⟩ := L.isCompact_hull.exists_isMinOn ⟨(0, 0), L.zero_mem_hull⟩ hcont
  exact ⟨p, hp, fun r hr => hmin hr⟩

/-- Euclidean projection `π_L(t)` onto a probability Lorenz polygon `L`. -/
noncomputable def euclidProj (L : LorenzPolygon) (t : ℝ × ℝ) : ℝ × ℝ :=
  Classical.choose (L.exists_dist_min_lorenzPolygon t)

/-- `L.euclidProj t` belongs to `L.hull`. -/
theorem euclidProj_mem (L : LorenzPolygon) (t : ℝ × ℝ) : L.euclidProj t ∈ L.hull :=
  (Classical.choose_spec (L.exists_dist_min_lorenzPolygon t)).1

/-- `L.euclidProj t` minimizes squared Euclidean distance to `t` over `L.hull`. -/
theorem euclidProj_isMin (L : LorenzPolygon) (t : ℝ × ℝ) :
    ∀ r ∈ L.hull, euclidDistSq t (L.euclidProj t) ≤ euclidDistSq t r :=
  (Classical.choose_spec (L.exists_dist_min_lorenzPolygon t)).2

/-- Any minimizer of `euclidDistSq t` in `L.hull` equals `L.euclidProj t`. -/
theorem euclidProj_eq_of_isMin (L : LorenzPolygon) {t p : ℝ × ℝ} (hp : p ∈ L.hull)
    (hmin : ∀ r ∈ L.hull, euclidDistSq t p ≤ euclidDistSq t r) :
    L.euclidProj t = p :=
  eq_of_isMin_euclidDistSq L.convex_hull (L.euclidProj_mem t) hp (L.euclidProj_isMin t) hmin

/-- Variational inequality characterization of `L.euclidProj t`. -/
theorem euclidProj_eq_of_dot2_le (L : LorenzPolygon) {t p : ℝ × ℝ} (hp : p ∈ L.hull)
    (hdot : ∀ r ∈ L.hull, dot2 (t - p) (r - p) ≤ 0) :
    L.euclidProj t = p :=
  L.euclidProj_eq_of_isMin hp ((isMin_euclidDistSq_iff_dot2_le L.convex_hull hp).mpr hdot)

/-- `L.euclidProj` fixes every point of `L.hull`. -/
theorem euclidProj_eq_self_of_mem (L : LorenzPolygon) {t : ℝ × ℝ} (ht : t ∈ L.hull) :
    L.euclidProj t = t :=
  L.euclidProj_eq_of_isMin ht fun r _ => by
    simp only [euclidDistSq_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity

/-- `L.euclidProj` is `1`-Lipschitz in planar Euclidean distance. -/
theorem euclidProj_nonexpansive (L : LorenzPolygon) (t₁ t₂ : ℝ × ℝ) :
    euclidDist (L.euclidProj t₁) (L.euclidProj t₂) ≤ euclidDist t₁ t₂ :=
  euclidDist_le_of_isMin L.convex_hull (L.euclidProj_mem t₁) (L.euclidProj_mem t₂)
    (L.euclidProj_isMin t₁) (L.euclidProj_isMin t₂)

/-! ### Support functions and Hahn–Banach characterization -/

/-- Support function `h_L(u) = ∑ᵢ max(0, ⟨u, vᵢ⟩)` of a probability Lorenz polygon. -/
@[expose] def supportFn (L : LorenzPolygon) (u : ℝ × ℝ) : ℝ :=
  ∑ i : Fin L.gens.length, max 0 (dot2 u L.gens[i])

/-- List-sum form of the support function `L.supportFn u`. -/
theorem supportFn_eq_list_sum (L : LorenzPolygon) (u : ℝ × ℝ) :
    L.supportFn u = (L.gens.map fun w => max 0 (dot2 u w)).sum := by
  conv_rhs => rw [← List.ofFn_getElem (xs := L.gens)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Every point `p ∈ L.hull` satisfies `dot2 u p ≤ L.supportFn u`. -/
theorem dot2_le_supportFn (L : LorenzPolygon) {p : ℝ × ℝ} (hp : p ∈ L.hull) (u : ℝ × ℝ) :
    dot2 u p ≤ L.supportFn u := by
  rcases hp with ⟨c, hc, rfl⟩
  rw [dot2_sum_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dot2_smul_right]
  by_cases h : 0 ≤ dot2 u L.gens[i]
  · rw [max_eq_right h]; exact mul_le_of_le_one_left h (hc i).2
  · rw [max_eq_left (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos (hc i).1 (le_of_not_ge h)

/-- The support function `L.supportFn u` is attained by a vertex of `L.hull`. -/
theorem exists_mem_hull_dot2_eq_supportFn (L : LorenzPolygon) (u : ℝ × ℝ) :
    ∃ p ∈ L.hull, dot2 u p = L.supportFn u := by
  let c : Fin L.gens.length → ℝ := fun i => if 0 ≤ dot2 u L.gens[i] then 1 else 0
  refine ⟨∑ i, c i • L.gens[i], L.sum_smul_mem_hull fun i => ?_, ?_⟩
  · dsimp only [c]; split_ifs <;> constructor <;> norm_num
  · rw [dot2_sum_right, supportFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot2_smul_right]
    dsimp only [c]
    split_ifs with h
    · rw [one_mul, max_eq_right h]
    · rw [zero_mul, max_eq_left (le_of_not_ge h)]

/-- Positive homogeneity of `L.supportFn`. -/
theorem supportFn_smul (L : LorenzPolygon) {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    L.supportFn (c • u) = c * L.supportFn u := by
  simp only [supportFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdot : dot2 (c • u) L.gens[i] = c * dot2 u L.gens[i] := by
    simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hdot, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Exact Hahn–Banach support-function characterization of membership in `L.hull + errBox δ`. -/
theorem mem_hull_add_errBox_iff_forall_dot2_le (L : LorenzPolygon) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ × ℝ) :
    p ∈ L.hull + errBox δ ↔ ∀ u : ℝ × ℝ, dot2 u p ≤ L.supportFn u + δ * l1Norm u := by
  constructor
  · rintro ⟨a, ha, e, he, rfl⟩ u
    rw [dot2_add_right]
    exact add_le_add (L.dot2_le_supportFn ha u) (dot2_le_of_mem_errBox he u)
  · intro hsup
    by_contra hp
    obtain ⟨f, c, hf_lt, hfp⟩ := geometric_hahn_banach_closed_point
      (L.convex_hull.add (convex_errBox δ)) (L.isCompact_hull.add (isCompact_errBox δ)).isClosed hp
    let u : ℝ × ℝ := (f (1, 0), f (0, 1))
    obtain ⟨a, ha, ha_eq⟩ := L.exists_mem_hull_dot2_eq_supportFn u
    let e : ℝ × ℝ := (if 0 ≤ u.1 then δ else -δ, if 0 ≤ u.2 then δ else -δ)
    have he : e ∈ errBox δ := by
      simp only [e, mem_errBox]
      constructor <;> split_ifs <;> simp only [abs_neg, abs_of_nonneg hδ, le_rfl]
    have hcoord : ∀ x : ℝ, x * (if 0 ≤ x then δ else -δ) = δ * |x| := fun x => by
      split_ifs with hx
      · rw [abs_of_nonneg hx]; ring
      · rw [abs_of_neg (lt_of_not_ge hx)]; ring
    have he_eq : dot2 u e = δ * l1Norm u := by
      simp only [e, dot2_def, l1Norm_def, hcoord]; ring
    have hlt : f (a + e) < f p := (hf_lt (a + e) ⟨a, ha, e, he, rfl⟩).trans hfp
    rw [strongDual_eq_dot2 f (a + e), strongDual_eq_dot2 f p, dot2_add_right, ha_eq, he_eq] at hlt
    linarith [hsup u]

/-- Exact support-function characterization of membership in `L.hull`. -/
theorem mem_hull_iff_forall_dot2_le (L : LorenzPolygon) (p : ℝ × ℝ) :
    p ∈ L.hull ↔ ∀ u : ℝ × ℝ, dot2 u p ≤ L.supportFn u := by
  have h := L.mem_hull_add_errBox_iff_forall_dot2_le le_rfl p
  have herr0 : L.hull + errBox 0 = L.hull := by
    ext q
    constructor
    · rintro ⟨a, ha, e, he, rfl⟩
      have he0 : e = (0, 0) := Prod.ext (abs_nonpos_iff.mp he.1) (abs_nonpos_iff.mp he.2)
      simpa only [he0, Prod.mk_zero_zero, add_zero] using ha
    · exact fun hq => ⟨q, hq, (0, 0), zero_mem_errBox le_rfl, add_zero q⟩
  simpa only [herr0, zero_mul, add_zero] using h

private theorem supportFn_one_zero (L : LorenzPolygon) : L.supportFn (1, 0) = 1 := by
  simp only [supportFn, dot2_def, one_mul, zero_mul, add_zero]
  exact (Finset.sum_congr rfl fun i _ => max_eq_right (L.gen_fst_nonneg i)).trans L.sum_gens_fst

/-- Membership of any point `r : ℝ × ℝ` in `L.hull + errBox δ` (`0 ≤ δ`) follows from checking the
support-function bound on unit mixed-sign directions `(-a, b)` and `(a, -b)` with `a + b = 1`: the
axis specializations `(a, b) = (1, 0)` and `(0, 1)` yield `-δ ≤ r.1, r.2 ≤ 1 + δ`, which together
with `(0, 0), (1, 1) ∈ L.hull` dominate the positive and negative quadrants. -/
theorem mem_hull_add_errBox_of_unit_quadrants (L : LorenzPolygon) {r : ℝ × ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hunit : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      dot2 (-a, b) r ≤ L.supportFn (-a, b) + δ ∧
      dot2 (a, -b) r ≤ L.supportFn (a, -b) + δ) :
    r ∈ L.hull + errBox δ := by
  rw [L.mem_hull_add_errBox_iff_forall_dot2_le hδ]
  have h10 := hunit 1 0 zero_le_one le_rfl (add_zero 1)
  have h01 := hunit 0 1 le_rfl zero_le_one (zero_add 1)
  intro u
  by_cases hu0 : l1Norm u = 0
  · rcases (add_eq_zero_iff_of_nonneg_left (abs_nonneg u.1) (abs_nonneg u.2)).mp hu0 with ⟨h1, h2⟩
    simp only [dot2_def, abs_eq_zero.mp h1, abs_eq_zero.mp h2, zero_mul, add_zero, hu0, mul_zero]
    exact Finset.sum_nonneg fun _ _ => le_max_left _ _
  · have hl1 : 0 < l1Norm u :=
      lt_of_le_of_ne (add_nonneg (abs_nonneg u.1) (abs_nonneg u.2)) (Ne.symm hu0)
    have hscale : ∀ (v : ℝ × ℝ), u = l1Norm u • v → dot2 v r ≤ L.supportFn v + δ →
        dot2 u r ≤ L.supportFn u + δ * l1Norm u := fun v huv hbd => by
      rw [show dot2 u r = l1Norm u * dot2 v r by rw [← dot2_smul_left, ← huv],
        show L.supportFn u = l1Norm u * L.supportFn v by rw [← L.supportFn_smul hl1.le, ← huv]]
      nlinarith
    set a := |u.1| / l1Norm u
    set b := |u.2| / l1Norm u
    have hab : a + b = 1 := by simp only [a, b, ← add_div, ← l1Norm_def, div_self hl1.ne']
    rcases le_total 0 u.1 with hu1 | hu1 <;> rcases le_total 0 u.2 with hu2 | hu2
    · have h1 := L.dot2_le_supportFn L.one_mem_hull u
      have hsup01 : L.supportFn (0, 1) = 1 := (Finset.sum_congr rfl fun i _ => by
        simpa only [dot2_def, zero_mul, one_mul, zero_add] using
          max_eq_right (L.gen_snd_nonneg i)).trans L.sum_gens_snd
      have hr1 : r.1 ≤ 1 + δ := by
        simpa only [dot2_def, neg_zero, one_mul, zero_mul, add_zero, L.supportFn_one_zero]
          using h10.2
      have hr2 : r.2 ≤ 1 + δ := by
        simpa only [dot2_def, neg_zero, zero_mul, one_mul, zero_add, hsup01] using h01.1
      simp only [dot2_def, mul_one, l1Norm_def, abs_of_nonneg hu1, abs_of_nonneg hu2] at h1 ⊢
      nlinarith
    · exact hscale (a, -b) (Prod.ext
        (by simp only [Prod.smul_fst, smul_eq_mul, a, abs_of_nonneg hu1, mul_div_cancel₀ _ hl1.ne'])
        (by simp only [Prod.smul_snd, smul_eq_mul, b, abs_of_nonpos hu2, mul_neg,
          mul_div_cancel₀ _ hl1.ne', neg_neg]))
        (hunit a b (div_nonneg (abs_nonneg _) hl1.le) (div_nonneg (abs_nonneg _) hl1.le) hab).2
    · exact hscale (-a, b) (Prod.ext
        (by simp only [Prod.smul_fst, smul_eq_mul, a, abs_of_nonpos hu1, mul_neg,
          mul_div_cancel₀ _ hl1.ne', neg_neg])
        (by simp only [Prod.smul_snd, smul_eq_mul, b, abs_of_nonneg hu2,
          mul_div_cancel₀ _ hl1.ne']))
        (hunit a b (div_nonneg (abs_nonneg _) hl1.le) (div_nonneg (abs_nonneg _) hl1.le) hab).1
    · have h0 := L.dot2_le_supportFn L.zero_mem_hull u
      have hsup_n10 : L.supportFn (-1, 0) = 0 := Finset.sum_eq_zero fun i _ => by
        simpa only [dot2_def, neg_mul, one_mul, zero_mul, add_zero] using
          max_eq_left (neg_nonpos.mpr (L.gen_fst_nonneg i))
      have hsup_0n1 : L.supportFn (0, -1) = 0 := Finset.sum_eq_zero fun i _ => by
        simpa only [dot2_def, zero_mul, neg_mul, one_mul, zero_add] using
          max_eq_left (neg_nonpos.mpr (L.gen_snd_nonneg i))
      have hr1 : -r.1 ≤ δ := by
        simpa only [dot2_def, neg_mul, one_mul, zero_mul, add_zero, hsup_n10, zero_add]
          using h10.1
      have hr2 : -r.2 ≤ δ := by
        simpa only [dot2_def, zero_mul, neg_mul, one_mul, zero_add, hsup_0n1] using h01.2
      simp only [dot2_def, mul_zero, add_zero, l1Norm_def, abs_of_nonpos hu1,
        abs_of_nonpos hu2] at h0 ⊢
      nlinarith

private theorem nonneg_of_hull_subset_add_errBox {K L : LorenzPolygon} {δ : ℝ}
    (hsub : K.hull ⊆ L.hull + errBox δ) : 0 ≤ δ := by
  rcases hsub K.zero_mem_hull with ⟨_, _, e, he, _⟩
  exact (abs_nonneg e.1).trans he.1

/-- Support-function characterization of `K.hull ⊆ L.hull + errBox δ`. -/
theorem hull_subset_add_errBox_iff (K L : LorenzPolygon) {δ : ℝ} :
    K.hull ⊆ L.hull + errBox δ ↔ ∀ u : ℝ × ℝ, K.supportFn u ≤ L.supportFn u + δ * l1Norm u := by
  constructor
  · intro hsub u
    have hδ := nonneg_of_hull_subset_add_errBox hsub
    obtain ⟨p, hpK, hpEq⟩ := K.exists_mem_hull_dot2_eq_supportFn u
    rw [← hpEq]
    exact (L.mem_hull_add_errBox_iff_forall_dot2_le hδ p).mp (hsub hpK) u
  · intro hle p hpK
    have hδ : 0 ≤ δ := by
      have h10 := hle (1, 0)
      rw [K.supportFn_one_zero, L.supportFn_one_zero] at h10
      simp only [l1Norm_def, abs_one, abs_zero, add_zero, mul_one] at h10
      linarith
    rw [L.mem_hull_add_errBox_iff_forall_dot2_le hδ p]
    exact fun u => (K.dot2_le_supportFn hpK u).trans (hle u)

/-- Support-function characterization of `K.hull ⊆ L.hull`. -/
theorem hull_subset_iff_supportFn_le (K L : LorenzPolygon) :
    K.hull ⊆ L.hull ↔ ∀ u : ℝ × ℝ, K.supportFn u ≤ L.supportFn u := by
  constructor
  · intro hsub u
    obtain ⟨p, hpK, hpEq⟩ := K.exists_mem_hull_dot2_eq_supportFn u
    rw [← hpEq]
    exact L.dot2_le_supportFn (hsub hpK) u
  · intro hle p hpK
    rw [L.mem_hull_iff_forall_dot2_le p]
    exact fun u => (K.dot2_le_supportFn hpK u).trans (hle u)

/-- Two probability Lorenz polygons have equal hulls iff their support functions coincide. -/
theorem hull_eq_iff_supportFn_eq (K L : LorenzPolygon) :
    K.hull = L.hull ↔ ∀ u : ℝ × ℝ, K.supportFn u = L.supportFn u := by
  rw [Set.Subset.antisymm_iff, hull_subset_iff_supportFn_le, hull_subset_iff_supportFn_le]
  exact ⟨fun ⟨h1, h2⟩ u => le_antisymm (h1 u) (h2 u),
    fun h => ⟨fun u => (h u).le, fun u => (h u).ge⟩⟩

end LorenzPolygon

/-! ### Distribution Lorenz hull -/

/-- The probability Lorenz polygon `LH(P, Q)` of two finite probability distributions
([SteinbergerZhang2026], Section 2, p. 2). -/
noncomputable def distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α) :
    LorenzPolygon where
  gens := (Finset.univ : Finset α).toList.map fun x => (P.pmf x, Q.pmf x)
  nonneg := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
    exact ⟨P.nonneg x, Q.nonneg x⟩
  sum_eq := by
    have hfst : ((Finset.univ : Finset α).toList.map fun x => (P.pmf x, Q.pmf x)).sum.1 = 1 := by
      have h := List.sum_map_hom ((Finset.univ : Finset α).toList)
        (fun x => (P.pmf x, Q.pmf x)) (AddMonoidHom.fst ℝ ℝ)
      simpa only [Function.comp_def, AddMonoidHom.fst_apply, Finset.sum_map_toList,
        P.sum_eq_one] using h.symm
    have hsnd : ((Finset.univ : Finset α).toList.map fun x => (P.pmf x, Q.pmf x)).sum.2 = 1 := by
      have h := List.sum_map_hom ((Finset.univ : Finset α).toList)
        (fun x => (P.pmf x, Q.pmf x)) (AddMonoidHom.snd ℝ ℝ)
      simpa only [Function.comp_def, AddMonoidHom.snd_apply, Finset.sum_map_toList,
        Q.sum_eq_one] using h.symm
    exact Prod.ext hfst hsnd

/-- Support function of `distLorenzPolygon P Q`. -/
theorem supportFn_distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (u : ℝ × ℝ) :
    (distLorenzPolygon P Q).supportFn u =
      ∑ x : α, max 0 (u.1 * P.pmf x + u.2 * Q.pmf x) := by
  rw [LorenzPolygon.supportFn_eq_list_sum, distLorenzPolygon, List.map_map]
  simpa only [Function.comp_def, dot2_def] using
    Finset.sum_map_toList (Finset.univ : Finset α)
      (fun x => max 0 (u.1 * P.pmf x + u.2 * Q.pmf x))

/-- Characterization of `LH(P, Q) = {(E_P f, E_Q f) : 0 ≤ f ≤ 1}` ([SteinbergerZhang2026],
Section 2, p. 2). -/
theorem mem_hull_distLorenzPolygon_iff {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (p : ℝ × ℝ) :
    p ∈ (distLorenzPolygon P Q).hull ↔
      ∃ f : α → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ p = (P.expect f, Q.expect f) := by
  classical
  let l : List α := (Finset.univ : Finset α).toList
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hlen : (distLorenzPolygon P Q).gens.length = l.length := List.length_map _
  have hbij : Function.Bijective (fun i : Fin (distLorenzPolygon P Q).gens.length =>
      l[i.val]'(hlen ▸ i.isLt)) := by
    refine ⟨fun i j hij => Fin.ext ((hnodup.getElem_inj_iff).mp hij), fun x => ?_⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr (Finset.mem_univ x))
    exact ⟨⟨k, hlen.symm ▸ hk⟩, hkx⟩
  let e : Fin (distLorenzPolygon P Q).gens.length ≃ α := Equiv.ofBijective _ hbij
  have hgen : ∀ i : Fin (distLorenzPolygon P Q).gens.length,
      (distLorenzPolygon P Q).gens[i] = (P.pmf (e i), Q.pmf (e i)) := fun i => List.getElem_map _
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun x => c (e.symm x), fun x => hc (e.symm x), ?_⟩
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hgen, FinDist.expect]
      exact Fintype.sum_equiv e (fun i => c i * P.pmf (e i)) (fun x => P.pmf x * c (e.symm x))
        fun i => by rw [Equiv.symm_apply_apply, mul_comm]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hgen, FinDist.expect]
      exact Fintype.sum_equiv e (fun i => c i * Q.pmf (e i)) (fun x => Q.pmf x * c (e.symm x))
        fun i => by rw [Equiv.symm_apply_apply, mul_comm]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i => f (e i), fun i => hf (e i), ?_⟩
    ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hgen, FinDist.expect]
      exact (Fintype.sum_equiv e (fun i => f (e i) * P.pmf (e i)) (fun x => P.pmf x * f x)
        fun i => mul_comm _ _).symm
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hgen, FinDist.expect]
      exact (Fintype.sum_equiv e (fun i => f (e i) * Q.pmf (e i)) (fun x => Q.pmf x * f x)
        fun i => mul_comm _ _).symm

/-- Every `[0, 1]`-valued test has acceptance pair in `distLorenzPolygon P Q`. -/
theorem expect_pair_mem_distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (P.expect f, Q.expect f) ∈ (distLorenzPolygon P Q).hull :=
  (mem_hull_distLorenzPolygon_iff P Q _).mpr ⟨f, hf, rfl⟩

/-- Every Boolean test has acceptance pair in `distLorenzPolygon P Q`. -/
theorem probBool_pair_mem_distLorenzPolygon {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (f : α → Bool) :
    (P.probBool f, Q.probBool f) ∈ (distLorenzPolygon P Q).hull := by
  rw [P.probBool_eq_expect_ite, Q.probBool_eq_expect_ite]
  exact expect_pair_mem_distLorenzPolygon P Q fun x => by
    cases f x <;> exact ⟨by norm_num, by norm_num⟩

/-! ### Coordinate-wise Lorenz product and Lemma 2 / Lemma 7 -/

private def hadamardHom (u : ℝ × ℝ) : (ℝ × ℝ) →+ (ℝ × ℝ) where
  toFun := hadamard u
  map_zero' := by ext <;> simp only [hadamard_fst, hadamard_snd, Prod.fst_zero, Prod.snd_zero,
    mul_zero]
  map_add' x y := by ext <;> simp only [hadamard_fst, hadamard_snd, Prod.fst_add, Prod.snd_add,
    mul_add]

/-- Coordinate-wise Lorenz product `K ⊙ L` of two probability Lorenz polygons
([SteinbergerZhang2026], Sections 2–3, Eq. (2), pp. 2–3). -/
def lorenzProd (K L : LorenzPolygon) : LorenzPolygon where
  gens := K.gens.flatMap fun u => L.gens.map fun v => hadamard u v
  nonneg := by
    intro w hw
    rcases List.mem_flatMap.mp hw with ⟨u, hu, hv⟩
    rcases List.mem_map.mp hv with ⟨v, hv', rfl⟩
    exact ⟨mul_nonneg (K.nonneg u hu).1 (L.nonneg v hv').1,
      mul_nonneg (K.nonneg u hu).2 (L.nonneg v hv').2⟩
  sum_eq := by
    rw [List.flatMap_def, List.sum_flatten, List.map_map]
    have hterm : (fun u : ℝ × ℝ => (L.gens.map fun v => hadamard u v).sum) = id := by
      ext u
      · have h := List.sum_map_hom L.gens id (hadamardHom u)
        simpa only [List.map_id, L.sum_eq, hadamardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Function.comp_def, id_eq, hadamard_fst, mul_one] using congrArg Prod.fst h
      · have h := List.sum_map_hom L.gens id (hadamardHom u)
        simpa only [List.map_id, L.sum_eq, hadamardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Function.comp_def, id_eq, hadamard_snd, mul_one] using congrArg Prod.snd h
    change (K.gens.map fun u => (L.gens.map fun v => hadamard u v).sum).sum = (1, 1)
    rw [hterm, List.map_id, K.sum_eq]

private theorem sum_flatMap_map {α β M : Type*} [AddCommMonoid M]
    (l₁ : List α) (l₂ : List β) (g : α → β → M) :
    (l₁.flatMap fun a => l₂.map fun b => g a b).sum =
      ∑ j : Fin l₂.length, ∑ i : Fin l₁.length, g l₁[i] l₂[j] := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  change (l₁.map fun a => (l₂.map fun b => g a b).sum).sum = _
  conv_lhs => rw [← List.ofFn_getElem (xs := l₁)]
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_def]
  conv_lhs => rw [← List.ofFn_getElem (xs := l₂)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Support function of the Lorenz product `K ⊙ L`. -/
theorem supportFn_lorenzProd (K L : LorenzPolygon) (u : ℝ × ℝ) :
    (lorenzProd K L).supportFn u =
      ∑ j : Fin L.gens.length, K.supportFn (hadamard u L.gens[j]) := by
  rw [LorenzPolygon.supportFn_eq_list_sum, lorenzProd, List.map_flatMap]
  have hcongr : (K.gens.flatMap fun a => (L.gens.map fun b => hadamard a b).map
      fun w => max 0 (dot2 u w)) =
      K.gens.flatMap fun a => L.gens.map fun b => max 0 (dot2 (hadamard u b) a) := by
    refine List.flatMap_congr fun a _ => ?_
    rw [List.map_map]
    exact List.map_congr_left fun b _ => by simp only [Function.comp_def, dot2_hadamard]
  rw [hcongr, sum_flatMap_map]
  rfl

/-- Eq. (2) Minkowski-sum characterization of the Lorenz product:
`K ⊙ L = ∑ⱼ diag(vⱼ) K` ([SteinbergerZhang2026], Section 3, Eq. (2), p. 3). -/
theorem mem_hull_lorenzProd_iff (K L : LorenzPolygon) (p : ℝ × ℝ) :
    p ∈ (lorenzProd K L).hull ↔
      ∃ k : Fin L.gens.length → ℝ × ℝ,
        (∀ j, k j ∈ K.hull) ∧ p = ∑ j, hadamard L.gens[j] (k j) := by
  let S : Set (ℝ × ℝ) :=
    { q | ∃ k : Fin L.gens.length → ℝ × ℝ,
        (∀ j, k j ∈ K.hull) ∧ q = ∑ j, hadamard L.gens[j] (k j) }
  change p ∈ (lorenzProd K L).hull ↔ p ∈ S
  constructor
  · intro hp
    by_contra hpS
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ a b ha hb hab
      refine ⟨fun j => a • k₁ j + b • k₂ j, fun j => K.convex_hull (hk₁ j) (hk₂ j) ha hb hab, ?_⟩
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          hadamard_fst, hadamard_snd, smul_eq_mul] <;> ring
    have hS_comp : IsCompact S := by
      let f : (Fin L.gens.length → ℝ × ℝ) → ℝ × ℝ := fun k => ∑ j, hadamard L.gens[j] (k j)
      have himg : f '' (Set.pi Set.univ fun _ => K.hull) = S := by
        ext q
        simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, S, Set.mem_ofPred_eq, f]
        exact ⟨fun ⟨k, hk, hq⟩ => ⟨k, hk, hq.symm⟩, fun ⟨k, hk, hq⟩ => ⟨k, hk, hq.symm⟩⟩
      rw [← himg]
      exact (isCompact_univ_pi fun _ => K.isCompact_hull).image
        (by unfold f hadamard; fun_prop)
    obtain ⟨φ, c, hφ_lt, hφp⟩ :=
      geometric_hahn_banach_closed_point hS_conv hS_comp.isClosed hpS
    let u : ℝ × ℝ := (φ (1, 0), φ (0, 1))
    choose k hk hk_eq using fun j : Fin L.gens.length =>
      K.exists_mem_hull_dot2_eq_supportFn (hadamard u L.gens[j])
    have hq_mem : ∑ j, hadamard L.gens[j] (k j) ∈ S := ⟨k, hk, rfl⟩
    have hq_dot : dot2 u (∑ j, hadamard L.gens[j] (k j)) = (lorenzProd K L).supportFn u := by
      rw [dot2_sum_right, supportFn_lorenzProd]
      exact Finset.sum_congr rfl fun j _ => by rw [hadamard_comm, dot2_hadamard, hk_eq j]
    have hlt := (hφ_lt _ hq_mem).trans hφp
    rw [strongDual_eq_dot2 φ _, strongDual_eq_dot2 φ p, hq_dot] at hlt
    linarith [(lorenzProd K L).dot2_le_supportFn hp u]
  · rintro ⟨k, hk, rfl⟩
    rw [(lorenzProd K L).mem_hull_iff_forall_dot2_le]
    intro u
    rw [dot2_sum_right, supportFn_lorenzProd]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hadamard_comm, dot2_hadamard]
    exact K.dot2_le_supportFn (hk j) (hadamard u L.gens[j])

/-- Commutativity of the Lorenz product on hulls. -/
theorem hull_lorenzProd_comm (K L : LorenzPolygon) :
    (lorenzProd K L).hull = (lorenzProd L K).hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_lorenzProd, supportFn_lorenzProd]
  simp only [LorenzPolygon.supportFn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← dot2_hadamard, hadamard_comm, dot2_hadamard]

/-- Associativity of the Lorenz product on hulls. -/
theorem hull_lorenzProd_assoc (K L M : LorenzPolygon) :
    (lorenzProd (lorenzProd K L) M).hull = (lorenzProd K (lorenzProd L M)).hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_lorenzProd, supportFn_lorenzProd]
  have h1 : ∀ j : Fin M.gens.length,
      (lorenzProd K L).supportFn (hadamard u M.gens[j]) =
        ∑ i : Fin L.gens.length, K.supportFn (hadamard u (hadamard L.gens[i] M.gens[j])) := by
    intro j
    rw [supportFn_lorenzProd]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hadamard_assoc, hadamard_comm M.gens[j] L.gens[i]]
  simp_rw [h1]
  have hRHS : ((lorenzProd L M).gens.map fun w => K.supportFn (hadamard u w)).sum =
      ∑ j : Fin (lorenzProd L M).gens.length,
        K.supportFn (hadamard u (lorenzProd L M).gens[j]) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := (lorenzProd L M).gens)]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [← hRHS, lorenzProd, List.map_flatMap]
  have hcongr : (L.gens.flatMap fun a => (M.gens.map fun b => hadamard a b).map
      fun w => K.supportFn (hadamard u w)) =
      L.gens.flatMap fun a => M.gens.map fun b => K.supportFn (hadamard u (hadamard a b)) :=
    List.flatMap_congr fun a _ => by rw [List.map_map]; rfl
  rw [hcongr, sum_flatMap_map]

/-- Right unit for the Lorenz product on hulls. -/
theorem hull_lorenzProd_one_right (K : LorenzPolygon) :
    (lorenzProd K LorenzPolygon.one).hull = K.hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_lorenzProd]
  change (∑ j : Fin 1, K.supportFn (hadamard u ([(1, 1)] : List (ℝ × ℝ))[j])) = K.supportFn u
  rw [Fin.sum_univ_one]
  congr 1
  change hadamard u (1, 1) = u
  ext <;> simp only [hadamard_fst, hadamard_snd, mul_one]

/-- Left unit for the Lorenz product on hulls. -/
theorem hull_lorenzProd_one_left (K : LorenzPolygon) :
    (lorenzProd LorenzPolygon.one K).hull = K.hull := by
  rw [hull_lorenzProd_comm, hull_lorenzProd_one_right]

/-- Inclusion preservation (monotonicity) of the Lorenz product ([SteinbergerZhang2026],
Section 2, p. 2). -/
theorem hull_lorenzProd_mono {K₁ K₂ L₁ L₂ : LorenzPolygon}
    (hK : K₁.hull ⊆ K₂.hull) (hL : L₁.hull ⊆ L₂.hull) :
    (lorenzProd K₁ L₁).hull ⊆ (lorenzProd K₂ L₂).hull := by
  rw [LorenzPolygon.hull_subset_iff_supportFn_le] at hK hL ⊢
  intro u
  calc (lorenzProd K₁ L₁).supportFn u
      = ∑ j : Fin L₁.gens.length, K₁.supportFn (hadamard u L₁.gens[j]) :=
        supportFn_lorenzProd K₁ L₁ u
    _ ≤ ∑ j : Fin L₁.gens.length, K₂.supportFn (hadamard u L₁.gens[j]) :=
        Finset.sum_le_sum fun j _ => hK _
    _ = (lorenzProd K₂ L₁).supportFn u := (supportFn_lorenzProd K₂ L₁ u).symm
    _ = (lorenzProd L₁ K₂).supportFn u :=
        (LorenzPolygon.hull_eq_iff_supportFn_eq _ _).mp (hull_lorenzProd_comm K₂ L₁) u
    _ = ∑ i : Fin K₂.gens.length, L₁.supportFn (hadamard u K₂.gens[i]) :=
        supportFn_lorenzProd L₁ K₂ u
    _ ≤ ∑ i : Fin K₂.gens.length, L₂.supportFn (hadamard u K₂.gens[i]) :=
        Finset.sum_le_sum fun i _ => hL _
    _ = (lorenzProd L₂ K₂).supportFn u := (supportFn_lorenzProd L₂ K₂ u).symm
    _ = (lorenzProd K₂ L₂).supportFn u :=
        (LorenzPolygon.hull_eq_iff_supportFn_eq _ _).mp (hull_lorenzProd_comm L₂ K₂) u

/-- Compatibility of `lorenzProd` with independent product distributions:
`LH(P₁ ⊗ P₂, Q₁ ⊗ Q₂) = LH(P₁, Q₁) ⊙ LH(P₂, Q₂)` ([SteinbergerZhang2026], Section 2, p. 2). -/
theorem hull_distLorenzPolygon_prod {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : FinDist ℝ α) (P₂ Q₂ : FinDist ℝ β) :
    (distLorenzPolygon (P₁.prod P₂) (Q₁.prod Q₂)).hull =
      (lorenzProd (distLorenzPolygon P₁ Q₁) (distLorenzPolygon P₂ Q₂)).hull := by
  rw [LorenzPolygon.hull_eq_iff_supportFn_eq]
  intro u
  rw [supportFn_distLorenzPolygon, supportFn_lorenzProd, Fintype.sum_prod_type]
  have hRHS : (∑ j : Fin (distLorenzPolygon P₂ Q₂).gens.length,
      (distLorenzPolygon P₁ Q₁).supportFn (hadamard u (distLorenzPolygon P₂ Q₂).gens[j])) =
      ∑ b : β, (distLorenzPolygon P₁ Q₁).supportFn (hadamard u (P₂.pmf b, Q₂.pmf b)) := by
    have hl : ((distLorenzPolygon P₂ Q₂).gens.map
        fun w => (distLorenzPolygon P₁ Q₁).supportFn (hadamard u w)).sum =
        ∑ j : Fin (distLorenzPolygon P₂ Q₂).gens.length,
          (distLorenzPolygon P₁ Q₁).supportFn (hadamard u (distLorenzPolygon P₂ Q₂).gens[j]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := (distLorenzPolygon P₂ Q₂).gens)]
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [← hl]
    change (((Finset.univ : Finset β).toList.map fun b => (P₂.pmf b, Q₂.pmf b)).map
      fun w => (distLorenzPolygon P₁ Q₁).supportFn (hadamard u w)).sum = _
    rw [List.map_map]
    exact Finset.sum_map_toList (Finset.univ : Finset β) _
  rw [hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [supportFn_distLorenzPolygon]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [FinDist.prod_pmf, hadamard_fst, hadamard_snd]
  ring_nf

/-- Finite `n`-fold coordinate-wise Lorenz product of a list of probability Lorenz polygons. -/
def lorenzProdList : List LorenzPolygon → LorenzPolygon
  | [] => LorenzPolygon.one
  | K :: Ks => lorenzProd K (lorenzProdList Ks)

/-- Empty-list unfolding lemma for `lorenzProdList`. -/
@[simp, scoped grind =]
theorem lorenzProdList_nil : lorenzProdList [] = LorenzPolygon.one := by rfl

/-- Cons unfolding lemma for `lorenzProdList`. -/
@[simp, scoped grind =]
theorem lorenzProdList_cons (K : LorenzPolygon) (Ks : List LorenzPolygon) :
    lorenzProdList (K :: Ks) = lorenzProd K (lorenzProdList Ks) := by rfl

/-- Polygon factorization building block ([SteinbergerZhang2026], Section 3, Lemma 2, p. 3): if
each coefficient function `lam j : X → ℝ` has acceptance pair in `K.hull`, then the acceptance
pair of `x ↦ ∑ j, lam j x • L.gens[j]` belongs to `(lorenzProd K L).hull`. -/
theorem mem_lorenzProd_of_factorization {X : Type*} [Fintype X]
    (K L : LorenzPolygon) (P Q : FinDist ℝ X)
    (lam : Fin L.gens.length → X → ℝ)
    (hlam : ∀ j, (P.expect (lam j), Q.expect (lam j)) ∈ K.hull) :
    (P.expect (fun x => (∑ j, lam j x • L.gens[j]).1),
     Q.expect (fun x => (∑ j, lam j x • L.gens[j]).2)) ∈ (lorenzProd K L).hull := by
  rw [mem_hull_lorenzProd_iff]
  refine ⟨fun j => (P.expect (lam j), Q.expect (lam j)), hlam, ?_⟩
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hadamard_fst, P.expect_sum,
      P.expect_mul_const]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hadamard_snd, Q.expect_sum,
      Q.expect_mul_const]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Single-factor error-box stability on the left of a Lorenz product: if `K.hull ⊆ L.hull + E_δ`,
then `(K ⊙ A).hull ⊆ (L ⊙ A).hull + E_δ` ([SteinbergerZhang2026], Section 9, Lemma 7, p. 7). -/
theorem lorenzProd_subset_add_errBox_left {K L : LorenzPolygon} (A : LorenzPolygon) {δ : ℝ}
    (hsub : K.hull ⊆ L.hull + errBox δ) :
    (lorenzProd K A).hull ⊆ (lorenzProd L A).hull + errBox δ := by
  rw [LorenzPolygon.hull_subset_add_errBox_iff] at hsub ⊢
  intro u
  rw [supportFn_lorenzProd, supportFn_lorenzProd]
  calc ∑ j : Fin A.gens.length, K.supportFn (hadamard u A.gens[j])
      ≤ ∑ j : Fin A.gens.length,
          (L.supportFn (hadamard u A.gens[j]) + δ * l1Norm (hadamard u A.gens[j])) :=
        Finset.sum_le_sum fun j _ => hsub _
    _ = (∑ j : Fin A.gens.length, L.supportFn (hadamard u A.gens[j])) +
        δ * ∑ j : Fin A.gens.length, l1Norm (hadamard u A.gens[j]) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ j : Fin A.gens.length, L.supportFn (hadamard u A.gens[j])) + δ * l1Norm u := by
        congr 2
        have hterm : ∀ j : Fin A.gens.length,
            l1Norm (hadamard u A.gens[j]) =
              |u.1| * (A.gens[j]).1 + |u.2| * (A.gens[j]).2 := fun j =>
          by simp only [l1Norm_def, hadamard_fst, hadamard_snd, abs_mul,
            abs_of_nonneg (A.gen_fst_nonneg j), abs_of_nonneg (A.gen_snd_nonneg j)]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, A.sum_gens_fst, A.sum_gens_snd,
          mul_one, l1Norm_def]

/-- Single-factor error-box stability on the right of a Lorenz product. -/
theorem lorenzProd_subset_add_errBox_right (A : LorenzPolygon) {K L : LorenzPolygon} {δ : ℝ}
    (hsub : K.hull ⊆ L.hull + errBox δ) :
    (lorenzProd A K).hull ⊆ (lorenzProd A L).hull + errBox δ := by
  rw [hull_lorenzProd_comm A K, hull_lorenzProd_comm A L]
  exact lorenzProd_subset_add_errBox_left A hsub

/-- Binary Lorenz product stability under error boxes ([SteinbergerZhang2026], Section 9, Lemma 7,
p. 7): if `K₁ ⊆ L₁ + E_{δ₁}` and `K₂ ⊆ L₂ + E_{δ₂}`, then `K₁ ⊙ K₂ ⊆ L₁ ⊙ L₂ + E_{δ₁ + δ₂}`. -/
theorem lorenzProd_subset_add_errBox {K₁ K₂ L₁ L₂ : LorenzPolygon} {δ₁ δ₂ : ℝ}
    (h₁ : K₁.hull ⊆ L₁.hull + errBox δ₁) (h₂ : K₂.hull ⊆ L₂.hull + errBox δ₂) :
    (lorenzProd K₁ K₂).hull ⊆ (lorenzProd L₁ L₂).hull + errBox (δ₁ + δ₂) := by
  have hδ₁ := LorenzPolygon.nonneg_of_hull_subset_add_errBox h₁
  have hδ₂ := LorenzPolygon.nonneg_of_hull_subset_add_errBox h₂
  have hstep1 := lorenzProd_subset_add_errBox_left K₂ h₁
  have hstep2 := lorenzProd_subset_add_errBox_right L₁ h₂
  intro p hp
  rcases hstep1 hp with ⟨q, hq, e₁, he₁, rfl⟩
  rcases hstep2 hq with ⟨r, hr, e₂, he₂, rfl⟩
  have hmem : e₂ + e₁ ∈ errBox (δ₁ + δ₂) := by
    rw [← errBox_add_errBox hδ₁ hδ₂]
    exact ⟨e₁, he₁, e₂, he₂, add_comm e₁ e₂⟩
  exact ⟨r, hr, e₂ + e₁, hmem, (add_assoc r e₂ e₁).symm⟩

/-- `n`-fold Lorenz product stability under error boxes ([SteinbergerZhang2026], Section 9, Lemma 7,
p. 7): errors add across arbitrary finite Lorenz products. -/
theorem lorenzProdList_subset_add_errBox :
    ∀ (Ks Ls : List LorenzPolygon) (δs : List ℝ)
      (hlen1 : Ks.length = Ls.length) (hlen2 : Ks.length = δs.length),
      (∀ i : Fin Ks.length,
        (Ks[i]).hull ⊆ (Ls[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen1)).hull +
          errBox (δs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen2))) →
      (lorenzProdList Ks).hull ⊆ (lorenzProdList Ls).hull + errBox δs.sum
  | [], [], [], _, _, _ => by
      intro p hp
      exact ⟨p, hp, (0, 0), zero_mem_errBox le_rfl, add_zero p⟩
  | K :: Ks, L :: Ls, δ :: δs, hlen1, hlen2, hsub => by
      have hlen1' : Ks.length = Ls.length := Nat.succ.inj hlen1
      have hlen2' : Ks.length = δs.length := Nat.succ.inj hlen2
      have hsub0 : K.hull ⊆ L.hull + errBox δ := hsub ⟨0, Nat.zero_lt_succ _⟩
      have ih := lorenzProdList_subset_add_errBox Ks Ls δs hlen1' hlen2' fun i => hsub i.succ
      simpa only [lorenzProdList, List.sum_cons] using lorenzProd_subset_add_errBox hsub0 ih

section Examples

open scoped Cslib.Analysis.Convex.LorenzHull

private def biasedCoin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist ℝ Bool :=
  { pmf := fun b => if b then p else 1 - p
    nonneg := fun b => by cases b <;> simp <;> linarith
    sum_eq_one := by rw [Fintype.sum_bool]; simp }

private def symTwoPoly (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : LorenzPolygon :=
  { gens := [(a, 1 - a), (1 - a, a)]
    nonneg := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> constructor <;> linarith
    sum_eq := by ext <;> simp }

private example :
    let coinP := biasedCoin (1 / 4) (by norm_num) (by norm_num)
    let coinQ := biasedCoin (3 / 4) (by norm_num) (by norm_num)
    (distLorenzPolygon (coinP.prod coinP) (coinQ.prod coinQ)).hull =
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull ∧
    ((1 / 16 : ℝ), (9 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull ∧
    ((15 / 16 : ℝ), (7 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull := by
  intro coinP coinQ
  have hprod := hull_distLorenzPolygon_prod coinP coinQ coinP coinQ
  have hmem : ((1 / 16 : ℝ), (9 / 16 : ℝ)) ∈
      (distLorenzPolygon (coinP.prod coinP) (coinQ.prod coinQ)).hull := by
    have hpair := probBool_pair_mem_distLorenzPolygon (coinP.prod coinP) (coinQ.prod coinQ)
      (fun ab : Bool × Bool => ab.1 && ab.2)
    have hP : (coinP.prod coinP).probBool (fun ab : Bool × Bool => ab.1 && ab.2) = 1 / 16 := by
      simp [FinDist.probBool, FinDist.prod_pmf, Fintype.sum_prod_type, coinP, biasedCoin]
      norm_num
    have hQ : (coinQ.prod coinQ).probBool (fun ab : Bool × Bool => ab.1 && ab.2) = 9 / 16 := by
      simp [FinDist.probBool, FinDist.prod_pmf, Fintype.sum_prod_type, coinQ, biasedCoin]
      norm_num
    rwa [hP, hQ] at hpair
  have hmem' : ((1 / 16 : ℝ), (9 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull :=
    hprod ▸ hmem
  have hsymm : ((15 / 16 : ℝ), (7 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull := by
    have h2 := ((lorenzProd (distLorenzPolygon coinP coinQ)
      (distLorenzPolygon coinP coinQ)).mem_hull_symm_iff _).mp hmem'
    rwa [show (1 - (1 / 16 : ℝ), 1 - (9 / 16 : ℝ)) = ((15 / 16 : ℝ), (7 / 16 : ℝ)) by
      ext <;> norm_num] at h2
  exact ⟨hprod, hmem', hsymm⟩

private example :
    let coinP := biasedCoin (1 / 4) (by norm_num) (by norm_num)
    let coinQ := biasedCoin (3 / 4) (by norm_num) (by norm_num)
    let coinPoly := symTwoPoly (3 / 4) (by norm_num) (by norm_num)
    ((7 / 16 : ℝ), (15 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) coinPoly).hull := by
  intro coinP coinQ coinPoly
  let lam : Fin coinPoly.gens.length → Bool → ℝ := fun j b =>
    if j.val = 0 then (if b then 1 else 0) else 1
  have hmem : ∀ j : Fin coinPoly.gens.length,
      (coinP.expect (fun x => lam j x), coinQ.expect (fun x => lam j x)) ∈
        (distLorenzPolygon coinP coinQ).hull := fun j =>
    expect_pair_mem_distLorenzPolygon coinP coinQ fun b => by
      dsimp only [lam]; split_ifs <;> constructor <;> norm_num
  have hfac := mem_lorenzProd_of_factorization (distLorenzPolygon coinP coinQ) coinPoly
    coinP coinQ lam hmem
  have hfst : coinP.expect (fun x => (∑ j : Fin coinPoly.gens.length,
      lam j x • coinPoly.gens[j]).1) = 7 / 16 := by
    rw [FinDist.expect, Fintype.sum_bool]
    change coinP.pmf true * (∑ j : Fin 2, lam j true • coinPoly.gens[j]).1 +
      coinP.pmf false * (∑ j : Fin 2, lam j false • coinPoly.gens[j]).1 = 7 / 16
    simp only [Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul, coinP, biasedCoin,
      coinPoly, symTwoPoly, lam]
    norm_num
  have hsnd : coinQ.expect (fun x => (∑ j : Fin coinPoly.gens.length,
      lam j x • coinPoly.gens[j]).2) = 15 / 16 := by
    rw [FinDist.expect, Fintype.sum_bool]
    change coinQ.pmf true * (∑ j : Fin 2, lam j true • coinPoly.gens[j]).2 +
      coinQ.pmf false * (∑ j : Fin 2, lam j false • coinPoly.gens[j]).2 = 15 / 16
    simp only [Fin.sum_univ_two, Prod.snd_add, Prod.smul_snd, smul_eq_mul, coinQ, biasedCoin,
      coinPoly, symTwoPoly, lam]
    norm_num
  rwa [hfst, hsnd] at hfac

private example :
    let K₁ := symTwoPoly (4 / 5) (by norm_num) (by norm_num)
    let L₁ := symTwoPoly (3 / 5) (by norm_num) (by norm_num)
    let boxPoly := symTwoPoly 1 (by norm_num) (by norm_num)
    let coinPoly := symTwoPoly (3 / 4) (by norm_num) (by norm_num)
    (lorenzProd K₁ boxPoly).hull ⊆ (lorenzProd L₁ coinPoly).hull + errBox (9 / 20) ∧
      (lorenzProdList [K₁, boxPoly]).hull ⊆
        (lorenzProdList [L₁, coinPoly]).hull + errBox (9 / 20) := by
  intro K₁ L₁ boxPoly coinPoly
  have hsym : ∀ {a b δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
      |a - b| ≤ δ → (symTwoPoly a ha0 ha1).hull ⊆ (symTwoPoly b hb0 hb1).hull + errBox δ := by
    rintro a b δ ha0 ha1 hb0 hb1 hδ p ⟨c, hc, rfl⟩
    let L := symTwoPoly b hb0 hb1
    let c2 : Fin 2 → ℝ := c
    refine ⟨∑ i : Fin L.gens.length, c i • L.gens[i], L.sum_smul_mem_hull hc,
      ((c2 0 - c2 1) * (a - b), (c2 1 - c2 0) * (a - b)), ?_, ?_⟩
    · simp only [mem_errBox, abs_mul]
      have h0 := hc (0 : Fin 2)
      have h1 := hc (1 : Fin 2)
      have hc01 : |c2 0 - c2 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc10 : |c2 1 - c2 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨by nlinarith [abs_nonneg (a - b)], by nlinarith [abs_nonneg (a - b)]⟩
    · change (∑ i : Fin 2, c2 i • L.gens[i]) + _ =
        ∑ i : Fin 2, c2 i • (symTwoPoly a ha0 ha1).gens[i]
      ext <;> simp only [Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ, L, symTwoPoly] <;> ring
  have hsub1 : K₁.hull ⊆ L₁.hull + errBox (1 / 5) := hsym _ _ _ _ (by norm_num)
  have hsub2 : boxPoly.hull ⊆ coinPoly.hull + errBox (1 / 4) := hsym _ _ _ _ (by norm_num)
  have hbin := lorenzProd_subset_add_errBox hsub1 hsub2
  have hlist := lorenzProdList_subset_add_errBox [K₁, boxPoly] [L₁, coinPoly] [1 / 5, 1 / 4] rfl rfl
    (fun | ⟨0, _⟩ => hsub1 | ⟨1, _⟩ => hsub2)
  rw [show (1 / 5 : ℝ) + 1 / 4 = 9 / 20 by norm_num] at hbin
  rw [show ([1 / 5, 1 / 4] : List ℝ).sum = 9 / 20 by simp; norm_num] at hlist
  exact ⟨hbin, hlist⟩

private example (a b c p q : ℝ × ℝ) (L : LorenzPolygon) (δ : ℝ) (hp : p ∈ errBox δ)
    (hp0 : q ∈ errBox 0) :
    dot2 a (hadamard b c) = a.1 * b.1 * c.1 + a.2 * b.2 * c.2 ∧
    det2 a b + det2 b a = 0 ∧
    euclidDistSq p q = euclidDistSq q p ∧
    euclidDist p p = 0 ∧
    l1Norm p ≤ 2 * δ ∧
    l1Norm q = 0 ∧
    lorenzProdList [] = LorenzPolygon.one ∧
    lorenzProdList [L] = lorenzProd L LorenzPolygon.one ∧
    (∑ i : Fin L.gens.length, (L.gens[i]).1) + (∑ i : Fin L.gens.length, (L.gens[i]).2) = 2 := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, ?_⟩
  simp only [LorenzPolygon.sum_gens_fst, LorenzPolygon.sum_gens_snd]
  norm_num

private example (L : LorenzPolygon) {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 + δ, 1 + δ) ∈ L.hull + errBox δ :=
  L.mem_hull_add_errBox_of_unit_quadrants hδ fun a b ha hb hab => by
    have h1 := L.dot2_le_supportFn L.one_mem_hull (-a, b)
    have h2 := L.dot2_le_supportFn L.one_mem_hull (a, -b)
    simp only [dot2_def, mul_one] at h1 h2 ⊢
    exact ⟨by nlinarith, by nlinarith⟩

end Examples

end Cslib.Analysis.Convex.LorenzHull
