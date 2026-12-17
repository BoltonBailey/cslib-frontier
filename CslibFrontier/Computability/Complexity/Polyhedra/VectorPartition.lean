/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Polyhedra.QuasiPolynomial
import CslibFrontier.Foundations.LinearAlgebra.IntLinearMap
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Vector Partition Functions and Parametric Rational Polytope Lattice Point Counts

This module defines `ℕ∞`-valued vector partition functions (`vectorPartitionCount`) and parametric
rational polyhedron lattice-point counts (`parametricPolytopeCount`), returning `⊤` on infinite
fibers, and proves finiteness and piecewise quasi-polynomiality on `ℤ^d` in the pointed regime:

* `vectorPartitionCount_isPiecewiseQuasiPolynomial`: for any integer linear map
  `A : (Fin s → ℤ) →+ (Fin k → ℤ)` admitting a strictly positive separating linear functional, every
  fiber `{x ∈ ℕ^s : A x = b}` is finite (`vectorPartitionCount A b ≠ ⊤`) and
  `b ↦ ((vectorPartitionCount A b).toNat : ℚ)` is piecewise quasi-polynomial on `ℤ^k`.
* `exists_pos_linearFunctional_of_pointed`: Gordan's separation lemma yielding an integer linear
  functional strictly positive on the columns of `A` whenever `ker(A_ℝ) ∩ ℝ≥0^s = {0}`.
* `parametricPolytopeCount_isPiecewiseQuasiPolynomial`: for any integer linear maps
  `A₁ : ℤ^s →+ ℤ^u`, `A₂ : ℤ^{s'} →+ ℤ^u`, and `B : ℤ^d →+ ℤ^u` with
  `ker(A_ℝ) ∩ (ℝ≥0^s × ℝ^{s'}) = {0}`, every fiber `{(x, z) ∈ ℕ^s × ℤ^{s'} : A₁ x + A₂ z = B y}` is
  finite (`parametricPolytopeCount A₁ A₂ B y ≠ ⊤`) and
  `y ↦ ((parametricPolytopeCount A₁ A₂ B y).toNat : ℚ)` is piecewise quasi-polynomial in `y`.
-/

public section

namespace Cslib.Complexity.Polyhedra

open scoped BigOperators

/-! ### 1. Summing a Piecewise Quasi-Polynomial Along an Integer Ray -/

section RaySum

open PiecewiseQuasiPolynomial

/-- The inequality `p.1 · y ≤ p.2` has the same truth value at all points of `D`. -/
private def PolyhedralChamber.Decides {k : ℕ} (D : PolyhedralChamber k)
    (p : (Fin k → ℤ) × ℤ) : Prop :=
  ∀ y₁ ∈ D.carrier, ∀ y₂ ∈ D.carrier, ((∑ i, p.1 i * y₁ i) ≤ p.2 ↔ (∑ i, p.1 i * y₂ i) ≤ p.2)

/-- A function is piecewise quasi-polynomial once, on each residue class modulo `M` of each
chamber deciding finitely many inequalities, it agrees with a piecewise quasi-polynomial. -/
private theorem isPiecewiseQuasiPolynomial_of_decides {k M : ℕ} (hM : 0 < M)
    {g : (Fin k → ℤ) → ℚ} (ineqs : List ((Fin k → ℤ) × ℤ))
    (h : ∀ D : PolyhedralChamber k, (∀ p ∈ ineqs, D.Decides p) → ∀ b₀ ∈ D.carrier,
      ∃ f : PiecewiseQuasiPolynomial k, ∀ b ∈ D.carrier,
        (fun i ↦ (b i : ZMod M)) = (fun i ↦ (b₀ i : ZMod M)) → f.eval b = g b) :
    IsPiecewiseQuasiPolynomial g := by
  classical
  let chambers := splitPartitionList [PolyhedralChamber.univ k] ineqs
  have hcov := splitPartitionList_cover (chambers := [PolyhedralChamber.univ k])
    (fun y ↦ ⟨PolyhedralChamber.univ k, by simp, by simp⟩) ineqs
  have hdisj := splitPartitionList_disjoint (chambers := [PolyhedralChamber.univ k]) (by simp)
    ineqs
  have hpiece : ∀ D ∈ chambers, ∃ fD : PiecewiseQuasiPolynomial k,
      ∀ b ∈ D.carrier, fD.eval b = g b := by
    intro D hD
    have hdec : ∀ p ∈ ineqs, D.Decides p := fun p hp y₁ h₁ y₂ h₂ ↦ by
      rcases splitPartitionList_decides _ ineqs D hD p hp with h | h
      · exact iff_of_true (h y₁ h₁) (h y₂ h₂)
      · exact iff_of_false (h y₁ h₁) (h y₂ h₂)
    have hres : ∀ z : Fin k → ZMod M, ∃ fz : PiecewiseQuasiPolynomial k,
        ∀ b ∈ D.carrier, (fun i ↦ (b i : ZMod M)) = z → fz.eval b = g b := by
      intro z
      by_cases hex : ∃ b₀ ∈ D.carrier, (fun i ↦ (b₀ i : ZMod M)) = z
      · obtain ⟨b₀, hb₀, rfl⟩ := hex
        exact h D hdec b₀ hb₀
      · exact ⟨zero k, fun b hb hbz ↦ (hex ⟨b, hb, hbz⟩).elim⟩
    choose fz hfz using hres
    have : NeZero M := ⟨hM.ne'⟩
    obtain ⟨fD, hfD⟩ := isPiecewiseQuasiPolynomial_sum Finset.univ
      (fun z b ↦ if (fun i ↦ (b i : ZMod M)) = z then (fz z).eval b else 0)
      (fun z _ ↦ isPiecewiseQuasiPolynomial_mulPeriodicIndicator hM (· = z) ⟨fz z, fun _ ↦ rfl⟩)
    refine ⟨fD, fun b hb ↦ ?_⟩
    rw [hfD b]
    beta_reduce
    rw [Finset.sum_eq_single (fun i ↦ (b i : ZMod M))]
    · simp [hfz _ b hb rfl]
    · intro z _ hne; simp [hne.symm]
    · simp
  let fOf (D : PolyhedralChamber k) : PiecewiseQuasiPolynomial k :=
    if hD : D ∈ chambers then (hpiece D hD).choose else zero k
  have hfOf : ∀ D ∈ chambers, ∀ b ∈ D.carrier, (fOf D).eval b = g b := fun D hD ↦ by
    simpa only [fOf, hD, ↓reduceDIte] using (hpiece D hD).choose_spec
  let f : PiecewiseQuasiPolynomial k :=
    { pieces := chambers.flatMap fun D ↦ (fOf D).pieces.map fun p ↦ (D.inter p.1, p.2)
      cover := fun b ↦ by
        obtain ⟨D, hD, hbD⟩ := hcov b
        obtain ⟨p, hp, hbp⟩ := (fOf D).cover b
        exact ⟨(D.inter p.1, p.2),
          List.mem_flatMap.2 ⟨D, hD, List.mem_map_of_mem hp⟩, by simp [hbD, hbp]⟩
      disjoint := by
        refine List.pairwise_flatMap.2 ⟨fun D _ ↦ ?_, hdisj.imp fun {D₁ D₂} h a ha b hb ↦ ?_⟩
        · refine List.pairwise_map.2 ((fOf D).disjoint.imp fun h ↦ ?_)
          simp only [PolyhedralChamber.carrier_inter]
          exact h.mono Set.inter_subset_right Set.inter_subset_right
        · obtain ⟨p₁, _, rfl⟩ := List.mem_map.1 ha
          obtain ⟨p₂, _, rfl⟩ := List.mem_map.1 hb
          simp only [PolyhedralChamber.carrier_inter]
          exact h.mono Set.inter_subset_left Set.inter_subset_left }
  refine ⟨f, fun b ↦ ?_⟩
  obtain ⟨D, hD, hbD⟩ := hcov b
  obtain ⟨p, hp, hbp⟩ := (fOf D).cover b
  rw [eval_eq_of_mem f (List.mem_flatMap.2 ⟨D, hD, List.mem_map_of_mem hp⟩)
      (by simp [hbD, hbp]), ← eval_eq_of_mem (fOf D) hp hbp, hfOf D hD b hbD]

/-- `s ⌊n₁ / d₁⌋ ≤ ⌊n₂ / d₂⌋` as a linear inequality in `n₁, n₂` offset by their remainders. -/
private theorem mul_ediv_le_ediv_iff {s n₁ n₂ d₁ d₂ : ℤ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    s * (n₁ / d₁) ≤ n₂ / d₂ ↔
      s * d₂ * n₁ - d₁ * n₂ ≤ s * d₂ * (n₁ % d₁) - d₁ * (n₂ % d₂) := by
  have key : s * d₂ * n₁ - d₁ * n₂ - (s * d₂ * (n₁ % d₁) - d₁ * (n₂ % d₂)) =
      d₁ * d₂ * (s * (n₁ / d₁) - n₂ / d₂) := by
    linear_combination d₁ * Int.mul_ediv_add_emod n₂ d₂ - s * d₂ * Int.mul_ediv_add_emod n₁ d₁
  have hd := mul_pos h₁ h₂
  constructor <;> intro h <;> nlinarith

/-- A bound `⌊(a · b + c) / d⌋` on the parameter of an integer ray, with `d > 0`. -/
private structure RayBound (k : ℕ) where
  /-- Linear part. -/
  a : Fin k → ℤ
  /-- Constant part. -/
  c : ℤ
  /-- Denominator. -/
  d : ℕ
  pos : 0 < d

namespace RayBound

variable {k : ℕ}

/-- The numerator `a · b + c` of a ray bound at `b`. -/
private def num (p : RayBound k) (b : Fin k → ℤ) : ℤ := (∑ i, p.a i * b i) + p.c

/-- The value `⌊(a · b + c) / d⌋` of a ray bound at `b`. -/
private def val (p : RayBound k) (b : Fin k → ℤ) : ℤ := p.num b / p.d

private theorem le_val_iff (p : RayBound k) {b : Fin k → ℤ} {x : ℤ} :
    x ≤ p.val b ↔ p.d * x ≤ p.num b := by
  rw [val, Int.le_ediv_iff_mul_le (by exact_mod_cast p.pos), mul_comm]

/-- The remainder of the numerator modulo `d` only depends on `b` modulo a multiple of `d`. -/
private theorem num_emod_eq (p : RayBound k) {M : ℕ} (hd : p.d ∣ M) {b₁ b₂ : Fin k → ℤ}
    (hb : (fun i ↦ (b₁ i : ZMod M)) = fun i ↦ (b₂ i : ZMod M)) :
    p.num b₁ % p.d = p.num b₂ % p.d := by
  rw [← ZMod.intCast_eq_intCast_iff']
  have h i : (b₁ i : ZMod p.d) = b₂ i := by
    simpa using congrArg (ZMod.castHom hd (ZMod p.d)) (congrFun hb i)
  simp only [num]
  push_cast
  simp only [h]

/-- The bound on `t` induced by `p` along the reindexing `m = M t + r`. -/
private def reindex (p : RayBound k) {M : ℕ} (hM : 0 < M) (r : ℤ) : RayBound k :=
  ⟨p.a, p.c + p.d * r, M * p.d, Nat.mul_pos hM p.pos⟩

private theorem le_reindex_val_iff (p : RayBound k) {M : ℕ} (hM : 0 < M) (r : ℤ)
    {b : Fin k → ℤ} {x : ℤ} : x ≤ (p.reindex hM r).val b ↔ M * x - r ≤ p.val b := by
  rw [le_val_iff, le_val_iff]
  simp only [reindex, num, Nat.cast_mul]
  constructor <;> intro <;> linarith

/-- The inequalities `(s d₂ a₁ - d₁ a₂) · b ≤ d₁ c₂ - s d₂ c₁ + t`, `|t| ≤ 2 d₁ d₂`, which decide
`s * p₁.val b ≤ p₂.val b` on each residue class of `b`. -/
private noncomputable def pairIneqs (s : ℤ) (p₁ p₂ : RayBound k) : List ((Fin k → ℤ) × ℤ) :=
  (Finset.Icc (-(2 * p₁.d * p₂.d : ℤ)) (2 * p₁.d * p₂.d)).toList.map fun t ↦
    (fun i ↦ s * p₂.d * p₁.a i - p₁.d * p₂.a i, p₁.d * p₂.c - s * p₂.d * p₁.c + t)

/-- On a chamber deciding `p₁.pairIneqs s p₂` (`s = ±1`), whether `s * p₁.val b ≤ p₂.val b`
depends only on the residue of `b` modulo a common multiple `M` of the denominators. -/
private theorem le_iff_of_modEq {s : ℤ} (hs : s = 1 ∨ s = -1) {M : ℕ} {p₁ p₂ : RayBound k}
    (h₁ : p₁.d ∣ M) (h₂ : p₂.d ∣ M)
    {D : PolyhedralChamber k} (hD : ∀ p ∈ p₁.pairIneqs s p₂, D.Decides p)
    {b₁ b₂ : Fin k → ℤ} (hb₁ : b₁ ∈ D.carrier) (hb₂ : b₂ ∈ D.carrier)
    (hb : (fun i ↦ (b₁ i : ZMod M)) = fun i ↦ (b₂ i : ZMod M)) :
    s * p₁.val b₁ ≤ p₂.val b₁ ↔ s * p₁.val b₂ ≤ p₂.val b₂ := by
  have hd₁ : (0 : ℤ) < p₁.d := by exact_mod_cast p₁.pos
  have hd₂ : (0 : ℤ) < p₂.d := by exact_mod_cast p₂.pos
  let t (b : Fin k → ℤ) : ℤ := s * p₂.d * (p₁.num b % p₁.d) - p₁.d * (p₂.num b % p₂.d)
  have hchar b : s * p₁.val b ≤ p₂.val b ↔
      (∑ i, (s * p₂.d * p₁.a i - p₁.d * p₂.a i) * b i) ≤ p₁.d * p₂.c - s * p₂.d * p₁.c + t b := by
    rw [val, val, mul_ediv_le_ediv_iff hd₁ hd₂]
    simp only [t, num, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    constructor <;> intro h <;> linarith
  have ht : t b₂ = t b₁ := by simp only [t, p₁.num_emod_eq h₁ hb, p₂.num_emod_eq h₂ hb]
  have hr₁ := Int.emod_nonneg (p₁.num b₁) hd₁.ne'
  have hr₁' := Int.emod_lt_of_pos (p₁.num b₁) hd₁
  have hr₂ := Int.emod_nonneg (p₂.num b₁) hd₂.ne'
  have hr₂' := Int.emod_lt_of_pos (p₂.num b₁) hd₂
  rw [hchar, hchar, ht]
  refine hD _ (List.mem_map.2 ⟨t b₁, Finset.mem_toList.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩), rfl⟩)
    b₁ hb₁ b₂ hb₂ <;> rcases hs with rfl | rfl <;> simp only [t] <;> nlinarith

end RayBound

private theorem int_ediv_cast_rat (n : ℤ) {D : ℕ} (hD : 0 < D) :
    ((n / (D : ℤ) : ℤ) : ℚ) = ((n : ℚ) - ((n % (D : ℤ) : ℤ) : ℚ)) / (D : ℚ) := by
  have hD' : (D : ℚ) ≠ 0 := by positivity
  have h := Int.mul_ediv_add_emod n (D : ℤ)
  have hq : (D : ℚ) * ((n / (D : ℤ) : ℤ) : ℚ) + ((n % (D : ℤ) : ℤ) : ℚ) = (n : ℚ) := by
    exact_mod_cast h
  field_simp [hD']
  linarith

/-- Summing a quasi-polynomial along the ray `b - m • v` over `-p₁.val b ≤ m ≤ p₂.val b` gives a
piecewise quasi-polynomial in `b`. -/
private theorem sum_ray_interval_quasiPoly {k : ℕ} (q : QuasiPolynomial k) (v : Fin k → ℤ)
    (p₁ p₂ : RayBound k) :
    IsPiecewiseQuasiPolynomial (fun b : Fin k → ℤ ↦
      ∑ m ∈ Finset.Icc (-p₁.val b) (p₂.val b), q.eval (b - m • v)) := by
  obtain ⟨M, hM, hML⟩ := q.exists_pos_period
  -- Split `m` by its residue `r` modulo the period `M` of `q` and write `m = M t + r`.
  let I₁ (r : ℤ) := p₁.reindex hM r
  let I₂ (r : ℤ) := p₂.reindex hM (-r)
  let S (r : ℤ) (b : Fin k → ℤ) : ℚ :=
    ∑ t ∈ Finset.Icc (-(I₁ r).val b) ((I₂ r).val b), q.eval (b - ((M : ℤ) * t + r) • v)
  have hsplit (b : Fin k → ℤ) : ∑ m ∈ Finset.Icc (-p₁.val b) (p₂.val b), q.eval (b - m • v) =
      ∑ r ∈ Finset.Ico (0 : ℤ) M, S r b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (· % (M : ℤ))) fun m _ ↦ Finset.mem_Ico.2
      ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hdiv (m : ℤ) (hm : m % M = r) : M * (m / M) + r = m := hm ▸ Int.mul_ediv_add_emod m M
    refine Finset.sum_nbij' (· / M) (M * · + r) (fun m hm ↦ ?_) (fun t ht ↦ ?_)
      (fun m hm ↦ hdiv m (Finset.mem_filter.1 hm).2) (fun t _ ↦ ?_) (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have := hdiv m hm.2
      simp only [Finset.mem_Icc, neg_le, I₁, I₂, RayBound.le_reindex_val_iff]
      constructor <;> linarith
    · simp only [Finset.mem_Icc, neg_le, I₁, I₂, RayBound.le_reindex_val_iff] at ht
      simp only [Finset.mem_filter, Finset.mem_Icc, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt hr.1 hr.2, and_true]
      constructor <;> linarith
    · rw [Int.mul_add_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt hr.1 hr.2, add_zero]
    · rw [hdiv m (Finset.mem_filter.1 hm).2]
  suffices h : ∀ r ∈ Finset.Ico (0 : ℤ) M, IsPiecewiseQuasiPolynomial (S r) by
    obtain ⟨f, hf⟩ := isPiecewiseQuasiPolynomial_sum _ _ h
    exact ⟨f, fun b ↦ (hf b).trans (hsplit b).symm⟩
  intro r hr
  rw [Finset.mem_Ico] at hr
  have := p₁.pos
  have := p₂.pos
  -- Work on residue classes modulo `N`, a multiple of `M` and of both denominators.
  let N := M * p₁.d * p₂.d
  have hN : 0 < N := by positivity
  have hd₁ : (I₁ r).d ∣ N := Dvd.intro p₂.d rfl
  have hd₂ : (I₂ r).d ∣ N := ⟨p₁.d, by simp only [I₂, RayBound.reindex, N]; ring⟩
  refine isPiecewiseQuasiPolynomial_of_decides hN ((I₁ r).pairIneqs (-1) (I₂ r))
    fun D hD b₀ hb₀ ↦ ?_
  -- On `D ∩ (b₀ + N ℤ^k)` the remainders `ρⱼ` of the bounds and the coset of `b - m • v` are
  -- those at `b₀`, so the sum is a polynomial in `b` by Faulhaber summation.
  let ρ₁ := (I₁ r).num b₀ % (I₁ r).d
  let ρ₂ := (I₂ r).num b₀ % (I₂ r).d
  obtain ⟨Q, hQ⟩ := exists_mvPoly_sum_Icc_ray (q.poly (QuotientAddGroup.mk (b₀ - r • v)))
    ((M : ℤ) • v)
  let lin (p : RayBound k) (ρ : ℤ) : MvPolynomial (Fin k) ℚ :=
    MvPolynomial.C ((p.d : ℚ)⁻¹) * ((∑ i, MvPolynomial.C (p.a i : ℚ) * MvPolynomial.X i) +
      MvPolynomial.C ((p.c - ρ : ℤ) : ℚ))
  let sub : Fin (k + 2) → MvPolynomial (Fin k) ℚ := fun j ↦
    if h : j.val < k then MvPolynomial.X ⟨j, h⟩ - MvPolynomial.C ((r * v ⟨j, h⟩ : ℤ) : ℚ)
    else if j.val = k then -lin (I₁ r) ρ₁ else lin (I₂ r) ρ₂
  classical
  refine ⟨if -1 * (I₁ r).val b₀ ≤ (I₂ r).val b₀ then
      ofQuasiPolynomial (QuasiPolynomial.ofMvPolynomial (MvPolynomial.aeval sub Q)) else zero k,
    fun b hb hbz ↦ ?_⟩
  have hne := RayBound.le_iff_of_modEq (.inr rfl) hd₁ hd₂ hD hb hb₀ hbz
  have hρ₁ : (I₁ r).num b % (I₁ r).d = ρ₁ := (I₁ r).num_emod_eq hd₁ hbz
  have hρ₂ : (I₂ r).num b % (I₂ r).d = ρ₂ := (I₂ r).num_emod_eq hd₂ hbz
  have hlin (p : RayBound k) (ρ : ℤ) (hρ : p.num b % p.d = ρ) :
      MvPolynomial.eval (fun i ↦ (b i : ℚ)) (lin p ρ) = (p.val b : ℚ) := by
    rw [RayBound.val, int_ediv_cast_rat _ p.pos, hρ]
    simp only [lin, RayBound.num, map_mul, map_add, map_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    push_cast
    ring
  split_ifs with h₀
  · have hcoset (t : ℤ) : (QuotientAddGroup.mk (b - ((M : ℤ) * t + r) • v) :
        (Fin k → ℤ) ⧸ q.sublattice) = QuotientAddGroup.mk (b₀ - r • v) := by
      refine (QuotientAddGroup.eq).2 (hML (QuasiPolynomial.mem_mulSublattice_iff.2 fun i ↦ ?_))
      have hMN : (M : ℤ) ∣ N := ⟨p₁.d * p₂.d, by push_cast [N]; ring⟩
      have hi : (-(b - ((M : ℤ) * t + r) • v) + (b₀ - r • v)) i = b₀ i - b i + M * (t * v i) := by
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hi]
      exact dvd_add (hMN.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hbz i)))
        (dvd_mul_right _ _)
    have hsub : (fun j ↦ MvPolynomial.eval (fun i ↦ (b i : ℚ)) (sub j)) = fun j : Fin (k + 2) ↦
        if h : j.val < k then (((b - r • v) ⟨j, h⟩ : ℤ) : ℚ)
        else if j.val = k then ((-(I₁ r).val b : ℤ) : ℚ) else (((I₂ r).val b : ℤ) : ℚ) := by
      funext j
      simp only [sub]
      split_ifs
      · simp
      · rw [map_neg, hlin _ _ hρ₁, Int.cast_neg]
      · exact hlin _ _ hρ₂
    rw [eval_ofQuasiPolynomial, QuasiPolynomial.eval_ofMvPolynomial,
      show MvPolynomial.eval (fun i ↦ (b i : ℚ)) (MvPolynomial.aeval sub Q) =
        MvPolynomial.eval (fun j ↦ MvPolynomial.eval (fun i ↦ (b i : ℚ)) (sub j)) Q from
        MvPolynomial.comp_aeval_apply sub (MvPolynomial.aeval fun i ↦ (b i : ℚ)) Q,
      hsub, ← hQ _ _ _ (by linarith [hne.2 h₀])]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [QuasiPolynomial.eval, hcoset]
    congr 2 with i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  · have hlt : ¬-(I₁ r).val b ≤ (I₂ r).val b := fun h ↦ h₀ (hne.1 (by linarith))
    simp only [eval_zero, S, Finset.Icc_eq_empty hlt, Finset.sum_empty]

/-- Summing a quasi-polynomial along the ray `b - m • v`, `0 ≤ m ≤ ℓ b / ℓ v`, over the parameters
`m` with `b - m • v` in a chamber `C` gives a piecewise quasi-polynomial in `b`: the admissible
`m` form an interval between the largest lower and smallest upper bound cut out by the
inequalities of `C`, and which bounds are extremal is constant on the chambers and residue
classes deciding all pairwise comparisons. -/
private theorem sum_ray_chamber_quasiPoly {k : ℕ} (C : PolyhedralChamber k)
    (q : QuasiPolynomial k) (v : Fin k → ℤ)
    (ℓ : (Fin k → ℤ) →+ ℤ) (hℓv : 0 < ℓ v) :
    PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial (fun b : Fin k → ℤ ↦
      ∑ m ∈ (Finset.Icc (0 : ℤ) (ℓ b / ℓ v)).filter (fun m ↦ b - m • v ∈ C.carrier),
        q.eval (b - m • v)) := by
  classical
  -- An inequality `p` of `C` holds at `b - m • v` iff `p.1 · b - m (p.1 · v) ≤ p.2`. When
  -- `s (p.1 · v) > 0` for a sign `s`, this says `-s m ≤ (bnd s p).val b`.
  let av (p : (Fin k → ℤ) × ℤ) : ℤ := ∑ i, p.1 i * v i
  have hstep (p : (Fin k → ℤ) × ℤ) (b : Fin k → ℤ) (m : ℤ) :
      ∑ i, p.1 i * (b - m • v) i = (∑ i, p.1 i * b i) - m * av p := by
    simp [av, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  let bnd (s : ℤ) (p : (Fin k → ℤ) × ℤ) : Option (RayBound k) :=
    if h : 0 < s * av p then some ⟨-p.1, p.2, (s * av p).toNat, by omega⟩ else none
  have hbnd_some {s : ℤ} {p : (Fin k → ℤ) × ℤ} (h : 0 < s * av p) : ∃ B, bnd s p = some B :=
    ⟨⟨-p.1, p.2, (s * av p).toNat, by omega⟩, by simp only [bnd, h, ↓reduceDIte]⟩
  have hbnd {s : ℤ} (hs : s = 1 ∨ s = -1) {p B} (hB : bnd s p = some B) (b : Fin k → ℤ) (m : ℤ) :
      ∑ i, p.1 i * (b - m • v) i ≤ p.2 ↔ -s * m ≤ B.val b := by
    simp only [bnd] at hB
    split_ifs at hB with h
    obtain rfl := Option.some.inj hB
    rw [RayBound.le_val_iff, hstep]
    simp only [RayBound.num, Int.toNat_of_nonneg h.le, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    rcases hs with rfl | rfl <;> constructor <;> intro <;> linarith
  let ℓvec : Fin k → ℤ := fun i ↦ ℓ (Pi.single i 1)
  have hℓ_eq : ∀ y : Fin k → ℤ, ℓ y = ∑ i, ℓvec i * y i :=
    Cslib.addMonoidHom_fin_to_int_apply ℓ
  -- `B₀` encodes `0 ≤ m`, `Bℓ` encodes `m ≤ ℓ b / ℓ v`.
  let B₀ : RayBound k := ⟨0, 0, 1, one_pos⟩
  let Bℓ : RayBound k := ⟨ℓvec, 0, (ℓ v).toNat, by omega⟩
  let lo := B₀ :: C.ineqs.filterMap (bnd 1)
  let up := Bℓ :: C.ineqs.filterMap (bnd (-1))
  let zeroIneqs := C.ineqs.filter (av · = 0)
  have hmem (b : Fin k → ℤ) (m : ℤ) :
      m ∈ (Finset.Icc (0 : ℤ) (ℓ b / ℓ v)).filter (fun m ↦ b - m • v ∈ C.carrier) ↔
        (∀ p ∈ zeroIneqs, ∑ i, p.1 i * b i ≤ p.2) ∧ (∀ B ∈ lo, -m ≤ B.val b) ∧
          (∀ B ∈ up, m ≤ B.val b) := by
    have h₀ : -m ≤ B₀.val b ↔ 0 ≤ m := by simp [RayBound.val, RayBound.num, B₀]
    have hℓ : m ≤ Bℓ.val b ↔ m ≤ ℓ b / ℓ v := by
      simp only [RayBound.val, RayBound.num, Bℓ, hℓ_eq b, add_zero, Int.toNat_of_nonneg hℓv.le]
    simp only [Finset.mem_filter, Finset.mem_Icc, PolyhedralChamber.mem_carrier_iff, lo, up,
      List.forall_mem_cons, h₀, hℓ, List.mem_filterMap, List.mem_filter, zeroIneqs,
      decide_eq_true_eq, forall_exists_index, and_imp]
    constructor
    · rintro ⟨⟨hm₀, hm⟩, hC⟩
      exact ⟨fun p hp h ↦ by simpa only [hstep, h, mul_zero, sub_zero] using hC p hp,
        ⟨hm₀, fun B p hp hB ↦ by simpa using (hbnd (.inl rfl) hB b m).1 (hC p hp)⟩,
        ⟨hm, fun B p hp hB ↦ by simpa using (hbnd (.inr rfl) hB b m).1 (hC p hp)⟩⟩
    · rintro ⟨hz, ⟨hm₀, hlo⟩, ⟨hm, hup⟩⟩
      refine ⟨⟨hm₀, hm⟩, fun p hp ↦ ?_⟩
      rcases lt_trichotomy (av p) 0 with h | h | h
      · obtain ⟨B, hB⟩ := hbnd_some (s := -1) (p := p) (by linarith)
        exact (hbnd (.inr rfl) hB b m).2 (by simpa using hup B p hp hB)
      · rw [hstep, h, mul_zero, sub_zero]; exact hz p hp h
      · obtain ⟨B, hB⟩ := hbnd_some (s := 1) (p := p) (by linarith)
        exact (hbnd (.inl rfl) hB b m).2 (by simpa using hlo B p hp hB)
  -- Split `ℤ^k` by `zeroIneqs` and by the inequalities comparing any two bounds, and by residues
  -- modulo the product `M` of all denominators.
  let bounds := lo ++ up
  let M : ℕ := (bounds.map (·.d)).prod
  have hM : 0 < M := List.prod_pos fun d hd ↦ by
    obtain ⟨B, _, rfl⟩ := List.mem_map.1 hd
    exact B.pos
  let pairs := bounds.flatMap fun B₁ ↦ bounds.flatMap fun B₂ ↦ B₁.pairIneqs 1 B₂
  refine isPiecewiseQuasiPolynomial_of_decides hM (zeroIneqs ++ pairs) fun D hD b₀ hb₀ ↦ ?_
  have hord {B₁ B₂} (h₁ : B₁ ∈ bounds) (h₂ : B₂ ∈ bounds) {b} (hb : b ∈ D.carrier)
      (hbz : (fun i ↦ (b i : ZMod M)) = fun i ↦ (b₀ i : ZMod M)) :
      B₁.val b ≤ B₂.val b ↔ B₁.val b₀ ≤ B₂.val b₀ := by
    simpa only [one_mul] using RayBound.le_iff_of_modEq (.inl rfl)
      (List.dvd_prod (List.mem_map_of_mem h₁)) (List.dvd_prod (List.mem_map_of_mem h₂))
      (fun p hp ↦ hD p (List.mem_append_right _
        (List.mem_flatMap.2 ⟨B₁, h₁, List.mem_flatMap.2 ⟨B₂, h₂, hp⟩⟩))) hb hb₀ hbz
  by_cases hz : ∀ p ∈ zeroIneqs, ∑ i, p.1 i * b₀ i ≤ p.2
  · -- On `D ∩ (b₀ + M ℤ^k)` the range of `m` is `[-B₁.val b, B₂.val b]` for the minimisers
    -- `B₁ ∈ lo`, `B₂ ∈ up` at `b₀`.
    obtain ⟨B₁, hB₁, hmin₁⟩ := lo.toFinset.exists_min_image (·.val b₀) ⟨B₀, by simp [lo]⟩
    obtain ⟨B₂, hB₂, hmin₂⟩ := up.toFinset.exists_min_image (·.val b₀) ⟨Bℓ, by simp [up]⟩
    rw [List.mem_toFinset] at hB₁ hB₂
    obtain ⟨f, hf⟩ := sum_ray_interval_quasiPoly q v B₁ B₂
    refine ⟨f, fun b hb hbz ↦ ?_⟩
    rw [hf b]
    refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
    rw [hmem, Finset.mem_Icc, neg_le]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun p hp ↦ (hD p (List.mem_append_left _ hp) b₀ hb₀ b hb).1 (hz p hp),
      fun B hB ↦ h₁.trans ?_, fun B hB ↦ h₂.trans ?_⟩, fun ⟨_, hlo, hup⟩ ↦ ⟨hlo B₁ hB₁, hup B₂ hB₂⟩⟩
    · exact (hord (List.mem_append_left _ hB₁) (List.mem_append_left _ hB) hb hbz).2
        (hmin₁ B (List.mem_toFinset.2 hB))
    · exact (hord (List.mem_append_right _ hB₂) (List.mem_append_right _ hB) hb hbz).2
        (hmin₂ B (List.mem_toFinset.2 hB))
  · -- Some inequality with `p.1 · v = 0` fails on all of `D`, so the range of `m` is empty.
    push Not at hz
    obtain ⟨p, hp, hp₀⟩ := hz
    refine ⟨zero k, fun b hb _ ↦ (eval_zero b).trans
      (Finset.sum_eq_zero fun m hm ↦ absurd ?_ (not_le.2 hp₀)).symm⟩
    exact (hD p (List.mem_append_left _ hp) b hb b₀ hb₀).1 (((hmem b m).1 hm).1 p hp)


private theorem sum_ray_piecewiseQuasiPoly {k : ℕ} {g : (Fin k → ℤ) → ℚ}
    (hg : PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial g) (v : Fin k → ℤ)
    (ℓ : (Fin k → ℤ) →+ ℤ) (hℓv : 0 < ℓ v) :
    PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial (fun b : Fin k → ℤ ↦
      ∑ m ∈ Finset.Icc (0 : ℤ) (ℓ b / ℓ v), g (b - m • v)) := by
  obtain ⟨f, hf⟩ := hg
  let pieceList := f.pieces
  have hsum_eq : ∀ b : Fin k → ℤ,
      (∑ m ∈ Finset.Icc (0 : ℤ) (ℓ b / ℓ v), g (b - m • v)) =
      ∑ idx : Fin pieceList.length,
        ∑ m ∈ (Finset.Icc (0 : ℤ) (ℓ b / ℓ v)).filter
            (fun m ↦ b - m • v ∈ (pieceList.get idx).1.carrier),
          (pieceList.get idx).2.eval (b - m • v) := by
    intro b
    have hinner : ∀ idx : Fin pieceList.length,
        (∑ m ∈ (Finset.Icc (0 : ℤ) (ℓ b / ℓ v)).filter
            (fun m ↦ b - m • v ∈ (pieceList.get idx).1.carrier),
          (pieceList.get idx).2.eval (b - m • v)) =
        ∑ m ∈ Finset.Icc (0 : ℤ) (ℓ b / ℓ v),
          if b - m • v ∈ (pieceList.get idx).1.carrier then g (b - m • v) else 0 := by
      intro idx
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rw [← hf (b - m • v)]
        exact (PiecewiseQuasiPolynomial.eval_eq_of_mem f (List.get_mem _ idx) hm).symm
      · rfl
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    obtain ⟨p, hp, hmp⟩ := f.cover (b - m • v)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin pieceList.length)]
    · simp only [pieceList, List.get_eq_getElem, hmp, ↓reduceIte]
    · intro j _ hne
      have hdisj : Disjoint (pieceList.get j).1.carrier (pieceList.get ⟨i, hi⟩).1.carrier := by
        have hpw := List.pairwise_iff_getElem.1 f.disjoint
        rcases lt_trichotomy j.val i with hlt | heq | hgt
        · exact hpw j.val i j.isLt hi hlt
        · exact (hne (Fin.ext heq)).elim
        · exact (hpw i j.val hi j.isLt hgt).symm
      have hnot : b - m • v ∉ (pieceList.get j).1.carrier :=
        fun h ↦ Set.disjoint_left.1 hdisj h hmp
      simp only [hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htot := PiecewiseQuasiPolynomial.isPiecewiseQuasiPolynomial_sum
    (Finset.univ : Finset (Fin pieceList.length))
    (fun idx b ↦ ∑ m ∈ (Finset.Icc (0 : ℤ) (ℓ b / ℓ v)).filter
        (fun m ↦ b - m • v ∈ (pieceList.get idx).1.carrier),
      (pieceList.get idx).2.eval (b - m • v))
    (fun idx _ ↦ sum_ray_chamber_quasiPoly (pieceList.get idx).1 (pieceList.get idx).2 v ℓ hℓv)
  rcases htot with ⟨F, hF⟩
  exact ⟨F, fun b ↦ by rw [hF b]; dsimp only; rw [hsum_eq b]⟩

end RaySum

/-! ### 2. Vector Partition Functions and Parametric Rational Polytopes -/

section VectorPartition

/-- The extended vector partition function `φ_A(b) = #{x ∈ ℕ^s : A x = b}` in `ℕ∞` associated to an
integer linear map `A : (Fin s → ℤ) →+ (Fin k → ℤ)`, returning `⊤` when the fiber is infinite. -/
@[expose]
noncomputable def vectorPartitionCount {s k : ℕ} (A : (Fin s → ℤ) →+ (Fin k → ℤ))
    (b : Fin k → ℤ) : ℕ∞ :=
  ENat.card {x : Fin s → ℕ // A (fun i ↦ (x i : ℤ)) = b}

/-- If `ℓ : ℤ^k →+ ℤ` is strictly positive on every column of `A`, then every fiber
`{x ∈ ℕ^s : A x = b}` is finite. -/
theorem finite_vectorPartitionFiber {s k : ℕ} (A : (Fin s → ℤ) →+ (Fin k → ℤ))
    (ℓ : (Fin k → ℤ) →+ ℤ) (hℓ : ∀ i : Fin s, 0 < ℓ (A (Pi.single i 1))) (b : Fin k → ℤ) :
    Finite {x : Fin s → ℕ // A (fun i ↦ (x i : ℤ)) = b} := by
  have hbound : ∀ (x : Fin s → ℕ), A (fun i ↦ (x i : ℤ)) = b →
      ∀ i : Fin s, x i ≤ (ℓ b).toNat := by
    intro x hx i
    have hsum : ℓ (A (fun j ↦ (x j : ℤ))) = ∑ j : Fin s, (x j : ℤ) * ℓ (A (Pi.single j 1)) := by
      simpa only [AddMonoidHom.comp_apply, mul_comm] using
        Cslib.addMonoidHom_fin_to_int_apply (ℓ.comp A) (fun j ↦ (x j : ℤ))
    rw [hx] at hsum
    have hle : (x i : ℤ) * ℓ (A (Pi.single i 1)) ≤ ℓ b := by
      rw [hsum]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hℓ j)))
        (Finset.mem_univ i)
    have h1 : (x i : ℤ) ≤ (x i : ℤ) * ℓ (A (Pi.single i 1)) := by
      have := hℓ i; nlinarith
    omega
  let B := (ℓ b).toNat + 1
  let f : {x : Fin s → ℕ // A (fun i ↦ (x i : ℤ)) = b} → (Fin s → Fin B) :=
    fun x i ↦ ⟨x.val i, Nat.lt_succ_of_le (hbound x.val x.property i)⟩
  have hinj : Function.Injective f := by
    intro x y hxy; apply Subtype.ext; ext i; exact congrArg Fin.val (congrFun hxy i)
  exact Finite.of_injective f hinj

/-- **Vector Partition Function Piecewise Quasi-Polynomiality**: for any integer linear map
`A : ℤ^s →+ ℤ^k` admitting a strictly positive separating linear functional `ℓ`, every count
`vectorPartitionCount A b` is finite (`≠ ⊤`) and `b ↦ ((vectorPartitionCount A b).toNat : ℚ)` is
piecewise quasi-polynomial on `ℤ^k`. -/
theorem vectorPartitionCount_isPiecewiseQuasiPolynomial {s k : ℕ}
    (A : (Fin s → ℤ) →+ (Fin k → ℤ))
    (ℓ : (Fin k → ℤ) →+ ℤ) (hℓ : ∀ i : Fin s, 0 < ℓ (A (Pi.single i 1))) :
    (∀ b : Fin k → ℤ, vectorPartitionCount A b ≠ ⊤) ∧
      PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial
        (fun b : Fin k → ℤ ↦ ((vectorPartitionCount A b).toNat : ℚ)) := by
  suffices PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial
      (fun b : Fin k → ℤ ↦ ((vectorPartitionCount A b).toNat : ℚ)) from
    ⟨fun b ↦ (ENat.card_lt_top.mpr (finite_vectorPartitionFiber A ℓ hℓ b)).ne, this⟩
  induction s with
  | zero =>
    have heq : ∀ b : Fin k → ℤ,
        ((vectorPartitionCount A b).toNat : ℚ) = if b = 0 then 1 else 0 := by
      intro b
      unfold vectorPartitionCount
      rw [ENat.toNat_card]
      by_cases hb : b = 0
      · subst hb
        have : Unique {x : Fin 0 → ℕ // A (fun i ↦ (x i : ℤ)) = 0} :=
          { default := ⟨Fin.elim0, by
              have : (fun i : Fin 0 ↦ ((Fin.elim0 i : ℕ) : ℤ)) = 0 := funext fun i ↦ i.elim0
              rw [this, map_zero]⟩
            uniq := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
        rw [Nat.card_unique]; simp
      · have : IsEmpty {x : Fin 0 → ℕ // A (fun i ↦ (x i : ℤ)) = b} :=
          ⟨fun ⟨x, hx⟩ ↦ by
            have : (fun i : Fin 0 ↦ (x i : ℤ)) = 0 := funext fun i ↦ i.elim0
            rw [this, map_zero] at hx; exact hb hx.symm⟩
        have : Fintype {x : Fin 0 → ℕ // A (fun i ↦ (x i : ℤ)) = b} := Fintype.ofIsEmpty
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]; simp [hb]
    -- Chambers deciding `± yᵢ ≤ 0` for all `i` either are `{0}` or avoid `0`.
    let zeroIneqs : List ((Fin k → ℤ) × ℤ) :=
      (List.finRange k).flatMap fun i ↦ [(Pi.single i (1 : ℤ), 0), (Pi.single i (-1 : ℤ), 0)]
    have hzero (y : Fin k → ℤ) : y = 0 ↔ ∀ p ∈ zeroIneqs, ∑ i, p.1 i * y i ≤ p.2 := by
      refine ⟨?_, fun h ↦ funext fun i ↦ ?_⟩
      · rintro rfl p hp
        obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp
      · have h₁ := h (Pi.single i 1, 0) (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩)
        have h₂ := h (Pi.single i (-1), 0) (List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩)
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Int.reduceNeg, neg_mul, Left.neg_nonpos_iff] at h₁ h₂
        rw [Pi.zero_apply]
        omega
    simp only [heq]
    refine isPiecewiseQuasiPolynomial_of_decides one_pos zeroIneqs fun C hC b₀ hb₀ ↦
      ⟨PiecewiseQuasiPolynomial.ofQuasiPolynomial
        (QuasiPolynomial.const k (if b₀ = 0 then 1 else 0)), fun b hb _ ↦ ?_⟩
    have hb0 : b = 0 ↔ b₀ = 0 := by
      rw [hzero, hzero]
      exact forall₂_congr fun p hp ↦ hC p hp b hb b₀ hb₀
    simp only [PiecewiseQuasiPolynomial.eval_ofQuasiPolynomial, QuasiPolynomial.eval_const, hb0]
  | succ s ih =>
    let A' : (Fin s → ℤ) →+ (Fin k → ℤ) :=
      A.comp
        { toFun := fun x ↦ Fin.snoc x 0
          map_zero' := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
          map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    have hA'_single : ∀ i : Fin s, A' (Pi.single i 1) = A (Pi.single i.castSucc 1) := by
      intro i
      change A (Fin.snoc (Pi.single i 1) 0) = A (Pi.single i.castSucc 1)
      congr 1; ext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp
      · simp [Pi.single_apply, Fin.castSucc_inj]
    have hℓ' : ∀ i : Fin s, 0 < ℓ (A' (Pi.single i 1)) := fun i ↦ by
      rw [hA'_single i]; exact hℓ i.castSucc
    let v : Fin k → ℤ := A (Pi.single (Fin.last s) 1)
    have hℓv : 0 < ℓ v := hℓ (Fin.last s)
    have hrec : ∀ b : Fin k → ℤ,
        ((vectorPartitionCount A b).toNat : ℚ) =
        ∑ m ∈ Finset.Icc (0 : ℤ) (ℓ b / ℓ v),
          ((vectorPartitionCount A' (b - m • v)).toNat : ℚ) := by
      intro b
      norm_cast
      have hdecomp : ∀ x : Fin (s + 1) → ℕ,
          A (fun i ↦ (x i : ℤ)) =
            A' (fun i : Fin s ↦ (x i.castSucc : ℤ)) + (x (Fin.last s) : ℤ) • v := by
        intro x
        have hx_eq : (fun i : Fin (s + 1) ↦ (x i : ℤ)) =
            Fin.snoc (fun i : Fin s ↦ (x i.castSucc : ℤ)) 0 +
              (x (Fin.last s) : ℤ) • Pi.single (Fin.last s) 1 := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
        conv_lhs => rw [hx_eq]
        rw [map_add, map_zsmul]
        rfl
      have hℓ_nonneg : ∀ y : Fin s → ℕ, 0 ≤ ℓ (A' (fun i ↦ (y i : ℤ))) := by
        intro y
        have hy : (fun i : Fin s ↦ (y i : ℤ)) = ∑ i : Fin s, (y i : ℤ) • Pi.single i (1 : ℤ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        rw [hy, map_sum, map_sum]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [map_zsmul, map_zsmul, zsmul_eq_mul, Int.cast_id]
        exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hℓ' i))
      let e : {x : Fin (s + 1) → ℕ // A (fun i ↦ (x i : ℤ)) = b} ≃
          Σ m : Finset.Icc (0 : ℤ) (ℓ b / ℓ v),
            {y : Fin s → ℕ // A' (fun i ↦ (y i : ℤ)) = b - (m : ℤ) • v} :=
        { toFun := fun ⟨x, hx⟩ ↦
            ⟨⟨(x (Fin.last s) : ℤ), Finset.mem_Icc.2 ⟨Int.natCast_nonneg _, by
              rw [Int.le_ediv_iff_mul_le hℓv]
              have h1 := congrArg ℓ (hdecomp x)
              rw [hx, map_add, map_zsmul, zsmul_eq_mul, Int.cast_id] at h1
              have h2 := hℓ_nonneg (fun i ↦ x i.castSucc)
              linarith⟩⟩,
              ⟨fun i ↦ x i.castSucc, by
                have := hdecomp x; rw [hx] at this; exact eq_sub_of_add_eq this.symm⟩⟩
          invFun := fun ⟨⟨m, hm⟩, ⟨y, hy⟩⟩ ↦
            ⟨Fin.snoc (α := fun _ ↦ ℕ) y m.toNat, by
              rw [hdecomp]
              have hm0 : 0 ≤ m := (Finset.mem_Icc.1 hm).1
              have hsnoc_cast :
                  (fun i : Fin s ↦ ((Fin.snoc (α := fun _ ↦ ℕ) y m.toNat i.castSucc : ℕ) : ℤ)) =
                  (fun i : Fin s ↦ (y i : ℤ)) := by ext i; simp
              rw [hsnoc_cast, Fin.snoc_last, Int.toNat_of_nonneg hm0, hy, sub_add_cancel]⟩
          left_inv := fun ⟨x, _⟩ ↦ by
            apply Subtype.ext; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          right_inv := fun ⟨⟨m, hm⟩, ⟨y, _⟩⟩ ↦ by
            have hm0 : 0 ≤ m := (Finset.mem_Icc.1 hm).1
            ext
            · simp [Int.toNat_of_nonneg hm0]
            · simp }
      have : ∀ m : Finset.Icc (0 : ℤ) (ℓ b / ℓ v),
          Finite {y : Fin s → ℕ // A' (fun i ↦ (y i : ℤ)) = b - (m : ℤ) • v} :=
        fun m ↦ finite_vectorPartitionFiber A' ℓ hℓ' (b - (m : ℤ) • v)
      unfold vectorPartitionCount
      simp_rw [ENat.toNat_card]
      rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_attach (Finset.Icc (0 : ℤ) (ℓ b / ℓ v))]
      rfl
    have hstep := sum_ray_piecewiseQuasiPoly (ih A' hℓ') v ℓ hℓv
    rcases hstep with ⟨F, hF⟩
    exact ⟨F, fun b ↦ by rw [hF b]; dsimp only; rw [← hrec b]⟩

/-- **Gordan's Separation Lemma**: if the real extension of `A : ℤ^s →+ ℤ^u` satisfies
`ker(A_ℝ) ∩ ℝ≥0^s = {0}`, then there exists an integer linear functional `ℓ : ℤ^u →+ ℤ` that is
strictly positive on every column `A (Pi.single i 1)` of `A`. -/
theorem exists_pos_linearFunctional_of_pointed {s u : ℕ}
    (A : (Fin s → ℤ) →+ (Fin u → ℤ))
    (hpointed : ∀ x : Fin s → ℝ, (∀ i, 0 ≤ x i) →
      (∀ j, ∑ i, (A (Pi.single i 1) j : ℝ) * x i = 0) → x = 0) :
    ∃ ℓ : (Fin u → ℤ) →+ ℤ, ∀ i : Fin s, 0 < ℓ (A (Pi.single i 1)) := by
  by_cases hs : s = 0
  · subst hs; exact ⟨0, fun i ↦ i.elim0⟩
  let col : Fin s → (Fin u → ℝ) := fun i j ↦ (A (Pi.single i 1) j : ℝ)
  let S : Set (Fin u → ℝ) := Set.range col
  let K : Set (Fin u → ℝ) := convexHull ℝ S
  have hSfin : S.Finite := Set.finite_range col
  have hKcomp : IsCompact K := hSfin.isCompact_convexHull (𝕜 := ℝ)
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hKconv : Convex ℝ K := convex_convexHull ℝ S
  have h0not : (0 : Fin u → ℝ) ∉ K := by
    intro h0
    change (0 : Fin u → ℝ) ∈ convexHull ℝ S at h0
    rw [convexHull_eq] at h0
    obtain ⟨ι, t, w, z, hw0, hw1, hzS, hsum⟩ := h0
    choose idx hidx using fun (a : t) ↦ hzS a.val a.property
    let x : Fin s → ℝ := fun i ↦ ∑ a ∈ t.attach, if idx a = i then w a.val else 0
    have hx0 : ∀ i, 0 ≤ x i := fun i ↦
      Finset.sum_nonneg fun a _ ↦ by
        split_ifs
        · exact hw0 a.val a.property
        · exact le_rfl
    have hAx : ∀ j, ∑ i, (A (Pi.single i 1) j : ℝ) * x i = 0 := by
      intro j
      have h1 : (∑ i, (A (Pi.single i 1) j : ℝ) * x i) =
          ∑ a ∈ t.attach, w a.val * col (idx a) j := by
        simp only [x, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, col]
        ring
      rw [h1]
      have h2 := congrFun hsum j
      simp only [Finset.centerMass, hw1, inv_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, one_mul] at h2
      rw [← h2, ← Finset.sum_attach t]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [hidx a]
    have hxzero := hpointed x hx0 hAx
    have hsum_x : ∑ i : Fin s, x i = 1 := by
      simp only [x]
      rw [Finset.sum_comm]
      calc
        (∑ a ∈ t.attach, ∑ i : Fin s, if idx a = i then w a.val else 0)
            = ∑ a ∈ t.attach, w a.val := Finset.sum_congr rfl fun a _ ↦ by simp
        _ = ∑ a ∈ t, w a := Finset.sum_attach t w
        _ = 1 := hw1
    simp [hxzero] at hsum_x
  obtain ⟨f, r, hfr0, hfrK⟩ := geometric_hahn_banach_point_closed hKconv hKclosed h0not
  have hfi : ∀ i : Fin s, 0 < f (col i) := fun i ↦ by
    have hmem : col i ∈ K := subset_convexHull ℝ S ⟨i, rfl⟩
    have := hfrK (col i) hmem
    rw [map_zero] at hfr0
    linarith
  let hne_img : (Finset.univ.image fun i : Fin s ↦ f (col i)).Nonempty :=
    Finset.image_nonempty.2 ⟨⟨0, Nat.pos_of_ne_zero hs⟩, Finset.mem_univ _⟩
  let δ : ℝ := (Finset.univ.image fun i : Fin s ↦ f (col i)).min' hne_img
  have hδ : 0 < δ := by
    have hmem := Finset.min'_mem (Finset.univ.image fun i : Fin s ↦ f (col i)) hne_img
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
    change 0 < (Finset.univ.image fun i : Fin s ↦ f (col i)).min' hne_img
    rw [← hi]; exact hfi i
  let M : ℝ := 1 + ∑ j : Fin u, ∑ i : Fin s, |col i j|
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ j : Fin u, ∑ i : Fin s, |col i j| :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hq_exists : ∀ j : Fin u, ∃ q : ℚ, |((q : ℝ) - f (Pi.single j 1))| < δ / (2 * M) := by
    intro j
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f (Pi.single j 1) - δ / (2 * M) <
      f (Pi.single j 1) + δ / (2 * M) by linarith [div_pos hδ (by positivity : (0 : ℝ) < 2 * M)])
    refine ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_exists
  let D : ℕ := ∏ j : Fin u, (q j).den
  have hD : 0 < D := Finset.prod_pos fun j _ ↦ (q j).pos
  let c : Fin u → ℤ := fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ)
  have hc_eq : ∀ j : Fin u, (c j : ℝ) = (D : ℝ) * (q j : ℝ) := by
    intro j
    have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul : (q j).den * (D / (q j).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((q j).den : ℝ) ≠ 0 := by positivity
    have hmulR : ((q j).den : ℝ) * ((D / (q j).den : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hmul
    rw [Rat.cast_def]
    simp only [c, Int.cast_mul, Int.cast_natCast]
    calc
      ((q j).num : ℝ) * ((D / (q j).den : ℕ) : ℝ)
          = ((q j).num : ℝ) / ((q j).den : ℝ) *
              (((q j).den : ℝ) * ((D / (q j).den : ℕ) : ℝ)) := by field_simp [hden_ne]
      _ = (D : ℝ) * (((q j).num : ℝ) / ((q j).den : ℝ)) := by rw [hmulR, mul_comm]
  let ℓ : (Fin u → ℤ) →+ ℤ :=
    { toFun := fun y ↦ ∑ j : Fin u, c j * y j
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib] }
  refine ⟨ℓ, fun i ↦ ?_⟩
  have hreal : (0 : ℝ) < (ℓ (A (Pi.single i 1)) : ℝ) := by
    have hcast : (ℓ (A (Pi.single i 1)) : ℝ) = (D : ℝ) * ∑ j : Fin u, (q j : ℝ) * col i j := by
      simp only [ℓ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul, hc_eq,
        Finset.mul_sum, col, mul_assoc]
    rw [hcast]
    refine mul_pos (by positivity) ?_
    have hf_expand : f (col i) = ∑ j : Fin u, f (Pi.single j 1) * col i j := by
      have hvec : col i = ∑ j : Fin u, col i j • Pi.single j (1 : ℝ) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hdiff : |(∑ j : Fin u, (q j : ℝ) * col i j) - f (col i)| ≤ δ / 2 := by
      rw [hf_expand, ← Finset.sum_sub_distrib]
      calc
        |∑ j : Fin u, ((q j : ℝ) * col i j - f (Pi.single j 1) * col i j)|
            ≤ ∑ j : Fin u, |(q j : ℝ) - f (Pi.single j 1)| * |col i j| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun j _ ↦ by rw [← sub_mul, abs_mul]
        _ ≤ ∑ j : Fin u, (δ / (2 * M)) * |col i j| :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (le_of_lt (hq j)) (abs_nonneg _)
        _ = (δ / (2 * M)) * ∑ j : Fin u, |col i j| := by rw [← Finset.mul_sum]
        _ ≤ (δ / (2 * M)) * M := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hle : ∑ j : Fin u, |col i j| ≤ ∑ j : Fin u, ∑ i' : Fin s, |col i' j| :=
                Finset.sum_le_sum fun j _ ↦
                  Finset.single_le_sum (f := fun i' : Fin s ↦ |col i' j|)
                    (fun i' _ ↦ abs_nonneg _) (Finset.mem_univ i)
              linarith
        _ = δ / 2 := by field_simp [hM.ne']
    have hδi : δ ≤ f (col i) :=
      Finset.min'_le _ _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
    have := (abs_le.1 hdiff).1
    linarith
  exact_mod_cast hreal

/-- Extended lattice-point count in `ℕ∞` of the parametric rational polyhedron
`Δ_{A,B}(y) = {(x, z) ∈ ℝ≥0^s × ℝ^{s'} : A₁ x + A₂ z = B y}`, returning `⊤` when the fiber is
infinite (in particular, when the system is not pointed and the polyhedron is unbounded). -/
@[expose]
noncomputable def parametricPolytopeCount {s s' u d : ℕ}
    (A₁ : (Fin s → ℤ) →+ (Fin u → ℤ)) (A₂ : (Fin s' → ℤ) →+ (Fin u → ℤ))
    (B : (Fin d → ℤ) →+ (Fin u → ℤ)) (y : Fin d → ℤ) : ℕ∞ :=
  ENat.card {p : (Fin s → ℕ) × (Fin s' → ℤ) //
    A₁ (fun i ↦ (p.1 i : ℤ)) + A₂ p.2 = B y}

/-- **Parametric Rational Polytope Piecewise Quasi-Polynomiality**:
for any integer linear maps `A₁ : ℤ^s →+ ℤ^u`, `A₂ : ℤ^{s'} →+ ℤ^u`, and `B : ℤ^d →+ ℤ^u` whose
real kernel intersects `ℝ≥0^s × ℝ^{s'}` trivially, every count `parametricPolytopeCount A₁ A₂ B y`
is finite (`≠ ⊤`) and `y ↦ ((parametricPolytopeCount A₁ A₂ B y).toNat : ℚ)` is a piecewise
quasi-polynomial function on `ℤ^d`. -/
theorem parametricPolytopeCount_isPiecewiseQuasiPolynomial {s s' u d : ℕ}
    (A₁ : (Fin s → ℤ) →+ (Fin u → ℤ)) (A₂ : (Fin s' → ℤ) →+ (Fin u → ℤ))
    (B : (Fin d → ℤ) →+ (Fin u → ℤ))
    (hpointed : ∀ (x : Fin s → ℝ) (z : Fin s' → ℝ), (∀ i, 0 ≤ x i) →
      (∀ j, (∑ i, (A₁ (Pi.single i 1) j : ℝ) * x i) +
            (∑ l, (A₂ (Pi.single l 1) j : ℝ) * z l) = 0) →
      x = 0 ∧ z = 0) :
    (∀ y : Fin d → ℤ, parametricPolytopeCount A₁ A₂ B y ≠ ⊤) ∧
      PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial
        (fun y : Fin d → ℤ ↦ ((parametricPolytopeCount A₁ A₂ B y).toNat : ℚ)) := by
  let AQ : Matrix (Fin u) (Fin s') ℚ := fun j l ↦ (A₂ (Pi.single l 1) j : ℚ)
  let A₂Q := AQ.mulVecLin
  have hA₂Q_inj : Function.Injective A₂Q := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hzR := (hpointed 0 (fun l ↦ (z l : ℝ)) (fun _ ↦ le_rfl) (fun j ↦ by
      have hj := congrFun hz j
      change ∑ l, (A₂ (Pi.single l 1) j : ℚ) * z l = 0 at hj
      have hjR : ∑ l : Fin s', (A₂ (Pi.single l 1) j : ℝ) * (z l : ℝ) = 0 := by
        exact_mod_cast hj
      simpa using hjR)).2
    ext l
    have hl : (z l : ℝ) = 0 := by simpa using congrFun hzR l
    exact_mod_cast hl
  obtain ⟨LQ, hLQ⟩ := A₂Q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA₂Q_inj)
  -- Clear the denominator of the rational left inverse to get an integral left multiple.
  let M := LinearMap.toMatrix' LQ
  let D := M.den
  have hD : 0 < D := Nat.pos_of_ne_zero M.den_ne_zero
  let L := M.num.mulVecLin.toAddMonoidHom
  have hLA₂ (z : Fin s' → ℤ) : L (A₂ z) = (D : ℤ) • z := by
    let castQ := Int.castRingHom ℚ
    have hcast : castQ ∘ A₂ z = A₂Q (castQ ∘ z) := by
      ext j
      change (A₂ z j : ℚ) = ∑ l, (A₂ (Pi.single l 1) j : ℚ) * (z l : ℚ)
      rw [Cslib.addMonoidHom_fin_apply A₂ z j, Int.cast_sum]
      simp only [Int.cast_mul]
    have hnum : M.num.map castQ = (D : ℚ) • M := by
      ext i j
      change (M.num i j : ℚ) = D * M i j
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast hD.ne')).mp (M.num_div_den i j)
    ext l
    apply Int.cast_injective (α := ℚ)
    change castQ (M.num.mulVec (A₂ z) l) = castQ ((D : ℤ) * z l)
    rw [castQ.map_mulVec, hnum, Matrix.smul_mulVec, hcast, LinearMap.toMatrix'_mulVec]
    have hleft := DFunLike.congr_fun hLQ (castQ ∘ z)
    change LQ (A₂Q (castQ ∘ z)) = castQ ∘ z at hleft
    rw [hleft]
    simp [castQ]
  let P : (Fin u → ℤ) →+ (Fin u → ℤ) :=
    (D : ℤ) • AddMonoidHom.id _ - A₂.comp L
  have hmem_range_A₂ : ∀ v : Fin u → ℤ,
      (∃ z : Fin s' → ℤ, A₂ z = v) ↔ P v = 0 ∧ ∀ l : Fin s', (D : ℤ) ∣ L v l := by
    intro v
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨?_, fun l ↦ ?_⟩
      · change (D : ℤ) • A₂ z - A₂ (L (A₂ z)) = 0
        rw [hLA₂, map_zsmul, sub_self]
      · simp only [hLA₂, Pi.smul_apply, zsmul_eq_mul]; exact dvd_mul_right _ _
    · rintro ⟨hPv, hdvd⟩
      choose z hz using hdvd
      refine ⟨z, ?_⟩
      have hLz : L v = (D : ℤ) • z := by ext l; simp [hz l]
      have hDv : (D : ℤ) • v = (D : ℤ) • A₂ z := by
        have h0 : (D : ℤ) • v - A₂ (L v) = 0 := hPv
        rw [hLz, map_zsmul] at h0
        exact sub_eq_zero.1 h0
      exact (zsmul_right_injective (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) hDv).symm
  have hA₂_inj : Function.Injective A₂ := by
    intro z₁ z₂ h
    apply zsmul_right_injective (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0)
    simpa only [hLA₂] using congrArg L h
  let PA₁ : (Fin s → ℤ) →+ (Fin u → ℤ) := P.comp A₁
  have hPA₁_pointed : ∀ x : Fin s → ℝ, (∀ i, 0 ≤ x i) →
      (∀ j, ∑ i, (PA₁ (Pi.single i 1) j : ℝ) * x i = 0) → x = 0 := by
    intro x hx0 hsum
    -- Lift a nonnegative kernel vector of the projection to one of the original system.
    let a : Matrix (Fin u) (Fin s) ℝ := fun j i ↦ (A₁ (Pi.single i 1) j : ℝ)
    let b : Matrix (Fin u) (Fin s') ℝ := fun j l ↦ (A₂ (Pi.single l 1) j : ℝ)
    let c : Matrix (Fin s') (Fin s) ℝ := fun l i ↦ (L (A₁ (Pi.single i 1)) l : ℝ)
    have hproj (j i) : (PA₁ (Pi.single i 1) j : ℝ) = ((D : ℝ) • a - b * c) j i := by
      change (((D : ℤ) * A₁ (Pi.single i 1) j - A₂ (L (A₁ (Pi.single i 1))) j : ℤ) : ℝ) =
        (D : ℝ) * a j i - ∑ l, b j l * c l i
      rw [Cslib.addMonoidHom_fin_apply A₂ (L (A₁ (Pi.single i 1))) j]
      push_cast
      rfl
    have hnull : ((D : ℝ) • a - b * c).mulVec x = 0 := by
      ext j
      simpa only [hproj, Matrix.mulVec, dotProduct, Pi.zero_apply] using hsum j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hnull
    have hxD := (hpointed ((D : ℝ) • x) (-(c.mulVec x))
      (fun i ↦ mul_nonneg (by positivity) (hx0 i)) (fun j ↦ by
        change a.mulVec ((D : ℝ) • x) j + b.mulVec (-(c.mulVec x)) j = 0
        rw [Matrix.mulVec_smul, Matrix.mulVec_neg, hnull]
        simp)).1
    ext i
    exact (mul_eq_zero.1 (congrFun hxD i)).resolve_left (by positivity : (D : ℝ) ≠ 0)
  obtain ⟨ℓ, hℓ⟩ := exists_pos_linearFunctional_of_pointed PA₁ hPA₁_pointed
  let DPA₁ : (Fin s → ℤ) →+ (Fin u → ℤ) :=
    (D : ℤ) • PA₁
  have hℓD : ∀ i : Fin s, 0 < ℓ (DPA₁ (Pi.single i 1)) := fun i ↦ by
    change 0 < ℓ ((D : ℤ) • PA₁ (Pi.single i 1))
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    exact mul_pos (by positivity) (hℓ i)
  have hDPA₁_pq := (vectorPartitionCount_isPiecewiseQuasiPolynomial DPA₁ ℓ hℓD).2
  let rVec (r : Fin s → Fin D) : Fin s → ℤ := fun i ↦ (r i : ℤ)
  let admissible (r : Fin s → Fin D) (y : Fin d → ℤ) :=
    ∀ l : Fin s', (D : ℤ) ∣ L (B y - A₁ (rVec r)) l
  let residueCount (r : Fin s → Fin D) (y : Fin d → ℤ) : ℚ :=
    if admissible r y then ((vectorPartitionCount DPA₁ (P (B y - A₁ (rVec r)))).toNat : ℚ) else 0
  have hcount_eq (y : Fin d → ℤ) :
      parametricPolytopeCount A₁ A₂ B y ≠ ⊤ ∧
        ((parametricPolytopeCount A₁ A₂ B y).toNat : ℚ) = ∑ r, residueCount r y := by
    classical
    let e₁ : {p : (Fin s → ℕ) × (Fin s' → ℤ) // A₁ (fun i ↦ (p.1 i : ℤ)) + A₂ p.2 = B y} ≃
        {x : Fin s → ℕ // P (B y - A₁ (fun i ↦ (x i : ℤ))) = 0 ∧
          ∀ l : Fin s', (D : ℤ) ∣ L (B y - A₁ (fun i ↦ (x i : ℤ))) l} :=
      { toFun := fun ⟨⟨x, z⟩, hxz⟩ ↦ ⟨x, (hmem_range_A₂ _).1 ⟨z, eq_sub_of_add_eq' hxz⟩⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨⟨x, ((hmem_range_A₂ _).2 hx).choose⟩,
            add_eq_of_eq_sub' ((hmem_range_A₂ _).2 hx).choose_spec⟩
        left_inv := fun ⟨⟨x, z⟩, hxz⟩ ↦ by
          apply Subtype.ext; refine Prod.ext rfl ?_; apply hA₂_inj
          have hs := ((hmem_range_A₂ _).2 ((hmem_range_A₂ _).1
            ⟨z, eq_sub_of_add_eq' hxz⟩)).choose_spec
          exact hs.trans (eq_sub_of_add_eq' hxz).symm
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext rfl }
    -- Separate the quotient vector from the residues. Adding D times a vector changes
    -- the projected equation by D times its image and preserves the divisibility test.
    let : NeZero D := ⟨hD.ne'⟩
    let goodR := {r // admissible r y}
    let quotientFiber (r : Fin s → Fin D) (q : Fin s → ℕ) :=
      DPA₁ (fun i ↦ (q i : ℤ)) = P (B y - A₁ (rVec r))
    let combine : ((Fin s → ℕ) × (Fin s → Fin D)) ≃ (Fin s → ℕ) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
        (Equiv.piCongrRight fun _ ↦ (Nat.divModEquiv D).symm)
    let pack : (Σ r : goodR, {q // quotientFiber r q}) ≃
        {p : (Fin s → ℕ) × (Fin s → Fin D) // quotientFiber p.2 p.1 ∧ admissible p.2 y} :=
      { toFun := fun ⟨r, q⟩ ↦ ⟨(q, r), q.property, r.property⟩
        invFun := fun ⟨(q, r), hq, hr⟩ ↦ ⟨⟨r, hr⟩, q, hq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e₂ := combine.subtypeEquiv (p := fun p ↦ quotientFiber p.2 p.1 ∧ admissible p.2 y)
      (q := fun x ↦ P (B y - A₁ (fun i ↦ (x i : ℤ))) = 0 ∧
        ∀ l : Fin s', (D : ℤ) ∣ L (B y - A₁ (fun i ↦ (x i : ℤ))) l) (by
        rintro ⟨q, r⟩
        have hsplit : (fun i ↦ (combine (q, r) i : ℤ)) =
            (D : ℤ) • (fun i ↦ (q i : ℤ)) + rVec r := by
          ext i
          change ((q i * D + (r i).val : ℕ) : ℤ) = D * (q i : ℤ) + (r i).val
          push_cast
          rw [mul_comm]
        have hsub : B y - A₁ (fun i ↦ (combine (q, r) i : ℤ)) =
            B y - A₁ (rVec r) - (D : ℤ) • A₁ (fun i ↦ (q i : ℤ)) := by
          rw [hsplit, map_add, map_zsmul]; abel
        rw [hsub, map_sub, map_zsmul, sub_eq_zero]
        refine and_congr eq_comm (forall_congr' fun l ↦ ?_)
        rw [map_sub L (B y - A₁ (rVec r)), map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul,
          Int.cast_id]
        exact (dvd_sub_left (dvd_mul_right (D : ℤ) _)).symm)
    have : ∀ r : goodR, Finite {q // quotientFiber r q} :=
      fun r ↦ finite_vectorPartitionFiber DPA₁ ℓ hℓD _
    have hfin : Finite {p : (Fin s → ℕ) × (Fin s' → ℤ) //
        A₁ (fun i ↦ (p.1 i : ℤ)) + A₂ p.2 = B y} :=
      Finite.of_equiv _ (e₁.trans (pack.trans e₂).symm).symm
    refine ⟨(ENat.card_lt_top.mpr hfin).ne, ?_⟩
    dsimp only [residueCount, admissible]
    norm_cast
    unfold parametricPolytopeCount vectorPartitionCount
    simp_rw [ENat.toNat_card]
    rw [Nat.card_congr (e₁.trans (pack.trans e₂).symm), Nat.card_sigma]
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subtype
    intro r
    simp [admissible]
  refine ⟨fun y ↦ (hcount_eq y).1, ?_⟩
  simp_rw [fun y ↦ (hcount_eq y).2]
  apply PiecewiseQuasiPolynomial.isPiecewiseQuasiPolynomial_sum
  intro r _
  have hcomp := PiecewiseQuasiPolynomial.isPiecewiseQuasiPolynomial_compAffine
    hDPA₁_pq (P.comp B) (-P (A₁ (rVec r)))
  let pred : (Fin d → ZMod D) → Prop := fun z ↦
    ∀ l : Fin s',
      (∑ i : Fin d, ((L (B (Pi.single i 1)) l : ℤ) : ZMod D) * z i) -
        ((L (A₁ (rVec r)) l : ℤ) : ZMod D) = 0
  classical
  have hind := PiecewiseQuasiPolynomial.isPiecewiseQuasiPolynomial_mulPeriodicIndicator
    hD pred hcomp
  rcases hind with ⟨F, hF⟩
  refine ⟨F, fun y ↦ ?_⟩
  rw [hF y]
  have hpred_iff : pred (fun i ↦ (y i : ZMod D)) ↔
      ∀ l : Fin s', (D : ℤ) ∣ L (B y - A₁ (rVec r)) l := by
    refine forall_congr' fun l ↦ ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hLB : L (B y - A₁ (rVec r)) l =
        (∑ i : Fin d, L (B (Pi.single i 1)) l * y i) - L (A₁ (rVec r)) l := by
      rw [map_sub, Pi.sub_apply]
      congr 1
      exact Cslib.addMonoidHom_fin_apply (L.comp B) y l
    rw [hLB]; push_cast; rfl
  have hPsub : P (B y) + -P (A₁ (rVec r)) = P (B y - A₁ (rVec r)) := by
    rw [map_sub, sub_eq_add_neg]
  simp only [residueCount, admissible, AddMonoidHom.comp_apply, hPsub, hpred_iff]

end VectorPartition

end Cslib.Complexity.Polyhedra
