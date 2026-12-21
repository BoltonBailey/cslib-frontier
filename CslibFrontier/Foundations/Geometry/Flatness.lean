/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khinchin's Flatness Theorem

This module gives a self-contained classical existence proof of Khinchin's flatness theorem
([Khinchin1948]; inspected secondary formulation in [CodenottiHallHofscheier2021, Section 1]):
every compact convex set `K ⊆ ℝⁿ` (`n ≥ 1`) disjoint from the standard integer lattice `ℤⁿ` admits
a nonzero integer direction `w ∈ ℤⁿ \ {0}` along which `K` has lattice width at most an explicit
dimension-only constant `flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`.

The proof combines:
1. unimodular completion of primitive integer vectors to `GL_n(ℤ)` by induction on dimension;
2. Minkowski's first theorem in the supremum norm
   (`ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow`);
3. an inductive primal–dual transference bound for lattice holes in `A(ℤⁿ)` (`A ∈ GL_n(ℝ)`); and
4. a maximum-volume simplex sandwich after thickening nonempty `K` to a full-dimensional
   lattice-free compact convex set.

## Scope and comparison with the literature

* **Bound scale.** `flatnessConst n` is an explicit elementary dimension-only bound that grows
  factorially in `n` (`2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`), sufficient for fixed-dimension
  flatness applications but far larger than modern polynomial and near-linear bounds; compare
  [ReisRothvoss2023, Corollary 9], which under the same lattice-free condition `K ∩ ℤⁿ = ∅` for
  convex bodies `K ⊆ ℝⁿ` bounds the number of intersecting integer hyperplanes `⟨c, x⟩ = δ`
  (`δ ∈ ℤ`) by `O(n log² (2n))`.
* **Compact convex sets.** Unlike formulations restricted to convex bodies (compact convex sets
  with nonempty interior), `khinchin_flatness` applies to every compact convex set `K ⊆ ℝⁿ`
  disjoint from `ℤⁿ` in positive dimension `n ≥ 1`, including empty and lower-dimensional compact
  convex sets.
* **Classical proof.** The proof is non-constructive: it relies on classical choice, compactness
  extrema, and Minkowski's theorem, and uses only standard Lean axioms.

## Main definitions

* `Cslib.Geometry.intLattice`: the standard integer lattice `ℤⁿ` embedded in `ℝⁿ`.
* `Cslib.Geometry.flatnessConst`: explicit dimension-only flatness bound
  `2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`.

## Main results

* `Cslib.Geometry.khinchin_flatness`: Khinchin's flatness theorem for compact convex lattice-free
  sets in `ℝⁿ` (`n ≥ 1`).

## References

* [A. Ya. Khinchin, *A quantitative formulation of the approximation theory of
  Kronecker*][Khinchin1948] (Izv. Akad. Nauk SSSR Ser. Mat. 12(2), 113–122, 1948).
* [G. Codenotti, T. Hall, and J. Hofscheier, *Generalised Flatness Constants: A Framework Applied
  in Dimension 2*][CodenottiHallHofscheier2021], Section 1 (arXiv:2110.02770v1, p. 1).
* [V. Reis and T. Rothvoss, *The Subspace Flatness Conjecture and Faster Integer
  Programming*][ReisRothvoss2023], Corollary 9.
-/

public section

namespace Cslib.Geometry

open Set MeasureTheory
open scoped Matrix Pointwise

/-- The standard integer lattice `ℤⁿ` embedded in `ℝⁿ`. -/
@[expose] def intLattice (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, ∃ k : ℤ, x i = (k : ℝ)}

/-- Explicit flatness constant `flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`. -/
@[expose] def flatnessConst (n : ℕ) : ℕ :=
  2 * n ^ 2 * (n + 1) * 2 ^ (n - 1) * (n - 1).factorial

private lemma isClosed_intLattice (n : ℕ) : IsClosed (intLattice n) :=
  (show intLattice n = Set.univ.pi fun _ : Fin n => Set.range (Int.cast : ℤ → ℝ) from
    Set.ext fun x => by simp [intLattice, Set.mem_pi, eq_comm]) ▸
    isClosed_set_pi fun _ _ => Int.isClosedEmbedding_coe_real.isClosed_range

/-! ### Part 1: Primitive integer vectors and unimodular completion -/

/-- An integer vector `v : Fin n → ℤ` is primitive if the gcd of its entries' absolute values
is `1`. -/
private def IsPrimitiveIntVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (v i).natAbs) = 1

/-- Dividing a vector by its positive entry gcd yields a primitive vector. -/
private lemma isPrimitive_div_gcd {n : ℕ} (v : Fin n → ℤ)
    (hg : 1 ≤ Finset.univ.gcd fun i => (v i).natAbs) :
    let g := Finset.univ.gcd fun i => (v i).natAbs
    IsPrimitiveIntVec (fun i => v i / (g : ℤ)) ∧ ∀ i, v i = (g : ℤ) * (v i / (g : ℤ)) := by
  intro g
  have hmul (i : Fin n) : v i = (g : ℤ) * (v i / (g : ℤ)) :=
    (Int.mul_ediv_cancel' (Int.natCast_dvd.2
      (Finset.gcd_dvd (f := fun i => (v i).natAbs) (Finset.mem_univ i)))).symm
  refine ⟨?_, hmul⟩
  have hmul_abs (i : Fin n) : (v i).natAbs = g * (v i / (g : ℤ)).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs (hmul i)
  have hg_eq : g * 1 = g * Finset.univ.gcd (fun i => (v i / (g : ℤ)).natAbs) := by
    have h : Finset.univ.gcd (fun i => g * (v i / (g : ℤ)).natAbs) =
        normalize g * Finset.univ.gcd (fun i => (v i / (g : ℤ)).natAbs) := Finset.gcd_mul_left
    simpa only [← hmul_abs, normalize_eq, mul_one] using h
  exact (Nat.mul_left_cancel (by omega : 0 < g) hg_eq).symm

/-- Every nonzero integer vector `v` is a positive integer multiple of a primitive vector. -/
private lemma exists_primitive_factor {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ (g : ℕ) (v' : Fin n → ℤ),
      1 ≤ g ∧ IsPrimitiveIntVec v' ∧ (∀ i, v i = (g : ℤ) * v' i) := by
  let g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun hg0 => hv <| funext fun i =>
    Int.natAbs_eq_zero.1 ((Finset.gcd_eq_zero_iff.1 hg0) i (Finset.mem_univ i))
  obtain ⟨hprim, hmul⟩ := isPrimitive_div_gcd v hg_pos
  exact ⟨g, fun i => v i / (g : ℤ), hg_pos, hprim, hmul⟩

/-- An integer matrix `U` with `IsUnit U.det` has an explicit integer inverse
`U.det • U.adjugate`. -/
private lemma intMatrix_mul_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    U * (U.det • U.adjugate) = 1 ∧ (U.det • U.adjugate) * U = 1 := by
  have hsq : U.det * U.det = 1 := by
    rcases Int.isUnit_iff.1 hU with h1 | h1 <;> simp [h1]
  exact ⟨by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]⟩

/-- Every primitive integer vector `v : Fin n → ℤ` (`n ≥ 1`) is the first column of an integer
unimodular matrix `U ∈ GL_n(ℤ)`. -/
private theorem exists_unimodular_with_first_col :
    ∀ (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℤ), IsPrimitiveIntVec v →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ ∀ i, U i ⟨0, hn⟩ = v i
  | 0, hn, _, _ => by omega
  | 1, _, v, hprim => by
    refine ⟨Matrix.of fun _ _ => v 0, ?_, fun i => congrArg v (Subsingleton.elim 0 i)⟩
    simpa [Matrix.det_fin_one, Int.isUnit_iff_natAbs_eq, IsPrimitiveIntVec] using hprim
  | n + 2, _, v, hprim => by
    let v' : Fin (n + 1) → ℤ := fun i => v i.succ
    let g : ℕ := Finset.univ.gcd fun i => (v' i).natAbs
    have hgcd_split : Nat.gcd (v 0).natAbs g = 1 := by
      rw [IsPrimitiveIntVec, Fin.univ_succ, Finset.gcd_cons, Finset.map_eq_image,
        Finset.gcd_image] at hprim
      exact hprim
    by_cases hg0 : g = 0
    · have hv'0 (i : Fin (n + 1)) : v i.succ = 0 :=
        Int.natAbs_eq_zero.1 ((Finset.gcd_eq_zero_iff.1 hg0) i (Finset.mem_univ i))
      refine ⟨Matrix.diagonal (Fin.cons (v 0) fun _ => 1), ?_,
        Fin.cases (by simp) fun i' => by simp [hv'0 i']⟩
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]
      simpa [Int.isUnit_iff_natAbs_eq, hg0] using hgcd_split
    · obtain ⟨hprim'', hmul⟩ := isPrimitive_div_gcd v' (by omega)
      obtain ⟨U', hU'det, hU'col⟩ :=
        exists_unimodular_with_first_col (n + 1) (Nat.succ_pos n) (fun i => v' i / g) hprim''
      let a : ℤ := Int.gcdA (v 0) g
      let b : ℤ := Int.gcdB (v 0) g
      have hbez : v 0 * a + (g : ℤ) * b = 1 := by
        simpa [Int.gcd, hgcd_split] using (Int.gcd_eq_gcd_ab (v 0) g).symm
      let e₁ : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr (by omega))
      let e₂ : Fin 2 ⊕ Fin n ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr (by omega))
      let U₁ := Matrix.reindex e₁ e₁ (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 U')
      let U₂ := Matrix.reindex e₂ e₂
        (Matrix.fromBlocks !![v 0, -b; (g : ℤ), a] 0 0 (1 : Matrix (Fin n) (Fin n) ℤ))
      have he₁0 : e₁.symm 0 = .inl 0 := e₁.symm_apply_eq.2 (Fin.ext (by simp [e₁]))
      have he₁s (i : Fin (n + 1)) : e₁.symm i.succ = .inr i :=
        e₁.symm_apply_eq.2 (Fin.ext (by simp [e₁]))
      have he₁1 : e₁.symm 1 = .inr 0 := he₁s 0
      have he₂0 : e₂.symm 0 = .inl 0 := e₂.symm_apply_eq.2 (Fin.ext (by simp [e₂]))
      have he₂1 : e₂.symm 1 = .inl 1 := e₂.symm_apply_eq.2 (Fin.ext (by simp [e₂]))
      have he₂s (k : Fin n) : e₂.symm k.succ.succ = .inr k :=
        e₂.symm_apply_eq.2 (Fin.ext (by simp [e₂]))
      refine ⟨U₁ * U₂, ?_, fun i => ?_⟩
      · rw [Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_reindex_self,
          Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
          Matrix.det_one, Matrix.det_fin_two]
        simpa [sub_neg_eq_add, mul_comm b, hbez] using hU'det
      · simp only [Fin.mk_zero]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [U₁, U₂, Matrix.reindex_apply, he₁0, he₁1, he₁s, he₂0, he₂s]
        · dsimp only [v'] at hmul
          rw [hmul i', mul_comm (g : ℤ), ← hU'col i']
          simp [U₁, U₂, Matrix.reindex_apply, he₁0, he₁1, he₁s, he₂0, he₂1, he₂s]

/-! ### Part 2: Minkowski's short integer vector via `ZLattice` -/

/-- **Minkowski's short integer vector lemma** in the supremum norm: for any nonsingular real
matrix `A ∈ GL_n(ℝ)` (`n ≥ 1`), there exists `v ∈ ℤⁿ \ {0}` such that
`‖A v‖_∞ ≤ |det A|^(1/n)`. Derived from `ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow`. -/
private theorem exists_short_int_vec_of_det_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      ∀ i : Fin n, |(A.mulVec fun j => (v j : ℝ)) i| ≤ |A.det| ^ ((n : ℝ)⁻¹) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' A
  let e := LinearMap.equivOfDetNeZero f (by simpa [f, Matrix.det_mulVecLin] using hdet)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map e
  let L : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range b)
  have hcov : ZLattice.covolume L volume = |A.det| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b _),
      Measure.real, ZSpan.volume_fundamentalDomain b, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hmat : Matrix.of b = Aᵀ := by
      ext j i
      simp [b, e, f, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hmat, Matrix.det_transpose]
  obtain ⟨x, hxL, hx_ne, hx_norm⟩ := ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow L
  rw [hcov, Fintype.card_fin] at hx_norm
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL
  have hsum_eq : (∑ j : Fin n, v j • b j) = A.mulVec (fun j => (v j : ℝ)) := by
    ext i
    simp [b, e, f, Matrix.mulVec, dotProduct, Pi.basisFun_apply, zsmul_eq_mul, mul_comm]
  refine ⟨v, fun h0 => hx_ne (by simp [h0]), fun i => ?_⟩
  rw [← hsum_eq]
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (∑ j : Fin n, v j • b j) i).trans hx_norm

/-! ### Part 3: Dual short vector of a lattice hole (transference by induction on `n`) -/

/-- Base case (`n = 1`) of the lattice-hole dual transference lemma. -/
private theorem exists_dual_short_vec_of_hole_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hdet : A.det ≠ 0)
    (p₀ : Fin 1 → ℝ) {r : ℝ} (hr : 0 < r)
    (hhole : ∀ z : Fin 1 → ℤ, ∃ i : Fin 1, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i|) :
    ∃ w : Fin 1 → ℤ, w ≠ 0 ∧
      ∀ i : Fin 1, |((A⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) i| ≤ 1 / r := by
  have ha_ne : A 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
  let m : ℤ := round (p₀ 0 / A 0 0)
  obtain ⟨i, hi⟩ := hhole (fun _ => m)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hdiff : (A.mulVec (fun _ => (m : ℝ)) - p₀) 0 =
      -(A 0 0 * ((p₀ 0 / A 0 0) - (m : ℝ))) := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    field_simp [ha_ne]
    ring
  rw [hdiff, abs_neg, abs_mul] at hi
  have ha_gt : 2 * r < |A 0 0| := by
    have := abs_sub_round (p₀ 0 / A 0 0)
    nlinarith [abs_pos.2 ha_ne]
  have hinv_eq : (A⁻¹) 0 0 = (A 0 0)⁻¹ := by
    have h00 := congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
    exact eq_inv_of_mul_eq_one_right h00
  refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
    Int.cast_one, mul_one, hinv_eq, abs_inv, one_div]
  exact (inv_le_inv₀ (abs_pos.2 ha_ne) hr).2 (by linarith)

/-- Projection step for `exists_dual_short_vec_of_hole`: given a nonsingular basis `A'` whose
first column `u` satisfies `0 < |u i₀| < r / 2` and maximizes `|u i|` at `i₀`, and a lattice hole
of radius `r` around `p₀`, the projected `(n + 1) × (n + 1)` lattice `B` is nonsingular and has a
hole of radius `r / 2` around `π p₀`. -/
private lemma projected_lattice_hole {n : ℕ} {A' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA'_det : A'.det ≠ 0) {p₀ : Fin (n + 2) → ℝ} {r : ℝ} {i₀ : Fin (n + 2)}
    (hu_max : ∀ i, |A' i 0| ≤ |A' i₀ 0|) (hu_pos : 0 < |A' i₀ 0|) (hu_lt : |A' i₀ 0| < r / 2)
    (hhole : ∀ z : Fin (n + 2) → ℤ,
      ∃ i : Fin (n + 2), r < |(A'.mulVec (fun j => (z j : ℝ)) - p₀) i|) :
    let u : Fin (n + 2) → ℝ := fun i => A' i 0
    let π : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun x k =>
      x (i₀.succAbove k) - (u (i₀.succAbove k) / u i₀) * x i₀
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun k j => π (fun i => A' i j.succ) k
    B.det ≠ 0 ∧
      ∀ z_bar : Fin (n + 1) → ℤ,
        ∃ k : Fin (n + 1), r / 2 < |(B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k| := by
  intro u π B
  have hu_ne : u i₀ ≠ 0 := abs_pos.1 hu_pos
  have hratio_le (k : Fin (n + 1)) : |u (i₀.succAbove k) / u i₀| ≤ 1 :=
    (abs_div (u (i₀.succAbove k)) (u i₀)).symm ▸ (div_le_one hu_pos).2 (hu_max _)
  have hπ_lin (z : Fin (n + 1) → ℝ) : B.mulVec z = π (A'.mulVec (Fin.cons 0 z)) := by
    ext k
    sum_ring [B, π, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
  refine ⟨?_, ?_⟩
  · refine ((Matrix.isUnit_iff_isUnit_det B).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)).ne_zero
    intro z₁ z₂ hz
    have hz0 : π (A'.mulVec (Fin.cons 0 (z₁ - z₂))) = 0 := by
      rw [← hπ_lin, Matrix.mulVec_sub, hz, sub_self]
    let lam : ℝ := (A'.mulVec (Fin.cons 0 (z₁ - z₂))) i₀ / u i₀
    have hcons : Fin.cons (α := fun _ => ℝ) 0 (z₁ - z₂) =
        Fin.cons (α := fun _ => ℝ) lam (fun _ => 0) :=
      Matrix.mulVec_injective_of_det_ne_zero hA'_det <| funext fun i => by
        have hAu : A'.mulVec (Fin.cons (α := fun _ => ℝ) lam (fun _ => 0)) i = lam * u i := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, mul_comm]
        rw [hAu]
        by_cases hi : i = i₀
        · subst hi
          exact (div_mul_cancel₀ _ hu_ne).symm
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          dsimp only [lam]
          rw [sub_eq_zero.1 (congrFun hz0 k)]
          ring
    exact sub_eq_zero.1 (funext fun j => by simpa using congrFun hcons j.succ)
  · intro z_bar
    let x : Fin (n + 2) → ℝ := A'.mulVec (Fin.cons 0 (fun j => (z_bar j : ℝ))) - p₀
    let m : ℤ := round (-x i₀ / u i₀)
    have hxi₀ : |x i₀ + (m : ℝ) * u i₀| ≤ |u i₀| / 2 := by
      have h1 : x i₀ + (m : ℝ) * u i₀ = -(u i₀ * ((-x i₀ / u i₀) - (m : ℝ))) := by
        field_simp [hu_ne]
        ring
      rw [h1, abs_neg, abs_mul]
      nlinarith [abs_sub_round (-x i₀ / u i₀), abs_nonneg (u i₀)]
    let z : Fin (n + 2) → ℤ := Fin.cons m z_bar
    obtain ⟨i, hi⟩ := hhole z
    have hAz_eq : A'.mulVec (fun j => (z j : ℝ)) - p₀ = x + (m : ℝ) • u := by
      ext l
      simp only [x, z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, u]
      ring
    rw [hAz_eq] at hi
    have hi_ne : i ≠ i₀ := fun heq => by
      subst heq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi_ne
    refine ⟨k, ?_⟩
    have hcoord : (x + (m : ℝ) • u) (i₀.succAbove k) =
        (B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k +
          (u (i₀.succAbove k) / u i₀) * (x i₀ + (m : ℝ) * u i₀) := by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, congrFun (hπ_lin _) k,
        π, x]
      field_simp [hu_ne]
      ring
    rw [hcoord] at hi
    have htri := abs_add_le ((B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k)
      ((u (i₀.succAbove k) / u i₀) * (x i₀ + (m : ℝ) * u i₀))
    rw [abs_mul] at htri
    nlinarith [hratio_le k, hxi₀, abs_nonneg (x i₀ + (m : ℝ) * u i₀)]

/-- Dual lifting step for `exists_dual_short_vec_of_hole`: lifting a dual vector `w_bar` of the
projected basis `B` to `w' = Fin.cons 0 w_bar` yields a dual vector of `A'` whose supremum norm
increases by at most a factor of `n + 1`. -/
private lemma lift_projected_dual_vec {n : ℕ} {A' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA'_det : A'.det ≠ 0) {i₀ : Fin (n + 2)}
    (hu_max : ∀ i, |A' i 0| ≤ |A' i₀ 0|) (hu_pos : 0 < |A' i₀ 0|)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB_det : B.det ≠ 0)
    (hB_def : B = Matrix.of fun k j =>
      A' (i₀.succAbove k) j.succ - (A' (i₀.succAbove k) 0 / A' i₀ 0) * A' i₀ j.succ)
    (w_bar : Fin (n + 1) → ℤ) {M : ℝ} (hM : 0 ≤ M)
    (hw_bar_le : ∀ k : Fin (n + 1), |((B⁻¹)ᵀ.mulVec fun j => (w_bar j : ℝ)) k| ≤ M) :
    ∀ i : Fin (n + 2),
      |((A'⁻¹)ᵀ.mulVec fun j => (Fin.cons (α := fun _ => ℤ) 0 w_bar j : ℝ)) i| ≤
        ((n + 1 : ℕ) : ℝ) * M := by
  have hu_ne : A' i₀ 0 ≠ 0 := abs_pos.1 hu_pos
  have hratio_le (k : Fin (n + 1)) : |A' (i₀.succAbove k) 0 / A' i₀ 0| ≤ 1 := by
    rw [abs_div, div_le_one hu_pos]
    exact hu_max _
  let y_bar : Fin (n + 1) → ℝ := (B⁻¹)ᵀ.mulVec (fun j => (w_bar j : ℝ))
  have hBy_bar : Bᵀ.mulVec y_bar = fun j => (w_bar j : ℝ) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB_det), Matrix.transpose_one,
      Matrix.one_mulVec]
  let y₀ : ℝ := -∑ k : Fin (n + 1), (A' (i₀.succAbove k) 0 / A' i₀ 0) * y_bar k
  let y : Fin (n + 2) → ℝ := i₀.insertNth y₀ y_bar
  have hA'y : A'ᵀ.mulVec y = fun j => (Fin.cons (α := fun _ => ℤ) 0 w_bar j : ℝ) := by
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀]
    simp only [Matrix.transpose_apply, y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero, Int.cast_zero, y₀, mul_neg, Finset.mul_sum]
      have hterm (k : Fin (n + 1)) :
          A' i₀ 0 * ((A' (i₀.succAbove k) 0 / A' i₀ 0) * y_bar k) =
            A' (i₀.succAbove k) 0 * y_bar k := by
        field_simp [hu_ne]
      simp_rw [hterm]
      exact neg_add_cancel _
    · simp only [Fin.cons_succ, y₀]
      have hBj := congrFun hBy_bar j'
      rw [Matrix.mulVec, dotProduct] at hBj
      rw [← hBj, hB_def]
      sum_ring [Matrix.transpose_apply, Matrix.of_apply]
  have hy_eq : (A'⁻¹)ᵀ.mulVec (fun j => (Fin.cons (α := fun _ => ℤ) 0 w_bar j : ℝ)) = y := by
    rw [← hA'y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv A' (isUnit_iff_ne_zero.2 hA'_det), Matrix.transpose_one,
      Matrix.one_mulVec]
  intro i
  rw [hy_eq]
  by_cases hi : i = i₀
  · rw [hi]
    simp only [y, Fin.insertNth_apply_same, y₀, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => M) fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    nlinarith [hratio_le k, hw_bar_le k, abs_nonneg (y_bar k)]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [y, Fin.insertNth_apply_succAbove]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
    nlinarith [hw_bar_le k]

/-- **Dual short vector of a lattice hole**: if `p₀ + [-r, r]ⁿ` misses the lattice `A(ℤⁿ)`
(`A ∈ GL_n(ℝ)`, `n ≥ 1`, `r > 0`), then there exists a nonzero integer vector `w ∈ ℤⁿ \ {0}`
with `‖(A⁻¹)ᵀ w‖_∞ ≤ 2^(n - 1) * (n - 1)! / r`. -/
private theorem exists_dual_short_vec_of_hole :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
      ∀ (p₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      (∀ z : Fin n → ℤ, ∃ i : Fin n, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i|) →
      ∃ w : Fin n → ℤ, w ≠ 0 ∧
        ∀ i : Fin n, |((A⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) i| ≤
          ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r
  | 0, hn, _, _, _, _, _, _ => by omega
  | 1, _, A, hdet, p₀, r, hr, hhole => by
    simpa using exists_dual_short_vec_of_hole_one A hdet p₀ hr hhole
  | n + 2, _, A, hdet, p₀, r, hr, hhole => by
    have hdet_pos : 0 < |A.det| := abs_pos.2 hdet
    let t : ℝ := |A.det| ^ (((n + 2 : ℕ) : ℝ)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet_pos _
    by_cases hs_le : t⁻¹ ≤ 2 / r
    · -- Subcase 1: dual lattice already has a short vector of norm ≤ t⁻¹ ≤ 2 / r
      obtain ⟨w, hw_ne, hw_le⟩ := exists_short_int_vec_of_det_ne_zero (Nat.succ_pos _) (A⁻¹)ᵀ
        (by simp [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet])
      have hdual_rpow : |(A⁻¹)ᵀ.det| ^ (((n + 2 : ℕ) : ℝ)⁻¹) = t⁻¹ := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
          Real.inv_rpow hdet_pos.le]
      have h2 : 2 ≤ 2 ^ (n + 1) * (n + 1).factorial :=
        (Nat.le_self_pow (Nat.succ_ne_zero n) 2).trans
          (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      exact ⟨w, hw_ne, fun i => (hdual_rpow ▸ hw_le i).trans
        (hs_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) hr.le))⟩
    · -- Subcase 2: primal lattice has a short primitive vector of norm < r / 2
      push Not at hs_le
      have ht_lt : t < r / 2 := by
        simpa [inv_div] using (inv_lt_inv₀ (inv_pos.2 ht_pos) (by positivity)).2 hs_le
      obtain ⟨v₀, hv₀_ne, hv₀_le⟩ := exists_short_int_vec_of_det_ne_zero (Nat.succ_pos _) A hdet
      obtain ⟨g, v, hg_pos, hv_prim, hv₀_eq⟩ := exists_primitive_factor hv₀_ne
      have hv_le (i : Fin (n + 2)) : |(A.mulVec fun j => (v j : ℝ)) i| < r / 2 := by
        have h1 : (A.mulVec fun j => (v₀ j : ℝ)) i = (g : ℝ) * (A.mulVec fun j => (v j : ℝ)) i := by
          sum_ring [Matrix.mulVec, dotProduct, hv₀_eq, Int.cast_mul, Int.cast_natCast]
        have h2 := hv₀_le i
        rw [h1, abs_mul, Nat.abs_cast] at h2
        nlinarith [abs_nonneg ((A.mulVec fun j => (v j : ℝ)) i),
          (by exact_mod_cast hg_pos : (1 : ℝ) ≤ g)]
      -- Complete `v` to a unimodular matrix `U ∈ GL_{n+2}(ℤ)`
      obtain ⟨U, hU_unit, hU_col⟩ :=
        exists_unimodular_with_first_col (n + 2) (Nat.succ_pos _) v hv_prim
      simp only [Fin.mk_zero] at hU_col
      let Uinv := U.det • U.adjugate
      have hU_inv := intMatrix_mul_inv hU_unit
      let Ur := U.map (Int.castRingHom ℝ)
      let Uinvr := Uinv.map (Int.castRingHom ℝ)
      have hUr_inv1 : Ur * Uinvr = 1 := by
        rw [← Matrix.map_mul, hU_inv.1, Matrix.map_one _ (map_zero _) (map_one _)]
      let A' := A * Ur
      have hA'_det : A'.det ≠ 0 := Matrix.det_mul A Ur ▸ mul_ne_zero hdet
        (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hUr_inv1, Matrix.det_one]))
      have hA'_inv : A'⁻¹ = Uinvr * A⁻¹ := Matrix.inv_eq_right_inv <| by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ur, hUr_inv1, Matrix.one_mul,
          Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)]
      have hu_eq : (fun i => A' i 0) = A.mulVec (fun j => (v j : ℝ)) := funext fun i => by
        simp only [A', Matrix.mul_apply, Matrix.mulVec, dotProduct, Ur, Matrix.map_apply,
          Int.coe_castRingHom, hU_col]
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ (fun i => |A' i 0|) ⟨0, Finset.mem_univ 0⟩
      have hu_i₀_pos : 0 < |A' i₀ 0| := by
        by_contra hle0
        have hu0 : A.mulVec (fun j => (v j : ℝ)) = 0 := hu_eq ▸ funext fun i =>
          abs_nonpos_iff.1 ((hi₀_max i (Finset.mem_univ i)).trans (not_lt.1 hle0))
        have hv0 := Matrix.mulVec_injective_of_det_ne_zero hdet
          (hu0.trans (Matrix.mulVec_zero A).symm)
        exact hv₀_ne (funext fun j => by
          rw [hv₀_eq j, Int.cast_eq_zero.1 (congrFun hv0 j), mul_zero, Pi.zero_apply])
      have hhole_A' (z : Fin (n + 2) → ℤ) : ∃ i, r < |(A'.mulVec (fun j => (z j : ℝ)) - p₀) i| := by
        obtain ⟨i, hi⟩ := hhole (U.mulVec z)
        have hmap : (fun j => ((U.mulVec z j : ℤ) : ℝ)) = Ur.mulVec (fun j => (z j : ℝ)) :=
          funext fun j => by simp [Matrix.mulVec, dotProduct, Ur]
        exact ⟨i, by rwa [hmap, Matrix.mulVec_mulVec] at hi⟩
      obtain ⟨hB_det, hhole_B⟩ :=
        projected_lattice_hole hA'_det (fun i => hi₀_max i (Finset.mem_univ i))
          hu_i₀_pos (congrFun hu_eq i₀ ▸ hv_le i₀) hhole_A'
      -- Apply IH in dimension `n + 1` and lift back to `A`
      obtain ⟨w_bar, hw_bar_ne, hw_bar_le⟩ :=
        exists_dual_short_vec_of_hole (n + 1) (Nat.succ_pos n) _ hB_det _ (r / 2)
          (by positivity) hhole_B
      have hlift := lift_projected_dual_vec hA'_det (fun i => hi₀_max i (Finset.mem_univ i))
        hu_i₀_pos hB_det rfl w_bar (by positivity) hw_bar_le
      let w := Uinvᵀ.mulVec (Fin.cons 0 w_bar)
      have hw_ne : w ≠ 0 := fun hw0 => by
        have hw'0 := congrArg Uᵀ.mulVec hw0
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hU_inv.2, Matrix.transpose_one,
          Matrix.one_mulVec, Matrix.mulVec_zero] at hw'0
        exact hw_bar_ne (funext fun j => by simpa using congrFun hw'0 j.succ)
      have hAw_eq : (A⁻¹)ᵀ.mulVec (fun j => (w j : ℝ)) =
          (A'⁻¹)ᵀ.mulVec (fun j => (Fin.cons (α := fun _ => ℤ) 0 w_bar j : ℝ)) := by
        rw [show (fun j => (w j : ℝ)) =
            Uinvrᵀ.mulVec (fun j => (Fin.cons (α := fun _ => ℤ) 0 w_bar j : ℝ)) from
            funext fun j => by simp [w, Uinvr, Matrix.mulVec, dotProduct],
          Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hA'_inv]
      refine ⟨w, hw_ne, fun i => hAw_eq ▸ (hlift i).trans_eq ?_⟩
      rw [show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega,
        pow_succ, Nat.factorial_succ]
      push_cast
      ring

/-! ### Part 4: Maximum-volume simplex sandwich and Khinchin's Flatness Theorem -/

/-- Thickening a lattice-free nonempty compact convex set `K` by a small `δ > 0` yields a
full-dimensional lattice-free compact convex set containing `K`. -/
private lemma exists_fullDim_thickening {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hK_free : K ∩ intLattice n = ∅) :
    ∃ (K' : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) (δ : ℝ),
      0 < δ ∧ K ⊆ K' ∧ IsCompact K' ∧ Convex ℝ K' ∧ K' ∩ intLattice n = ∅ ∧
      (∀ u : Fin n → ℝ, (∀ i, |u i| ≤ δ) → x₀ + u ∈ K') := by
  obtain ⟨xm, hxm_mem, hxm_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne (Metric.continuous_infDist_pt (intLattice n)).continuousOn
  have hδ0_pos : 0 < Metric.infDist xm (intLattice n) :=
    ((isClosed_intLattice n).notMem_iff_infDist_pos ⟨0, fun _ => ⟨0, by simp⟩⟩).1 fun h =>
      Set.eq_empty_iff_forall_notMem.1 hK_free xm ⟨hxm_mem, h⟩
  let δ : ℝ := Metric.infDist xm (intLattice n) / 2
  have hδ_pos : 0 < δ := by positivity
  let K' : Set (Fin n → ℝ) := K + Metric.closedBall 0 δ
  have hK'_free : K' ∩ intLattice n = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨y, hyK, u, huB, hxy⟩, hxZ⟩ => by
      have hdist : dist y x ≤ δ := by
        rw [← hxy, dist_eq_norm, sub_add_cancel_left, norm_neg]
        simpa [Metric.mem_closedBall, dist_eq_norm] using huB
      have hinf_le := (Metric.infDist_le_dist_of_mem hxZ).trans hdist
      have hinf_ge : Metric.infDist xm (intLattice n) ≤ Metric.infDist y (intLattice n) :=
        hxm_min hyK
      dsimp only [δ] at hinf_le
      linarith
  refine ⟨K', xm, δ, hδ_pos,
    fun x hx => ⟨x, hx, 0, Metric.mem_closedBall_self hδ_pos.le, add_zero x⟩,
    hK_cpt.add (isCompact_closedBall 0 δ), hK_conv.add (convex_closedBall 0 δ), hK'_free,
    fun u hu => ⟨xm, hxm_mem, u, Metric.mem_closedBall.2 ((dist_pi_le_iff hδ_pos.le).2
      fun i => by simpa [Real.dist_eq] using hu i), rfl⟩⟩

/-- Maximum-volume simplex sandwich: every full-dimensional compact convex set `K' ⊆ ℝⁿ` (`n ≥ 1`)
admits a base point `v₀` and a nonsingular matrix `M ∈ GL_n(ℝ)` such that
`v₀ + M (b + [-r, r]ⁿ) ⊆ K' ⊆ v₀ + M [-1, 1]ⁿ`, where `b = (1/(n+1), …, 1/(n+1))` and
`r = 1 / (n * (n + 1))`. -/
private lemma exists_simplex_sandwich {n : ℕ} (hn : 1 ≤ n) {K' : Set (Fin n → ℝ)}
    (hK'_cpt : IsCompact K') (hK'_conv : Convex ℝ K') {x₀ : Fin n → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hball : ∀ u : Fin n → ℝ, (∀ i, |u i| ≤ δ) → x₀ + u ∈ K') :
    ∃ (v₀ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      M.det ≠ 0 ∧
      (∀ x ∈ K', ∀ k : Fin n, |(M⁻¹.mulVec (x - v₀)) k| ≤ 1) ∧
      (∀ u : Fin n → ℝ, (∀ j, |u j| ≤ 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) →
        v₀ + M.mulVec ((fun _ => 1 / ((n + 1 : ℕ) : ℝ)) + u) ∈ K') := by
  let S : Set (Fin (n + 1) → Fin n → ℝ) := Set.univ.pi fun _ => K'
  have hS_cpt : IsCompact S := isCompact_univ_pi fun _ => hK'_cpt
  let Mof : (Fin (n + 1) → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun v =>
    Matrix.of fun i j => v j.succ i - v 0 i
  let F : (Fin (n + 1) → Fin n → ℝ) → ℝ := fun v => |(Mof v).det|
  have hF_cont : Continuous F :=
    continuous_abs.comp (continuous_id.matrix_det.comp
      (continuous_pi fun i => continuous_pi fun j => by
        dsimp only [Mof, Matrix.of_apply]
        fun_prop))
  let v_init : Fin (n + 1) → Fin n → ℝ := Fin.cons x₀ (fun j => x₀ + Pi.single j δ)
  have hv_init_mem : v_init ∈ S := fun k _ =>
    Fin.cases (by simpa [v_init] using hball 0 fun _ => by simp [hδ_pos.le])
      (fun j => hball (Pi.single j δ) fun i => by
        by_cases hij : i = j <;> simp [hij, Pi.single_eq_of_ne, abs_of_pos hδ_pos, hδ_pos.le]) k
  have hF_init : F v_init = δ ^ n := by
    have hM_init : Mof v_init = Matrix.diagonal (fun _ : Fin n => δ) := by
      ext i j
      by_cases hij : i = j <;> simp [Mof, v_init, hij]
    simp [F, hM_init, abs_of_pos (pow_pos hδ_pos n)]
  obtain ⟨v, hv_mem, hv_max⟩ := hS_cpt.exists_isMaxOn ⟨v_init, hv_init_mem⟩ hF_cont.continuousOn
  let M : Matrix (Fin n) (Fin n) ℝ := Mof v
  have hM_det_pos : 0 < |M.det| := lt_of_lt_of_le (pow_pos hδ_pos n) (hF_init ▸ hv_max hv_init_mem)
  have hM_det : M.det ≠ 0 := abs_pos.1 hM_det_pos
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)
  refine ⟨v 0, M, hM_det, ?_, ?_⟩
  · intro x hx k
    let y : Fin n → ℝ := M⁻¹.mulVec (x - v 0)
    have hMy : M.mulVec y = x - v 0 := by
      rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
    let v' : Fin (n + 1) → Fin n → ℝ := fun j => if j = k.succ then x else v j
    have hv'_mem : v' ∈ S := fun j _ => by
      by_cases h : j = k.succ <;> simp [v', h, hx, hv_mem j trivial]
    have hM'_eq : Mof v' = M.updateCol k (fun i => ∑ j : Fin n, y j • M i j) := by
      ext i j
      by_cases hjk : j = k
      · subst hjk
        rw [Matrix.updateCol_self,
          show (∑ l : Fin n, y l • M i l) = (M.mulVec y) i by
            simp [Matrix.mulVec, dotProduct, mul_comm],
          hMy]
        simp [Mof, v', (Fin.succ_ne_zero j).symm]
      · simp [Mof, M, v', hjk, (Fin.succ_ne_zero k).symm]
    have hF' : F v' = |y k| * |M.det| := by
      dsimp only [F]
      rw [hM'_eq, Matrix.det_updateCol_sum, smul_eq_mul, abs_mul]
    have hle : |y k| * |M.det| ≤ |M.det| := hF' ▸ hv_max hv'_mem
    nlinarith
  · intro u hu
    let b : Fin n → ℝ := fun _ => 1 / ((n + 1 : ℕ) : ℝ)
    let r : ℝ := 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
    let w0 : ℝ := 1 - ∑ j : Fin n, (b j + u j)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hw_nonneg (j : Fin n) : 0 ≤ b j + u j := by
      have hr_le : r ≤ 1 / ((n + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity)
        (by nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)])
      linarith [(abs_le.1 (hu j)).1]
    have hsum_le : ∑ j : Fin n, (b j + u j) ≤ 1 := by
      calc ∑ j : Fin n, (b j + u j)
          ≤ ∑ _j : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + r) :=
            Finset.sum_le_sum fun j _ => by linarith [(abs_le.1 (hu j)).2]
        _ = (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) + r) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 := by
            dsimp only [r]
            field_simp
            push_cast
            ring
    let wts : Fin (n + 1) → ℝ := Fin.cons w0 (fun j => b j + u j)
    have hwts_sum : ∑ k : Fin (n + 1), wts k = 1 := by simp [Fin.sum_univ_succ, wts, w0]
    have hcomb_eq : Finset.univ.centerMass wts v = v 0 + M.mulVec (b + u) := by
      rw [Finset.centerMass, hwts_sum, inv_one, one_smul, Fin.sum_univ_succ]
      ext i
      sum_ring [wts, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct, M, Mof, Matrix.of_apply, w0]
    rw [← hcomb_eq]
    exact hK'_conv.centerMass_mem (fun k _ => Fin.cases (sub_nonneg.2 hsum_le) hw_nonneg k)
      (hwts_sum.symm ▸ zero_lt_one) (fun k _ => hv_mem k trivial)

/-- **Khinchin's Flatness Theorem** ([Khinchin1948]; inspected secondary formulation in
[CodenottiHallHofscheier2021, Section 1], arXiv:2110.02770v1, p. 1): for every positive dimension
`n ≥ 1` and every compact convex set `K ⊆ ℝⁿ` disjoint from `ℤⁿ` (`K ∩ intLattice n = ∅`), there
exists a nonzero integer vector `w ∈ ℤⁿ \ {0}` such that `⟨w, x⟩ - ⟨w, y⟩ ≤ flatnessConst n` for
all `x, y ∈ K`, where `flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`.

This states an explicit dimension-only flatness bound for all compact convex lattice-free sets
(including empty and lower-dimensional ones); for asymptotic scale comparison (not a source of this
factorial bound), compare [ReisRothvoss2023, Corollary 9], which under the same disjointness
condition for convex bodies bounds the number of intersecting integer hyperplanes by
`O(n log² (2n))`. -/
theorem khinchin_flatness {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_free : K ∩ intLattice n = ∅) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧
      ∀ x ∈ K, ∀ y ∈ K,
        (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y ≤ (flatnessConst n : ℝ) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨K', x₀, δ, hK'⟩ := exists_fullDim_thickening hK_cpt hK_conv hK_ne hK_free
    obtain ⟨hδ_pos, hK_sub, hK'_cpt, hK'_rest⟩ := hK'
    obtain ⟨hK'_conv, hK'_free, hball⟩ := hK'_rest
    obtain ⟨v₀, M, hM_det, houter, hinner⟩ :=
      exists_simplex_sandwich hn hK'_cpt hK'_conv hδ_pos hball
    have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)
    let b : Fin n → ℝ := fun _ => 1 / ((n + 1 : ℕ) : ℝ)
    let r : ℝ := 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    let A : Matrix (Fin n) (Fin n) ℝ := M⁻¹
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hM_det
    let p₀ : Fin n → ℝ := A.mulVec v₀ + b
    have hhole (z : Fin n → ℤ) : ∃ i, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i| := by
      by_contra hall
      push Not at hall
      have hbu : b + (A.mulVec (fun j => (z j : ℝ)) - p₀) =
          A.mulVec ((fun j => (z j : ℝ)) - v₀) := by
        rw [Matrix.mulVec_sub]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, p₀]
        ring
      have hpt : v₀ + M.mulVec (b + (A.mulVec (fun j => (z j : ℝ)) - p₀)) =
          fun j => (z j : ℝ) := by
        rw [hbu, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
        exact add_sub_cancel _ _
      exact Set.eq_empty_iff_forall_notMem.1 hK'_free _
        ⟨hpt ▸ hinner _ hall, fun j => ⟨z j, rfl⟩⟩
    obtain ⟨w, hw_ne, hw_le⟩ := exists_dual_short_vec_of_hole n hn A hA_det p₀ r hr_pos hhole
    rw [Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)] at hw_le
    refine ⟨w, hw_ne, fun x hx y hy => ?_⟩
    let ux := M⁻¹.mulVec (x - v₀)
    let uy := M⁻¹.mulVec (y - v₀)
    have hdiff : x - y = M.mulVec (ux - uy) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_mul_inv,
        Matrix.one_mulVec, Matrix.one_mulVec, sub_sub_sub_cancel_right]
    rw [← dotProduct_sub, hdiff, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    calc (Mᵀ.mulVec fun i => (w i : ℝ)) ⬝ᵥ (ux - uy)
        ≤ ∑ _i : Fin n, (2 * ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r) :=
          Finset.sum_le_sum fun i _ => by
            have h1 : |(ux - uy) i| ≤ 2 := (abs_sub (ux i) (uy i)).trans
              (by linarith [houter x (hK_sub hx) i, houter y (hK_sub hy) i])
            have h2 := mul_le_mul (hw_le i) h1 (abs_nonneg _) (by positivity)
            exact (le_abs_self _).trans ((abs_mul _ _).le.trans (h2.trans_eq (by ring)))
      _ = (flatnessConst n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            flatnessConst, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
            Nat.cast_one]
          field_simp
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact ⟨Pi.single ⟨0, hn⟩ 1, fun h0 => by simpa using congrFun h0 ⟨0, hn⟩, fun _ hx => hx.elim⟩

end Cslib.Geometry
