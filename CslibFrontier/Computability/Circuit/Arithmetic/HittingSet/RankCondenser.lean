/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.Polynomial.CoeffProd
import CslibFrontier.Tactic.SumRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Folded-Wronskian lossless rank condensers across all characteristics

Over an arbitrary field `F` (of any characteristic) and an element `ω : F` whose powers
`1, ω, …, ω ^ (N - 1)` are pairwise distinct, the `r × N` **folded Wronskian matrix**
`foldedWronskianMatrix ω r N` has `(i, j)` entry `(ω ^ i * X) ^ j ∈ F[X]`.
This construction is a polynomial lossless rank condenser after Forbes and Shpilka
[ForbesShpilka2012, ForbesShpilka2013] and Forbes and Guruswami [ForbesGuruswami2015]
(related to arithmetic PIT and ROABP hitting-set work tracked on `#4693` and `#891`).

Because the proof relies on multiplicative shifts `X ↦ ω ^ i * X` rather than ordinary
derivatives, it requires no characteristic-zero hypothesis: it holds over every field of
characteristic zero (taking `ω = 2`) and over every finite field `𝔽_q` of arbitrary
characteristic `p` with `q > N` (taking `ω` to be a generator of `𝔽_qˣ`).

## Main definitions

* `Cslib.Circuits.Arithmetic.IsLosslessRankCondenser`: a polynomial matrix
  `E : Matrix (Fin r) (Fin N) F[X]` preserves the column rank of every `N × m` matrix over `F`
  of full column rank `m ≤ r` (some `m × m` minor of `E * M` has nonzero determinant in `F[X]`).
* `Cslib.Circuits.Arithmetic.foldedWronskianMatrix`: the `r × N` matrix over `F[X]` with entries
  `C (ω ^ (i * j)) * X ^ j`.
* `Cslib.Circuits.Arithmetic.foldedWronskianPolyMatrix`: the `m × m` folded Wronskian matrix
  `((p k).comp (C (ω ^ i) * X))` of a family of univariate polynomials `p : Fin m → F[X]`.

## Main results

* `Cslib.Circuits.Arithmetic.det_foldedWronskianPolyMatrix_ne_zero`: for any `m` linearly
  independent polynomials `p : Fin m → F[X]` of degree `< N` and any `ω : F` with
  `j ↦ ω ^ j` injective on `Fin N`, the folded Wronskian determinant is nonzero in `F[X]`.
* `Cslib.Circuits.Arithmetic.isLosslessRankCondenser_foldedWronskianMatrix`: the folded
  Wronskian matrix is a lossless rank condenser over any field with such `ω`.
* `Cslib.Circuits.Arithmetic.span_eval_foldedWronskian_eq`: over any field extension
  `emb : F →+* K` with a transcendental element `t : K`, the `r` evaluations of a vector of
  polynomials `P : ι → F[X]` (with `|ι| ≤ r` and degree `< N`) at `ω ^ j * t` span the full
  coefficient span of `P` over `K`.
* `Cslib.Circuits.Arithmetic.injective_two_pow_of_charZero`,
  `Cslib.Circuits.Arithmetic.exists_injective_pow_of_finite`: existence of `ω` in every
  characteristic-zero field and in every finite field of cardinality `> N` (any characteristic).

## References

* [M. A. Forbes, A. Shpilka, *On identity testing of tensors, low-rank recovery and compressed
  sensing*, STOC 2012][ForbesShpilka2012]
* [M. A. Forbes, A. Shpilka, *Quasipolynomial-time identity testing of non-commutative and
  read-once oblivious algebraic branching programs*, FOCS 2013][ForbesShpilka2013]
* [M. A. Forbes, V. Guruswami, *Dimension expanders via rank condensers*,
  RANDOM 2015][ForbesGuruswami2015]
-/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset Matrix Polynomial

variable {F : Type*} [Field F]

/-- A polynomial matrix `E : Matrix (Fin r) (Fin N) F[X]` is a *lossless rank condenser* if for
every `m ≤ r` and every `N × m` matrix `M` over `F` with linearly independent columns, some
`m × m` minor of `E * M` has nonzero determinant in `F[X]`. -/
@[expose] def IsLosslessRankCondenser {r N : ℕ} (E : Matrix (Fin r) (Fin N) F[X]) : Prop :=
  ∀ {m : ℕ} (_hm : m ≤ r) (M : Matrix (Fin N) (Fin m) F),
    LinearIndependent F (fun k : Fin m => fun j : Fin N => M j k) →
    ∃ I : Fin m ↪ Fin r, ((E.submatrix I id) * M.map Polynomial.C).det ≠ 0

/-- The `r × N` **folded Wronskian matrix** over `F[X]` with parameter `ω : F`, having `(i, j)`
entry `(ω ^ i * X) ^ j = C (ω ^ (i * j)) * X ^ j`. -/
@[expose] noncomputable def foldedWronskianMatrix (ω : F) (r N : ℕ) :
    Matrix (Fin r) (Fin N) F[X] :=
  Matrix.of fun i j => Polynomial.C (ω ^ ((i : ℕ) * (j : ℕ))) * Polynomial.X ^ (j : ℕ)

/-- The `m × m` folded Wronskian matrix of a family of univariate polynomials `p : Fin m → F[X]`,
with `(i, k)` entry `(p k).comp (C (ω ^ i) * X)`. -/
@[expose] noncomputable def foldedWronskianPolyMatrix (ω : F) {m : ℕ} (p : Fin m → F[X]) :
    Matrix (Fin m) (Fin m) F[X] :=
  Matrix.of fun i k => (p k).comp (Polynomial.C (ω ^ (i : ℕ)) * Polynomial.X)

/-! ### Polynomial scaling and coefficient helpers -/

private theorem coeff_comp_C_mul_X (p : F[X]) (c : F) (n : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff n = p.coeff n * c ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial k a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs <;> grind

/-! ### Folded Wronskian non-vanishing and rank condensation -/

private theorem det_foldedWronskianPolyMatrix_ne_zero_of_distinct_deg {N m : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    {p : Fin m → F[X]} (hp_ne : ∀ k, p k ≠ 0) (hp_deg : ∀ k, (p k).natDegree < N)
    (hp_inj : Function.Injective fun k => (p k).natDegree) :
    (foldedWronskianPolyMatrix ω p).det ≠ 0 := by
  let d : Fin m → ℕ := fun k => (p k).natDegree
  have hcoeff : (foldedWronskianPolyMatrix ω p).det.coeff (∑ k, d k) =
      (∏ k, (p k).leadingCoeff) * (Matrix.vandermonde (fun k => ω ^ d k))ᵀ.det := by
    rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
    have hterm (σ : Equiv.Perm (Fin m)) :
        (∏ k, foldedWronskianPolyMatrix ω p (σ k) k).coeff (∑ k, d k) =
          (∏ k, (p k).leadingCoeff) * ∏ k, (ω ^ d k) ^ (σ k : ℕ) := by
      rw [coeff_prod_sum_of_natDegree_le univ _ d fun k _ => by
        simpa [foldedWronskianPolyMatrix, Polynomial.natDegree_comp] using
          Nat.mul_le_mul_left (d k)
            ((Polynomial.natDegree_C_mul_le (ω ^ (σ k : ℕ)) (Polynomial.X : F[X])).trans
              Polynomial.natDegree_X_le)]
      simp only [foldedWronskianPolyMatrix, Matrix.of_apply, coeff_comp_C_mul_X, d,
        Polynomial.leadingCoeff, ← pow_mul, mul_comm (σ _ : ℕ), prod_mul_distrib]
    simp_rw [Polynomial.coeff_intCast_mul, hterm]
    sum_ring [Matrix.det_apply', Matrix.transpose_apply, Matrix.vandermonde_apply]
  exact fun h0 => mul_ne_zero
    (prod_ne_zero_iff.2 fun k _ => Polynomial.leadingCoeff_ne_zero.2 (hp_ne k))
    (show (Matrix.vandermonde (fun k => ω ^ d k))ᵀ.det ≠ 0 by
      rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
      exact fun i j h => hp_inj
        (congrArg Fin.val (hω (a₁ := ⟨d i, hp_deg i⟩) (a₂ := ⟨d j, hp_deg j⟩) h)))
    (by rw [← hcoeff, h0, Polynomial.coeff_zero])

/-- **Folded Wronskian determinant non-vanishing** (after [ForbesShpilka2012, ForbesShpilka2013]
and [ForbesGuruswami2015]). Over any field `F` of arbitrary characteristic, if `ω : F` has pairwise
distinct powers `ω ^ 0, …, ω ^ (N - 1)` and `p : Fin m → F[X]` are `F`-linearly independent
polynomials of degree `< N`, then the `m × m` folded Wronskian matrix
`((p k).comp (C (ω ^ i) * X))` has nonzero determinant in `F[X]`. -/
theorem det_foldedWronskianPolyMatrix_ne_zero {N m : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    {p : Fin m → F[X]} (hp_li : LinearIndependent F p)
    (hp_deg : ∀ k, (p k).natDegree < N) :
    (foldedWronskianPolyMatrix ω p).det ≠ 0 := by
  classical
  induction hS : ∑ k, (p k).natDegree using Nat.strong_induction_on generalizing p with
  | ind S ih =>
    by_cases hinj : Function.Injective fun k => (p k).natDegree
    · exact det_foldedWronskianPolyMatrix_ne_zero_of_distinct_deg hω hp_li.ne_zero hp_deg hinj
    · obtain ⟨j, k, hdeq, hjk⟩ : ∃ j k, (p j).natDegree = (p k).natDegree ∧ j ≠ k := by
        simpa [Function.Injective] using hinj
      let c : F := (p k).leadingCoeff / (p j).leadingCoeff
      let p' : Fin m → F[X] := Function.update p k (p k - c • p j)
      have hli' : LinearIndependent F p' := Fintype.linearIndependent_iff.2 fun g hg => by
        have h0 := Fintype.linearIndependent_iff.1 hp_li
          (fun i => g i - if i = j then g k * c else 0) <| by
          rw [← hg, Finset.sum_apply_update_eq_add_sub_of_mem (mem_univ k) (fun i x => g i • x)]
          simp only [sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ,
            ↓reduceIte, smul_sub, mul_smul]
          abel
        exact fun i => by simpa [show g k = 0 by simpa [hjk.symm] using h0 k] using h0 i
      have hpk : (p' k).natDegree < (p k).natDegree := lt_of_le_of_ne
        (by
          simpa only [p', Function.update_self] using (Polynomial.natDegree_sub_le _ _).trans
            (max_le le_rfl ((Polynomial.natDegree_smul_le _ _).trans hdeq.le)))
        fun heq => Polynomial.leadingCoeff_ne_zero.2 (hli'.ne_zero k) <| by
          rw [Polynomial.leadingCoeff, heq, show p' k = p k - c • p j from Function.update_self ..,
            Polynomial.coeff_sub, Polynomial.coeff_natDegree, ← hdeq]
          simp [Polynomial.smul_eq_C_mul, c,
            div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 (hp_li.ne_zero j))]
      have hdet : (foldedWronskianPolyMatrix ω p').det = (foldedWronskianPolyMatrix ω p).det := by
        rw [← Matrix.det_updateCol_add_smul_self (foldedWronskianPolyMatrix ω p) hjk.symm
          (-Polynomial.C c)]
        refine congrArg Matrix.det <| Matrix.ext fun i l => ?_
        rcases eq_or_ne l k with rfl | hlk
        · simp [foldedWronskianPolyMatrix, p', Polynomial.smul_eq_C_mul, sub_eq_add_neg, add_comm]
        · simp [foldedWronskianPolyMatrix, p', hlk]
      exact hdet ▸ ih _ (hS ▸ sum_lt_sum
        (fun i _ => by rcases eq_or_ne i k with rfl | h <;> [exact hpk.le; simp [p', h]])
        ⟨k, mem_univ k, hpk⟩) hli' (fun i => by
        rcases eq_or_ne i k with rfl | h <;> [exact hpk.trans (hp_deg i); simp [p', h, hp_deg i]])
        rfl

/-- Multiplication of a submatrix of `foldedWronskianMatrix` with `M.map C` equals
`foldedWronskianPolyMatrix` applied to the column polynomials of `M`. -/
theorem foldedWronskianMatrix_submatrix_mul (ω : F) {r N m : ℕ} (hm : m ≤ r)
    (M : Matrix (Fin N) (Fin m) F) :
    (foldedWronskianMatrix ω r N).submatrix (Fin.castLE hm) id * M.map Polynomial.C =
      foldedWronskianPolyMatrix ω
        (fun k => ∑ j : Fin N, Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
    foldedWronskianMatrix, foldedWronskianPolyMatrix, Matrix.of_apply,
    ← Polynomial.coe_compRingHom_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Polynomial.coe_compRingHom_apply, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, map_pow, pow_mul, Fin.val_castLE]
    ring

/-- **The folded Wronskian matrix is a lossless rank condenser across all characteristics**
(after [ForbesShpilka2012, ForbesShpilka2013] and [ForbesGuruswami2015]). -/
theorem isLosslessRankCondenser_foldedWronskianMatrix {r N : ℕ} {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ))) :
    IsLosslessRankCondenser (foldedWronskianMatrix ω r N) := fun hm M hM => by
  refine ⟨Fin.castLEEmb hm, ?_⟩
  rw [Fin.coe_castLEEmb, foldedWronskianMatrix_submatrix_mul ω hm M]
  let p : Fin _ → F[X] := fun k => ∑ j : Fin N, Polynomial.C (M j k) * Polynomial.X ^ (j : ℕ)
  have hp_li : LinearIndependent F p := Fintype.linearIndependent_iff.2 fun g hg =>
    Fintype.linearIndependent_iff.1 hM g (funext fun j => by
      simpa [p, Fin.val_inj, Polynomial.smul_eq_C_mul] using
        congrArg (fun q : F[X] => q.coeff (j : ℕ)) hg)
  exact det_foldedWronskianPolyMatrix_ne_zero hω hp_li fun k => not_le.1 fun h =>
    Polynomial.leadingCoeff_ne_zero.2 (hp_li.ne_zero k) <| by
      rw [Polynomial.leadingCoeff]
      simp [p, show ∀ j : Fin N, (p k).natDegree ≠ j from fun j => ne_of_gt (j.isLt.trans_le h)]

/-! ### Span preservation under transcendental folded-Wronskian evaluations -/

/-- Helper extracting the `m` linearly independent degree-`< N` coordinate polynomials from a
polynomial tuple `P : ι → F[X]` with respect to a basis `B` of its coefficient span `V`. -/
private theorem exists_basis_poly_decomp {ι : Type*} [Finite ι] {N : ℕ}
    (P : ι → F[X]) (hP : ∀ a, (P a).natDegree < N) :
    let V : Submodule F (ι → F) :=
      Submodule.span F (Set.range fun e : ℕ => fun a : ι => (P a).coeff e)
    ∃ p : Fin (Module.finrank F V) → F[X],
      LinearIndependent F p ∧
      (∀ k, (p k).natDegree < N) ∧
      (∀ a, P a = ∑ k, ((Module.finBasis F V k : ι → F) a) • p k) := by
  classical
  intro V
  let B := Module.finBasis F V
  let m := Module.finrank F V
  let v : ℕ → V := fun e => ⟨fun a => (P a).coeff e, Submodule.subset_span ⟨e, rfl⟩⟩
  let p : Fin m → F[X] :=
    fun k => ∑ e ∈ Finset.range N, Polynomial.C (B.repr (v e) k) * Polynomial.X ^ e
  have hp_coeff (k : Fin m) (e : ℕ) : (p k).coeff e = B.repr (v e) k := by
    by_cases he : e < N
    · simp [p, he]
    · have hz : v e = 0 := Subtype.ext <| funext fun a =>
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hP a).trans_le (not_lt.1 he))
      simp [p, he, hz]
  have hp_li : LinearIndependent F p := Fintype.linearIndependent_iff.2 fun g hg k => by
    have hker : V ≤ (LinearMap.ker (B.constr F g)).map V.subtype := Submodule.span_le.2 <| by
      rintro _ ⟨e, rfl⟩
      refine ⟨v e, ?_, rfl⟩
      change B.constr F g (v e) = 0
      rw [← B.sum_repr (v e), map_sum]
      simpa [Polynomial.smul_eq_C_mul, hp_coeff, mul_comm] using
        congrArg (fun q : F[X] => q.coeff e) hg
    obtain ⟨_, hy, hy'⟩ := hker (B k).property
    simpa [Subtype.ext hy'] using hy
  refine ⟨p, hp_li, fun k => not_le.1 fun h =>
    Polynomial.leadingCoeff_ne_zero.2 (hp_li.ne_zero k) <| by
      rw [Polynomial.leadingCoeff]
      simp [p, not_lt.2 h], fun a => by
    ext e
    simpa [-Module.Basis.sum_repr, Polynomial.smul_eq_C_mul, hp_coeff, mul_comm,
      Finset.sum_apply] using (congrArg (fun x : V => (x : ι → F) a) (B.sum_repr (v e))).symm⟩

/-- Over any field extension `emb : F →+* K` with an element `t : K` transcendental over `emb`,
evaluating a tuple of polynomials `P : ι → F[X]` (with `|ι| ≤ r` and every `(P a).natDegree < N`)
at the `r` folded-Wronskian points `ω ^ j * t` (`j : Fin r`) spans the exact same `K`-subspace of
`ι → K` as the embedded coefficient vectors of `P`. -/
theorem span_eval_foldedWronskian_eq {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (emb : F →+* K) {t : K} (ht : ∀ p : F[X], p ≠ 0 → Polynomial.eval₂ emb t p ≠ 0)
    {r N : ℕ} (hr : Fintype.card ι ≤ r) {ω : F}
    (hω : Function.Injective (fun j : Fin N => ω ^ (j : ℕ)))
    (P : ι → F[X]) (hP : ∀ a, (P a).natDegree < N) :
    Submodule.span K (Set.range fun j : Fin r =>
        fun a : ι => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)) =
      Submodule.span K (Set.range fun e : ℕ => fun a : ι => emb ((P a).coeff e)) := by
  classical
  let evP : Fin r → ι → K := fun j a => Polynomial.eval₂ emb (emb (ω ^ (j : ℕ)) * t) (P a)
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact show evP j ∈ _ from (funext fun a => by
      simpa [evP, Finset.sum_apply, mul_comm] using
        Polynomial.eval₂_eq_sum_range' emb (hP a) (emb (ω ^ (j : ℕ)) * t) : evP j =
        ∑ e ∈ Finset.range N, ((emb (ω ^ (j : ℕ)) * t) ^ e) • (fun a : ι => emb ((P a).coeff e))) ▸
      Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  · let V : Submodule F (ι → F) :=
      Submodule.span F (Set.range fun e : ℕ => fun a : ι => (P a).coeff e)
    let B := Module.finBasis F V
    let m := Module.finrank F V
    have hm_le : m ≤ r := ((Submodule.finrank_le V).trans_eq (Module.finrank_pi F)).trans hr
    obtain ⟨p, hp_li, hp_deg, hP_decomp⟩ := exists_basis_poly_decomp P hP
    let A : Matrix (Fin m) (Fin m) K :=
      (foldedWronskianPolyMatrix ω p).map (Polynomial.eval₂RingHom emb t)
    have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A <| isUnit_iff_ne_zero.2 <|
      (RingHom.map_det (Polynomial.eval₂RingHom emb t) (foldedWronskianPolyMatrix ω p)).symm ▸
        ht _ (det_foldedWronskianPolyMatrix_ne_zero hω hp_li hp_deg)
    have heval (i : Fin m) (a : ι) :
        evP (Fin.castLE hm_le i) a = ∑ l : Fin m, A i l * emb ((B l : ι → F) a) := by
      dsimp only [evP]
      rw [hP_decomp a, ← Polynomial.coe_eval₂RingHom, map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        simp only [A, B, V, Matrix.map_apply, foldedWronskianPolyMatrix, Matrix.of_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.smul_eq_C_mul, Polynomial.eval₂_comp,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Fin.val_castLE]
        exact mul_comm _ _
    have hB (k : Fin m) : (fun a => emb ((B k : ι → F) a)) ∈ Submodule.span K (Set.range evP) :=
      (funext fun a => by
        trans ∑ l : Fin m, (A⁻¹ * A) k l * emb ((B l : ι → F) a)
        · simp [hA_inv, Matrix.one_apply]
        · sum_ring [heval, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] :
          (fun a : ι => emb ((B k : ι → F) a)) =
            ∑ i : Fin m, A⁻¹ k i • evP (Fin.castLE hm_le i)) ▸
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    refine Submodule.span_le.2 <| by
      rintro _ ⟨e, rfl⟩
      exact show (fun a => emb ((P a).coeff e)) ∈ _ from (funext fun a => by
        simp only [hP_decomp a, Polynomial.finsetSum_coeff, Polynomial.smul_eq_C_mul,
          Polynomial.coeff_C_mul, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _ :
          (fun a => emb ((P a).coeff e)) =
            ∑ k, emb ((p k).coeff e) • (fun a => emb ((B k : ι → F) a))) ▸
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB k)

/-! ### Existence of high-order elements across all characteristics -/

/-- Over any field of characteristic zero, `ω = 2` has pairwise distinct powers on `Fin N` for
every `N : ℕ`. -/
theorem injective_two_pow_of_charZero [CharZero F] (N : ℕ) :
    Function.Injective (fun j : Fin N => (2 : F) ^ (j : ℕ)) :=
  fun _ _ hab => Fin.ext <|
    Nat.pow_right_injective le_rfl (Nat.cast_injective (R := F) (by simpa using hab))

/-- Over any finite field `F` of arbitrary characteristic with `N < |F|`, a generator of `Fˣ`
has pairwise distinct powers on `Fin N`. -/
theorem exists_injective_pow_of_finite [Fintype F] {N : ℕ} (hN : N < Fintype.card F) :
    ∃ ω : F, Function.Injective (fun j : Fin N => ω ^ (j : ℕ)) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units] using
      orderOf_eq_card_of_forall_mem_zpowers hg
  refine ⟨g, fun a b hab => Fin.ext ?_⟩
  have hmod := pow_eq_pow_iff_modEq.1 (Units.ext (by simpa using hab) : g ^ (a : ℕ) = g ^ (b : ℕ))
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

end Cslib.Circuits.Arithmetic
