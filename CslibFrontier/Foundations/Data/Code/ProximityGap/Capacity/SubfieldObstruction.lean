/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldAlgebra
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Basis.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subfield-Evaluated Reed–Solomon and Small-Characteristic Multiplicity Obstructions

Unconditional obstructions to plain Reed–Solomon and small-characteristic univariate multiplicity
proximity gaps and list decoding past (and in the base-field case, strictly below) the Johnson
bound [BenSassonCarmonIshaiKoppartySaraf2020], [GuruswamiRudraSudan2019].

## Mathematical overview

Building on the `𝔽_p`-subspace counting, `p`-linearized subspace polynomials, rational map fiber
bounds, and finite-field trace kernels proved in
`CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldAlgebra`, we construct explicit
affine lines over extension fields `𝔽_Q = 𝔽_q[ω]` (`q = p^m`, `Q = q^d`) that refute
polynomial-field proximity-gap conjectures for plain Reed–Solomon codes past the Johnson bound,
establish base-field (`d = 1`) failure strictly below the Johnson bound, prove field-independent
superpolynomial list-size explosion, and embed the obstruction into characteristic-`p` univariate
multiplicity codes for arbitrarily large folding order `s = p^a`.

## Main results

* `Cslib.Code.Capacity.subfieldRS_proximityGap_obstruction`: subfield-evaluated plain RS
  proximity-gap obstruction on `D = 𝔽_q` at `δ = 1 - p ^ (-d) ∈ (1 - √ρ, 1 - ρ)`.
* `Cslib.Code.Capacity.subfieldRS_density_gt_const`: constant false-witness density
  `> (p - 1) / p ^ (d ^ 2 + 1)` over `Q = n ^ d` whenever `m ≥ d ^ 2 + 1`.
* `Cslib.Code.Capacity.subfieldRS_units_proximityGap_obstruction`: restriction to `D = 𝔽_qˣ`.
* `Cslib.Code.Capacity.not_exists_poly_proximityGap_bound_reedSolomon`: unconditional refutation
  of every polynomial-field proximity-gap bound `f ρ ε * n ^ c / Q` for plain RS codes.
* `Cslib.Code.Capacity.baseFieldRS_below_johnson_obstruction`: base-field (`d = 1`) failure
  strictly below the Johnson bound `1 - 1/p < 1 - √ρ`.
* `Cslib.Code.Capacity.reedSolomon_superpolynomial_listSize_explosion`: field-independent
  superpolynomial RS list-size explosion (`> p ^ (t * (m - t))`).
* `Cslib.Code.Capacity.smallChar_multiplicity_proximityGap_obstruction`,
  `Cslib.Code.Capacity.smallChar_hasseDeriv_ker_ge_two`: characteristic-`p` multiplicity collapse.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [V. Guruswami, A. Rudra, M. Sudan,
  *Essential Coding Theory*][GuruswamiRudraSudan2019]
-/

public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Finset Polynomial Module Cslib.Code

/-! ### Lightweight Polynomial Helpers -/

private theorem degree_sum_lt {R ι : Type*} [Semiring R] {s : Finset ι} {f : ι → R[X]} {n : ℕ}
    (hf : ∀ i ∈ s, (f i).degree < (n : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_sum_le s f).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 hf)

private theorem degree_C_mul_lt {R : Type*} [Semiring R] (c : R) {P : R[X]} {n : ℕ}
    (hP : P.degree < (n : WithBot ℕ)) : (C c * P).degree < (n : WithBot ℕ) :=
  calc (C c * P).degree ≤ (C c).degree + P.degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + P.degree := by gcongr; exact Polynomial.degree_C_le
    _ < (n : WithBot ℕ) := by simpa using hP

private theorem hasseDeriv_X_pow {R : Type*} [CommSemiring R] (j e : ℕ) :
    Polynomial.hasseDeriv j ((X : R[X]) ^ e) = C ((e.choose j : ℕ) : R) * X ^ (e - j) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.hasseDeriv_monomial, mul_one,
    ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Helper: degree-`< k` polynomial expands as its range-`k` monomial sum. -/
private theorem poly_eq_sum_range_of_degree_lt {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hf : f.degree < (k : WithBot ℕ)) :
    f = ∑ e ∈ Finset.range k, C (f.coeff e) * X ^ e := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' f k ((Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf)

/-- Helper: subtracting a `< k`-degree polynomial from `X ^ k` is nonzero of `natDegree = k`. -/
private theorem X_pow_sub_ne_zero_and_natDegree {F : Type*} [Field F] {k : ℕ} {g : F[X]}
    (hg : g.degree < (k : WithBot ℕ)) :
    (X ^ k - g) ≠ 0 ∧ (X ^ k - g).natDegree = k := by
  have hdeg : (X ^ k - g).degree = (k : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  exact ⟨fun h0 => by simp [h0] at hdeg, Polynomial.natDegree_eq_of_degree_eq_some hdeg⟩

/-- Helper: projecting the `j`-th Hasse derivative of a degree-`< k` polynomial `f` over `FQ`
onto `Fq` via an `Fq`-linear functional `ℓ` commutes with coefficient-wise projection. -/
private theorem coord_eval_hasseDeriv_proj {Fq FQ : Type*} [Field Fq] [Field FQ] [Algebra Fq FQ]
    (ℓ : FQ →ₗ[Fq] Fq) {k : ℕ} {f : FQ[X]} (hf : f.degree < (k : WithBot ℕ)) (y : Fq) (j : ℕ) :
    ℓ ((f.hasseDeriv j).eval (algebraMap Fq FQ y)) =
      ((∑ e ∈ Finset.range k, C (ℓ (f.coeff e)) * X ^ e).hasseDeriv j).eval y := by
  conv_lhs => rw [poly_eq_sum_range_of_degree_lt hf]
  simp only [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
    hasseDeriv_X_pow, hasseDeriv_X_pow, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← map_pow, ← map_natCast (algebraMap Fq FQ), ← map_mul]
  rw [mul_comm (f.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Helper: `pSubspacePoly S` vanishes at every `x ∈ S`. -/
private theorem pSubspacePoly_eval_eq_zero {F : Type*} [Field F] {S : Finset F} {x : F}
    (hx : x ∈ S) : (pSubspacePoly S).eval x = 0 := by
  simp only [pSubspacePoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_eq_zero hx (sub_self _)

/-- Helper: cardinality of the finset of `s`-dimensional `ZMod p`-submodules of `Fq`. -/
private theorem card_filter_finrank_eq_gaussianBinom {p m s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] (hcardq : Fintype.card Fq = p ^ m) :
    open scoped Classical in
    (univ.filter fun W : Submodule (ZMod p) Fq => finrank (ZMod p) W = s).card =
      gaussianBinom p m s := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (card_submodules_finrank_eq (finrank_zmod_of_card_pow hcardq) s).2

/-! ### Subfield-Evaluated Plain Reed–Solomon Proximity-Gap Obstructions -/

section SubfieldRS

variable {p m d : ℕ} [Fact p.Prime]
variable {Fq FQ : Type*} [Field Fq] [Field FQ] [Algebra Fq FQ]

omit [Fact p.Prime] in
/-- Helper: projecting `u₁(algebraMap y)` onto the top basis coordinate `ω ^ (d - 1)` extracts
`y ^ (p ^ (m - d - 1))`. -/
private theorem coord_last_eval_u₁ (hd : 2 ≤ d) (hmd : d + 1 ≤ m)
    (ω : FQ) (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val) (y : Fq) :
    b.coord ⟨d - 1, by omega⟩
        ((∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))).eval (algebraMap Fq FQ y)) =
      y ^ (p ^ (m - d - 1)) := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
  rw [map_sum, Finset.sum_eq_single ⟨d - 1, by omega⟩]
  · rw [mul_comm, ← Algebra.smul_def, map_smul, ← hb, show m - 2 - (d - 1) = m - d - 1 by omega]
    simp
  · intro j _ hne
    rw [mul_comm, ← Algebra.smul_def, map_smul, ← hb]
    simp [b.coord_apply, Finsupp.single_eq_of_ne hne.symm]
  · exact fun h => absurd (mem_univ _) h

omit [Fact p.Prime] in
/-- Helper: correlated agreement upper bound `≤ k = p ^ (m - d - 1)` for `(u₀, u₁)` on any subset
`D ⊆ Fq` via extracting the `ω ^ (d - 1)`-coordinate of `u₁`. -/
private theorem subfieldRS_corrAgree_le (hd : 2 ≤ d) (hmd : d + 1 ≤ m)
    (ω : FQ) (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    {ι : Type*} (α : ι → Fq) (hα : Function.Injective α) :
    let k := p ^ (m - d - 1)
    let u₀ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    IsCorrelatedAgreeLe (reedSolomon (algebraMap Fq FQ ∘ α) k : Set (ι → FQ))
      (fun i => u₀.eval (algebraMap Fq FQ (α i)))
      (fun i => u₁.eval (algebraMap Fq FQ (α i))) k := by
  intro k u₀ u₁ T _ v₁ _ hv₁ hT
  obtain ⟨f₁, hf₁deg, hf₁eq⟩ := mem_reedSolomon.1 hv₁
  let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  let g : Fq[X] := ∑ e ∈ Finset.range k, C (ℓ (f₁.coeff e)) * X ^ e
  obtain ⟨hH_ne, hH_deg⟩ := X_pow_sub_ne_zero_and_natDegree (k := k) (g := g) <|
    degree_sum_lt fun e he =>
      (Polynomial.degree_C_mul_X_pow_le e _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 he))
  refine hH_deg ▸ Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hH_ne hα.injOn fun i hi => ?_
  have hl_eq := congrArg ℓ ((hT i hi).2.trans (congrFun hf₁eq i).symm)
  dsimp only [Function.comp_apply] at hl_eq
  rw [coord_last_eval_u₁ hd hmd ω b hb (α i),
    show ℓ (f₁.eval (algebraMap Fq FQ (α i))) = g.eval (α i) by
      simpa using coord_eval_hasseDeriv_proj ℓ hf₁deg (α i) 0] at hl_eq
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  exact hl_eq

omit [Fact p.Prime] in
/-- Helper: trace-kernel agreement identity for the degree-`< k` polynomial `vpoly`. -/
private theorem subfieldRS_agree_on_trace_ker (hmd : d + 1 ≤ m)
    (ω zW : FQ) (γ : Fin (d + 1) → FQ) (lam : Fin d → FQ) (c : Fin d → Fq)
    (hγ_def : ∀ r : Fin (d + 1), γ r =
      (if r.val < d then ω ^ r.val else 0) + (if 1 ≤ r.val then zW * ω ^ (r.val - 1) else 0))
    (hlam : ∀ r : Fin (d + 1),
      γ r = ∑ i : Fin d, lam i * algebraMap Fq FQ ((c i) ^ (p ^ (m - 1 - r.val))))
    {x : Fq} (hTr : ∀ i : Fin d, ∑ e ∈ Finset.range m, (c i * x) ^ (p ^ e) = 0) :
    let u₀ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    let vpoly : FQ[X] := -∑ i : Fin d, C (lam i) *
      ∑ e ∈ Finset.range (m - d - 1), C (algebraMap Fq FQ ((c i) ^ (p ^ e))) * X ^ (p ^ e)
    (u₀ + C zW * u₁).eval (algebraMap Fq FQ x) = vpoly.eval (algebraMap Fq FQ x) := by
  intro u₀ u₁ vpoly
  have hTr0 (i : Fin d) : ∑ e ∈ Finset.range m,
      algebraMap Fq FQ ((c i) ^ (p ^ e)) * (algebraMap Fq FQ x) ^ (p ^ e) = 0 := by
    simpa only [map_sum, mul_pow, map_mul, map_pow, map_zero] using
      congrArg (algebraMap Fq FQ) (hTr i)
  have hlhs : (u₀ + C zW * u₁).eval (algebraMap Fq FQ x) =
      ∑ r : Fin (d + 1), γ r * (algebraMap Fq FQ x) ^ (p ^ (m - 1 - r.val)) := by
    simp only [u₀, u₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, hγ_def, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp
    · conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, zero_add,
        Fin.val_succ, Nat.le_add_left, Nat.add_sub_cancel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [show m - 1 - (j.val + 1) = m - 2 - j.val by omega]
        ring
  rw [hlhs]
  apply sub_eq_zero.1
  simp only [vpoly, Polynomial.eval_neg, sub_neg_eq_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hlam,
    Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_congr rfl fun _ _ => mul_assoc .., ← Finset.mul_sum, ← mul_add,
    ← mul_zero (lam i), ← hTr0 i, mul_eq_mul_left_iff]
  left
  conv_rhs => rw [show m = (m - d - 1) + (d + 1) by omega, Finset.sum_range_add, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun r => by
    simp only [Fin.revPerm_apply, Fin.val_rev,
      show m - d - 1 + (d + 1 - (r.val + 1)) = m - 1 - r.val by omega]

/-- Helper: orthogonality `∑ r, a r * γ r = 0` for the rational witness scalar `zW = phiMap ω`. -/
private theorem subfieldRS_gamma_orth (hd : 2 ≤ d) (ω : FQ) (a : Fin (d + 1) → Fq)
    (ha0 : a 0 = 1) (hden : (∑ j : Fin d, algebraMap Fq FQ (a j.succ) * ω ^ j.val) ≠ 0) :
    let zW := phiMap ω (fun j : Fin d => a j.succ)
    let γ : Fin (d + 1) → FQ := fun r =>
      (if r.val < d then ω ^ r.val else 0) + (if 1 ≤ r.val then zW * ω ^ (r.val - 1) else 0)
    ∑ r : Fin (d + 1), algebraMap Fq FQ (a r) * γ r = 0 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  intro zW γ
  have hsplit : ∑ r : Fin (d' + 2), algebraMap Fq FQ (a r) * γ r =
      (1 + ∑ j : Fin d', algebraMap Fq FQ (a j.castSucc.succ) * ω ^ (j.val + 1)) +
      zW * (∑ j : Fin (d' + 1), algebraMap Fq FQ (a j.succ) * ω ^ j.val) := by
    simp only [γ, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp [ha0]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, zero_add,
        Fin.val_succ, Nat.le_add_left, Nat.add_sub_cancel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, show zW = phiMap ω (fun j : Fin (d' + 1) => a j.succ) from rfl, phiMap,
    div_mul_cancel₀ _ hden, ← sub_eq_add_neg, sub_eq_zero]
  congr 1

/-- Helper: degree bound `vpoly.degree < p ^ (m - d - 1)`. -/
private theorem subfieldRS_vpoly_degree_lt (lam : Fin d → FQ) (c : Fin d → Fq) :
    (-∑ i : Fin d, C (lam i) *
      ∑ e ∈ Finset.range (m - d - 1),
        C (algebraMap Fq FQ ((c i) ^ (p ^ e))) * X ^ (p ^ e)).degree <
      ((p ^ (m - d - 1) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_neg]
  exact degree_sum_lt fun _ _ => degree_C_mul_lt _ <| degree_sum_lt fun _ he =>
    (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (mem_range.1 he)))

/-- Helper: for each `d`-dimensional `ZMod p`-subspace `W ≤ Fq` with subspace polynomial
coefficients `a`, `zW = phiMap ω (a₁, ..., a_d)` yields a degree-`< k` codeword within Hamming
distance `p ^ m - p ^ (m - d)` of `u₀ + zW u₁`. -/
private theorem subfieldRS_subspace_witness [Fintype Fq] [DecidableEq FQ] [CharP Fq p]
    [CharP FQ p] [Algebra (ZMod p) Fq] [Algebra (ZMod p) FQ]
    (hd : 2 ≤ d) (hmd : d + 1 ≤ m) (hcardq : Fintype.card Fq = p ^ m)
    (ω : FQ) (W : Submodule (ZMod p) Fq) (hWdim : finrank (ZMod p) W = d)
    (a : Fin (d + 1) → Fq) (ha0 : a 0 = 1)
    (hpoly : open scoped Classical in pSubspacePoly (univ.filter fun x : Fq => x ∈ W) =
      ∑ j : Fin (d + 1), C (a j) * X ^ (p ^ (d - j.val))) :
    let k := p ^ (m - d - 1)
    let u₀ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    let zW := phiMap ω (fun j : Fin d => a j.succ)
    (∑ j : Fin d, algebraMap Fq FQ (a j.succ) * ω ^ j.val) ≠ 0 →
    ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
      hammingDist (fun x : Fq => (u₀ + C zW * u₁).eval (algebraMap Fq FQ x)) v ≤
        p ^ m - p ^ (m - d) := by
  classical
  intro k u₀ u₁ zW hden
  let γ : Fin (d + 1) → FQ := fun r =>
    (if r.val < d then ω ^ r.val else 0) + (if 1 ≤ r.val then zW * ω ^ (r.val - 1) else 0)
  have : FiniteDimensional (ZMod p) W :=
    Module.finite_of_finrank_pos (by omega : 0 < finrank (ZMod p) W)
  let bw : Basis (Fin d) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hWdim
  let w : Fin d → Fq := fun i => (bw i : Fq)
  have hw_li : LinearIndependent (ZMod p) w := bw.linearIndependent.map' W.subtype W.ker_subtype
  have hroot (i : Fin d) : ∑ r : Fin (d + 1),
      algebraMap Fq FQ (a r) * (algebraMap Fq FQ (w i)) ^ (p ^ (d - r.val)) = 0 := by
    simpa only [hpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, map_zero] using
      congrArg (algebraMap Fq FQ)
        (pSubspacePoly_eval_eq_zero (mem_filter.2 ⟨mem_univ (w i), (bw i).property⟩))
  obtain ⟨lam, hlam⟩ := exists_moore_linear_comb (p := p) (fun i => algebraMap Fq FQ (w i))
    (hw_li.map' ((Algebra.linearMap Fq FQ).restrictScalars (ZMod p))
      (LinearMap.ker_eq_bot.2 (algebraMap Fq FQ).injective))
    (fun r => algebraMap Fq FQ (a r)) (by rw [ha0, map_one]) hroot γ
    (subfieldRS_gamma_orth hd ω a ha0 hden)
  let c : Fin d → Fq := fun i => (w i) ^ (p ^ (d + 1))
  have hc_li : LinearIndependent (ZMod p) c := Fintype.linearIndependent_iff.2 fun g hg =>
    (Fintype.linearIndependent_iff.1 hw_li) g <| iterateFrobenius_inj Fq p (d + 1) <| by
      simpa only [c, iterateFrobenius_def, sum_pow_char_pow, zmod_smul_eq, mul_pow,
        zmod_cast_pow_prime_pow, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] using hg
  have hcpow (i : Fin d) (r : Fin (d + 1)) :
      (c i) ^ (p ^ (m - 1 - r.val)) = (w i) ^ (p ^ (d - r.val)) := by
    rw [← pow_mul, ← pow_add, show d + 1 + (m - 1 - r.val) = m + (d - r.val) by omega,
      pow_add, pow_mul, ← hcardq, FiniteField.pow_card]
  let vpoly : FQ[X] := -∑ i : Fin d, C (lam i) *
    ∑ e ∈ Finset.range (m - d - 1), C (algebraMap Fq FQ ((c i) ^ (p ^ e))) * X ^ (p ^ e)
  refine ⟨fun x => vpoly.eval (algebraMap Fq FQ x),
    eval_mem_reedSolomon _ (subfieldRS_vpoly_degree_lt (p := p) (m := m) (d := d) lam c), ?_⟩
  refine (Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn
    (s := univ.filter fun x : Fq => ∀ i : Fin d, ∑ e ∈ Finset.range m, (c i * x) ^ (p ^ e) = 0)
    fun x hx => subfieldRS_agree_on_trace_ker hmd ω zW γ lam c (fun _ => rfl)
      (fun r => by rw [hlam r]; exact Finset.sum_congr rfl fun i _ => by rw [hcpow i r, map_pow])
      (mem_filter.1 hx).2).trans_eq ?_
  rw [hcardq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    trace_surj_zmod_tuple hcardq (by omega) c hc_li]

/-- **Subfield-Evaluated Plain RS Proximity-Gap Obstruction on `D = 𝔽_q`:**
for any finite extension `𝔽_Q = 𝔽_q[ω]` of degree `d ≥ 2` over `𝔽_q` (`|𝔽_q| = p ^ m`,
`m ≥ d + 1`), the explicit affine line `(u₀, u₁)` has correlated agreement `≤ k = p ^ (m - d - 1)`
yet achieves Hamming distance `≤ p ^ m - p ^ (m - d)` (`δ = 1 - p ^ (-d) ∈ (1 - √ρ, 1 - ρ)`)
on at least `gaussianBinom p m d - (p ^ m) ^ (d - 1) + 1` scalars `z ∈ 𝔽_Q`. -/
theorem subfieldRS_proximityGap_obstruction [Fintype Fq] [DecidableEq FQ] [CharP Fq p] [CharP FQ p]
    (hd : 2 ≤ d) (hmd : d + 1 ≤ m) (hcardq : Fintype.card Fq = p ^ m) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val) :
    let k := p ^ (m - d - 1)
    let u₀ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    IsCorrelatedAgreeLe (reedSolomon (algebraMap Fq FQ) k : Set (Fq → FQ))
      (fun x => u₀.eval (algebraMap Fq FQ x)) (fun x => u₁.eval (algebraMap Fq FQ x)) k ∧
    gaussianBinom p m d ≤
      Nat.card {z : FQ // ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
        hammingDist (fun x => (u₀ + C z * u₁).eval (algebraMap Fq FQ x)) v ≤
          p ^ m - p ^ (m - d)} + ((p ^ m) ^ (d - 1) - 1) := by
  classical
  have : Fintype FQ := Fintype.ofEquiv (Fin d → Fq) b.equivFun.symm
  let : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  intro k u₀ u₁
  refine ⟨subfieldRS_corrAgree_le hd hmd ω b hb id Function.injective_id, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Wset : Finset (Submodule (ZMod p) Fq) := univ.filter fun W => finrank (ZMod p) W = d
  choose aW haW0 haWlast haWpoly using fun W (hW : W ∈ Wset) =>
    pSubspacePoly_linearized W (univ.filter (· ∈ W)) (fun _ => by simp) (mem_filter.1 hW).2
  let coeffMap : Submodule (ZMod p) Fq → (Fin d → Fq) := fun W =>
    if hW : W ∈ Wset then fun j : Fin d => aW W hW j.succ else 0
  have hinj_c : Set.InjOn coeffMap Wset := fun W₁ h₁ W₂ h₂ heq =>
    submodule_eq_of_pSubspacePoly_eq (W₁f := univ.filter (· ∈ W₁)) (W₂f := univ.filter (· ∈ W₂))
      (fun _ => by simp) (fun _ => by simp) <| by
      rw [haWpoly W₁ h₁, haWpoly W₂ h₂]
      exact Finset.sum_congr rfl fun j _ => Fin.cases (by rw [haW0 W₁ h₁, haW0 W₂ h₂])
        (fun i => by
          simpa [coeffMap, Finset.mem_coe.1 h₁, Finset.mem_coe.1 h₂] using congrFun heq i) j
  have hlast_idx : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
  have hSlast (n : Fin d → Fq) (hn : n ∈ Wset.image coeffMap) : n ⟨d - 1, by omega⟩ ≠ 0 := by
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hn
    simpa only [coeffMap, dite_eq_left hW, hlast_idx] using haWlast W hW
  have hfib := card_image_phiMap_ge hd ω b hb (Wset.image coeffMap) hSlast
  rw [Finset.card_image_of_injOn hinj_c,
    card_filter_finrank_eq_gaussianBinom (p := p) (m := m) (s := d) hcardq, hcardq] at hfib
  refine hfib.trans (Nat.add_le_add_right (Finset.card_le_card fun z hz => ?_) _)
  obtain ⟨_, hnS, rfl⟩ := mem_image.1 hz
  obtain ⟨W, hW, rfl⟩ := mem_image.1 hnS
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [show phiMap ω (coeffMap W) = phiMap ω (fun j : Fin d => aW W hW j.succ) by
    simp only [coeffMap, dite_eq_left hW]]
  exact subfieldRS_subspace_witness hd hmd hcardq ω W (mem_filter.1 hW).2
    (aW W hW) (haW0 W hW) (haWpoly W hW) fun h0 => haWlast W hW <| hlast_idx ▸ congrFun
      (b.equivFun.symm.injective
        (by simpa [Basis.equivFun_symm_apply, Algebra.smul_def, hb] using h0 :
        b.equivFun.symm (fun j => aW W hW j.succ) = b.equivFun.symm 0))
      ⟨d - 1, by omega⟩

/-- Helper: transferring the subfield-RS witness count lower bound to any target predicate `P`
implied by the existence of a close degree-`< k` polynomial on `𝔽_q`. -/
private theorem gaussianBinom_le_of_subfieldRS_transfer [Fintype Fq] [DecidableEq FQ]
    [CharP Fq p] [CharP FQ p] (hd : 2 ≤ d) (hmd : d + 1 ≤ m)
    (hcardq : Fintype.card Fq = p ^ m) (ω : FQ) (b : Basis (Fin d) Fq FQ)
    (hb : ∀ j : Fin d, b j = ω ^ j.val) (P : FQ → Prop)
    (htransfer : ∀ (z : FQ) (f : FQ[X]),
      f.degree < ((p ^ (m - d - 1) : ℕ) : WithBot ℕ) →
      hammingDist
        (fun x : Fq =>
          ((∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))) +
            C z * ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))).eval
              (algebraMap Fq FQ x))
        (fun x : Fq => f.eval (algebraMap Fq FQ x)) ≤ p ^ m - p ^ (m - d) →
      P z) :
    gaussianBinom p m d ≤ Nat.card {z : FQ // P z} + ((p ^ m) ^ (d - 1) - 1) := by
  classical
  have : Fintype FQ := Fintype.ofEquiv (Fin d → Fq) b.equivFun.symm
  have hobs := (subfieldRS_proximityGap_obstruction hd hmd hcardq ω b hb).2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hobs ⊢
  refine hobs.trans (Nat.add_le_add_right (Finset.card_le_card fun z hz => ?_) _)
  obtain ⟨_, hv, hdist⟩ := (mem_filter.1 hz).2
  obtain ⟨f, hfdeg, rfl⟩ := mem_reedSolomon.1 hv
  exact mem_filter.2 ⟨mem_univ _, htransfer z f hfdeg hdist⟩

/-- **Constant & Superpolynomial False-Witness Density:**
Whenever `m ≥ d ^ 2 + 1`, the fraction of close scalars strictly exceeds
`(p - 1) / p ^ (d ^ 2 + 1)` over `Q = (p ^ m) ^ d`. -/
theorem subfieldRS_density_gt_const [Fintype Fq] [Fintype FQ] [DecidableEq FQ]
    [CharP Fq p] [CharP FQ p]
    (hd : 2 ≤ d) (hmd2 : d ^ 2 + 1 ≤ m) (hcardq : Fintype.card Fq = p ^ m) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val) :
    let k := p ^ (m - d - 1)
    let u₀ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    ((p : ℝ) - 1) / (p : ℝ) ^ (d ^ 2 + 1) <
      (Nat.card {z : FQ // ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
        hammingDist (fun x => (u₀ + C z * u₁).eval (algebraMap Fq FQ x)) v ≤
          p ^ m - p ^ (m - d)} : ℝ) / (Fintype.card FQ : ℝ) := by
  intro k u₀ u₁
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmd : d + 1 ≤ m := by nlinarith
  have hcardQ : Fintype.card FQ = (p ^ m) ^ d := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := FQ), hcardq,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hobs := (subfieldRS_proximityGap_obstruction hd hmd hcardq ω b hb).2
  have hgb := pow_lt_gaussianBinom (p := p) (m := m) (s := d) (by omega) (by omega)
  have hN_gt : (p : ℝ) ^ (d * (m - d)) <
      (Nat.card {z : FQ // ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
        hammingDist (fun x => (u₀ + C z * u₁).eval (algebraMap Fq FQ x)) v ≤
          p ^ m - p ^ (m - d)} : ℝ) +
      ((p : ℝ) ^ m) ^ (d - 1) := by
    exact_mod_cast (hgb.trans_le hobs).trans_le (Nat.add_le_add_left (Nat.sub_le _ 1) _)
  have h1 : (p : ℝ) ^ (d * (m - d)) * (p : ℝ) ^ (d ^ 2 + 1) = (p : ℝ) * ((p : ℝ) ^ m) ^ d := by
    rw [← pow_mul, ← pow_add, ← pow_succ']
    exact congrArg ((p : ℝ) ^ ·) (by zify [show d ≤ m by omega]; ring)
  have h2 : ((p : ℝ) ^ m) ^ (d - 1) * (p : ℝ) ^ (d ^ 2 + 1) ≤ ((p : ℝ) ^ m) ^ d := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p))
      (by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ d)])
  rw [hcardQ, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [mul_lt_mul_of_pos_right hN_gt (by positivity : (0 : ℝ) < (p : ℝ) ^ (d ^ 2 + 1))]

/-- **Subfield-Evaluated Plain RS Obstruction on the Multiplicative Subgroup `D = 𝔽_qˣ`:**
restricting the domain to `𝔽_qˣ` (`n = p^m - 1`, `m ≥ d + 2`) preserves the exact same false-witness
count lower bound while strictly exceeding the Johnson bound `(p^(m-d) - 1)^2 < k * (p^m - 1)`. -/
theorem subfieldRS_units_proximityGap_obstruction [Fintype Fq] [DecidableEq Fq] [DecidableEq FQ]
    [CharP Fq p] [CharP FQ p]
    (hd : 2 ≤ d) (hmd2 : d + 2 ≤ m) (hcardq : Fintype.card Fq = p ^ m) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val) :
    let k := p ^ (m - d - 1)
    let u₀ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁ : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    let α : Fqˣ → FQ := fun x => algebraMap Fq FQ (x : Fq)
    IsCorrelatedAgreeLe (reedSolomon α k : Set (Fqˣ → FQ))
      (fun x => u₀.eval (α x)) (fun x => u₁.eval (α x)) k ∧
    (p ^ (m - d) - 1) ^ 2 < k * (p ^ m - 1) ∧
    gaussianBinom p m d ≤
      Nat.card {z : FQ // ∃ v ∈ reedSolomon α k,
        hammingDist (fun x => (u₀ + C z * u₁).eval (α x)) v ≤
          (p ^ m - 1) - (p ^ (m - d) - 1)} + ((p ^ m) ^ (d - 1) - 1) := by
  classical
  have : Fintype FQ := Fintype.ofEquiv (Fin d → Fq) b.equivFun.symm
  intro k u₀ u₁ α
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨subfieldRS_corrAgree_le hd (by omega) ω b hb Units.val Units.val_injective, ?_, ?_⟩
  · have hpow1 : (p ^ (m - d) : ℤ) = (p : ℤ) * k := by
      exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m - d)] :
        p ^ (m - d) = p * k)
    have hpow2 : (p : ℤ) * p ^ (m - d) ≤ p ^ m := by
      exact_mod_cast (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega) :
        p * p ^ (m - d) ≤ p ^ m)
    have hk2 : (2 : ℤ) ≤ k := by
      exact_mod_cast
        hp2.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hp2z : (2 : ℤ) ≤ p := by exact_mod_cast hp2
    have hmul : (k : ℤ) * ((p : ℤ) * ((p : ℤ) * k)) ≤ k * p ^ m := by
      rw [← hpow1]
      exact mul_le_mul_of_nonneg_left hpow2 (by omega)
    zify [Nat.one_le_pow (m - d) p (by omega), Nat.one_le_pow m p (by omega)]
    rw [hpow1]
    nlinarith
  · refine gaussianBinom_le_of_subfieldRS_transfer hd (by omega) hcardq ω b hb _
      fun z f hfdeg hdist => ⟨fun x => f.eval (α x), eval_mem_reedSolomon α hfdeg, ?_⟩
    have hle : hammingDist (fun x => (u₀ + C z * u₁).eval (α x)) (fun x => f.eval (α x)) ≤
        p ^ m - p ^ (m - d) := (Finset.card_le_card_of_injOn Units.val
      (fun _ hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
      Units.val_injective.injOn).trans hdist
    have := Nat.one_le_pow (m - d) p (by omega)
    have := Nat.pow_le_pow_right (by omega : 0 < p) (Nat.sub_le m d)
    omega

/-- Existence of a finite-field tower `𝔽_{p^m} ⊆ 𝔽_{p^{md}}` with a power basis. -/
theorem exists_finiteField_powerBasis (p m d : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ (Fq FQ : Type) (_ : Field Fq) (_ : Field FQ) (_ : Fintype Fq) (_ : Fintype FQ)
      (_ : CharP Fq p) (_ : CharP FQ p) (_ : Algebra Fq FQ)
      (ω : FQ) (b : Basis (Fin d) Fq FQ),
      Fintype.card Fq = p ^ m ∧ Fintype.card FQ = (p ^ m) ^ d ∧
      ∀ j : Fin d, b j = ω ^ j.val := by
  classical
  let Fq := GaloisField p m
  let FQ := GaloisField p (m * d)
  have hm0 : m ≠ 0 := by omega
  have hmd0 : m * d ≠ 0 := Nat.mul_ne_zero hm0 (by omega)
  have : Fintype Fq := Fintype.ofFinite Fq
  have : Fintype FQ := Fintype.ofFinite FQ
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := Fq) (L := FQ) <| by
    rw [GaloisField.finrank p hm0, GaloisField.finrank p hmd0]
    exact dvd_mul_right m d
  let : Algebra Fq FQ := ι.toRingHom.toAlgebra
  have hdim : finrank Fq FQ = d := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) <| by
    simpa only [Fq, FQ, GaloisField.finrank p hm0, GaloisField.finrank p hmd0] using
      Module.finrank_mul_finrank (ZMod p) Fq FQ
  obtain ⟨ω, hω⟩ := Field.exists_primitive_element_of_finite_top Fq FQ
  let pb : PowerBasis Fq FQ :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral ω)).map
      ((IntermediateField.equivOfEq hω).trans IntermediateField.topEquiv)
  have hpb_dim : pb.dim = d := by rw [← pb.finrank, hdim]
  refine ⟨Fq, FQ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ω, pb.basis.reindex (finCongr hpb_dim),
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card p m hm0,
    by rw [Fintype.card_eq_nat_card, GaloisField.card p (m * d) hmd0, pow_mul],
    fun j => by rw [Basis.reindex_apply, pb.coe_basis]; simp [pb]⟩

/-- Helper: arithmetic dominance `f ρ ε * (2^m)^c / (2^m)^d ≤ 1 / 2^(d^2 + 1)`. -/
private theorem poly_bound_arith {c d m : ℕ} {val : ℝ} (hdc : c + 1 ≤ d)
    (hm : max 0 val * (2 : ℝ) ^ (d ^ 2 + 1) < (m : ℝ)) :
    val * ((2 : ℝ) ^ m) ^ c / ((2 : ℝ) ^ m) ^ d ≤ 1 / (2 : ℝ) ^ (d ^ 2 + 1) := by
  have hpow_ge : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m * (d - c)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right m (by omega))
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hsplit : ((2 : ℝ) ^ m) ^ d = ((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (m * (d - c)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
  rw [div_le_div_iff₀ (by positivity) (by positivity), hsplit]
  have h1 : val * (2 : ℝ) ^ (d ^ 2 + 1) ≤ (2 : ℝ) ^ (m * (d - c)) := by
    nlinarith [le_max_right (0 : ℝ) val, show (0 : ℝ) < (2 : ℝ) ^ (d ^ 2 + 1) by positivity]
  calc val * ((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (d ^ 2 + 1)
      = ((2 : ℝ) ^ m) ^ c * (val * (2 : ℝ) ^ (d ^ 2 + 1)) := by ring
    _ ≤ ((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (m * (d - c)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 * (((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (m * (d - c))) := (one_mul _).symm

/-- **Unconditional Refutation of Polynomial-Field Reed–Solomon Proximity-Gap Bounds
(BCIKS20 Conjecture 8.4):** for every fixed exponent `c : ℕ` and arbitrary function
`f : ℝ → ℝ → ℝ`, there exists a finite field `F` of size `Q = n ^ d`, an injective domain
`α : ι → F` of size `n = 2 ^ m`, a degree bound `k` (rate `ρ = k / n`), a radius
`δ ∈ (1 - √ρ, 1 - ρ)` (`ε = 1 - ρ - δ`), and an affine line `(u₀, u₁)` with correlated agreement
`≤ k` whose close-scalar fraction strictly exceeds `f ρ ε * n ^ c / Q`. -/
theorem not_exists_poly_proximityGap_bound_reedSolomon (c : ℕ) (f : ℝ → ℝ → ℝ) :
    ∃ (F ι : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype ι)
      (α : ι → F) (_ : Function.Injective α) (k : ℕ) (u₀ u₁ : ι → F) (δ : ℝ),
      0 < k ∧ k < Fintype.card ι ∧
      1 - Real.sqrt ((k : ℝ) / Fintype.card ι) < δ ∧ δ < 1 - (k : ℝ) / Fintype.card ι ∧
      IsCorrelatedAgreeLe (reedSolomon α k : Set (ι → F)) u₀ u₁ k ∧
      f ((k : ℝ) / Fintype.card ι) ((1 - (k : ℝ) / Fintype.card ι) - δ) *
          (Fintype.card ι : ℝ) ^ c / (Fintype.card F : ℝ) <
        (Nat.card {z : F // ∃ v ∈ reedSolomon α k,
          (hammingDist (fun i => u₀ i + z * u₁ i) v : ℝ) ≤ δ * Fintype.card ι} : ℝ) /
          (Fintype.card F : ℝ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d := max 2 (c + 1)
  have hd2 : 2 ≤ d := le_max_left _ _
  set ρ : ℝ := (2 : ℝ)⁻¹ ^ (d + 1)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 0 (f ρ ρ) * (2 : ℝ) ^ (d ^ 2 + 1))
  set m := max (d ^ 2 + 1) m₀
  have hmd1 : d + 1 ≤ m := by nlinarith [show d ^ 2 + 1 ≤ m from le_max_left _ _]
  obtain ⟨Fq, FQ, _, _, _, _, _, _, _, ω, b, hcardq, hcardQ, hb⟩ :=
    exists_finiteField_powerBasis 2 m d (by omega) (by omega)
  let : DecidableEq FQ := Classical.decEq FQ
  set k := 2 ^ (m - d - 1)
  let u₀ : Fq → FQ := fun x =>
    (∑ j : Fin d, C (ω ^ j.val) * X ^ (2 ^ (m - 1 - j.val))).eval (algebraMap Fq FQ x)
  let u₁ : Fq → FQ := fun x =>
    (∑ j : Fin d, C (ω ^ j.val) * X ^ (2 ^ (m - 2 - j.val))).eval (algebraMap Fq FQ x)
  set δ : ℝ := 1 - (2 : ℝ)⁻¹ ^ d
  have hpow (r : ℕ) (hr : r ≤ m) : (2 : ℝ) ^ (m - r) = (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ m := by
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (by positivity : (2 : ℝ) ^ r ≠ 0), ← pow_add,
      Nat.add_sub_cancel' hr]
  have hρ_eq : (k : ℝ) / (Fintype.card Fq : ℝ) = ρ := by
    rw [hcardq]
    simp only [k, ρ, Nat.cast_pow, Nat.cast_ofNat, show m - d - 1 = m - (d + 1) by omega,
      hpow (d + 1) hmd1, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hdist_eq : ((2 ^ m - 2 ^ (m - d) : ℕ) : ℝ) = δ * (Fintype.card Fq : ℝ) := by
    rw [hcardq, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (Nat.sub_le m d))]
    simp only [δ, Nat.cast_pow, Nat.cast_ofNat, hpow d (by omega)]
    ring
  refine ⟨FQ, Fq, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap Fq FQ, (algebraMap Fq FQ).injective, k, u₀, u₁, δ,
    pow_pos (by omega) _, by rw [hcardq]; exact Nat.pow_lt_pow_right (by omega) (by omega),
    ?_, ?_, (subfieldRS_proximityGap_obstruction hd2 hmd1 hcardq ω b hb).1, ?_⟩
  · rw [hρ_eq, sub_lt_sub_iff_left, Real.lt_sqrt (by positivity), ← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
  · rw [hρ_eq, sub_lt_sub_iff_left]
    exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
  · have hε_eq : (1 - (k : ℝ) / Fintype.card Fq) - δ = ρ := by
      rw [hρ_eq]
      simp only [ρ, δ, inv_pow, pow_succ]
      ring
    rw [hε_eq, hρ_eq]
    refine (by
      rw [hcardq, hcardQ]
      simpa only [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] using
        poly_bound_arith (le_max_right 2 (c + 1))
          (lt_of_lt_of_le hm₀ (Nat.cast_le.2 (le_max_right _ _))) :
      f ρ ρ * (Fintype.card Fq : ℝ) ^ c / (Fintype.card FQ : ℝ) ≤
        ((2 : ℝ) - 1) / (2 : ℝ) ^ (d ^ 2 + 1)).trans_lt ?_
    convert subfieldRS_density_gt_const hd2 (le_max_left _ m₀) hcardq ω b hb using 2
    exact congrArg Nat.cast <| Nat.card_congr <| Equiv.subtypeEquivRight fun _ => by
      simp only [← hdist_eq, Nat.cast_le, u₀, u₁, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C]
      rfl

end SubfieldRS

/-! ### Base-Field Below-Johnson Failure, Superpolynomial List Size, & Multiplicity Collapse -/

section Extensions

/-- Helper: correlated agreement `≤ p ^ (m - 2)` for the base-field Frobenius line. -/
private theorem baseFieldRS_corrAgree_le {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    (hm3 : 3 ≤ m) :
    IsCorrelatedAgreeLe (reedSolomon (id : Fq → Fq) (p ^ (m - 3) + 1) : Set (Fq → Fq))
      (fun x => x ^ (p ^ (m - 1))) (fun x => x ^ (p ^ (m - 2))) (p ^ (m - 2)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro T _ v₁ _ hv₁ hT
  obtain ⟨f₁, hf₁deg, hf₁eq⟩ := mem_reedSolomon.1 hv₁
  have hlt : p ^ (m - 3) + 1 ≤ p ^ (m - 2) := by
    have h1 : p ^ (m - 2) = p * p ^ (m - 3) := by rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
    have h2 : 1 ≤ p ^ (m - 3) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨hH_ne, hH_deg⟩ :=
    X_pow_sub_ne_zero_and_natDegree (k := p ^ (m - 2)) (hf₁deg.trans_le (by exact_mod_cast hlt))
  exact hH_deg ▸ Polynomial.card_le_natDegree_of_forall_eval_eq_zero hH_ne fun x hx => by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (hT x hx).2.trans (congrFun hf₁eq x).symm

/-- Helper: fiber size `≤ p - 1` for `c ↦ c ^ (p^(m-2)) / c ^ (p^(m-1))` on `Fqˣ`. -/
private theorem baseFieldRS_psi_fiber_le {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [CharP Fq p] (hm3 : 3 ≤ m) (c₀ : Fqˣ) :
    let ψ : Fqˣ → Fq := fun c => (c : Fq) ^ (p ^ (m - 2)) * ((c : Fq) ^ (p ^ (m - 1)))⁻¹
    (univ.filter fun c : Fqˣ => ψ c = ψ c₀).card ≤ p - 1 := by
  classical
  intro ψ
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hψ_eq (u : Fqˣ) : ψ u = (((u : Fq) ^ (p - 1)) ^ (p ^ (m - 2)))⁻¹ := by
    simp only [ψ, ← pow_mul, mul_comm (p - 1),
      show p ^ (m - 1) = p ^ (m - 2) + p ^ (m - 2) * (p - 1) by
        rw [← mul_one_add, Nat.add_sub_cancel' (by omega : 1 ≤ p), ← pow_succ,
          show m - 2 + 1 = m - 1 by omega],
      pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ u.ne_zero), one_mul]
  obtain ⟨hP_ne, hP_deg⟩ := X_pow_sub_ne_zero_and_natDegree (F := Fq) (k := p - 1) (g := 1)
    (by rw [Polynomial.degree_one]; exact_mod_cast (by omega : 0 < p - 1))
  have hinj : Function.Injective (fun c : Fqˣ => (c * c₀⁻¹ : Fqˣ).val) :=
    fun _ _ h => mul_right_cancel (Units.ext h)
  refine (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero
    hP_ne hinj.injOn fun c hc => ?_).trans hP_deg.le
  have hpow : (c : Fq) ^ (p - 1) = (c₀ : Fq) ^ (p - 1) :=
    iterateFrobenius_inj Fq p (m - 2) <| inv_injective <| by
      simpa only [iterateFrobenius_def, hψ_eq] using (mem_filter.1 hc).2
  simp [Polynomial.eval_sub, mul_pow, inv_pow, hpow]

/-- Helper: each unit `c : Fqˣ` yields a close codeword for `u₀ + ψ c * u₁`. -/
private theorem baseFieldRS_witness_close {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hm3 : 3 ≤ m) (hcardq : Fintype.card Fq = p ^ m) (c : Fqˣ) :
    let k := p ^ (m - 3) + 1
    let ψc : Fq := (c : Fq) ^ (p ^ (m - 2)) * ((c : Fq) ^ (p ^ (m - 1)))⁻¹
    ∃ v ∈ reedSolomon (id : Fq → Fq) k,
      hammingDist (fun x : Fq => x ^ (p ^ (m - 1)) + ψc * x ^ (p ^ (m - 2))) v ≤
        p ^ m - p ^ (m - 1) := by
  classical
  intro k ψc
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let vpoly : Fq[X] := C (-(((c : Fq) ^ (p ^ (m - 1)))⁻¹)) *
    ∑ e ∈ Finset.range (m - 2), C ((c : Fq) ^ (p ^ e)) * X ^ (p ^ e)
  have hvdeg : vpoly.degree < (k : WithBot ℕ) := degree_C_mul_lt _ <| degree_sum_lt fun _ he =>
    (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 <| Nat.lt_succ_of_le <|
      Nat.pow_le_pow_right (by omega) (by have := mem_range.1 he; omega))
  refine ⟨fun x => vpoly.eval x, eval_mem_reedSolomon (id : Fq → Fq) hvdeg, ?_⟩
  refine (Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn
    (s := univ.filter fun x : Fq => ∑ e ∈ Finset.range m, ((c : Fq) * x) ^ (p ^ e) = 0)
    fun x hx => ?_).trans_eq ?_
  · have h0 : ∑ e ∈ Finset.range m, (c : Fq) ^ (p ^ e) * x ^ (p ^ e) = 0 := by
      simpa [mul_pow] using (mem_filter.1 hx).2
    rw [show m = (m - 2) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      show m - 2 + 1 = m - 1 by omega] at h0
    have hden : (c : Fq) ^ (p ^ (m - 1)) ≠ 0 := pow_ne_zero _ c.ne_zero
    simp only [ψc, vpoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    apply mul_left_cancel₀ hden
    linear_combination h0 + ((c : Fq) ^ (p ^ (m - 2)) * x ^ (p ^ (m - 2)) +
      ∑ e ∈ Finset.range (m - 2), (c : Fq) ^ (p ^ e) * x ^ (p ^ e)) * mul_inv_cancel₀ hden
  · rw [hcardq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hli : LinearIndependent (ZMod p) (fun _ : Fin 1 => (c : Fq)) :=
      Fintype.linearIndependent_iff.2 fun g hg i => by
        fin_cases i
        simpa [Algebra.smul_def, c.ne_zero] using hg
    simpa using congrArg (p ^ m - ·)
      (trace_surj_zmod_tuple (p := p) (m := m) hcardq (by omega) _ hli)

/-- **Base-Field (`d = 1`) RS Failure Strictly Below the Johnson Bound:**
On `D = 𝔽_q` (`|𝔽_q| = p^m`, `m ≥ 3`, `(p, m) ≠ (2, 3)`), `k = p^(m-3) + 1`, the Frobenius line
`(X^(p^(m-1)), X^(p^(m-2)))` has correlated agreement `≤ p^(m-2)` yet achieves Hamming distance
`≤ p^m - p^(m-1)` (`1 - 1/p < 1 - √(k/p^m)`) on at least `(p^m - 1) / (p - 1)` scalars. -/
theorem baseFieldRS_below_johnson_obstruction {p m : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p]
    (hm3 : 3 ≤ m) (hpm : ¬(p = 2 ∧ m = 3)) (hcardq : Fintype.card Fq = p ^ m) :
    let k := p ^ (m - 3) + 1
    let u₀ : Fq → Fq := fun x => x ^ (p ^ (m - 1))
    let u₁ : Fq → Fq := fun x => x ^ (p ^ (m - 2))
    IsCorrelatedAgreeLe (reedSolomon (id : Fq → Fq) k : Set (Fq → Fq)) u₀ u₁ (p ^ (m - 2)) ∧
    (1 : ℝ) - 1 / (p : ℝ) < 1 - Real.sqrt ((k : ℝ) / (p ^ m : ℝ)) ∧
    (p ^ m - 1) / (p - 1) ≤
      Nat.card {z : Fq // ∃ v ∈ reedSolomon (id : Fq → Fq) k,
        hammingDist (fun x => u₀ x + z * u₁ x) v ≤ p ^ m - p ^ (m - 1)} := by
  classical
  let : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  intro k u₀ u₁
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨baseFieldRS_corrAgree_le hm3, ?_, ?_⟩
  · have hstrict : k < p ^ (m - 2) := by
      have h1 : p ^ (m - 2) = p * p ^ (m - 3) := by
        rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
      rcases le_or_gt 4 m with hm4 | hm4
      · have : 2 ≤ p ^ (m - 3) :=
          hp2.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        dsimp only [k]
        nlinarith
      · have : m = 3 := by omega
        subst this
        simp only [k, Nat.sub_self, pow_zero, show 3 - 2 = 1 by rfl, pow_one]
        omega
    rw [sub_lt_sub_iff_left, Real.sqrt_lt' (by positivity), div_pow, one_pow,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right hstrict (by positivity)).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel (by omega)] : p ^ (m - 2) * p ^ 2 = p ^ m)
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let ψ : Fqˣ → Fq := fun c => (c : Fq) ^ (p ^ (m - 2)) * ((c : Fq) ^ (p ^ (m - 1)))⁻¹
    have hle : (univ : Finset Fqˣ).card ≤ ((univ : Finset Fqˣ).image ψ).card * (p - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := ψ) (s := univ) (t := univ.image ψ)
        fun _ hx => mem_image_of_mem _ hx]
      exact (Finset.sum_le_sum (g := fun _ => p - 1) fun _ hz =>
        let ⟨c₀, _, h⟩ := mem_image.1 hz
        h ▸ baseFieldRS_psi_fiber_le hm3 c₀).trans (by simp)
    rw [card_univ, Fintype.card_units, hcardq] at hle
    exact (Nat.div_le_of_le_mul (by rwa [mul_comm])).trans
      (Finset.card_le_card (s := (univ : Finset Fqˣ).image ψ) fun _ hz =>
        let ⟨c, _, h⟩ := mem_image.1 hz
        h ▸ mem_filter.2 ⟨mem_univ _, baseFieldRS_witness_close hm3 hcardq c⟩)

/-- Helper: for any `t`-dimensional subspace `W ≤ Fq`, `X ^ (p ^ t) - pSubspacePoly Wfin` has
degree `< p ^ (t - 1) + 1`. -/
private theorem subspace_residual_degree_lt {p t : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (ht : 1 ≤ t)
    (W : Submodule (ZMod p) Fq) (Wfin : Finset Fq) (hWfin : ∀ x, x ∈ Wfin ↔ x ∈ W)
    (hWdim : finrank (ZMod p) W = t) :
    (X ^ (p ^ t) - pSubspacePoly Wfin).degree < ((p ^ (t - 1) + 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨a, ha0, _, hpoly⟩ := pSubspacePoly_linearized W Wfin hWfin hWdim
  rw [hpoly, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ha0, map_one, Nat.sub_zero, one_mul, sub_add_eq_sub_sub, sub_self,
    zero_sub, Polynomial.degree_neg]
  exact degree_sum_lt fun j _ =>
    (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 <|
      Nat.lt_succ_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (show t - j.succ.val ≤ t - 1 by simp; omega)))

/-- Helper: distinct `t`-dimensional subspaces produce distinct residual codewords on `Fq`. -/
private theorem subspace_residual_injOn {p m t : ℕ} [Fact p.Prime] {Fq K : Type*} [Field Fq]
    [Fintype Fq] [CharP Fq p] [Algebra (ZMod p) Fq] [Field K] [Algebra Fq K]
    (ht1 : 1 ≤ t) (htm : t < m) (hcardq : Fintype.card Fq = p ^ m)
    (Wfin : Submodule (ZMod p) Fq → Finset Fq)
    (hWfin : ∀ W x, x ∈ Wfin W ↔ x ∈ W) :
    ∀ W₁ W₂ : Submodule (ZMod p) Fq,
      finrank (ZMod p) W₁ = t → finrank (ZMod p) W₂ = t →
      (fun x : Fq => ((X ^ (p ^ t) - pSubspacePoly (Wfin W₁)).map (algebraMap Fq K)).eval
          (algebraMap Fq K x)) =
        (fun x : Fq => ((X ^ (p ^ t) - pSubspacePoly (Wfin W₂)).map (algebraMap Fq K)).eval
          (algebraMap Fq K x)) →
      W₁ = W₂ := by
  intro W₁ W₂ h₁ h₂ heq
  let fW : Submodule (ZMod p) Fq → Fq[X] := fun W => X ^ (p ^ t) - pSubspacePoly (Wfin W)
  have hpoly_eq : fW W₁ = fW W₂ := by
    by_contra hne
    have hdiff_ne : fW W₁ - fW W₂ ≠ 0 := sub_ne_zero.2 hne
    have hdiff_deg : (fW W₁ - fW W₂).natDegree < p ^ (t - 1) + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hdiff_ne).2 (lt_of_le_of_lt
        (Polynomial.degree_sub_le _ _) (max_lt
          (subspace_residual_degree_lt ht1 W₁ (Wfin W₁) (hWfin W₁) h₁)
          (subspace_residual_degree_lt ht1 W₂ (Wfin W₂) (hWfin W₂) h₂)))
    have hcard := Polynomial.card_le_natDegree_of_forall_eval_eq_zero (s := (univ : Finset Fq))
      hdiff_ne fun x _ => (algebraMap Fq K).injective <| by
        simpa [fW, Polynomial.eval_map, Polynomial.eval₂_at_apply, sub_eq_zero] using
          (congrFun heq x).symm
    rw [card_univ, hcardq] at hcard
    have : p ^ (t - 1) < p ^ m := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
    omega
  exact submodule_eq_of_pSubspacePoly_eq (hWfin W₁) (hWfin W₂) (sub_right_injective hpoly_eq)

/-- **Field-Independent Superpolynomial RS List-Size Explosion:**
For any prime `p`, `m ≥ 4`, `t = m / 2`, `k = p ^ (t - 1) + 1`, and *every* field extension `K / Fq`
(`|Fq| = p ^ m`), the word `u(x) = (algebraMap Fq K x) ^ (p ^ t)` has at least `gaussianBinom p m t`
(`> p ^ (t * (m - t))`) distinct codewords in `reedSolomon (algebraMap Fq K) k` within Hamming
distance `p ^ m - p ^ t` (strictly past the Johnson bound). -/
theorem reedSolomon_superpolynomial_listSize_explosion {p m : ℕ} [Fact p.Prime]
    {Fq K : Type*} [Field Fq] [Fintype Fq] [CharP Fq p]
    [Field K] [DecidableEq K] [Algebra Fq K]
    (hm4 : 4 ≤ m) (hcardq : Fintype.card Fq = p ^ m) :
    let t := m / 2
    let k := p ^ (t - 1) + 1
    let α : Fq → K := algebraMap Fq K
    let u : Fq → K := fun x => (α x) ^ (p ^ t)
    p ^ (t * (m - t)) < gaussianBinom p m t ∧
    (p ^ t) ^ 2 < k * p ^ m ∧
    ∃ L : Finset (Fq → K),
      gaussianBinom p m t ≤ L.card ∧
      ∀ v ∈ L, v ∈ reedSolomon α k ∧ hammingDist u v ≤ p ^ m - p ^ t := by
  classical
  let : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  intro t k α u
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ht2 : 2 ≤ t := by omega
  have h2tm : 2 * t ≤ m := Nat.mul_div_le m 2
  refine ⟨pow_lt_gaussianBinom (by omega) (by omega), ?_, ?_⟩
  · calc (p ^ t) ^ 2 = p ^ (2 * t) := by rw [← pow_mul, mul_comm]
      _ < p ^ (t - 1 + m) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = p ^ (t - 1) * p ^ m := pow_add p (t - 1) m
      _ < (p ^ (t - 1) + 1) * p ^ m := by nlinarith [pow_pos (by omega : 0 < p) m]
  · let Wset : Finset (Submodule (ZMod p) Fq) := univ.filter fun W => finrank (ZMod p) W = t
    let Wfin : Submodule (ZMod p) Fq → Finset Fq := fun W => univ.filter (· ∈ W)
    let wordW : Submodule (ZMod p) Fq → (Fq → K) := fun W x =>
      ((X ^ (p ^ t) - pSubspacePoly (Wfin W)).map (algebraMap Fq K)).eval (α x)
    have hinj : Set.InjOn wordW Wset := fun W₁ h₁ W₂ h₂ heq =>
      subspace_residual_injOn (p := p) (m := m) (t := t) (by omega) (by omega) hcardq
        Wfin (fun _ _ => by simp [Wfin]) W₁ W₂ (mem_filter.1 h₁).2 (mem_filter.1 h₂).2 heq
    refine ⟨Wset.image wordW, by
      rw [Finset.card_image_of_injOn hinj,
        card_filter_finrank_eq_gaussianBinom (p := p) (m := m) (s := t) hcardq], fun _ hv => ?_⟩
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hv
    refine ⟨eval_mem_reedSolomon α (by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap Fq K).injective]
      exact subspace_residual_degree_lt (by omega) W (Wfin W) (fun _ => by simp [Wfin])
        (mem_filter.1 hW).2), ?_⟩
    refine (Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn (s := Wfin W) fun x hx => by
      simp [wordW, u, α, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        pSubspacePoly_eval_eq_zero hx]).trans_eq ?_
    rw [hcardq, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
      (mem_filter.1 hW).2]

/-- Helper: in prime characteristic `p`, `hasseDeriv j (f.comp (X ^ (p ^ a))) = 0` for all
`1 ≤ j < p ^ a`. -/
private theorem hasseDeriv_comp_X_pow_char_pow {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (a : ℕ) (f : F[X]) {j : ℕ} (hj1 : 1 ≤ j) (hja : j < p ^ a) :
    Polynomial.hasseDeriv j (f.comp (X ^ (p ^ a))) = 0 := by
  have hmon (e : ℕ) : Polynomial.hasseDeriv j ((X : F[X]) ^ (p ^ a * e)) = 0 := by
    rw [hasseDeriv_X_pow]
    have hdiv : p ∣ (p ^ a * e).choose j := by
      have hc := congrArg (fun Q : (ZMod p)[X] => Q.coeff j)
        (by rw [pow_mul, add_pow_char_pow, one_pow] :
          ((1 + X : (ZMod p)[X]) ^ (p ^ a * e)) = (1 + X ^ (p ^ a)) ^ e)
      rw [add_comm, Polynomial.coeff_X_add_one_pow, add_comm 1 (X ^ (p ^ a)), add_pow,
        Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun r _ => by
          have hne : j ≠ p ^ a * r := by
            rcases r with _ | r'
            · omega
            · have := Nat.le_mul_of_pos_right (p ^ a) (show 0 < r' + 1 by omega)
              omega
          rw [one_pow, mul_one, ← pow_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow,
            ite_eq_right hne, zero_mul]] at hc
      exact (ZMod.natCast_eq_zero_iff _ p).1 hc
    rw [(CharP.cast_eq_zero_iff F p _).2 hdiv, map_zero, zero_mul]
  induction f using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => rw [Polynomial.add_comp, map_add, ih₁, ih₂, add_zero]
  | monomial e c =>
    rw [Polynomial.monomial_comp, ← pow_mul, ← Polynomial.smul_eq_C_mul, map_smul, hmon e,
      smul_zero]

/-- Helper: correlated agreement upper bound `≤ k'` for the `p ^ a`-lifted multiplicity line. -/
private theorem smallChar_mult_corrAgree_le {p m d a : ℕ} [Fact p.Prime]
    {Fq FQ : Type*} [Field Fq] [Field FQ] [Fintype Fq] [DecidableEq FQ]
    [CharP Fq p] [Algebra Fq FQ]
    (hd : 2 ≤ d) (hmda : d + a + 1 ≤ m) (ω : FQ) (b : Basis (Fin d) Fq FQ)
    (hb : ∀ j : Fin d, b j = ω ^ j.val) :
    let s := p ^ a
    let k' := p ^ (m - d - 1)
    let k := s * k'
    let D : Finset FQ := univ.image (algebraMap Fq FQ)
    let u₀p : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁p : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    let u₀ : D → Fin s → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ s) else 0
    let u₁ : D → Fin s → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ s) else 0
    IsCorrelatedAgreeLe (multiplicityCode D k s : Set (D → Fin s → FQ)) u₀ u₁ k' := by
  classical
  intro s k' k D u₀p u₁p u₀ u₁ T _ v₁ _ hv₁ hT
  have hs_pos : 0 < s := pow_pos (Fact.out : p.Prime).pos a
  obtain ⟨f₁, hf₁⟩ := LinearMap.mem_range.1 hv₁
  let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  let g : Fq[X] := ∑ e ∈ Finset.range k, C (ℓ (f₁.val.coeff e)) * X ^ e
  obtain ⟨hH_ne, hH_deg⟩ := X_pow_sub_ne_zero_and_natDegree (k := k) (g := g) <|
    degree_sum_lt fun e he =>
      (Polynomial.degree_C_mul_X_pow_le e _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 he))
  choose yOf hyOf using fun x : D => (mem_image.1 x.property).imp fun _ h => h.2
  have hdvd_x (x : D) (hx : x ∈ T) : (X - C (yOf x)) ^ s ∣ X ^ k - g :=
    Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff.2 fun j hj => by
      rw [Polynomial.taylor_coeff]
      have hjet := congrArg ℓ <| congrFun ((hT x hx).2.trans (congrFun hf₁.symm x)) ⟨j, hj⟩
      dsimp only [u₁, multiplicityEncode, LinearMap.coe_mk, AddHom.coe_mk, hasseJet] at hjet
      rw [← hyOf x, coord_eval_hasseDeriv_proj ℓ (mem_degreeLT.1 f₁.property) (yOf x) j] at hjet
      simp only [map_sub, Polynomial.eval_sub, sub_eq_zero, g]
      rw [← hjet]
      split_ifs with hj0
      · subst hj0
        rw [← map_pow, coord_last_eval_u₁ hd (by omega) ω b hb ((yOf x) ^ s)]
        simp [k, k', pow_mul]
      · rw [map_zero,
          show (X ^ k : Fq[X]) = (X ^ k').comp (X ^ s) by simp [k, Polynomial.pow_comp, ← pow_mul],
          hasseDeriv_comp_X_pow_char_pow (p := p) a (X ^ k') (by omega) hj, Polynomial.eval_zero]
  have hle := Polynomial.natDegree_le_of_dvd (Finset.prod_dvd_of_coprime
    (fun x₁ _ x₂ _ hne => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub <| isUnit_iff_ne_zero.2 <|
      sub_ne_zero.2 fun h => hne <| Subtype.ext <|
        (hyOf x₁).symm.trans ((congrArg (algebraMap Fq FQ) h).trans (hyOf x₂))).pow) hdvd_x) hH_ne
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _,
    hH_deg] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    smul_eq_mul] at hle
  exact Nat.le_of_mul_le_mul_left (by rwa [mul_comm] at hle) hs_pos

/-- Helper: transferring a subfield-RS Hamming distance bound into
`multiplicityCode D (p^a * k') (p^a)` via the `p^a`-th power composition `f ↦ f(X^{p^a})`. -/
private theorem smallChar_mult_hammingDist_le {p a k' d : ℕ} [Fact p.Prime]
    {Fq FQ : Type*} [Field Fq] [Field FQ] [Fintype Fq] [DecidableEq FQ]
    [CharP Fq p] [CharP FQ p] [Algebra Fq FQ]
    (u₀p u₁p f : FQ[X]) (hfdeg : f.degree < (k' : WithBot ℕ)) (z : FQ)
    (hdist : hammingDist (fun x : Fq => (u₀p + C z * u₁p).eval (algebraMap Fq FQ x))
      (fun x : Fq => f.eval (algebraMap Fq FQ x)) ≤ d) :
    let s := p ^ a
    let D : Finset FQ := univ.image (algebraMap Fq FQ)
    let u₀ : D → Fin s → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ s) else 0
    let u₁ : D → Fin s → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ s) else 0
    ∃ v ∈ multiplicityCode D (s * k') s,
      hammingDist (fun x j => u₀ x j + z * u₁ x j) v ≤ d := by
  classical
  intro s D u₀ u₁
  have hs_pos : 0 < s := pow_pos (Fact.out : p.Prime).pos a
  let ft : FQ[X] := f.comp (X ^ s)
  have hft_deg : ft.degree < ((s * k' : ℕ) : WithBot ℕ) := by
    by_cases hf0 : f = 0
    · simp only [ft, hf0, Polynomial.zero_comp, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · refine Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 ?_)
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      exact (Nat.mul_lt_mul_of_pos_right ((Polynomial.natDegree_lt_iff_degree_lt hf0).2 hfdeg)
        hs_pos).trans_eq (mul_comm k' s)
  refine ⟨multiplicityEncode D (s * k') s ⟨ft, mem_degreeLT.2 hft_deg⟩,
    LinearMap.mem_range_self _ _, ?_⟩
  have hft_jet (x : D) :
      hasseJet s x.val ft =
        fun j => if j.val = 0 then f.eval (x.val ^ s) else 0 := funext fun j => by
    simp only [hasseJet, ft]
    split_ifs with hj0
    · simp [hj0, Polynomial.eval_comp]
    · rw [hasseDeriv_comp_X_pow_char_pow (p := p) a f (by omega) j.isLt, Polynomial.eval_zero]
  choose yOf hyOf using fun x : D => (mem_image.1 x.property).imp fun _ h => h.2
  have hy_inj : Function.Injective fun x : D => (yOf x) ^ s := fun x₁ x₂ h =>
    Subtype.ext <| (hyOf x₁).symm.trans <|
      (congrArg (algebraMap Fq FQ) <|
        iterateFrobenius_inj Fq p a (by simpa only [iterateFrobenius_def] using h)).trans (hyOf x₂)
  refine (Finset.card_le_card_of_injOn (fun x : D => (yOf x) ^ s)
    (t := univ.filter fun y : Fq =>
      (u₀p + C z * u₁p).eval (algebraMap Fq FQ y) ≠ f.eval (algebraMap Fq FQ y))
    (fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩) hy_inj.injOn).trans hdist
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (mem_filter.1 hx).2
  change u₀ x j + z * u₁ x j ≠ hasseJet s x.val ft j at hj
  rw [hft_jet x] at hj
  by_cases hj0 : j.val = 0
  · simpa only [u₀, u₁, hj0, ↓reduceIte, map_pow, hyOf x, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] using hj
  · simp only [u₀, u₁, hj0, ↓reduceIte, mul_zero, add_zero, ne_eq, not_true_eq_false] at hj

/-- **Small-Characteristic Multiplicity Code Collapse:**
in characteristic `p` with `d ≥ 2` and `m ≥ d + a + 1`, lifting `(u₀, u₁)` via `x ↦ x^(p^a)`
embeds the subfield-RS obstruction into `multiplicityCode D k s` for arbitrarily large `s = p ^ a`,
achieving correlated agreement `≤ k' = ρ * p ^ m` yet distance `≤ p ^ m - p ^ (m - d)` on at least
`gaussianBinom p m d - (p ^ m) ^ (d - 1) + 1` scalars `z ∈ 𝔽_Q`. -/
theorem smallChar_multiplicity_proximityGap_obstruction {p m d a : ℕ} [Fact p.Prime]
    {Fq FQ : Type*} [Field Fq] [Field FQ] [Fintype Fq] [DecidableEq FQ]
    [CharP Fq p] [CharP FQ p] [Algebra Fq FQ]
    (hd : 2 ≤ d) (hmda : d + a + 1 ≤ m)
    (hcardq : Fintype.card Fq = p ^ m) (ω : FQ) (b : Basis (Fin d) Fq FQ)
    (hb : ∀ j : Fin d, b j = ω ^ j.val) :
    let s := p ^ a
    let k' := p ^ (m - d - 1)
    let k := s * k'
    let D : Finset FQ := univ.image (algebraMap Fq FQ)
    let u₀p : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 1 - j.val))
    let u₁p : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (p ^ (m - 2 - j.val))
    let u₀ : D → Fin s → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ s) else 0
    let u₁ : D → Fin s → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ s) else 0
    IsCorrelatedAgreeLe (multiplicityCode D k s : Set (D → Fin s → FQ)) u₀ u₁ k' ∧
    gaussianBinom p m d ≤
      Nat.card {z : FQ // ∃ v ∈ multiplicityCode D k s,
        hammingDist (fun x j => u₀ x j + z * u₁ x j) v ≤ p ^ m - p ^ (m - d)} +
        ((p ^ m) ^ (d - 1) - 1) := by
  intro s k' k D u₀p u₁p u₀ u₁
  refine ⟨smallChar_mult_corrAgree_le hd hmda ω b hb,
    gaussianBinom_le_of_subfieldRS_transfer hd (by omega) hcardq ω b hb _ fun z f hfdeg hdist =>
      smallChar_mult_hammingDist_le (p := p) (a := a) u₀p u₁p f hfdeg z hdist⟩

/-- **Small-Characteristic Hasse-Derivative Kernel Dimension Collapse:**
Whenever `k ≥ p + 1` in prime characteristic `p`, `f ↦ f^{[1]}` on `degreeLT F k` has kernel
dimension at least `2` (spanned by `1` and `X ^ p`), violating the order-1 kernel bound `≤ 1`. -/
theorem smallChar_hasseDeriv_ker_ge_two {p k : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (hk : p + 1 ≤ k) :
    let D1 : degreeLT F k →ₗ[F] F[X] := (Polynomial.hasseDeriv 1).comp (degreeLT F k).subtype
    2 ≤ finrank F (LinearMap.ker D1) := by
  intro D1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let v : Fin 2 → LinearMap.ker D1 := ![
    ⟨⟨1, mem_degreeLT.2 (by rw [Polynomial.degree_one]; exact_mod_cast (by omega : 0 < k))⟩,
      LinearMap.mem_ker.2 (by simp [D1])⟩,
    ⟨⟨X ^ p, mem_degreeLT.2 (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : p < k))⟩,
      LinearMap.mem_ker.2 (by
        simp only [D1, LinearMap.comp_apply, Submodule.coe_subtype, hasseDeriv_X_pow,
          Nat.choose_one_right, CharP.cast_eq_zero F p, map_zero, zero_mul])⟩]
  have hli_poly : LinearIndependent F (fun i : Fin 2 => (v i).val.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpoly : C (c 0) + C (c 1) * X ^ p = 0 := by
      simpa [v, Fin.sum_univ_two, Polynomial.smul_eq_C_mul] using hc
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    fin_cases i
    · simpa [hp0, hp0.symm] using congrArg (fun Q : F[X] => Q.coeff 0) hpoly
    · simpa [hp0, Polynomial.coeff_C] using congrArg (fun Q : F[X] => Q.coeff p) hpoly
  have : FiniteDimensional F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  exact Fintype.card_fin 2 ▸
    (LinearIndependent.of_comp ((degreeLT F k).subtype.comp (LinearMap.ker D1).subtype)
      hli_poly).fintype_card_le_finrank

end Extensions

end Cslib.Code.Capacity
