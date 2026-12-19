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
import Mathlib.Tactic.FieldSimp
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
  ext n; rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases h : n = e - j
  · by_cases hje : j ≤ e
    · subst h; rw [Nat.sub_add_cancel hje]; simp
    · have hne : n + j ≠ e := by omega
      have hch : e.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hne, hch]
  · have hne : n + j ≠ e := fun h' => h (by omega)
    simp [h, hne]

/-- Helper: degree-`< k` polynomial expands as its range-`k` monomial sum. -/
private theorem poly_eq_sum_range_of_degree_lt {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    (hf : f.degree < (k : WithBot ℕ)) :
    f = ∑ e ∈ Finset.range k, C (f.coeff e) * X ^ e := by
  ext e; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases he : e < k
  · rw [Finset.sum_eq_single e (fun r _ hne => by simp [hne.symm])
      (fun h => absurd (mem_range.2 he) h)]; simp
  · rw [Finset.sum_eq_zero fun r hr => by
      simp [(Nat.ne_of_lt (lt_of_lt_of_le (mem_range.1 hr) (not_lt.1 he))).symm]]
    exact Polynomial.coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 he))

/-- Helper: subtracting a `< k`-degree linear-functional projection from `X ^ k` gives a nonzero
polynomial of exact `natDegree = k`. -/
private theorem monic_sub_proj_poly {Fq FQ : Type*} [Field Fq] [Field FQ] [Algebra Fq FQ]
    (ℓ : FQ →ₗ[Fq] Fq) {k : ℕ} (hk : 0 < k) (f₁ : FQ[X]) :
    let g : Fq[X] := ∑ e ∈ Finset.range k, C (ℓ (f₁.coeff e)) * X ^ e
    (X ^ k - g) ≠ 0 ∧ (X ^ k - g).natDegree = k := by
  intro g
  have hg_deg : g.degree < (k : WithBot ℕ) := degree_sum_lt fun e he =>
    (Polynomial.degree_C_mul_X_pow_le e _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 he))
  refine ⟨fun h0 => lt_irrefl _ (Polynomial.degree_X_pow (R := Fq) k ▸ sub_eq_zero.1 h0 ▸ hg_deg),
    ?_⟩
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow k
  · by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]; exact hk
    · rw [Polynomial.natDegree_X_pow]; exact (Polynomial.natDegree_lt_iff_degree_lt hg0).2 hg_deg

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
  classical
  intro k u₀ u₁ T v₀ v₁ _ hv₁ hT
  obtain ⟨f₁, hf₁deg, hf₁eq⟩ := mem_reedSolomon.1 hv₁
  let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  let g : Fq[X] := ∑ e ∈ Finset.range k, C (ℓ (f₁.coeff e)) * X ^ e
  let H : Fq[X] := X ^ k - g
  have hH := monic_sub_proj_poly ℓ (k := k) (pow_pos (Fact.out : p.Prime).pos _) f₁
  have hH_ne : H ≠ 0 := hH.1
  have hH_deg : H.natDegree = k := hH.2
  have hroot : ∀ i ∈ T, H.eval (α i) = 0 := fun i hi => by
    have hl_eq := congrArg ℓ ((hT i hi).2.trans (congrFun hf₁eq i).symm)
    dsimp only [Function.comp_apply] at hl_eq
    have hl_u₁ : ℓ (u₁.eval (algebraMap Fq FQ (α i))) = (α i) ^ k := by
      simp only [u₁, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
      rw [map_sum, Finset.sum_eq_single ⟨d - 1, by omega⟩]
      · have hexp : m - 2 - (d - 1) = m - d - 1 := by omega
        rw [mul_comm, ← Algebra.smul_def, map_smul, ← hb, hexp]; simp [ℓ, k]
      · intro j _ hne
        rw [mul_comm, ← Algebra.smul_def, map_smul, ← hb]
        simp [ℓ, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne.symm]
      · intro h; exact absurd (mem_univ _) h
    have hl_f₁ : ℓ (f₁.eval (algebraMap Fq FQ (α i))) = g.eval (α i) := by
      conv_lhs => rw [poly_eq_sum_range_of_degree_lt hf₁deg]
      simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_comm (f₁.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [hl_u₁, hl_f₁] at hl_eq
    simp only [H, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hl_eq, sub_self]
  have hsub : T.image α ⊆ H.roots.toFinset := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hH_ne).2 (hroot i hi))
  calc T.card = (T.image α).card := (Finset.card_image_of_injective T hα).symm
    _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ = k := hH_deg

omit [Fact p.Prime] in
/-- Helper: trace-kernel agreement identity for the degree-`< k` polynomial `vpoly`. -/
private theorem subfieldRS_agree_on_trace_ker (hd : 2 ≤ d) (hmd : d + 1 ≤ m)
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
  have hTr0 : ∀ i : Fin d, ∑ e ∈ Finset.range m,
      algebraMap Fq FQ ((c i) ^ (p ^ e)) * (algebraMap Fq FQ x) ^ (p ^ e) = 0 := fun i => by
    have h0 := congrArg (algebraMap Fq FQ) (hTr i)
    simpa only [map_sum, mul_pow, map_mul, map_pow, map_zero] using h0
  have hlhs : (u₀ + C zW * u₁).eval (algebraMap Fq FQ x) =
      ∑ r : Fin (d + 1), γ r * (algebraMap Fq FQ x) ^ (p ^ (m - 1 - r.val)) := by
    simp only [u₀, u₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, hγ_def, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp
    · conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ite_false, zero_mul, zero_add,
        Fin.val_succ, Nat.le_add_left, ite_true, Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun (j : Fin d) _ => by
        have : m - 1 - (j.val + 1) = m - 2 - j.val := by omega
        rw [this]; ring
  rw [hlhs]; apply sub_eq_zero.1
  have hsub_tr : (∑ r : Fin (d + 1), γ r * (algebraMap Fq FQ x) ^ (p ^ (m - 1 - r.val))) -
      vpoly.eval (algebraMap Fq FQ x) =
      ∑ i : Fin d, lam i * ∑ e ∈ Finset.range m,
        algebraMap Fq FQ ((c i) ^ (p ^ e)) * (algebraMap Fq FQ x) ^ (p ^ e) := by
    simp only [vpoly, Polynomial.eval_neg, sub_neg_eq_add, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have htop : ∑ r : Fin (d + 1), γ r * (algebraMap Fq FQ x) ^ (p ^ (m - 1 - r.val)) =
        ∑ i : Fin d, lam i * ∑ r : Fin (d + 1),
          algebraMap Fq FQ ((c i) ^ (p ^ (m - 1 - r.val))) *
            (algebraMap Fq FQ x) ^ (p ^ (m - 1 - r.val)) := by
      simp_rw [hlam, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [htop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add]; congr 1
    have hsplit : Finset.range m =
        Finset.range (m - d - 1) ∪
          (univ : Finset (Fin (d + 1))).image (fun r => m - 1 - r.val) := by
      ext e; simp only [mem_range, mem_union, mem_image, mem_univ, true_and]
      constructor
      · intro he
        by_cases hlt : e < m - d - 1
        · exact Or.inl hlt
        · exact Or.inr ⟨⟨m - 1 - e, by omega⟩, by change m - 1 - (m - 1 - e) = e; omega⟩
      · rintro (hlt | ⟨r, rfl⟩)
        · omega
        · have := r.isLt; omega
    have hdisj : Disjoint (Finset.range (m - d - 1))
        ((univ : Finset (Fin (d + 1))).image (fun r => m - 1 - r.val)) :=
      Finset.disjoint_left.2 fun e h1 h2 => by
        obtain ⟨r, _, rfl⟩ := mem_image.1 h2
        have := Finset.mem_range.1 h1; have := r.isLt; omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun r₁ _ r₂ _ h => Fin.ext (by
        have := r₁.isLt; have := r₂.isLt; omega)), add_comm]
  exact hsub_tr.trans (Finset.sum_eq_zero fun i _ => by rw [hTr0 i, mul_zero])

/-- Helper: orthogonality `∑ r, a r * γ r = 0` for the rational witness scalar `zW = phiMap ω`. -/
private theorem subfieldRS_gamma_orth (hd : 2 ≤ d) (ω : FQ) (a : Fin (d + 1) → Fq)
    (ha0 : a 0 = 1) (hden : (∑ j : Fin d, algebraMap Fq FQ (a j.succ) * ω ^ j.val) ≠ 0) :
    let zW := phiMap ω (fun j : Fin d => a j.succ)
    let γ : Fin (d + 1) → FQ := fun r =>
      (if r.val < d then ω ^ r.val else 0) + (if 1 ≤ r.val then zW * ω ^ (r.val - 1) else 0)
    ∑ r : Fin (d + 1), algebraMap Fq FQ (a r) * γ r = 0 := by
  intro zW γ
  have hsplit : ∑ r : Fin (d + 1), algebraMap Fq FQ (a r) * γ r =
      (1 + ∑ j : Fin (d - 1), algebraMap Fq FQ (a ⟨j.val + 1, by have := j.isLt; omega⟩) *
        ω ^ (j.val + 1)) +
      zW * (∑ j : Fin d, algebraMap Fq FQ (a j.succ) * ω ^ j.val) := by
    simp only [γ, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ite_false,
        mul_zero, add_zero, Fin.val_castSucc, Fin.isLt, ite_true]
      have hsum1 : ∑ x : Fin d, algebraMap Fq FQ (a x.castSucc) * ω ^ x.val =
          ∑ x : Fin (d - 1 + 1),
            algebraMap Fq FQ (a (Fin.cast (Nat.sub_add_cancel (by omega)) x).castSucc) *
              ω ^ (Fin.cast (Nat.sub_add_cancel (by omega)) x).val :=
        Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (by omega)).symm) _ _
          fun _ => by simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      rw [hsum1, Fin.sum_univ_succ]
      have h0 : (Fin.cast (Nat.sub_add_cancel (by omega)) (0 : Fin (d - 1 + 1))).castSucc = 0 :=
        Fin.ext (by simp)
      rw [h0, ha0, map_one]; simp only [Fin.val_cast, Fin.val_zero, pow_zero, mul_one]; congr 1
    · rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ite_false,
        mul_zero, zero_add, Fin.val_succ, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, show zW = phiMap ω (fun j : Fin d => a j.succ) from rfl, phiMap,
    div_mul_cancel₀ _ hden]
  have hsucc : ∀ j : Fin (d - 1),
      (⟨j.val, by have := j.isLt; omega⟩ : Fin d).succ = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
    fun j => Fin.ext (by simp)
  simp_rw [hsucc]; ring

/-- Helper: degree bound `vpoly.degree < p ^ (m - d - 1)`. -/
private theorem subfieldRS_vpoly_degree_lt (lam : Fin d → FQ) (c : Fin d → Fq) :
    (-∑ i : Fin d, C (lam i) *
      ∑ e ∈ Finset.range (m - d - 1),
        C (algebraMap Fq FQ ((c i) ^ (p ^ e))) * X ^ (p ^ e)).degree <
      ((p ^ (m - d - 1) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_neg]
  exact degree_sum_lt fun i _ => degree_C_mul_lt _ <| degree_sum_lt fun e he =>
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
  have hγ_orth : ∑ r : Fin (d + 1), algebraMap Fq FQ (a r) * γ r = 0 :=
    subfieldRS_gamma_orth hd ω a ha0 hden
  have : FiniteDimensional (ZMod p) W :=
    Module.finite_of_finrank_pos (by omega : 0 < finrank (ZMod p) W)
  let bw : Basis (Fin d) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hWdim
  let w : Fin d → Fq := fun i => (bw i : Fq)
  have hw_li : LinearIndependent (ZMod p) w := bw.linearIndependent.map' W.subtype W.ker_subtype
  have hw_liQ : LinearIndependent (ZMod p) (fun i => algebraMap Fq FQ (w i)) :=
    hw_li.map' ((Algebra.linearMap Fq FQ).restrictScalars (ZMod p))
      (LinearMap.ker_eq_bot.2 (algebraMap Fq FQ).injective)
  have hroot : ∀ i : Fin d, ∑ r : Fin (d + 1),
      algebraMap Fq FQ (a r) * (algebraMap Fq FQ (w i)) ^ (p ^ (d - r.val)) = 0 := fun i => by
    have h0 : (pSubspacePoly (univ.filter fun x : Fq => x ∈ W)).eval (w i) = 0 := by
      simp only [pSubspacePoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (mem_filter.2 ⟨mem_univ _, (bw i).property⟩) (sub_self _)
    rw [hpoly] at h0
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, map_zero] using
      congrArg (algebraMap Fq FQ) h0
  obtain ⟨lam, hlam⟩ := exists_moore_linear_comb (p := p) (fun i => algebraMap Fq FQ (w i))
    hw_liQ (fun r => algebraMap Fq FQ (a r)) (by rw [ha0, map_one]) hroot γ hγ_orth
  let c : Fin d → Fq := fun i => (w i) ^ (p ^ (d + 1))
  have hc_li : LinearIndependent (ZMod p) c := by
    let φpow : Fq →ₗ[ZMod p] Fq :=
      { toFun := fun x => x ^ (p ^ (d + 1))
        map_add' := fun x y => add_pow_char_pow x y p (d + 1)
        map_smul' := fun t x => by
          rw [RingHom.id_apply, zmod_smul_eq, mul_pow, zmod_cast_pow_prime_pow, ← zmod_smul_eq] }
    exact hw_li.map' φpow (LinearMap.ker_eq_bot.2 fun x y h =>
      sub_eq_zero.1 (eq_zero_of_pow_eq_zero (by rw [sub_pow_prime_pow]; exact sub_eq_zero.2 h)))
  have hcpow : ∀ (i : Fin d) (r : Fin (d + 1)),
      (c i) ^ (p ^ (m - 1 - r.val)) = (w i) ^ (p ^ (d - r.val)) := fun i r => by
    simp only [c, ← pow_mul, ← pow_add]
    have hexp : d + 1 + (m - 1 - r.val) = m + (d - r.val) := by have := r.isLt; omega
    rw [hexp, pow_add, pow_mul, show (w i) ^ (p ^ m) = w i from hcardq ▸ FiniteField.pow_card _]
  let vpoly : FQ[X] := -∑ i : Fin d, C (lam i) *
    ∑ e ∈ Finset.range (m - d - 1), C (algebraMap Fq FQ ((c i) ^ (p ^ e))) * X ^ (p ^ e)
  refine ⟨fun x => vpoly.eval (algebraMap Fq FQ x),
    eval_mem_reedSolomon _ (subfieldRS_vpoly_degree_lt (p := p) (m := m) (d := d) lam c), ?_⟩
  let VW : Finset Fq :=
    univ.filter fun x : Fq => ∀ i : Fin d, ∑ e ∈ Finset.range m, (c i * x) ^ (p ^ e) = 0
  have hVW_card : VW.card = p ^ (m - d) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact trace_surj_zmod_tuple hcardq (by omega) c hc_li
  have hle_eq : VW.card ≤ #{x : Fq | (u₀ + C zW * u₁).eval (algebraMap Fq FQ x) =
      vpoly.eval (algebraMap Fq FQ x)} := Finset.card_le_card fun x hx => mem_filter.2 ⟨mem_univ _,
    subfieldRS_agree_on_trace_ker hd hmd ω zW γ lam c (fun _ => rfl)
      (fun r => by rw [hlam r]; refine Finset.sum_congr rfl fun i _ => by rw [hcpow i r, map_pow])
      (mem_filter.1 hx).2⟩
  have htot := card_filter_eq_add_hammingDist
    (fun x : Fq => (u₀ + C zW * u₁).eval (algebraMap Fq FQ x))
    (fun x : Fq => vpoly.eval (algebraMap Fq FQ x))
  rw [hcardq] at htot; omega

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
  have hWcard : Wset.card = gaussianBinom p m d :=
    card_filter_finrank_eq_gaussianBinom (p := p) (m := m) (s := d) hcardq
  have hex : ∀ W ∈ Wset, ∃ a : Fin (d + 1) → Fq, a 0 = 1 ∧ a (Fin.last d) ≠ 0 ∧
      pSubspacePoly (univ.filter fun x : Fq => x ∈ W) =
        ∑ j : Fin (d + 1), C (a j) * X ^ (p ^ (d - j.val)) := fun W hW =>
    pSubspacePoly_linearized W _ (fun x => by simp) (mem_filter.1 hW).2
  choose aW haW0 haWlast haWpoly using hex
  let coeffMap : Submodule (ZMod p) Fq → (Fin d → Fq) := fun W =>
    if hW : W ∈ Wset then fun j : Fin d => aW W hW j.succ else 0
  have hinj_c : Set.InjOn coeffMap Wset := fun W₁ h₁ W₂ h₂ heq => by
    have h₁' : W₁ ∈ Wset := Finset.mem_coe.1 h₁
    have h₂' : W₂ ∈ Wset := Finset.mem_coe.1 h₂
    apply submodule_eq_of_pSubspacePoly_eq (W₁f := univ.filter fun x : Fq => x ∈ W₁)
      (W₂f := univ.filter fun x : Fq => x ∈ W₂) (fun _ => by simp) (fun _ => by simp)
    rw [haWpoly W₁ h₁', haWpoly W₂ h₂']
    refine Finset.sum_congr rfl fun j _ => Fin.cases (by rw [haW0 W₁ h₁', haW0 W₂ h₂'])
      (fun i => by
        have hci : aW W₁ h₁' i.succ = aW W₂ h₂' i.succ := by
          have := congrFun heq i
          simpa only [coeffMap, h₁', h₂', ↓reduceDIte] using this
        rw [hci]) j
  let S : Finset (Fin d → Fq) := Wset.image coeffMap
  have hSlast : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0 := fun n hn => by
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hn
    simp only [coeffMap, dite_eq_left hW]
    rw [show (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d from Fin.ext (by simp; omega)]
    exact haWlast W hW
  have hfib := card_image_phiMap_ge hd ω b hb S hSlast
  rw [Finset.card_image_of_injOn hinj_c, hWcard, hcardq] at hfib
  refine hfib.trans (Nat.add_le_add_right (Finset.card_le_card fun z hz => ?_) _)
  obtain ⟨n, hnS, rfl⟩ := mem_image.1 hz; obtain ⟨W, hW, rfl⟩ := mem_image.1 hnS
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have hden : ∑ j : Fin d, algebraMap Fq FQ (aW W hW j.succ) * ω ^ j.val ≠ 0 := fun h0 => by
    have hlin : ∑ j : Fin d, (aW W hW j.succ) • b j = 0 := by
      simpa only [Algebra.smul_def, hb] using h0
    have hlast0 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hlin ⟨d - 1, by omega⟩
    rw [show (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d from Fin.ext (by simp; omega)] at hlast0
    exact haWlast W hW hlast0
  rw [show phiMap ω (coeffMap W) = phiMap ω (fun j : Fin d => aW W hW j.succ) by
    simp only [coeffMap, dite_eq_left hW]]
  exact subfieldRS_subspace_witness hd hmd hcardq ω W (mem_filter.1 hW).2
    (aW W hW) (haW0 W hW) (haWpoly W hW) hden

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
  obtain ⟨v, hv, hdist⟩ := (mem_filter.1 hz).2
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
  set N := Nat.card {z : FQ // ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
    hammingDist (fun x => (u₀ + C z * u₁).eval (algebraMap Fq FQ x)) v ≤ p ^ m - p ^ (m - d)}
  have hN_gt : p ^ (d * (m - d)) < N + (p ^ m) ^ (d - 1) := by
    have : 1 ≤ (p ^ m) ^ (d - 1) := Nat.one_le_pow _ _ (pow_pos (by omega) _)
    omega
  have hmul_Q : (p - 1) * (p ^ m) ^ d < N * p ^ (d ^ 2 + 1) := by
    have h1 : p ^ (d * (m - d)) * p ^ (d ^ 2) = (p ^ m) ^ d := by
      rw [← pow_add, ← pow_mul, show d * (m - d) + d ^ 2 = m * d by
        zify [show d ≤ m by omega]; ring]
    have h2 : (p ^ m) ^ (d - 1) * p ^ (d ^ 2 + 1) ≤ (p ^ m) ^ d := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by
        have hmd' : m * (d - 1) + m = m * d := by
          rw [← Nat.mul_succ, show (d - 1).succ = d by omega]
        omega)
    have h3 : p ^ (d * (m - d)) * p ^ (d ^ 2 + 1) = p * (p ^ m) ^ d := by
      rw [pow_succ, ← mul_assoc, h1, mul_comm]
    have h4 : p * (p ^ m) ^ d < N * p ^ (d ^ 2 + 1) + (p ^ m) ^ d := by
      calc p * (p ^ m) ^ d
          = p ^ (d * (m - d)) * p ^ (d ^ 2 + 1) := h3.symm
        _ < (N + (p ^ m) ^ (d - 1)) * p ^ (d ^ 2 + 1) :=
            Nat.mul_lt_mul_of_pos_right hN_gt (pow_pos (by omega : 0 < p) (d ^ 2 + 1))
        _ = N * p ^ (d ^ 2 + 1) + (p ^ m) ^ (d - 1) * p ^ (d ^ 2 + 1) := add_mul _ _ _
        _ ≤ N * p ^ (d ^ 2 + 1) + (p ^ m) ^ d := Nat.add_le_add_left h2 _
    have hsub_eq : (p - 1) * (p ^ m) ^ d + (p ^ m) ^ d = p * (p ^ m) ^ d := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0 < p))]
    exact Nat.lt_of_add_lt_add_right (hsub_eq.symm ▸ h4)
  rw [hcardQ, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hcast : (((p - 1) * (p ^ m) ^ d : ℕ) : ℝ) < ((N * p ^ (d ^ 2 + 1) : ℕ) : ℝ) :=
    Nat.cast_lt.2 hmul_Q
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_mul] at hcast
  push_cast at hcast ⊢; linarith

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
  · have hpow1 : p ^ (m - d) = p * k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m - d)]
    have hk2 : 2 ≤ k := calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m - d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : p ^ (2 * (m - d)) < p ^ (2 * m - d - 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hkm : k * p ^ m = p ^ (2 * m - d - 1) := by rw [← pow_add]; congr 1; omega
    have hsq : p ^ (m - d) * p ^ (m - d) = p ^ (2 * (m - d)) := by rw [← pow_add]; congr 1; omega
    zify [Nat.one_le_pow (m - d) p (by omega), Nat.one_le_pow m p (by omega)]
    have h1 : (p ^ (m - d) : ℤ) = (p : ℤ) * k := by exact_mod_cast hpow1
    have h2 : (p ^ (2 * (m - d)) : ℤ) < (k : ℤ) * p ^ m := by exact_mod_cast (hkm ▸ hpow2)
    have h3 : (p ^ (m - d) : ℤ) ^ 2 = p ^ (2 * (m - d)) := by rw [sq]; exact_mod_cast hsq
    nlinarith
  · refine gaussianBinom_le_of_subfieldRS_transfer hd (by omega) hcardq ω b hb _
      fun z f hfdeg hdist => ?_
    change hammingDist (fun x => (u₀ + C z * u₁).eval (algebraMap Fq FQ x))
      (fun x => f.eval (algebraMap Fq FQ x)) ≤ p ^ m - p ^ (m - d) at hdist
    refine ⟨fun x => f.eval (α x), eval_mem_reedSolomon α hfdeg, ?_⟩
    have hsub : (univ.filter fun x : Fqˣ =>
        (u₀ + C z * u₁).eval (α x) ≠ f.eval (α x)).image Units.val ⊆
        univ.filter fun x : Fq =>
          (u₀ + C z * u₁).eval (algebraMap Fq FQ x) ≠ f.eval (algebraMap Fq FQ x) := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
    have hle : hammingDist (fun x => (u₀ + C z * u₁).eval (α x)) (fun x => f.eval (α x)) ≤
        hammingDist (fun x => (u₀ + C z * u₁).eval (algebraMap Fq FQ x))
          (fun x => f.eval (algebraMap Fq FQ x)) := by
      rw [hammingDist, hammingDist, ← Finset.card_image_of_injective _ Units.val_injective]
      exact Finset.card_le_card hsub
    have h1 : 1 ≤ p ^ (m - d) := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ (m - d) ≤ p ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m d)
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
  have hdvd : finrank (ZMod p) Fq ∣ finrank (ZMod p) FQ := by
    rw [GaloisField.finrank p hm0, GaloisField.finrank p hmd0]; exact dvd_mul_right m d
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let : Algebra Fq FQ := ι.toRingHom.toAlgebra
  have hdim : finrank Fq FQ = d := by
    have hmul := Module.finrank_mul_finrank (ZMod p) Fq FQ
    rw [GaloisField.finrank p hm0, GaloisField.finrank p hmd0] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  obtain ⟨ω, hω⟩ := Field.exists_primitive_element_of_finite_top Fq FQ
  let pb : PowerBasis Fq FQ :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral ω)).map
      ((IntermediateField.equivOfEq hω).trans IntermediateField.topEquiv)
  have hpb_dim : pb.dim = d := by rw [← pb.finrank, hdim]
  have hpb_gen : pb.gen = ω := by simp [pb]
  let b : Basis (Fin d) Fq FQ := pb.basis.reindex (finCongr hpb_dim)
  refine ⟨Fq, FQ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ω, b, ?_, ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card]; exact GaloisField.card p m hm0
  · rw [Fintype.card_eq_nat_card, GaloisField.card p (m * d) hmd0, pow_mul]
  · intro j
    simp only [b, Basis.reindex_apply, finCongr_symm, finCongr_apply, PowerBasis.basis_eq_pow,
      hpb_gen]
    rfl

/-- Helper: arithmetic dominance `f ρ ε * (2^m)^c / (2^m)^d ≤ 1 / 2^(d^2 + 1)`. -/
private theorem poly_bound_arith {c d m : ℕ} {val : ℝ} (hdc : c + 1 ≤ d)
    (hm : max 0 val * (2 : ℝ) ^ (d ^ 2 + 1) < (m : ℝ)) :
    val * ((2 : ℝ) ^ m) ^ c / ((2 : ℝ) ^ m) ^ d ≤ 1 / (2 : ℝ) ^ (d ^ 2 + 1) := by
  set C0 : ℝ := max 0 val
  have hpow_ge : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m * (d - c)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right m (by omega))
  have h2m_gt : C0 * (2 : ℝ) ^ (d ^ 2 + 1) < (2 : ℝ) ^ m := by
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsplit : ((2 : ℝ) ^ m) ^ d = ((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (m * (d - c)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
  rw [hsplit]
  have hstep1 : val * ((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (d ^ 2 + 1) ≤
      C0 * (2 : ℝ) ^ (d ^ 2 + 1) * ((2 : ℝ) ^ m) ^ c := by
    have hfC : val ≤ C0 := le_max_right _ _
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ c * (2 : ℝ) ^ (d ^ 2 + 1) by positivity]
  nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ m) ^ c by positivity]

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
  set d := max 2 (c + 1); have hd2 : 2 ≤ d := le_max_left _ _
  have hdc : c + 1 ≤ d := le_max_right _ _
  set ρ : ℝ := (2 : ℝ)⁻¹ ^ (d + 1); set ε : ℝ := (2 : ℝ)⁻¹ ^ (d + 1)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 0 (f ρ ε) * (2 : ℝ) ^ (d ^ 2 + 1))
  set m := max (d ^ 2 + 1) m₀; have hmd2 : d ^ 2 + 1 ≤ m := le_max_left _ _
  obtain ⟨Fq, FQ, _, _, _, _, _, _, _, ω, b, hcardq, hcardQ, hb⟩ :=
    exists_finiteField_powerBasis 2 m d (by nlinarith) (by omega)
  let : DecidableEq FQ := Classical.decEq FQ
  set k := 2 ^ (m - d - 1)
  let u₀p : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (2 ^ (m - 1 - j.val))
  let u₁p : FQ[X] := ∑ j : Fin d, C (ω ^ j.val) * X ^ (2 ^ (m - 2 - j.val))
  let u₀ : Fq → FQ := fun x => u₀p.eval (algebraMap Fq FQ x)
  let u₁ : Fq → FQ := fun x => u₁p.eval (algebraMap Fq FQ x)
  set δ : ℝ := 1 - (2 : ℝ)⁻¹ ^ d
  have hmd1 : d + 1 ≤ m := by nlinarith
  have hρ_eq : (k : ℝ) / (Fintype.card Fq : ℝ) = ρ := by
    rw [hcardq]; simp only [k, ρ, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    rw [div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add,
      show m - d - 1 + (d + 1) = m by omega]
  have hε_eq : (1 - (k : ℝ) / Fintype.card Fq) - δ = ε := by
    rw [hρ_eq]; simp only [ρ, ε, δ, inv_pow, pow_succ]; ring
  have hδ_hi : δ < 1 - (k : ℝ) / Fintype.card Fq := by
    rw [hρ_eq]; simp only [δ, ρ, inv_pow, pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
    rw [inv_pow] at hpos; linarith
  have hδ_lo : 1 - Real.sqrt ((k : ℝ) / Fintype.card Fq) < δ := by
    rw [hρ_eq]; simp only [δ, ρ]
    have hsq : ((2 : ℝ)⁻¹ ^ d) ^ 2 < (2 : ℝ)⁻¹ ^ (d + 1) := by
      rw [← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
    have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d)] at hlt; linarith
  have hca := (subfieldRS_proximityGap_obstruction hd2 (by nlinarith) hcardq ω b hb).1
  have hdens := subfieldRS_density_gt_const hd2 hmd2 hcardq ω b hb
  have hdist_eq : ((2 ^ m - 2 ^ (m - d) : ℕ) : ℝ) = δ * (Fintype.card Fq : ℝ) := by
    rw [hcardq, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (Nat.sub_le m d))]
    simp only [δ, Nat.cast_pow, Nat.cast_ofNat, inv_pow, sub_mul, one_mul]
    congr 1; rw [inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add,
      Nat.sub_add_cancel (by nlinarith : d ≤ m)]
  have hcard_eq : Nat.card {z : FQ // ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
        hammingDist (fun x => (u₀p + C z * u₁p).eval (algebraMap Fq FQ x)) v ≤
          2 ^ m - 2 ^ (m - d)} =
      Nat.card {z : FQ // ∃ v ∈ reedSolomon (algebraMap Fq FQ) k,
        (hammingDist (fun i => u₀ i + z * u₁ i) v : ℝ) ≤ δ * Fintype.card Fq} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext z; simp only [mem_filter, mem_univ, true_and, ← hdist_eq, Nat.cast_le, u₀, u₁,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hupper : f ρ ε * (Fintype.card Fq : ℝ) ^ c / (Fintype.card FQ : ℝ) ≤
      1 / (2 : ℝ) ^ (d ^ 2 + 1) := by
    rw [hcardq, hcardQ]; simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact poly_bound_arith hdc (lt_of_lt_of_le hm₀ (Nat.cast_le.2 (le_max_right _ _)))
  refine ⟨FQ, Fq, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap Fq FQ, (algebraMap Fq FQ).injective, k, u₀, u₁, δ,
    pow_pos (by omega) _, by rw [hcardq]; exact Nat.pow_lt_pow_right (by omega) (by omega),
    hδ_lo, hδ_hi, hca, ?_⟩
  rw [hε_eq, hρ_eq, ← hcard_eq]
  have h1 : ((2 : ℝ) - 1) / (2 : ℝ) ^ (d ^ 2 + 1) = 1 / (2 : ℝ) ^ (d ^ 2 + 1) := by norm_num
  linarith

end SubfieldRS

/-! ### Base-Field Below-Johnson Failure, Superpolynomial List Size, & Multiplicity Collapse -/

section Extensions

/-- Helper: correlated agreement `≤ p ^ (m - 2)` for the base-field Frobenius line. -/
private theorem baseFieldRS_corrAgree_le {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    (hm3 : 3 ≤ m) :
    IsCorrelatedAgreeLe (reedSolomon (id : Fq → Fq) (p ^ (m - 3) + 1) : Set (Fq → Fq))
      (fun x => x ^ (p ^ (m - 1))) (fun x => x ^ (p ^ (m - 2))) (p ^ (m - 2)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro T _ v₁ _ hv₁ hT
  obtain ⟨f₁, hf₁deg, hf₁eq⟩ := mem_reedSolomon.1 hv₁
  let H : Fq[X] := X ^ (p ^ (m - 2)) - f₁
  have hlt : ((p ^ (m - 3) + 1 : ℕ) : WithBot ℕ) ≤ p ^ (m - 2) := by
    have : p ^ (m - 3) + 1 ≤ p ^ (m - 2) := by
      have h1 : p ^ (m - 2) = p * p ^ (m - 3) := by
        rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
      have h2 : 1 ≤ p ^ (m - 3) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact_mod_cast this
  have hf₁lt : f₁.degree < (p ^ (m - 2) : ℕ) := hf₁deg.trans_le hlt
  have hH_ne : H ≠ 0 := fun h0 => by
    rw [← sub_eq_zero.1 h0, Polynomial.degree_X_pow] at hf₁lt; exact lt_irrefl _ hf₁lt
  have hH_deg : H.natDegree = p ^ (m - 2) := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · by_cases hf0 : f₁ = 0
      · rw [hf0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]
        exact pow_pos (by omega) _
      · rw [Polynomial.natDegree_X_pow]; exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf₁lt
  have hsub : T ⊆ H.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hH_ne).2 <| by
      simp only [H, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero]
      exact (hT x hx).2.trans (congrFun hf₁eq x).symm)
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' H).trans hH_deg.le))

/-- Helper: fiber size `≤ p - 1` for `c ↦ c ^ (p^(m-2)) / c ^ (p^(m-1))` on `Fqˣ`. -/
private theorem baseFieldRS_psi_fiber_le {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [CharP Fq p] (hm3 : 3 ≤ m) (c₀ : Fqˣ) :
    let ψ : Fqˣ → Fq := fun c => (c : Fq) ^ (p ^ (m - 2)) * ((c : Fq) ^ (p ^ (m - 1)))⁻¹
    (univ.filter fun c : Fqˣ => ψ c = ψ c₀).card ≤ p - 1 := by
  classical
  intro ψ
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub : (univ.filter fun c : Fqˣ => ψ c = ψ c₀).image (fun c => (c * c₀⁻¹ : Fqˣ).val) ⊆
      (X ^ (p - 1) - 1 : Fq[X]).roots.toFinset := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hy
    have hψ := (mem_filter.1 hc).2
    have hpow_eq : ((c * c₀⁻¹ : Fqˣ).val ^ (p - 1)) ^ (p ^ (m - 2)) = 1 := by
      have hc0 : (c₀ : Fq) ≠ 0 := c₀.ne_zero; have hcc : (c : Fq) ≠ 0 := c.ne_zero
      have hrel : (c : Fq) ^ (p ^ (m - 2)) * (c₀ : Fq) ^ (p ^ (m - 1)) =
          (c₀ : Fq) ^ (p ^ (m - 2)) * (c : Fq) ^ (p ^ (m - 1)) := by
        have h1 := congrArg (· * ((c : Fq) ^ (p ^ (m - 1)) * (c₀ : Fq) ^ (p ^ (m - 1)))) hψ
        simp only [ψ] at h1
        have ha := mul_inv_cancel₀ (pow_ne_zero (p ^ (m - 1)) hcc)
        have hb := mul_inv_cancel₀ (pow_ne_zero (p ^ (m - 1)) hc0)
        linear_combination h1 + ((c₀ : Fq) ^ p ^ (m - 2) * (c : Fq) ^ p ^ (m - 1)) * hb -
          ((c : Fq) ^ p ^ (m - 2) * (c₀ : Fq) ^ p ^ (m - 1)) * ha
      have hpm1 : p ^ (m - 1) = p ^ (m - 2) * p := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      rw [hpm1, pow_mul, pow_mul] at hrel
      have hdiv : (((c : Fq) * (c₀ : Fq)⁻¹) ^ (p ^ (m - 2))) ^ (p - 1) = 1 := by
        have hden : ((c : Fq) * (c₀ : Fq)⁻¹) ^ (p ^ (m - 2)) ≠ 0 :=
          pow_ne_zero _ (mul_ne_zero hcc (inv_ne_zero hc0))
        apply mul_left_cancel₀ hden
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), mul_one, mul_pow, inv_pow,
          mul_pow, inv_pow]
        field_simp [pow_ne_zero _ hc0]; linear_combination -hrel
      simpa only [Units.val_mul, Units.val_inv_eq_inv_val, ← pow_mul, mul_comm (p - 1)] using hdiv
    have hy1 : (c * c₀⁻¹ : Fqˣ).val ^ (p - 1) = 1 :=
      sub_eq_zero.1 (eq_zero_of_pow_eq_zero (by rw [sub_pow_prime_pow, one_pow, hpow_eq, sub_self]))
    refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots ?_).2 ?_)
    · intro h0; have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this; omega
    · rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hy1, sub_self]
  have hinj : Function.Injective (fun c : Fqˣ => (c * c₀⁻¹ : Fqˣ).val) := fun a b h =>
    mul_right_cancel (Units.ext h)
  calc (univ.filter fun c : Fqˣ => ψ c = ψ c₀).card
      = ((univ.filter fun c : Fqˣ => ψ c = ψ c₀).image (fun c => (c * c₀⁻¹ : Fqˣ).val)).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (X ^ (p - 1) - 1 : Fq[X]).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (X ^ (p - 1) - 1 : Fq[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ (p - 1) - 1 : Fq[X]).natDegree := Polynomial.card_roots' _
    _ ≤ p - 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)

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
  have hvdeg : vpoly.degree < (k : WithBot ℕ) := degree_C_mul_lt _ <| degree_sum_lt fun e he =>
    (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 <| by
      have hle := Nat.pow_le_pow_right (by omega : 1 ≤ p)
        (show e ≤ m - 3 by have := mem_range.1 he; omega)
      exact Nat.lt_succ_of_le hle)
  refine ⟨fun x => vpoly.eval x, eval_mem_reedSolomon (id : Fq → Fq) hvdeg, ?_⟩
  let Hc : Finset Fq :=
    univ.filter fun x : Fq => ∑ e ∈ Finset.range m, ((c : Fq) * x) ^ (p ^ e) = 0
  have hHc_card : Hc.card = p ^ (m - 1) := by
    have hli : LinearIndependent (ZMod p) (fun _ : Fin 1 => (c : Fq)) :=
      Fintype.linearIndependent_iff.2 fun f hf i => by
        fin_cases i
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hf
        exact (smul_eq_zero.1 hf).resolve_right c.ne_zero
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simpa [Hc] using trace_surj_zmod_tuple (p := p) (m := m) hcardq (by omega)
      (fun _ : Fin 1 => (c : Fq)) hli
  have hagree : ∀ x ∈ Hc, x ^ (p ^ (m - 1)) + ψc * x ^ (p ^ (m - 2)) = vpoly.eval x := by
    intro x hx
    have h0 : ∑ e ∈ Finset.range m, (c : Fq) ^ (p ^ e) * x ^ (p ^ e) = 0 := by
      simpa [mul_pow] using (mem_filter.1 hx).2
    have hsplit : ∑ e ∈ Finset.range m, (c : Fq) ^ (p ^ e) * x ^ (p ^ e) =
        (∑ e ∈ Finset.range (m - 2), (c : Fq) ^ (p ^ e) * x ^ (p ^ e)) +
        (c : Fq) ^ (p ^ (m - 2)) * x ^ (p ^ (m - 2)) +
        (c : Fq) ^ (p ^ (m - 1)) * x ^ (p ^ (m - 1)) := by
      conv_lhs =>
        rw [show m = (m - 2) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show m - 2 + 1 = m - 1 by omega]
    rw [hsplit] at h0
    have hden : (c : Fq) ^ (p ^ (m - 1)) ≠ 0 := pow_ne_zero _ c.ne_zero
    simp only [ψc, vpoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    apply mul_left_cancel₀ hden
    have hinv := mul_inv_cancel₀ hden
    linear_combination h0 + (c : Fq) ^ (p ^ (m - 2)) * x ^ (p ^ (m - 2)) * hinv +
      (∑ e ∈ Finset.range (m - 2), (c : Fq) ^ (p ^ e) * x ^ (p ^ e)) * hinv
  have hle := Finset.card_le_card (s := Hc)
    (t := univ.filter fun x : Fq => x ^ (p ^ (m - 1)) + ψc * x ^ (p ^ (m - 2)) = vpoly.eval x)
    (fun x hx => mem_filter.2 ⟨mem_univ _, hagree x hx⟩)
  have htot := card_filter_eq_add_hammingDist
    (fun x => x ^ (p ^ (m - 1)) + ψc * x ^ (p ^ (m - 2))) (fun x => vpoly.eval x)
  rw [hcardq] at htot; omega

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
      by_cases hm4 : 4 ≤ m
      · have : 2 ≤ p ^ (m - 3) := calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (m - 3) := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [k]; nlinarith
      · have : m = 3 := by omega
        subst this; simp [k]; omega
    have hsq : ((k : ℝ) / (p ^ m : ℝ)) < (1 / (p : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have : k * p ^ 2 < p ^ m :=
        (Nat.mul_lt_mul_of_pos_right hstrict (by positivity)).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel (by omega)])
      exact_mod_cast this
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))] at hsqrt; linarith
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let ψ : Fqˣ → Fq := fun c => (c : Fq) ^ (p ^ (m - 2)) * ((c : Fq) ^ (p ^ (m - 1)))⁻¹
    have himg_ge : (p ^ m - 1) / (p - 1) ≤ ((univ : Finset Fqˣ).image ψ).card := by
      have htot := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := (univ : Finset Fqˣ))
        (t := (univ : Finset Fqˣ).image ψ) (fun _ hx => mem_image_of_mem _ hx)
      have hle : (univ : Finset Fqˣ).card ≤ ((univ : Finset Fqˣ).image ψ).card * (p - 1) :=
        htot.le.trans ((Finset.sum_le_sum (g := fun _ => p - 1) fun z hz => by
          obtain ⟨c₀, _, rfl⟩ := mem_image.1 hz
          have hf := baseFieldRS_psi_fiber_le hm3 c₀
          dsimp only at hf; exact hf).trans (by simp))
      rw [card_univ, Fintype.card_units, hcardq] at hle
      exact Nat.div_le_of_le_mul (by rwa [mul_comm])
    refine himg_ge.trans (Finset.card_le_card fun z hz => ?_)
    obtain ⟨c, _, rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨mem_univ _, baseFieldRS_witness_close hm3 hcardq c⟩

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
  classical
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
    have hzero : ∀ x : Fq, (fW W₁ - fW W₂).eval (id x) = 0 := fun x =>
      (algebraMap Fq K).injective <| by
        have h1 := congrFun heq x
        simp only [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
        rw [Polynomial.eval_sub, map_sub, id, h1, sub_self, map_zero]
    have hcard := card_filter_eval_eq_zero_le Function.injective_id hdiff_ne
    rw [Finset.filter_eq_self.2 (fun x _ => hzero x), card_univ, hcardq] at hcard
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
    have hWcard : Wset.card = gaussianBinom p m t :=
      card_filter_finrank_eq_gaussianBinom (p := p) (m := m) (s := t) hcardq
    let Wfin : Submodule (ZMod p) Fq → Finset Fq := fun W => univ.filter fun y : Fq => y ∈ W
    let wordW : Submodule (ZMod p) Fq → (Fq → K) := fun W x =>
      ((X ^ (p ^ t) - pSubspacePoly (Wfin W)).map (algebraMap Fq K)).eval (α x)
    have hinj : Set.InjOn wordW Wset := fun W₁ h₁ W₂ h₂ heq =>
      subspace_residual_injOn (p := p) (m := m) (t := t) (by omega) (by omega) hcardq
        Wfin (fun _ _ => by simp [Wfin]) W₁ W₂ (mem_filter.1 h₁).2 (mem_filter.1 h₂).2 heq
    refine ⟨Wset.image wordW, by rw [Finset.card_image_of_injOn hinj, hWcard], fun v hv => ?_⟩
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hv
    refine ⟨eval_mem_reedSolomon α (by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap Fq K).injective]
      exact subspace_residual_degree_lt (by omega) W (Wfin W) (fun _ => by simp [Wfin])
        (mem_filter.1 hW).2), ?_⟩
    have hW_card : (Wfin W).card = p ^ t := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
        (mem_filter.1 hW).2]
    have hagree : ∀ x ∈ Wfin W, u x = wordW W x := fun x hx => by
      simp only [wordW, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, u, α]
      have h0 : (pSubspacePoly (Wfin W)).eval x = 0 := by
        simp only [pSubspacePoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hx (sub_self _)
      rw [h0, sub_zero, map_pow]
    have hle := Finset.card_le_card (s := Wfin W)
      (t := univ.filter fun x : Fq => u x = wordW W x)
      (fun x hx => mem_filter.2 ⟨mem_univ _, hagree x hx⟩)
    have htot := card_filter_eq_add_hammingDist u (wordW W)
    rw [hcardq] at htot; omega

/-- Helper: in prime characteristic `p`, `hasseDeriv j (f.comp (X ^ (p ^ a))) = 0` for all
`1 ≤ j < p ^ a`. -/
private theorem hasseDeriv_comp_X_pow_char_pow {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (a : ℕ) (f : F[X]) {j : ℕ} (hj1 : 1 ≤ j) (hja : j < p ^ a) :
    Polynomial.hasseDeriv j (f.comp (X ^ (p ^ a))) = 0 := by
  have hmon : ∀ e : ℕ, Polynomial.hasseDeriv j ((X : F[X]) ^ (p ^ a * e)) = 0 := fun e => by
    rw [hasseDeriv_X_pow]
    have hdiv : p ∣ (p ^ a * e).choose j := by
      have hpoly : ((1 + X : (ZMod p)[X]) ^ (p ^ a * e)) = (1 + X ^ (p ^ a)) ^ e := by
        rw [pow_mul, add_pow_char_pow, one_pow]
      have hc := congrArg (fun Q : (ZMod p)[X] => Q.coeff j) hpoly
      rw [add_comm, Polynomial.coeff_X_add_one_pow] at hc
      have hrhs : ((1 + X ^ (p ^ a) : (ZMod p)[X]) ^ e).coeff j = 0 := by
        rw [add_comm 1 (X ^ (p ^ a)), add_pow]
        simp only [Polynomial.finsetSum_coeff, one_pow, mul_one, ← pow_mul]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
        split_ifs with h
        · cases r with
          | zero => simp at h; omega
          | succ r' =>
            have : p ^ a ≤ p ^ a * (r' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r')
            omega
        · simp
      rw [hrhs] at hc; exact (ZMod.natCast_eq_zero_iff _ p).1 hc
    rw [(CharP.cast_eq_zero_iff F p _).2 hdiv, map_zero, zero_mul]
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [Polynomial.add_comp, map_add, ih₁, ih₂, add_zero]
  | monomial e c =>
    have h1 : C c * (X ^ (p ^ a)) ^ e = c • X ^ (p ^ a * e) := by
      rw [← pow_mul, Polynomial.smul_eq_C_mul]
    rw [Polynomial.monomial_comp, h1, map_smul, hmon e, smul_zero]

/-- Helper: projecting the Hasse jet of `u₁` and `f₁` via the top basis coordinate `ℓ`. -/
private theorem smallChar_mult_jet_proj {p m d a : ℕ} [Fact p.Prime]
    {Fq FQ : Type*} [Field Fq] [Field FQ] [CharP Fq p] [Algebra Fq FQ]
    (hd : 2 ≤ d) (hmda : d + a + 1 ≤ m) (ω : FQ) (b : Basis (Fin d) Fq FQ)
    (hb : ∀ j : Fin d, b j = ω ^ j.val) (f₁ : FQ[X])
    (hf₁ : f₁.degree < ((p ^ a * p ^ (m - d - 1) : ℕ) : WithBot ℕ))
    (y : Fq) (j : ℕ) (hj : j < p ^ a) :
    let s := p ^ a
    let k := s * p ^ (m - d - 1)
    let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
    let g : Fq[X] := ∑ e ∈ Finset.range k, C (ℓ (f₁.coeff e)) * X ^ e
    let u₁p : FQ[X] := ∑ r : Fin d, C (ω ^ r.val) * X ^ (p ^ (m - 2 - r.val))
    ℓ ((f₁.hasseDeriv j).eval (algebraMap Fq FQ y)) = (g.hasseDeriv j).eval y ∧
    ℓ (if j = 0 then u₁p.eval ((algebraMap Fq FQ y) ^ s) else 0) =
      ((X ^ k : Fq[X]).hasseDeriv j).eval y := by
  intro s k ℓ g u₁p
  constructor
  · conv_lhs => rw [poly_eq_sum_range_of_degree_lt hf₁]
    have hterm : ∀ e : ℕ, ℓ (((C (f₁.coeff e) * X ^ e).hasseDeriv j).eval (algebraMap Fq FQ y)) =
        (((C (ℓ (f₁.coeff e)) * X ^ e).hasseDeriv j).eval y) := fun e => by
      rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
        hasseDeriv_X_pow, hasseDeriv_X_pow, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_X,
        ← map_pow, ← map_natCast (algebraMap Fq FQ), ← map_mul, mul_comm (f₁.coeff e),
        ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    simp only [g, map_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun e _ => hterm e
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
        Polynomial.eval_pow, Polynomial.eval_X, u₁p, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, ← map_pow]
      rw [map_sum, Finset.sum_eq_single ⟨d - 1, by omega⟩]
      · rw [mul_comm, ← Algebra.smul_def, map_smul, ← hb]
        simp only [ℓ, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          ← pow_mul]
        congr 1; simp only [k, s]; rw [show m - 2 - (d - 1) = m - d - 1 by omega]
      · intro r _ hne
        rw [mul_comm, ← Algebra.smul_def, map_smul, ← hb]
        simp [ℓ, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne.symm]
      · intro h; exact absurd (mem_univ _) h
    · simp only [hj0, ↓reduceIte, map_zero]
      have h0 := hasseDeriv_comp_X_pow_char_pow (p := p) (F := Fq) a (X ^ (p ^ (m - d - 1)))
        (by omega : 1 ≤ j) hj
      rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul] at h0; rw [h0, Polynomial.eval_zero]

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
  obtain ⟨hH_ne, hH_deg⟩ := monic_sub_proj_poly (b.coord ⟨d - 1, by omega⟩) (k := k)
    (mul_pos hs_pos (pow_pos (Fact.out : p.Prime).pos _)) f₁.val
  set ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  set g : Fq[X] := ∑ e ∈ Finset.range k, C (ℓ (f₁.val.coeff e)) * X ^ e
  set H : Fq[X] := X ^ k - g
  choose yOf hyOf using fun x : D => (mem_image.1 x.property).imp fun _ h => h.2
  have hy_inj : Function.Injective yOf := fun x₁ x₂ h =>
    Subtype.ext ((hyOf x₁).symm.trans ((congrArg (algebraMap Fq FQ) h).trans (hyOf x₂)))
  have hdvd_x : ∀ x ∈ T, (X - C (yOf x)) ^ s ∣ H := fun x hx => by
    rw [Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff]
    intro j hj; rw [Polynomial.taylor_coeff]
    have hjet := congrFun ((hT x hx).2.trans (congrFun hf₁.symm x)) ⟨j, hj⟩
    simp only [multiplicityEncode, LinearMap.coe_mk, AddHom.coe_mk, hasseJet] at hjet
    have hproj := smallChar_mult_jet_proj hd hmda ω b hb f₁.val (mem_degreeLT.1 f₁.property)
      (yOf x) j hj
    have hl_eq := congrArg ℓ hjet
    simp only [u₁] at hl_eq
    rw [← hyOf x, hproj.1, hproj.2] at hl_eq
    simp only [H, map_sub, Polynomial.eval_sub]
    exact sub_eq_zero.2 hl_eq
  have hdvd_prod : (∏ x ∈ T, (X - C (yOf x)) ^ s) ∣ H :=
    Finset.prod_dvd_of_coprime
      (fun x₁ _ x₂ _ hne => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h => hne (hy_inj h)))).pow) hdvd_x
  have hdeg_prod : (∏ x ∈ T, (X - C (yOf x)) ^ s).natDegree = T.card * s := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _]
    simp [Polynomial.natDegree_pow]
  have hle := hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hdvd_prod hH_ne
  rw [hH_deg] at hle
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
  have hfrob_bij : Function.Bijective (fun x : Fq => x ^ s) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h =>
      sub_eq_zero.1 (eq_zero_of_pow_eq_zero
        (by rw [sub_pow_prime_pow]; exact sub_eq_zero.2 h)), rfl⟩
  let ft : FQ[X] := f.comp (X ^ s)
  have hft_deg : ft.degree < ((s * k' : ℕ) : WithBot ℕ) := by
    by_cases hf0 : f = 0
    · rw [show ft = 0 by simp [ft, hf0], Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hfnat := (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hfdeg
      refine Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 ?_)
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      exact (Nat.mul_lt_mul_of_pos_right hfnat hs_pos).trans_eq (mul_comm k' s)
  refine ⟨multiplicityEncode D (s * k') s ⟨ft, mem_degreeLT.2 hft_deg⟩,
    LinearMap.mem_range_self _ _, ?_⟩
  have hft_jet : ∀ x : D,
      hasseJet s x.val ft = fun j => if j.val = 0 then f.eval (x.val ^ s) else 0 :=
    fun x => funext fun j => by
      simp only [hasseJet, ft]
      by_cases hj0 : j.val = 0
      · simp [hj0, Polynomial.eval_comp]
      · rw [ite_eq_right hj0, hasseDeriv_comp_X_pow_char_pow (p := p) a f (by omega) j.isLt,
          Polynomial.eval_zero]
  have hcard_eq : #{x : D | (fun j => u₀ x j + z * u₁ x j) ≠ hasseJet s x.val ft} =
      #{y : Fq | (u₀p + C z * u₁p).eval (algebraMap Fq FQ y) ≠ f.eval (algebraMap Fq FQ y)} := by
    refine Finset.card_bij (fun x _ => (mem_image.1 x.property).choose ^ s) ?_ ?_ ?_
    · intro x hx
      have hch := (mem_image.1 x.property).choose_spec.2
      refine mem_filter.2 ⟨mem_univ _, fun heq => (mem_filter.1 hx).2 (funext fun j => ?_)⟩
      rw [hft_jet x]; by_cases hj0 : j.val = 0
      · dsimp only [u₀, u₁]
        rw [ite_eq_left hj0, ite_eq_left hj0, ite_eq_left hj0, ← hch, ← map_pow]
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using heq
      · dsimp only [u₀, u₁]
        rw [ite_eq_right hj0, ite_eq_right hj0, ite_eq_right hj0, mul_zero, add_zero]
    · intro x₁ _ x₂ _ h
      exact Subtype.ext ((mem_image.1 x₁.property).choose_spec.2.symm.trans
        ((congrArg (algebraMap Fq FQ) (hfrob_bij.injective h)).trans
          (mem_image.1 x₂.property).choose_spec.2))
    · intro y hy
      obtain ⟨x₀, hx₀⟩ := hfrob_bij.surjective y
      dsimp only at hx₀
      let d₀ : D := ⟨algebraMap Fq FQ x₀, mem_image.2 ⟨x₀, mem_univ _, rfl⟩⟩
      have hd₀ : (mem_image.1 d₀.property).choose = x₀ :=
        (algebraMap Fq FQ).injective (mem_image.1 d₀.property).choose_spec.2
      refine ⟨d₀, mem_filter.2 ⟨mem_univ _, fun heq => (mem_filter.1 hy).2 ?_⟩, by rw [hd₀, hx₀]⟩
      have h0 := congrFun heq ⟨0, hs_pos⟩; rw [hft_jet d₀] at h0
      simp only [u₀, u₁, ↓reduceIte, d₀, ← map_pow, hx₀] at h0
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h0
  rw [hammingDist] at hdist
  rw [hammingDist, multiplicityEncode]
  change #{x : D | (fun j => u₀ x j + z * u₁ x j) ≠ hasseJet s x.val ft} ≤ d
  rw [hcard_eq]
  convert hdist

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
  have h1mem : (1 : F[X]) ∈ degreeLT F k := mem_degreeLT.2 <| by
    rw [Polynomial.degree_one]
    exact_mod_cast (by have := (Fact.out : p.Prime).two_le; omega : 0 < k)
  have hpmem : (X ^ p : F[X]) ∈ degreeLT F k := mem_degreeLT.2 <| by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (by omega : p < k)
  let v : Fin 2 → LinearMap.ker D1 := ![
    ⟨⟨1, h1mem⟩, LinearMap.mem_ker.2 (by simp [D1])⟩,
    ⟨⟨X ^ p, hpmem⟩, LinearMap.mem_ker.2 (by
      simp only [D1, LinearMap.comp_apply, Submodule.coe_subtype, hasseDeriv_X_pow,
        Nat.choose_one_right, CharP.cast_eq_zero F p, map_zero, zero_mul])⟩]
  have hli_poly : LinearIndependent F (fun i : Fin 2 => (v i).val.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpoly : C (c 0) + C (c 1) * X ^ p = 0 := by
      simpa [v, Fin.sum_univ_two, Polynomial.smul_eq_C_mul] using hc
    have h0 := congrArg (fun Q : F[X] => Q.coeff 0) hpoly
    have hp := congrArg (fun Q : F[X] => Q.coeff p) hpoly
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero, ite_eq_right hp0, ite_eq_right hp0.symm, add_zero, zero_add] at h0 hp
    fin_cases i <;> assumption
  have hli : LinearIndependent F v :=
    LinearIndependent.of_comp ((degreeLT F k).subtype.comp (LinearMap.ker D1).subtype) hli_poly
  have : FiniteDimensional F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  exact Fintype.card_fin 2 ▸ hli.fintype_card_le_finrank

end Extensions

end Cslib.Code.Capacity
