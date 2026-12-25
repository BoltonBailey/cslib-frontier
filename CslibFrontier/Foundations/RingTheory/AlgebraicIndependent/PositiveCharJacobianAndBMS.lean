/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.Units
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Jacobian Criteria, BMS Faithful Reductions, and Mason–Stothers

Over a characteristic-zero field, Jacobi's criterion characterizes algebraic independence of
`f : Fin m → MvPolynomial (Fin n) F` by the nonvanishing of an `m × m` minor of `jacobianMatrix f`
(`Cslib.ForMathlib.MvPolynomial.algebraicIndependent_iff_exists_jacobian_minor_ne_zero` in
`CslibFrontier/Foundations/RingTheory/AlgebraicIndependent/Jacobian.lean`). In prime characteristic
`p`, inseparable algebraic relations can annihilate all Jacobian minors even when `f` is
algebraically independent.

This module develops the positive-characteristic Jacobian criterion, faithful variable reductions,
and multivariate Mason–Stothers radical-degree bound over arbitrary fields `F`:

1. **Universal separable Jacobi soundness
   (`algebraicIndependent_of_exists_jacobian_minor_ne_zero`):**
   Over *every* field `F` (including imperfect fields of positive characteristic), existence of a
   nonvanishing `m × m` Jacobian minor implies `AlgebraicIndependent F f`. Minimal-degree
   annihilators that are `p`-th powers in all variables are descended using an `F^p`-vector space
   basis of `F`.
2. **Perron–Beecken–Mittmann–Saxena large-characteristic Jacobi criterion
   (`algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP`):**
   Whenever `p = 0` or `∏ i, max 1 (f i).totalDegree < p`, `AlgebraicIndependent F f` holds if and
   only if `jacobianMatrix f` has a nonvanishing `m × m` minor, proved via Perron degree-bounded
   residue pigeonhole at `L = 2 * n * D ^ 2`.
3. **Faithful variable reductions (`n → #B`) and multivariate Mason–Stothers:**
   - Large-characteristic coordinate-freezing (`exists_coordFreezeHom_aeval_eq_zero_iff`, exporting
     the embedding `ι`, grid point `c ∈ S ^ n`, and coordinate-freezing homomorphism `Φ`) and the
     shifted affine-grid Vandermonde homomorphism `bmsVandermondeHom`
     (`exists_bmsVandermondeHom_aeval_eq_zero_iff`, sending
     `X j ↦ c j + ∑ l, v j ^ (l + 1) * X l` over `2 * n` parameters `(c, v) ∈ Sc ^ n × Sv ^ n`
     with `(∑ i ∈ B, ((f i).totalDegree - 1)) < #Sc` and `#B * (#B + 1) / 2 < #Sv`) take a
     maximum-size algebraically independent subset `B` (`hB`, `hBmax`) under the
     large-characteristic hypothesis `hp : p = 0 ∨ (∏ i ∈ B, max 1 (f i).totalDegree) < p` and
     preserve every polynomial relation on `f` while reducing `n` variables to `#B` variables
     without increasing total degree. Unlike [BeeckenMittmannSaxena2013, Section 3.1, Lemma 14]
     (arbitrary characteristic over infinite fields) and [BeeckenMittmannSaxena2013, Section 3.2,
     Lemma 16] (the univariate mod-`(t ^ p - 1)` blackbox hitting-set construction `Ψ_{D,p,c}` for
     PIT Theorems 1–3), these are existential large-characteristic affine-grid counterparts,
     leaving both full endpoints open.
   - Over any field of characteristic `p` with `p = 0` or `max deg(T_i) < p`, any nontrivial coprime
     three-term relation `T₁ + T₂ + T₃ = 0` satisfies the multivariate Mason–Stothers radical
     degree bound `max_i deg(T_i) + 1 ≤ ∑_{Q ∈ S} deg(Q)`
     (`max_totalDegree_lt_sum_prime_totalDegree_of_three_term`).

### Scope note

In [BeeckenMittmannSaxena2013] (arXiv:1102.2789v1),
`algebraicIndependent_of_exists_jacobian_minor_ne_zero` and
`algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP` formalize Section 2.2,
Lemma 7 and Theorem 6 (pp. 5–6; Appendix A.2, pp. 20–22; using Perron's Section 2.1, Theorem 4
degree bound inline; [Perron1927] not inspected locally), and
`aeval_map_eq_zero_iff_of_max_algebraicIndependent` formalizes Section 3, Theorem 12 (pp. 7–8).
By contrast, `exists_coordFreezeHom_aeval_eq_zero_iff` and
`exists_bmsVandermondeHom_aeval_eq_zero_iff` are existential large-characteristic affine-grid
counterparts after Section 3.1, Lemma 14 (p. 8) and Section 3.2, Lemma 16 (p. 10), rather than the
arbitrary-characteristic Lemma 14 or the univariate mod-`(t ^ p - 1)` map `Ψ_{D,p,c}` of Lemma 16.
The radical-degree bound generalizes [Snyder2000, pp. 93–94] (historically crediting
[Stothers][Stothers1981] and [Mason][Mason1984], whose original printings were not inspected
locally).

## Main definitions and results

* `Cslib.ForMathlib.MvPolynomial.algebraicIndependent_of_exists_jacobian_minor_ne_zero`
* `Cslib.ForMathlib.MvPolynomial.algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP`
* `Cslib.ForMathlib.MvPolynomial.aeval_map_eq_zero_iff_of_max_algebraicIndependent`
* `Cslib.ForMathlib.MvPolynomial.aeval_map_ne_zero_of_bounded_algebraicIndependent`
* `Cslib.ForMathlib.MvPolynomial.exists_coordFreezeHom_aeval_eq_zero_iff`
* `Cslib.ForMathlib.MvPolynomial.bmsVandermondeHom`
* `Cslib.ForMathlib.MvPolynomial.exists_bmsVandermondeHom_aeval_eq_zero_iff`
* `Cslib.ForMathlib.MvPolynomial.max_totalDegree_lt_sum_prime_totalDegree_of_three_term`

## References

* [O. Perron, *Algebra I: Die Grundlagen*][Perron1927]
* [W. W. Stothers, *Polynomial identities and Hauptmoduln*][Stothers1981]
* [R. C. Mason, *Diophantine Equations over Function Fields*][Mason1984]
* [M. Beecken, J. Mittmann, and N. Saxena, *Algebraic independence and blackbox identity
  testing*][BeeckenMittmannSaxena2013]
* [N. Snyder, *An alternate proof of Mason's theorem*][Snyder2000]
-/

public section

open Finset
open scoped BigOperators Matrix

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

/-! ### Section 0: Total-Degree Additivity, Grading, and Partial-Derivative Helpers -/

section Helpers

private theorem totalDegree_eq_of_associated {σ F : Type*} [Field F]
    {p q : MvPolynomial σ F} (h : Associated p q) :
    p.totalDegree = q.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  by_cases hp : p = 0
  · subst hp; simp
  · have hu : (u : MvPolynomial σ F) ≠ 0 := Units.ne_zero u
    rw [totalDegree_mul_of_isDomain hp hu,
      (isUnit_iff_totalDegree_eq_zero_of_ne_zero hu).mp u.isUnit, add_zero]

end Helpers

/-! ### Section 1: Universal Separable Jacobi Soundness Over Every Field -/

section UniversalJacobiSoundness

private def pthPowerSubfield (F : Type*) [Field F] (p : ℕ) (hp : Nat.Prime p) [CharP F p] :
    Subfield F where
  carrier := {x : F | ∃ y : F, y ^ p = x}
  mul_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, mul_pow y₁ y₂ p⟩
  one_mem' := ⟨1, one_pow p⟩
  add_mem' := by
    have : Fact p.Prime := ⟨hp⟩
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, add_pow_char y₁ y₂ p⟩
  zero_mem' := ⟨0, zero_pow hp.ne_zero⟩
  neg_mem' := by
    rintro _ ⟨y, rfl⟩
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨y, ?_⟩
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have hsum : y ^ 2 + y ^ 2 = 0 := by
        calc y ^ 2 + y ^ 2 = (2 : F) * y ^ 2 := (two_mul (y ^ 2)).symm
          _ = 0 := by rw [h2, zero_mul]
      exact eq_neg_of_add_eq_zero_left hsum
    · exact ⟨-y, Odd.neg_pow hodd y⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨y⁻¹, inv_pow y p⟩

/-- If every first partial derivative of `g` vanishes in prime characteristic `p` and
`aeval f g = 0` with `g ≠ 0` and `0 < g.totalDegree`, then there exists a nonzero relation `h` of
strictly smaller total degree (`h.totalDegree < g.totalDegree`) with `aeval f h = 0`. -/
private theorem exists_smaller_relation_of_forall_pderiv_eq_zero
    {F : Type*} [Field F] {p : ℕ} (hp : Nat.Prime p) [CharP F p]
    {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) F)
    {g : MvPolynomial (Fin m) F} (hg0 : g ≠ 0) (hdeg_pos : 0 < g.totalDegree)
    (hga : aeval f g = 0) (hp0 : ∀ i : Fin m, pderiv i g = 0) :
    ∃ h : MvPolynomial (Fin m) F, h ≠ 0 ∧ aeval f h = 0 ∧ h.totalDegree < g.totalDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hcharPoly : ∀ {σ : Type}, CharP (MvPolynomial σ F) p := fun {σ} =>
    ⟨fun x => by
      rw [← map_natCast C, ← map_zero C, (C_injective σ F).eq_iff, CharP.cast_eq_zero_iff F p]⟩
  have : CharP (MvPolynomial (Fin m) F) p := hcharPoly
  have : CharP (MvPolynomial (Fin n) F) p := hcharPoly
  let divP (d : Fin m →₀ ℕ) : Fin m →₀ ℕ := d.mapRange (· / p) (Nat.zero_div p)
  have hmul_divP : ∀ d ∈ g.support, p • divP d = d := fun d hd => Finsupp.ext fun i => by
    simp only [smul_apply, divP, Finsupp.mapRange_apply, smul_eq_mul]
    refine Nat.mul_div_cancel' ?_
    exact (CharP.cast_eq_zero_iff F p (d i)).mp <| by_contra fun hcast =>
      pderiv_ne_zero_of_coeff_ne_zero (mem_support_iff.mp hd) hcast (hp0 i)
  let Fp := pthPowerSubfield F p hp
  let B := Module.Basis.ofVectorSpace ↥Fp F
  let rootP (z : ↥Fp) : F := if z = 0 then 0 else z.property.choose
  have hrootP_pow : ∀ z : ↥Fp, (rootP z) ^ p = (z : F) := fun z => by
    dsimp only [rootP]
    split_ifs with hz
    · rw [hz, ZeroMemClass.coe_zero, zero_pow hp.ne_zero]
    · exact z.property.choose_spec
  let S_β : Finset (Fin m →₀ ℕ) := g.support.image divP
  let Λ_fin : Finset _ := S_β.biUnion fun β => (B.repr (g.coeff (p • β))).support
  let h_fam (l : Module.Basis.ofVectorSpaceIndex ↥Fp F) : MvPolynomial (Fin m) F :=
    ∑ β ∈ S_β, monomial β (rootP (B.repr (g.coeff (p • β)) l))
  obtain ⟨d₁, hd₁⟩ := support_nonempty.mpr hg0
  have hβ₁_mem : divP d₁ ∈ S_β := Finset.mem_image.mpr ⟨d₁, hd₁, rfl⟩
  obtain ⟨l₀, hl₀_supp⟩ := Finsupp.support_nonempty_iff.mpr fun h0 =>
    mem_support_iff.mp hd₁ (hmul_divP d₁ hd₁ ▸ B.repr.injective (h0.trans (map_zero _).symm))
  have hl₀_mem : l₀ ∈ Λ_fin := Finset.mem_biUnion.mpr ⟨divP d₁, hβ₁_mem, hl₀_supp⟩
  have hhl₀_ne : h_fam l₀ ≠ 0 := fun h0 => by
    have hc := congrArg (fun q => q.coeff (divP d₁)) h0
    simp only [h_fam, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply,
      Finset.sum_ite_eq, hβ₁_mem, ↓reduceIte] at hc
    exact Finsupp.mem_support_iff.mp hl₀_supp <| Subtype.ext <| by
      rw [← hrootP_pow, hc, zero_pow hp.ne_zero]
      rfl
  have hdeg_le_div : (h_fam l₀).totalDegree ≤ g.totalDegree / p := by
    refine totalDegree_finsetSum_le fun β hβ => (totalDegree_monomial_le β _).trans ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hβ
    rw [Nat.le_div_iff_mul_le hp.pos, Finsupp.sum, Finset.sum_mul]
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      ((Finset.sum_le_sum_of_subset (Finsupp.support_mapRange (f := (· / p)))).trans
        (le_totalDegree hd))
    simpa [divP, mul_comm] using (congrArg (fun u : Fin m →₀ ℕ => u i) (hmul_divP d hd)).le
  have hsum_eq_g : ∑ l ∈ Λ_fin, C (B l) * (h_fam l) ^ p = g := by
    have hpow : ∀ l, (h_fam l) ^ p =
        ∑ β ∈ S_β, monomial (p • β) ((B.repr (g.coeff (p • β)) l : ↥Fp) : F) := fun l => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun β _ => by rw [monomial_pow, hrootP_pow]
    simp_rw [hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ β ∈ S_β,
        (∑ l ∈ Λ_fin, C (B l) * monomial (p • β) ((B.repr (g.coeff (p • β)) l : ↥Fp) : F)) =
          monomial (p • β) (g.coeff (p • β)) := fun β hβ => by
      simp_rw [C_mul_monomial, ← map_sum (monomial (p • β))]
      congr 1
      have hrepr : (B.repr (g.coeff (p • β))).sum (fun l c => c • B l) = g.coeff (p • β) := by
        simpa [Finsupp.linearCombination_apply] using B.linearCombination_repr (g.coeff (p • β))
      have hsub : (B.repr (g.coeff (p • β))).support ⊆ Λ_fin :=
        fun l hl => Finset.mem_biUnion.mpr ⟨β, hβ, hl⟩
      rw [Finsupp.sum_of_support_subset _ hsub (fun l c => c • B l)
        (fun _ _ => zero_smul _ _)] at hrepr
      exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hrepr
    rw [Finset.sum_congr rfl hinner]
    conv_rhs => rw [g.as_sum]
    rw [Finset.sum_image fun d₁ hd₁ d₂ hd₂ heq => by
      rw [← hmul_divP d₁ hd₁, ← hmul_divP d₂ hd₂, heq]]
    exact Finset.sum_congr rfl fun d hd => by rw [hmul_divP d hd]
  have htot_zero : ∑ l ∈ Λ_fin, C (B l) * (aeval f (h_fam l)) ^ p = 0 := by
    simpa only [map_sum, map_mul, map_pow, aeval_C, algebraMap_eq, hga] using
      congrArg (aeval f) hsum_eq_g
  have hcoeff_pow_mem (q : MvPolynomial (Fin n) F) (μ : Fin n →₀ ℕ) : ((q ^ p).coeff μ) ∈ Fp := by
    rw [show q ^ p = ∑ ν ∈ q.support, monomial (p • ν) ((q.coeff ν) ^ p) by
      conv_lhs => rw [q.as_sum, sum_pow_char]
      exact Finset.sum_congr rfl fun _ _ => monomial_pow, coeff_sum]
    refine Subfield.sum_mem Fp fun ν _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact ⟨q.coeff ν, rfl⟩
    · exact Fp.zero_mem
  have haeval_zero : aeval f (h_fam l₀) = 0 := by
    refine eq_zero_of_pow_eq_zero (n := p) (_root_.MvPolynomial.ext _ _ fun μ => ?_)
    rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    have hc_μ := congrArg (fun Q : MvPolynomial (Fin n) F => Q.coeff μ) htot_zero
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_sum] at hc_μ
    exact congrArg Subtype.val <| linearIndependent_iff'.mp B.linearIndependent Λ_fin
      (fun l => ⟨((aeval f (h_fam l)) ^ p).coeff μ, hcoeff_pow_mem _ μ⟩)
      (hc_μ ▸ Finset.sum_congr rfl fun l _ => by rw [coeff_C_mul, Algebra.smul_def, mul_comm]; rfl)
      l₀ hl₀_mem
  exact ⟨h_fam l₀, hhl₀_ne, haeval_zero, hdeg_le_div.trans_lt (Nat.div_lt_self hdeg_pos hp.one_lt)⟩

/-- **Universal separable Jacobi soundness** over *every* field `F` (including imperfect fields of
positive characteristic): if `jacobianMatrix f` has a nonvanishing `m × m` minor, then `f` is
algebraically independent over `F`. -/
theorem algebraicIndependent_of_exists_jacobian_minor_ne_zero
    {F : Type*} [Field F] {m n : ℕ} {f : Fin m → MvPolynomial (Fin n) F}
    (h : ∃ ι : Fin m ↪ Fin n, ((jacobianMatrix f).submatrix id ι).det ≠ 0) :
    AlgebraicIndependent F f := by
  classical
  obtain ⟨ι, hdet⟩ := h
  refine algebraicIndependent_iff.mpr fun g₀ hg₀ => by_contra fun hg₀_ne => ?_
  have hex : ∃ d, ∃ g : MvPolynomial (Fin m) F, g ≠ 0 ∧ aeval f g = 0 ∧ g.totalDegree = d :=
    ⟨g₀.totalDegree, g₀, hg₀_ne, hg₀, rfl⟩
  obtain ⟨g, hg0, hga, hgdeg⟩ := Nat.find_spec hex
  have hmin : ∀ {g' : MvPolynomial (Fin m) F}, g' ≠ 0 → aeval f g' = 0 →
      g.totalDegree ≤ g'.totalDegree := fun {g'} hg'0 hg'a =>
    hgdeg ▸ Nat.find_min' hex ⟨g', hg'0, hg'a, rfl⟩
  have hdeg_pos : 0 < g.totalDegree := Nat.pos_of_ne_zero fun hdg0 => by
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdg0
    rw [hC, aeval_C] at hga
    have hc0 : g.coeff 0 = 0 :=
      C_injective (Fin n) F (by simpa only [algebraMap_eq, map_zero] using hga)
    exact hg0 (by rw [hC, hc0, map_zero])
  obtain ⟨i₀, hp_ne⟩ : ∃ i₀ : Fin m, pderiv i₀ g ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hchar : CharP F (ringChar F) := ringChar.charP F
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp_prime | hp_zero
    · obtain ⟨h_sm, hh0, hha, hh_lt⟩ :=
        exists_smaller_relation_of_forall_pderiv_eq_zero hp_prime f hg0 hdeg_pos hga hall0
      exact absurd (hmin hh0 hha) (not_le_of_gt hh_lt)
    · have : CharP F 0 := hp_zero ▸ hchar
      have : CharZero F := CharP.charP_to_charZero F
      rw [eq_C_of_pderiv_eq_zero hall0, totalDegree_C] at hdeg_pos
      omega
  exact absurd (hmin hp_ne (aeval_pderiv_eq_zero_of_jacobian_minor_ne_zero hdet hga i₀))
    (not_le_of_gt (totalDegree_pderiv_lt hp_ne))

end UniversalJacobiSoundness

/-! ### Section 2: Sharp Perron–BMS Large-Characteristic Jacobi Criterion -/

section PerronBMSJacobi

private def consNat {n : ℕ} (c : ℕ) (z : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  @Fin.cons n (fun _ => ℕ) c z

private theorem consNat_injective {n : ℕ} (c : ℕ) :
    Function.Injective (@consNat n c) :=
  @Fin.cons_right_injective n (fun _ => ℕ) c

/-- Cardinality of `{y : Fin n → ℕ // ∑ i, y i ≤ L}` equals `(L + n).choose n`. -/
private def boundedTupleFinset : ∀ (n : ℕ), ℕ → Finset (Fin n → ℕ)
  | 0, _ => {Fin.elim0}
  | n + 1, L =>
    (Finset.range (L + 1)).biUnion fun c =>
      (boundedTupleFinset n (L - c)).image (consNat c)

private theorem mem_boundedTupleFinset : ∀ {n L : ℕ} {y : Fin n → ℕ},
    y ∈ boundedTupleFinset n L ↔ ∑ i : Fin n, y i ≤ L
  | 0, _, y => by
    have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hy
    simp [boundedTupleFinset]
  | n + 1, L, y => by
    simp only [boundedTupleFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨c, hc_lt, z, hz, rfl⟩
      dsimp only [consNat]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hz_sum := mem_boundedTupleFinset.mp hz
      omega
    · intro hsum
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨y 0, by omega, Fin.tail y, mem_boundedTupleFinset.mpr (by dsimp [Fin.tail]; omega),
        Fin.cons_self_tail y⟩

private theorem card_boundedTupleFinset : ∀ (n L : ℕ),
    #(boundedTupleFinset n L) = (L + n).choose n
  | 0, _ => by simp [boundedTupleFinset]
  | n + 1, L => by
    have hdisj : Set.PairwiseDisjoint (Finset.range (L + 1) : Set ℕ)
        fun c => (boundedTupleFinset n (L - c)).image (consNat c) := by
      intro c _ c' _ hne
      refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (by simpa [consNat] using (congrFun heq 0).symm)
    rw [boundedTupleFinset, Finset.card_biUnion hdisj]
    simp_rw [Finset.card_image_of_injective _ (consNat_injective _), card_boundedTupleFinset n]
    have hsum : ∀ k,
        ∑ c ∈ Finset.range (k + 1), (c + n).choose n = (k + (n + 1)).choose (n + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, show k + 1 + n = k + (n + 1) by omega,
          show k + 1 + (n + 1) = k + (n + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
    rw [← hsum L]
    simpa [Nat.sub_add_cancel] using Finset.sum_range_reflect (fun c => (c + n).choose n) (L + 1)

/-- Telescoping binomial inequality at `L = 2 * n * D ^ 2` (`n ≥ 1`, `D ≥ 1`):
`D * (L + D + n).choose n < (D + 1) * (L + n).choose n`. -/
private theorem mul_choose_add_lt_succ_mul_choose {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) :
    D * (2 * n * D ^ 2 + D + n).choose n < (D + 1) * (2 * n * D ^ 2 + n).choose n := by
  let L := 2 * n * D ^ 2
  let N := n * D
  have hprod_fact : ∀ (A k : ℕ),
      (A + k).choose k * k.factorial = ∏ j ∈ Finset.range k, (A + 1 + j) := by
    intro A k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, ← mul_assoc]
      have hch : (A + (k + 1)).choose (k + 1) * (k + 1) = (A + k + 1) * (A + k).choose k := by
        have h := Nat.add_one_mul_choose_eq (A + k) k
        rw [show A + (k + 1) = A + k + 1 by omega]
        linarith
      calc (A + (k + 1)).choose (k + 1) * (k + 1) * k.factorial
          = (A + k + 1) * ((A + k).choose k * k.factorial) := by rw [hch]; ring
        _ = (∏ j ∈ Finset.range k, (A + 1 + j)) * (A + 1 + k) := by rw [ih]; ring
  have htel : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      N * ∏ j ∈ Finset.range k, (L + D + 1 + j) <
        (N + k) * ∏ j ∈ Finset.range k, (L + 1 + j) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      have hk_lt : k < n := hkn
      have hstep : (L + D + 1 + k) * (N + k) < (L + 1 + k) * (N + k + 1) := by
        have hDN : D * (N + k) ≤ L :=
          calc D * (N + k)
              = n * D ^ 2 + D * k := by dsimp only [N]; ring
            _ ≤ n * D ^ 2 + D * n := Nat.add_le_add_left (Nat.mul_le_mul_left D (by omega)) _
            _ ≤ n * D ^ 2 + D * n * D :=
                Nat.add_le_add_left (Nat.le_mul_of_pos_right (D * n) (by omega)) _
            _ = L := by dsimp only [L]; ring
        calc (L + D + 1 + k) * (N + k)
            = (L + 1 + k) * (N + k) + D * (N + k) := by ring
          _ < (L + 1 + k) * (N + k) + (L + 1 + k) := Nat.add_lt_add_left (by omega) _
          _ = (L + 1 + k) * (N + k + 1) := by ring
      have hposP : 0 < ∏ j ∈ Finset.range k, (L + 1 + j) :=
        Finset.prod_pos fun j _ => by omega
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Finset.range_one, Finset.prod_singleton, add_zero, zero_add] at hstep ⊢
        linarith
      · have hk_ge1 : 1 ≤ k := by omega
        have hih := ih hk_ge1 (by omega)
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        calc N * ((∏ j ∈ Finset.range k, (L + D + 1 + j)) * (L + D + 1 + k))
            = (N * ∏ j ∈ Finset.range k, (L + D + 1 + j)) * (L + D + 1 + k) := by ring
          _ < ((N + k) * ∏ j ∈ Finset.range k, (L + 1 + j)) * (L + D + 1 + k) :=
              Nat.mul_lt_mul_of_pos_right hih (by omega)
          _ = (∏ j ∈ Finset.range k, (L + 1 + j)) * ((L + D + 1 + k) * (N + k)) := by ring
          _ < (∏ j ∈ Finset.range k, (L + 1 + j)) * ((L + 1 + k) * (N + k + 1)) :=
              Nat.mul_lt_mul_of_pos_left hstep hposP
          _ = (N + (k + 1)) * ((∏ j ∈ Finset.range k, (L + 1 + j)) * (L + 1 + k)) := by ring
  have hn_ineq := htel n hn le_rfl
  have hNn : N + n = n * (D + 1) := by dsimp only [N]; ring
  rw [← hprod_fact (L + D) n, ← hprod_fact L n, hNn] at hn_ineq
  have hcancel_n : D * ((L + D + n).choose n * n.factorial) <
      (D + 1) * ((L + n).choose n * n.factorial) := by
    have h1 : n * (D * ((L + D + n).choose n * n.factorial)) <
        n * ((D + 1) * ((L + n).choose n * n.factorial)) := by
      dsimp only [N] at hn_ineq
      linarith
    exact Nat.lt_of_mul_lt_mul_left h1
  exact Nat.lt_of_mul_lt_mul_right (by linarith :
    D * (L + D + n).choose n * n.factorial < (D + 1) * (L + n).choose n * n.factorial)

/-- **Perron degree-bounded relation lemma:** if `g : Fin n → MvPolynomial (Fin n) F` (`1 ≤ n`) has
`(g u).totalDegree ≤ d u` (`1 ≤ d u`) with `D = ∏ u, d u`, then for every polynomial
`Y : MvPolynomial (Fin n) F` with `Y.totalDegree ≤ 1`, there exists a nonzero polynomial
`R : MvPolynomial (Option (Fin n)) F` with `R.degreeOf none ≤ D` such that
`aeval (Option.elim' Y g) R = 0`. -/
private theorem exists_bounded_none_relation {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin n → MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (hd1 : ∀ u, 1 ≤ d u) (hdeg : ∀ u, (g u).totalDegree ≤ d u)
    (Y : MvPolynomial (Fin n) F) (hY : Y.totalDegree ≤ 1) :
    ∃ R : MvPolynomial (Option (Fin n)) F,
      R ≠ 0 ∧ R.degreeOf none ≤ (∏ u : Fin n, d u) ∧ aeval (Option.elim' Y g) R = 0 := by
  classical
  let D := ∏ u : Fin n, d u
  have hD_pos : 1 ≤ D := Finset.one_le_prod fun u _ => hd1 u
  let L := 2 * n * D ^ 2
  let T := boundedTupleFinset n L
  let Res := ∀ u : Fin n, Fin (d u)
  let resMap (y : Fin n → ℕ) : Res := fun u => ⟨y u % d u, Nat.mod_lt _ (hd1 u)⟩
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Res)
    (fun r => #(T.filter fun y => resMap y = r)) ⟨fun u => ⟨0, hd1 u⟩, Finset.mem_univ _⟩
  let T₀ := T.filter fun y => resMap y = r₀
  let quotMap (y : Fin n → ℕ) : Fin n → ℕ := fun u => y u / d u
  have hquot_inj : Set.InjOn quotMap ↑T₀ := fun y₁ hy₁ y₂ hy₂ hq => funext fun u => by
    rw [← Nat.div_add_mod (y₁ u) (d u), ← Nat.div_add_mod (y₂ u) (d u),
      show y₁ u / d u = y₂ u / d u from congrFun hq u,
      show y₁ u % d u = y₂ u % d u from congrArg Fin.val <| congrFun
        ((Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm) u]
  let W : Finset (Fin n → ℕ) := T₀.image quotMap
  have hW_card : #T ≤ D * #W := by
    rw [Finset.card_image_of_injOn hquot_inj,
      Finset.card_eq_sum_card_fiberwise (f := resMap) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
    exact (Finset.sum_le_sum fun r hr => hr₀_max r hr).trans_eq (by simp [D, Res, T₀])
  have hW_deg : ∀ e ∈ W, ∑ u : Fin n, d u * e u ≤ L := fun e he => by
    obtain ⟨y, hyT₀, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.sum_le_sum fun u _ => Nat.mul_div_le (y u) (d u)).trans
      (mem_boundedTupleFinset.mp (Finset.mem_filter.mp hyT₀).1)
  let Idx := Fin (D + 1) × ↥W
  let Target := ↥(boundedTupleFinset n (L + D))
  have hcard_Idx_gt : Fintype.card Target < Fintype.card Idx := by
    rw [Fintype.card_coe, card_boundedTupleFinset, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe]
    refine Nat.lt_of_mul_lt_mul_left (a := D) ?_
    calc D * (L + D + n).choose n
        < (D + 1) * (L + n).choose n := mul_choose_add_lt_succ_mul_choose hn hD_pos
      _ ≤ (D + 1) * (D * #W) := card_boundedTupleFinset n L ▸ Nat.mul_le_mul_left _ hW_card
      _ = D * ((D + 1) * #W) := by ring
  let evalIdx (p : Idx) : MvPolynomial (Fin n) F :=
    Y ^ p.1.val * ∏ u : Fin n, (g u) ^ (p.2.val u)
  have hevalIdx_deg : ∀ p : Idx, (evalIdx p).totalDegree ≤ L + D := fun p => by
    total_degree
    have := p.1.isLt
    have := hW_deg p.2.val p.2.property
    simp_rw [Nat.mul_comm]
    omega
  let φ_lin : (Idx → F) →ₗ[F] (Target → F) :=
    { toFun := fun c t => ∑ p : Idx, c p * (evalIdx p).coeff (Finsupp.equivFunOnFinite.symm t.val)
      map_add' := fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext; simp [Finset.mul_sum, mul_assoc] }
  have hker_ne : φ_lin.ker ≠ ⊥ := fun hbot => by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hcomb_zero : ∑ p : Idx, c p • evalIdx p = 0 := by
    ext μ
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_sum]
    by_cases hμ_le : (∑ u : Fin n, μ u) ≤ L + D
    · have h0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨⇑μ, mem_boundedTupleFinset.mpr hμ_le⟩
      have hμ_eq : Finsupp.equivFunOnFinite.symm ⇑μ = μ :=
        Finsupp.equivFunOnFinite.symm_apply_apply μ
      simpa only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hμ_eq,
        Algebra.smul_def, algebraMap_eq, coeff_C_mul] using h0
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [Algebra.smul_def, algebraMap_eq, coeff_C_mul, coeff_eq_zero_of_totalDegree_lt, mul_zero]
      have hsum : (∑ i ∈ μ.support, μ i) = ∑ u : Fin n, μ u :=
        Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl
      exact (hevalIdx_deg p).trans_lt (by change L + D < ∑ i ∈ μ.support, μ i; omega)
  let expOfIdx (p : Idx) : Option (Fin n) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Option.elim' p.1.val p.2.val)
  have hexp_inj : Function.Injective expOfIdx := fun p₁ p₂ heq =>
    Prod.ext (Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective heq) none))
      (Subtype.ext (funext fun u =>
        congrFun (Finsupp.equivFunOnFinite.symm.injective heq) (some u)))
  let R : MvPolynomial (Option (Fin n)) F := ∑ p : Idx, monomial (expOfIdx p) (c p)
  refine ⟨R, ?_, ?_, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hc_ne
    exact fun h0 => hp₀ <| by
      simpa only [R, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, zero_apply,
        Pi.zero_apply, hexp_inj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        using congrArg (fun Q => Q.coeff (expOfIdx p₀)) h0
  · refine (degreeOf_eq_sup none R).symm ▸ Finset.sup_le fun m hm => ?_
    obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by simpa only [R, coeff_sum, coeff_monomial] using mem_support_iff.mp hm)
    split_ifs at hp_ne with hpm
    · exact hpm ▸ Nat.le_of_lt_succ p.1.isLt
    · exact absurd rfl hp_ne
  · refine (map_sum ..).trans <| (Finset.sum_congr rfl fun p _ => ?_).trans hcomb_zero
    rw [aeval_monomial, algebraMap_eq, Algebra.smul_def, algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ fun _ _ => pow_zero _,
      Fintype.prod_option]
    rfl

/-- **Sharp Perron–Beecken–Mittmann–Saxena large-characteristic Jacobian criterion:** over a field
`F` of characteristic `p` with `p = 0` or `∏ i, max 1 (f i).totalDegree < p`, `f` is algebraically
independent over `F` if and only if `jacobianMatrix f` has a nonvanishing `m × m` minor. -/
theorem algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP
    {F : Type*} [Field F] (p : ℕ) [CharP F p] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F)
    (hp : p = 0 ∨ (∏ i : Fin m, max 1 (f i).totalDegree) < p) :
    AlgebraicIndependent F f ↔
      ∃ ι : Fin m ↪ Fin n, ((jacobianMatrix f).submatrix id ι).det ≠ 0 := by
  classical
  refine ⟨fun hf => ?_, algebraicIndependent_of_exists_jacobian_minor_ne_zero⟩
  rcases hp with rfl | hD_lt_p
  · have : CharZero F := CharP.charP_to_charZero F
    exact (algebraicIndependent_iff_exists_jacobian_minor_ne_zero f).mp hf
  · obtain ⟨s, hs, hcard_eq, _⟩ := exists_max_algIndep_coord_extension hf
    by_cases hn0 : n = 0
    · subst hn0
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨Function.Embedding.refl _, by simp⟩
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hcard_sum : Fintype.card (Fin m ⊕ s) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        exact hcard_eq
      let fs : Fin m ⊕ s → MvPolynomial (Fin n) F := Sum.elim f fun j : s => X j.val
      let e_n : Fin n ≃ Fin m ⊕ s := (Fintype.equivFinOfCardEq hcard_sum).symm
      let g_full : Fin n → MvPolynomial (Fin n) F := fs ∘ e_n
      have hg_indep : AlgebraicIndependent F g_full := hs.comp e_n e_n.injective
      let d_vec : Fin n → ℕ :=
        Sum.elim (fun i : Fin m => max 1 (f i).totalDegree) (fun _ : s => 1) ∘ e_n
      have hd_pos : ∀ u : Fin n, 1 ≤ d_vec u := fun u => by
        dsimp only [d_vec, Function.comp_apply]
        rcases e_n u with i | j <;> simp
      have hg_deg : ∀ u : Fin n, (g_full u).totalDegree ≤ d_vec u := fun u => by
        dsimp only [g_full, d_vec, fs, Function.comp_apply]
        rcases e_n u with i | j
        · exact le_max_right 1 _
        · exact totalDegree_X_le j.val
      have hD_eq : ∏ u : Fin n, d_vec u = ∏ i : Fin m, max 1 (f i).totalDegree := by
        rw [← e_n.symm.prod_comp]
        simp only [d_vec, Function.comp_apply, Equiv.apply_symm_apply, Fintype.prod_sum_type,
          Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]
      refine exists_jacobian_minor_ne_zero_of_separable_relations f s hcard_eq.le fun k _ => ?_
      obtain ⟨R₀, hR₀_ne, hR₀_deg, hR₀_aeval⟩ :=
        exists_bounded_none_relation hn_pos g_full d_vec hd_pos hg_deg (X k) (totalDegree_X_le k)
      rw [hD_eq] at hR₀_deg
      have hex_min : ∃ δ : ℕ, ∃ R : MvPolynomial (Option (Fin n)) F,
          R ≠ 0 ∧ aeval (Option.elim' (X k) g_full) R = 0 ∧ R.degreeOf none = δ :=
        ⟨R₀.degreeOf none, R₀, hR₀_ne, hR₀_aeval, rfl⟩
      let δ₀ := Nat.find hex_min
      obtain ⟨R_min, hR_ne, hR_aeval, hR_deg⟩ := Nat.find_spec hex_min
      have hδ₀_lt_p : δ₀ < p :=
        ((Nat.find_min' hex_min ⟨R₀, hR₀_ne, hR₀_aeval, rfl⟩).trans hR₀_deg).trans_lt hD_lt_p
      have hδ₀_pos : 0 < δ₀ := by
        by_contra h0
        have hdeg0 : R_min.degreeOf none = 0 := by omega
        obtain ⟨R', rfl⟩ := eq_rename_some_of_forall_none_eq_zero fun d hd =>
          Nat.eq_zero_of_le_zero ((monomial_le_degreeOf none hd).trans_eq hdeg0)
        have hrel : aeval g_full R' = 0 := by
          rw [aeval_rename] at hR_aeval
          exact hR_aeval
        exact hR_ne (by rw [algebraicIndependent_iff.mp hg_indep R' hrel, map_zero])
      have hpnone_ne : pderiv none R_min ≠ 0 := by
        obtain ⟨d, hd, hdn⟩ :=
          Finset.exists_mem_eq_sup _ (support_nonempty.mpr hR_ne) (fun d => d none)
        have hdn_eq : d none = δ₀ := hdn.symm.trans (by rw [← degreeOf_eq_sup, hR_deg])
        have hcast_ne : ((d none : ℕ) : F) ≠ 0 := by
          rw [hdn_eq, Ne, CharP.cast_eq_zero_iff F p]
          exact fun hdvd => absurd (Nat.le_of_dvd hδ₀_pos hdvd) (by omega)
        exact pderiv_ne_zero_of_coeff_ne_zero (mem_support_iff.mp hd) hcast_ne
      have hpnone_deg_lt : (pderiv none R_min).degreeOf none < δ₀ := by
        rw [degreeOf_eq_sup, Finset.sup_lt_iff hδ₀_pos]
        intro μ hμ
        have hmem : μ + Finsupp.single none 1 ∈ R_min.support :=
          mem_support_iff.mpr (left_ne_zero_of_mul (by rwa [← coeff_pderiv, ← mem_support_iff]))
        have hle := (monomial_le_degreeOf none hmem).trans_eq hR_deg
        simp only [add_apply, Finsupp.single_eq_same] at hle
        omega
      have hc_ne : aeval (Option.elim' (X k) g_full) (pderiv none R_min) ≠ 0 := fun hc0 =>
        (not_le_of_gt hpnone_deg_lt)
          (Nat.find_min' hex_min ⟨pderiv none R_min, hpnone_ne, hc0, rfl⟩)
      have hcomp : Option.elim' (X k) fs ∘ Option.map e_n = Option.elim' (X k) g_full := by
        funext o
        cases o <;> rfl
      refine ⟨rename (Option.map e_n) R_min, ?_, ?_⟩
      · rwa [aeval_rename, hcomp]
      · rw [show (none : Option (Fin m ⊕ s)) = Option.map e_n none from rfl,
          pderiv_rename (Option.map_injective e_n.injective), aeval_rename, hcomp]
        exact hc_ne

end PerronBMSJacobi

/-! ### Section 2b: Faithfulness of Algebra Homomorphisms (BMS Section 3, Theorem 12) -/

section BMSFaithfulness

variable {F R A ι : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [CommRing A] [Algebra F A]

/-- **Faithfulness of algebra homomorphisms (exact form, Section 3, Theorem 12 "Faithful is useful"
in [BeeckenMittmannSaxena2013], arXiv:1102.2789v1, pp. 7–8):** Let `F` be any field, `R` a
commutative `F`-algebra that is an integral domain, `A` any commutative `F`-algebra, `g : ι → R` a
family, and `Φ : R →ₐ[F] A`. If `B : Finset ι` achieves the maximum cardinality among
`F`-algebraically independent subfamilies of `g` and `Φ ∘ g|_B` remains algebraically independent
over `F`, then for every `P : MvPolynomial ι F`, `Φ (aeval g P) = 0 ↔ aeval g P = 0`. -/
theorem aeval_map_eq_zero_iff_of_max_algebraicIndependent
    (g : ι → R) (Φ : R →ₐ[F] A) (B : Finset ι)
    (hB_max : ∀ S : Finset ι, AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ B.card)
    (hΦB_ind : AlgebraicIndependent F (fun b : B => Φ (g b.val)))
    (P : MvPolynomial ι F) :
    Φ (aeval g P) = 0 ↔ aeval g P = 0 := by
  classical
  constructor
  · intro hΦf
    by_contra hf
    have hB_ind : AlgebraicIndependent F (fun b : B => g b.val) := hΦB_ind.of_comp Φ
    let RB : Subalgebra F R := Algebra.adjoin F (Set.range fun b : B => g b.val)
    -- Every `g i` is algebraic over `RB` by maximality of `B.card`.
    have hg_alg : ∀ i : ι, IsAlgebraic RB (g i) := by
      intro i
      by_cases hi : i ∈ B
      · exact isAlgebraic_algebraMap
          (⟨g i, Algebra.subset_adjoin ⟨⟨i, hi⟩, rfl⟩⟩ : RB)
      · refine not_not.mp fun htr => ?_
        have htr' : Transcendental (Algebra.adjoin F (g '' (B : Set ι))) (g i) := by
          rw [Set.image_eq_range]
          exact htr
        have hins : AlgebraicIndepOn F g (insert i (B : Set ι)) :=
          (AlgebraicIndepOn.insert_iff (by simpa only [Finset.mem_coe] using hi)).mpr ⟨hB_ind, htr'⟩
        have hins' : AlgebraicIndependent F (fun b : (insert i B : Finset ι) => g b.val) :=
          hins.comp
            (fun b : (insert i B : Finset ι) =>
              ⟨b.val, Finset.coe_insert i B ▸ Finset.mem_coe.mpr b.property⟩)
            fun _ _ h => Subtype.ext (Subtype.mk.inj h)
        have hle := hB_max (insert i B) hins'
        rw [Finset.card_insert_of_notMem hi] at hle
        omega
    -- Therefore `f := aeval g P` lies in `Subalgebra.algebraicClosure RB R`.
    have hf_alg : IsAlgebraic RB (aeval g P) := by
      let algSub : Subalgebra F R := (Subalgebra.algebraicClosure RB R).restrictScalars F
      have hmem : aeval g P ∈ Algebra.adjoin F (Set.range g) :=
        Algebra.adjoin_range_eq_range_aeval F g ▸ ⟨P, rfl⟩
      exact (Algebra.adjoin_le (S := algSub) (Set.range_subset_iff.mpr hg_alg)) hmem
    -- Extract a nonzero multiple of `f` lying in `RB` (constant-term minimal relation).
    obtain ⟨r, hr0, c, hrc⟩ := hf_alg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hf)
    have hΦr : Φ (r : R) = 0 := by
      rw [show (r : R) = aeval g P * c from hrc, map_mul, hΦf, zero_mul]
    -- Represent `r ∈ RB` as `aeval (g|_B) Q` with `Q ≠ 0`, contradicting `hΦB_ind`.
    let Q : MvPolynomial B F := hB_ind.aevalEquiv.symm r
    have hQ0 : Q ≠ 0 := (map_ne_zero_iff _ hB_ind.aevalEquiv.symm.injective).mpr hr0
    have hQr : aeval (fun b : B => g b.val) Q = (r : R) :=
      congrArg (Subtype.val : RB → R) (hB_ind.aevalEquiv.apply_symm_apply r)
    have hΦQ : aeval (fun b : B => Φ (g b.val)) Q = 0 := by
      rw [← comp_aeval_apply (fun b : B => g b.val) Φ Q, hQr, hΦr]
    exact hQ0 (algebraicIndependent_iff.mp hΦB_ind Q hΦQ)
  · intro hf
    rw [hf, map_zero]

/-- **BMS Faithfulness (`(R_max + 1)`-Bounded Transfer):** If `Φ : R →ₐ[F] A` preserves algebraic
independence of every finite subset of `g` of cardinality at most `R_max + 1`, and every
algebraically independent finite subset of `Φ ∘ g` has cardinality at most `R_max`, then `Φ`
preserves nonvanishing of every polynomial expression `aeval g P`. -/
theorem aeval_map_ne_zero_of_bounded_algebraicIndependent
    (g : ι → R) (Φ : R →ₐ[F] A) (R_max : ℕ)
    (hPres : ∀ S : Finset ι, S.card ≤ R_max + 1 →
      AlgebraicIndependent F (fun b : S => g b.val) →
      AlgebraicIndependent F (fun b : S => Φ (g b.val)))
    (hBound : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => Φ (g b.val)) → S.card ≤ R_max)
    {P : MvPolynomial ι F} (hNe : aeval g P ≠ 0) :
    Φ (aeval g P) ≠ 0 := by
  classical
  have hCardLe : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ R_max := by
    intro S hS
    by_contra hgt
    have hge : R_max + 1 ≤ S.card := by omega
    obtain ⟨T, hTS, hTCard⟩ := Finset.exists_subset_card_eq hge
    let incl : T → S := fun t => ⟨t.val, hTS t.property⟩
    have hincl_inj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : S → ι) h)
    have hTInd : AlgebraicIndependent F (fun t : T => g t.val) := hS.comp incl hincl_inj
    have hTLe := hBound T (hPres T (le_of_eq hTCard) hTInd)
    omega
  let hasInd (k : ℕ) : Prop :=
    ∃ S : Finset ι, S.card = k ∧ AlgebraicIndependent F (fun b : S => g b.val)
  have hZero : hasInd 0 := ⟨∅, Finset.card_empty, algebraicIndependent_empty_type⟩
  let kMax := Nat.findGreatest hasInd R_max
  obtain ⟨B, hBCard, hBInd⟩ := Nat.findGreatest_spec (Nat.zero_le R_max) hZero
  have hBCardLe : B.card ≤ R_max := hBCard.trans_le (Nat.findGreatest_le R_max)
  have hΦBInd : AlgebraicIndependent F (fun b : B => Φ (g b.val)) :=
    hPres B (Nat.le_succ_of_le hBCardLe) hBInd
  have hBMaxAll : ∀ S : Finset ι,
      AlgebraicIndependent F (fun b : S => g b.val) → S.card ≤ B.card := fun S hS => by
    rw [hBCard]
    exact Nat.le_findGreatest (hCardLe S hS) ⟨S, rfl, hS⟩
  intro h0
  exact hNe ((aeval_map_eq_zero_iff_of_max_algebraicIndependent g Φ B hBMaxAll hΦBInd P).mp h0)

end BMSFaithfulness

/-! ### Section 3: Coordinate-Freezing Faithful Reduction (`n → #B`) -/

private theorem exists_eval_jacobian_minor_ne_zero_of_subset
    {F : Type*} [Field F] (p : ℕ) [CharP F p] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) {B : Finset (Fin m)}
    (hB : AlgebraicIndependent F (fun b : B => f b.val))
    (hp : p = 0 ∨ (∏ i ∈ B, max 1 (f i).totalDegree) < p)
    {S : Finset F} (hS : (∑ i ∈ B, ((f i).totalDegree - 1)) < #S) :
    ∃ (eB : Fin #B ≃ ↥B) (ι : Fin #B ↪ Fin n) (c : Fin n → F),
      (∀ j, c j ∈ S) ∧
      eval c ((jacobianMatrix fun l : Fin #B => f (eB l).val).submatrix id ι).det ≠ 0 := by
  classical
  let r := #B
  let eB : Fin r ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let fB : Fin r → MvPolynomial (Fin n) F := fun l => f (eB l).val
  have hfB_ind : AlgebraicIndependent F fB := hB.comp eB eB.injective
  have hprod_B : (∏ l : Fin r, max 1 (fB l).totalDegree) = ∏ i ∈ B, max 1 (f i).totalDegree := by
    rw [← Finset.prod_coe_sort B, ← eB.prod_comp]
  have hp_fB : p = 0 ∨ (∏ l : Fin r, max 1 (fB l).totalDegree) < p := by
    rwa [hprod_B]
  obtain ⟨ι, hdet_ne⟩ :=
    (algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP p fB hp_fB).mp hfB_ind
  let M_minor := (jacobianMatrix fB).submatrix id ι
  have hM_deg : M_minor.det.totalDegree ≤ ∑ i ∈ B, ((f i).totalDegree - 1) := by
    have hsum_B : (∑ l : Fin r, ((fB l).totalDegree - 1)) =
        ∑ i ∈ B, ((f i).totalDegree - 1) := by
      rw [← Finset.sum_coe_sort B, ← eB.sum_comp]
    have hM_entry (i j : Fin r) : (M_minor i j).totalDegree ≤ (fB i).totalDegree - 1 :=
      totalDegree_pderiv_le (fB i) (ι j)
    total_degree [hsum_B.symm, Matrix.det_apply]
    exact (Equiv.sum_comp _ fun i => (fB i).totalDegree - 1).le
  obtain ⟨c, hc_mem, hc_eval_ne⟩ :=
    exists_eval_ne_zero_of_totalDegree_lt_card hdet_ne
      (hM_deg.trans_lt hS)
  exact ⟨eB, ι, c, hc_mem, hc_eval_ne⟩

private theorem aeval_comp_eq_zero_iff_of_jacobian_det_ne_zero
    {F : Type*} [Field F] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) {B : Finset (Fin m)}
    (hBmax : ∀ S : Finset (Fin m), AlgebraicIndependent F (fun b : S => f b.val) → #S ≤ #B)
    (eB : Fin #B ≃ ↥B)
    (Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin #B) F)
    (hdet : (jacobianMatrix fun l : Fin #B => Φ (f (eB l).val)).det ≠ 0)
    (P : MvPolynomial (Fin m) F) :
    aeval (fun i => Φ (f i)) P = 0 ↔ aeval f P = 0 := by
  have hΦB_ind : AlgebraicIndependent F (fun b : B => Φ (f b.val)) := by
    suffices hΦfB : AlgebraicIndependent F (fun l : Fin #B => Φ (f (eB l).val)) by
      have hcomp : (fun b : B => Φ (f b.val)) =
          (fun l : Fin #B => Φ (f (eB l).val)) ∘ eB.symm := by
        funext b; simp
      rw [hcomp]
      exact hΦfB.comp eB.symm eB.symm.injective
    refine algebraicIndependent_of_exists_jacobian_minor_ne_zero ⟨Function.Embedding.refl _, ?_⟩
    have hsub_id : (jacobianMatrix fun l : Fin #B => Φ (f (eB l).val)).submatrix id
        (Function.Embedding.refl _) = jacobianMatrix fun l : Fin #B => Φ (f (eB l).val) := by
      ext l k; rfl
    rwa [hsub_id]
  rw [← comp_aeval_apply f Φ P]
  exact aeval_map_eq_zero_iff_of_max_algebraicIndependent f Φ B hBmax hΦB_ind P

section CoordFreezeReduction

/-- **Large-characteristic coordinate-freezing faithful `n → #B` variable reduction** (a
large-characteristic grid counterpart after [BeeckenMittmannSaxena2013, arXiv:1102.2789v1,
Section 3.1, Lemma 14, p. 8], which holds in arbitrary characteristic over infinite fields): given a
maximum-size algebraically independent subset `B` (`hB`, `hBmax`) over a field `F` of characteristic
`p` satisfying `hp : p = 0 ∨ (∏ i ∈ B, max 1 (f i).totalDegree) < p`, any grid `S` with
`(∑ i ∈ B, ((f i).totalDegree - 1)) < #S` admits an embedding `ι : Fin #B ↪ Fin n`, a freezing
point `c ∈ S ^ n`, and a coordinate-freezing homomorphism
`Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin #B) F` (sending `X (ι l) ↦ X l` and
`X j ↦ C (c j)` off `range ι`) that does not increase total degree or support size and preserves
all polynomial relations on `f`. -/
theorem exists_coordFreezeHom_aeval_eq_zero_iff
    {F : Type*} [Field F] (p : ℕ) [CharP F p] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) {B : Finset (Fin m)}
    (hB : AlgebraicIndependent F (fun b : B => f b.val))
    (hBmax : ∀ S : Finset (Fin m), AlgebraicIndependent F (fun b : S => f b.val) → #S ≤ #B)
    (hp : p = 0 ∨ (∏ i ∈ B, max 1 (f i).totalDegree) < p)
    {S : Finset F} (hS : (∑ i ∈ B, ((f i).totalDegree - 1)) < #S) :
    ∃ (ι : Fin #B ↪ Fin n) (c : Fin n → F)
      (Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin #B) F),
      (∀ j, c j ∈ S) ∧
      (∀ l : Fin #B, Φ (X (ι l)) = X l) ∧
      (∀ j : Fin n, (∀ l : Fin #B, ι l ≠ j) → Φ (X j) = C (c j)) ∧
      (∀ i, (Φ (f i)).totalDegree ≤ (f i).totalDegree) ∧
      (∀ i, #(Φ (f i)).support ≤ #(f i).support) ∧
      ∀ P : MvPolynomial (Fin m) F, aeval (fun i => Φ (f i)) P = 0 ↔ aeval f P = 0 := by
  classical
  obtain ⟨eB, ι, c, hc_mem, hc_eval_ne⟩ :=
    exists_eval_jacobian_minor_ne_zero_of_subset p f hB hp hS
  let r := #B
  let fB : Fin r → MvPolynomial (Fin n) F := fun l => f (eB l).val
  let M_minor := (jacobianMatrix fB).submatrix id ι
  let substFn : Fin n → MvPolynomial (Fin r) F := Function.extend ι X (fun j => C (c j))
  let Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F := aeval substFn
  have hsubst_ι : ∀ l : Fin r, substFn (ι l) = X l := ι.injective.extend_apply X _
  have hsubst_out : ∀ j : Fin n, j ∉ Set.range ι → substFn j = C (c j) := fun j hj =>
    Function.extend_apply' X (fun j => C (c j)) j hj
  have hsubst_deg (j : Fin n) : (substFn j).totalDegree ≤ 1 := by
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨l, rfl⟩ := hj
      total_degree [hsubst_ι l]
    · total_degree [hsubst_out j hj]
  have hΦ_deg : ∀ i : Fin m, (Φ (f i)).totalDegree ≤ (f i).totalDegree := fun i => by total_degree
  have hΦ_supp : ∀ i : Fin m, #(Φ (f i)).support ≤ #(f i).support := by
    intro i
    let projExp (d : Fin n →₀ ℕ) : Fin r →₀ ℕ := d.comapDomain ι ι.injective.injOn
    have hmon_map : ∀ (d : Fin n →₀ ℕ) (a : F),
        Φ (monomial d a) = monomial (projExp d)
          (a * ∏ j ∈ Finset.univ.filter (· ∉ Set.range ι), c j ^ d j) := fun d a => by
      dsimp only [Φ]
      rw [aeval_monomial, algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ fun _ _ => pow_zero _,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Set.range ι)]
      have hfilt_in : Finset.univ.filter (· ∈ Set.range ι) = Finset.univ.image ι := by
        ext j
        simp [Set.mem_range]
      rw [hfilt_in, Finset.prod_image fun _ _ _ _ h => ι.injective h]
      have hin : (∏ l : Fin r, substFn (ι l) ^ d (ι l)) = monomial (projExp d) 1 := by
        simp_rw [hsubst_ι]
        rw [monomial_eq, map_one, one_mul,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ fun _ _ => pow_zero _]
        rfl
      have hout : ∏ j ∈ Finset.univ.filter (· ∉ Set.range ι), substFn j ^ d j =
          C (∏ j ∈ Finset.univ.filter (· ∉ Set.range ι), c j ^ d j) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun j hj => by
          rw [hsubst_out j (Finset.mem_filter.mp hj).2, map_pow]
      rw [hin, hout, mul_comm (monomial (projExp d) 1), ← mul_assoc, ← map_mul,
        C_mul_monomial, mul_one]
    have hsupp_sub : (Φ (f i)).support ⊆ (f i).support.image projExp := fun μ hμ => by
      have hc_ne : (Φ (f i)).coeff μ ≠ 0 := mem_support_iff.mp hμ
      conv at hc_ne => lhs; rw [(f i).as_sum, map_sum, coeff_sum]
      obtain ⟨d, hd_supp, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_ne
      rw [hmon_map, coeff_monomial] at hd_ne
      split_ifs at hd_ne with heq
      · exact Finset.mem_image.mpr ⟨d, hd_supp, heq.symm⟩
      · exact absurd rfl hd_ne
    exact (Finset.card_le_card hsupp_sub).trans Finset.card_image_le
  have hJ_det_ne : (jacobianMatrix fun l : Fin r => Φ (fB l)).det ≠ 0 := by
    have hJ_chain : jacobianMatrix (fun l : Fin r => Φ (fB l)) = M_minor.map Φ := by
      ext l k
      simp only [jacobianMatrix, M_minor, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
        Matrix.map_apply, Φ]
      rw [pderiv_aeval substFn (fB l) k, Finset.sum_eq_single (ι k)]
      · rw [hsubst_ι k, pderiv_X, Pi.single_eq_same, mul_one]
      · intro j _ hjk
        have hp0 : pderiv k (substFn j) = 0 := by
          by_cases hj : j ∈ Set.range ι
          · obtain ⟨l', rfl⟩ := hj
            rw [hsubst_ι l', pderiv_X, Pi.single_eq_of_ne fun h => hjk (congrArg ι h)]
          · rw [hsubst_out j hj, pderiv_C]
        rw [hp0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have heval_comp : (eval (c ∘ ι)).comp Φ.toRingHom = eval c := by
      refine _root_.MvPolynomial.ringHom_ext (fun _ => by simp [Φ]) fun j => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Φ, aeval_X, eval_X]
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨l, rfl⟩ := hj
        rw [hsubst_ι l, eval_X, Function.comp_apply]
      · rw [hsubst_out j hj, eval_C]
    intro hdet0
    rw [hJ_chain, show (M_minor.map Φ).det = Φ M_minor.det from (AlgHom.map_det Φ M_minor).symm]
      at hdet0
    have hev := congrArg (eval (c ∘ ι)) hdet0
    rw [map_zero] at hev
    exact hc_eval_ne ((RingHom.congr_fun heval_comp M_minor.det).symm.trans hev)
  exact ⟨ι, c, Φ, hc_mem, fun l => by simp only [Φ, aeval_X, hsubst_ι l],
    fun j hj => by simp only [Φ, aeval_X, hsubst_out j (by simpa [Set.mem_range] using hj)],
    hΦ_deg, hΦ_supp, aeval_comp_eq_zero_iff_of_jacobian_det_ne_zero f hBmax eB Φ hJ_det_ne⟩

end CoordFreezeReduction

/-! ### Section 4: Shifted Beecken–Mittmann–Saxena Vandermonde Reduction -/

section BMSVandermonde

/-- Shifted affine-grid Vandermonde homomorphism
`X j ↦ c j + ∑ l : Fin r, v j ^ (l.val + 1) * X l` (an affine-grid counterpart motivated by
[BeeckenMittmannSaxena2013, Section 3.2, Lemma 16], rather than the univariate mod-`(t ^ p - 1)`
hitting-set map `Ψ_{D,p,c}`). -/
@[expose] noncomputable def bmsVandermondeHom {F : Type*} [CommSemiring F] {n r : ℕ}
    (c v : Fin n → F) : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F :=
  aeval fun j => C (c j) + ∑ l : Fin r, C (v j ^ (l.val + 1)) * X l

private theorem sum_fin_succ_eq_choose (r : ℕ) :
    (∑ l : Fin r, (l.val + 1)) = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have h1 : (∑ i : Fin r, (i.castSucc.val + 1)) = ∑ l : Fin r, (l.val + 1) := rfl
    rw [h1, ih]
    have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
    obtain ⟨q, hq⟩ := heven
    have hq2 : (r + 1) * (r + 2) = 2 * (q + r + 1) := by linarith
    rw [hq, hq2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    omega

/-- **Existential affine-grid Vandermonde faithful `n → #B` reduction** (a `2 * n`-parameter
large-characteristic affine-grid counterpart after [BeeckenMittmannSaxena2013, arXiv:1102.2789v1,
Section 3.2, Lemma 16, p. 10], rather than the univariate mod-`(t ^ p - 1)` blackbox hitting-set
construction `Ψ_{D,p,c}`): given a maximum-size algebraically independent subset `B` (`hB`, `hBmax`)
over a field `F` of characteristic `p` satisfying
`hp : p = 0 ∨ (∏ i ∈ B, max 1 (f i).totalDegree) < p` and finite grids `Sc, Sv` with
`(∑ i ∈ B, ((f i).totalDegree - 1)) < #Sc` and `#B * (#B + 1) / 2 < #Sv`, there exist
`c ∈ Sc ^ n` and `v ∈ Sv ^ n` such that `bmsVandermondeHom c v` preserves all polynomial relations
on `f` without increasing total degree. -/
theorem exists_bmsVandermondeHom_aeval_eq_zero_iff
    {F : Type*} [Field F] (p : ℕ) [CharP F p] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) {B : Finset (Fin m)}
    (hB : AlgebraicIndependent F (fun b : B => f b.val))
    (hBmax : ∀ S : Finset (Fin m), AlgebraicIndependent F (fun b : S => f b.val) → #S ≤ #B)
    (hp : p = 0 ∨ (∏ i ∈ B, max 1 (f i).totalDegree) < p)
    {Sc Sv : Finset F} (hSc : (∑ i ∈ B, ((f i).totalDegree - 1)) < #Sc)
    (hSv : #B * (#B + 1) / 2 < #Sv) :
    ∃ c v : Fin n → F, (∀ j, c j ∈ Sc) ∧ (∀ j, v j ∈ Sv) ∧
      (∀ i, (bmsVandermondeHom (r := #B) c v (f i)).totalDegree ≤ (f i).totalDegree) ∧
      ∀ P : MvPolynomial (Fin m) F,
        aeval (fun i => bmsVandermondeHom (r := #B) c v (f i)) P = 0 ↔ aeval f P = 0 := by
  classical
  obtain ⟨eB, ι, c, hc_mem, hc_eval_ne⟩ :=
    exists_eval_jacobian_minor_ne_zero_of_subset p f hB hp hSc
  let r := #B
  let fB : Fin r → MvPolynomial (Fin n) F := fun l => f (eB l).val
  let M_minor := (jacobianMatrix fB).submatrix id ι
  let J_c : Matrix (Fin r) (Fin n) F := (jacobianMatrix fB).map (eval c)
  let V_poly : Matrix (Fin n) (Fin r) (MvPolynomial (Fin n) F) :=
    Matrix.of fun j l => (X j) ^ (l.val + 1)
  let M_prod : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) := J_c.map C * V_poly
  let P_v : MvPolynomial (Fin n) F := M_prod.det
  have hPv_deg : P_v.totalDegree ≤ r * (r + 1) / 2 := by
    dsimp only [P_v]
    total_degree [(sum_fin_succ_eq_choose r).symm, Matrix.det_apply]
    refine Finset.sum_le_sum fun l _ => ?_
    dsimp only [M_prod, V_poly]
    total_degree [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have hPv_ne : P_v ≠ 0 := by
    let φ_sub : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F :=
      aeval (Function.extend ι X (0 : Fin n → MvPolynomial (Fin r) F))
    let J_sub : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) F) :=
      C.mapMatrix (J_c.submatrix id ι)
    let D_X : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) F) := Matrix.diagonal X
    let V_std : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) F) := Matrix.vandermonde X
    have hmap_prod : M_prod.map φ_sub = J_sub * (D_X * V_std) := by
      refine Matrix.ext fun i l => ?_
      rw [Matrix.map_apply]
      dsimp only [M_prod, V_poly]
      rw [Matrix.mul_apply, map_sum, Matrix.mul_apply,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
      · rw [Finset.sum_image fun _ _ _ _ h => ι.injective h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.map_apply, Matrix.of_apply, map_mul, aeval_C, algebraMap_eq, map_pow,
          aeval_X, ι.injective.extend_apply, Matrix.diagonal_mul, pow_succ']
        simp [J_sub, V_std, Matrix.vandermonde_apply]
      · intro j _ hj_not
        have hnot : j ∉ Set.range ι := fun ⟨k, hk⟩ =>
          hj_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        rw [Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, aeval_X,
          Function.extend_apply' _ _ _ hnot, Pi.zero_apply, zero_pow (Nat.succ_ne_zero l.val),
          mul_zero]
    have hJsub_ne : J_sub.det ≠ 0 := by
      have hJc_eq : J_c.submatrix id ι = (eval c).mapMatrix M_minor := rfl
      rw [show J_sub.det = C (eval c M_minor.det) by
        rw [← RingHom.map_det, hJc_eq, ← RingHom.map_det]]
      exact fun h0 => hc_eval_ne (C_injective _ _ (h0.trans C_0.symm))
    have hDX_ne : D_X.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => X_ne_zero k
    intro h0
    have hφ_Pv : φ_sub P_v = J_sub.det * (D_X.det * V_std.det) := by
      rw [show φ_sub P_v = (M_prod.map φ_sub).det from AlgHom.map_det φ_sub M_prod,
        hmap_prod, Matrix.det_mul, Matrix.det_mul]
    rw [h0, map_zero] at hφ_Pv
    exact mul_ne_zero hJsub_ne
      (mul_ne_zero hDX_ne (Matrix.det_vandermonde_ne_zero_iff.mpr X_injective)) hφ_Pv.symm
  obtain ⟨v, hv_mem, hv_eval_ne⟩ :=
    exists_eval_ne_zero_of_totalDegree_lt_card hPv_ne
      (hPv_deg.trans_lt hSv)
  let Φ_bms := bmsVandermondeHom (r := r) c v
  have hΦ_deg : ∀ i : Fin m, (Φ_bms (f i)).totalDegree ≤ (f i).totalDegree := fun i =>
    totalDegree_aeval_le (fun _ => by total_degree) (f i)
  have hJ_det_ne : (jacobianMatrix fun l : Fin r => Φ_bms (fB l)).det ≠ 0 := by
    have heval0_comp : (eval (0 : Fin r → F)).comp Φ_bms.toRingHom = eval c :=
      _root_.MvPolynomial.ringHom_ext (fun _ => by simp [Φ_bms, bmsVandermondeHom])
        (fun _ => by simp [Φ_bms, bmsVandermondeHom])
    have heval0_J : (jacobianMatrix fun l : Fin r => Φ_bms (fB l)).map (eval 0) =
        M_prod.map (eval v) := Matrix.ext fun i k => by
      simp only [Matrix.map_apply, jacobianMatrix, Matrix.of_apply, Φ_bms, bmsVandermondeHom,
        M_prod, V_poly, Matrix.mul_apply]
      rw [pderiv_aeval _ (fB i) k, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, show pderiv k (C (c j) + ∑ l : Fin r, C (v j ^ (l.val + 1)) * X l) =
          C (v j ^ (k.val + 1)) by simp [pderiv_X, Pi.single_apply, Finset.sum_ite_eq'],
        eval_C, map_mul, eval_C, map_pow, eval_X]
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Φ_bms,
        bmsVandermondeHom, J_c, Matrix.map_apply, jacobianMatrix, Matrix.of_apply] using
        congrArg (· * v j ^ (k.val + 1)) (RingHom.congr_fun heval0_comp (pderiv j (fB i)))
    intro hdet0
    have hev0 := congrArg (eval (0 : Fin r → F)) hdet0
    rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, heval0_J] at hev0
    exact hv_eval_ne ((RingHom.map_det (eval v) M_prod).trans hev0)
  exact ⟨c, v, hc_mem, hv_mem, hΦ_deg,
    aeval_comp_eq_zero_iff_of_jacobian_det_ne_zero f hBmax eB Φ_bms hJ_det_ne⟩

end BMSVandermonde

/-! ### Section 5: Multivariate Mason–Stothers Radical-Degree Bound -/

section MasonStothers

private theorem pow_dvd_pderiv_pow_succ {σ R : Type*} [CommSemiring R] (j : σ)
    (P : MvPolynomial σ R) : ∀ k : ℕ, P ^ k ∣ pderiv j (P ^ (k + 1))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ' P (k + 1), pderiv_mul]
    refine dvd_add (dvd_mul_left (P ^ (k + 1)) (pderiv j P)) ?_
    simpa only [← pow_succ' P k] using mul_dvd_mul_left P (pow_dvd_pderiv_pow_succ j P k)

private theorem isRelPrime_of_add_add_eq_zero {R : Type*} [CommRing R] {a b c : R}
    (hsum : a + b + c = 0) (hab : IsRelPrime a b) : IsRelPrime a c := fun _ hda hdc =>
  hab hda (by rw [show b = -(a + c) by linear_combination hsum]; exact (dvd_add hda hdc).neg_right)

/-- UFD radical-quotient decomposition for a single polynomial `T`: extracts a subset `S_T ⊆ S` of
distinct prime representatives and a divisor `D_T` dividing both `T` and `pderiv j T` such that
`T.totalDegree ≤ D_T.totalDegree + ∑ Q ∈ S_T, Q.totalDegree`. -/
private theorem exists_radical_quotient_dvd_pderiv
    {F : Type*} [Field F] {n : ℕ} (j : Fin n)
    {S : Finset (MvPolynomial (Fin n) F)}
    {T : MvPolynomial (Fin n) F} (hT_ne : T ≠ 0)
    (hS_T : ∀ P : MvPolynomial (Fin n) F, Prime P → P ∣ T → ∃ Q ∈ S, Associated P Q) :
    ∃ (S_T : Finset (MvPolynomial (Fin n) F)) (D_T : MvPolynomial (Fin n) F),
      S_T ⊆ S ∧ D_T ≠ 0 ∧ D_T ∣ T ∧ D_T ∣ pderiv j T ∧
      (∀ Q ∈ S_T, ∃ P : MvPolynomial (Fin n) F, Prime P ∧ P ∣ T ∧ Associated P Q) ∧
      (∀ P : MvPolynomial (Fin n) F, Prime P → P ∣ D_T → P ∣ T) ∧
      T.totalDegree ≤ D_T.totalDegree + ∑ Q ∈ S_T, Q.totalDegree := by
  classical
  induction hT_deg : T.totalDegree using Nat.strongRecOn generalizing T with
  | ind deg ih =>
    by_cases hunit : IsUnit T
    · refine ⟨∅, 1, Finset.empty_subset S, one_ne_zero, one_dvd T, one_dvd _,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ hP h1 => False.elim (hP.not_isUnit (isUnit_of_dvd_one h1)), ?_⟩
      rw [← hT_deg, (isUnit_iff_totalDegree_eq_zero_of_ne_zero hT_ne).mp hunit, totalDegree_one,
        Finset.sum_empty]
      omega
    · obtain ⟨f_ms, hf_prime, h_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors T hT_ne
      have hf_nonempty : f_ms ≠ 0 := fun hf0 =>
        hunit (h_assoc.isUnit_iff.mp (by rw [hf0, Multiset.prod_zero]; exact isUnit_one))
      obtain ⟨P, hP_mem⟩ := Multiset.exists_mem_of_ne_zero hf_nonempty
      have hP_prime : Prime P := hf_prime P hP_mem
      have hP_ne : P ≠ 0 := hP_prime.ne_zero
      have hP_dvd_T : P ∣ T := (Multiset.dvd_prod hP_mem).trans h_assoc.dvd
      have hP_deg_pos : 1 ≤ P.totalDegree := Nat.pos_of_ne_zero fun hd0 =>
        hP_prime.not_isUnit ((isUnit_iff_totalDegree_eq_zero_of_ne_zero hP_ne).mpr hd0)
      have hdvd_le : ∀ e, P ^ e ∣ T → e ≤ deg := by
        rintro e ⟨U, hU⟩
        have hU_ne : U ≠ 0 := fun hz => hT_ne (by rw [hU, hz, mul_zero])
        have hd := totalDegree_mul_of_isDomain (pow_ne_zero e hP_ne) hU_ne
        rw [← hU, hT_deg, totalDegree_pow_of_noZeroDivisors] at hd
        nlinarith
      let e := Nat.findGreatest (fun e => P ^ e ∣ T) deg
      have he_ge1 : 1 ≤ e :=
        Nat.le_findGreatest (P := fun e => P ^ e ∣ T) (hdvd_le 1 (by simpa using hP_dvd_T))
          (by simpa using hP_dvd_T)
      have hPe_dvd : P ^ e ∣ T :=
        Nat.findGreatest_spec (P := fun e => P ^ e ∣ T) (m := 1)
          (hdvd_le 1 (by simpa using hP_dvd_T)) (by simpa using hP_dvd_T)
      obtain ⟨k, he_succ⟩ : ∃ k : ℕ, e = k + 1 := ⟨e - 1, by omega⟩
      obtain ⟨T', hT_eq⟩ := hPe_dvd
      have hT'_ne : T' ≠ 0 := fun hz => hT_ne (by rw [hT_eq, hz, mul_zero])
      have hP_not_dvd_T' : ¬ (P ∣ T') := by
        rintro ⟨U, hU⟩
        have hPe1 : P ^ (e + 1) ∣ T := ⟨U, by rw [hT_eq, hU, pow_succ, mul_assoc]⟩
        have hle := Nat.le_findGreatest (P := fun e => P ^ e ∣ T) (hdvd_le (e + 1) hPe1) hPe1
        omega
      have hT'_deg_lt : T'.totalDegree < deg := by
        have hd := totalDegree_mul_of_isDomain (pow_ne_zero e hP_ne) hT'_ne
        rw [← hT_eq, totalDegree_pow_of_noZeroDivisors, hT_deg] at hd
        nlinarith
      obtain ⟨S', D', hS'_sub, hD'_ne, hD'_dvd, hD'_pderiv, hS'_assoc, hD'_primes, hT'_bound⟩ :=
        ih T'.totalDegree hT'_deg_lt hT'_ne
          (fun P' hP' hdvd' => hS_T P' hP' (hdvd'.trans ⟨P ^ e, by rw [hT_eq, mul_comm]⟩)) rfl
      obtain ⟨Q₀, hQ₀_S, hPQ₀⟩ := hS_T P hP_prime hP_dvd_T
      have hQ₀_notMem : Q₀ ∉ S' := fun hmem => by
        obtain ⟨P', _, hP'_T', hP'Q₀⟩ := hS'_assoc Q₀ hmem
        exact hP_not_dvd_T' ((hPQ₀.trans hP'Q₀.symm).dvd.trans hP'_T')
      have hcop_Pk_D' : IsRelPrime (P ^ k) D' := by
        rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (pow_ne_zero k hP_ne)]
        intro q hq_Pk hq_D' hq_prime
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hq_prime.not_isUnit (isUnit_of_dvd_one (by simpa using hq_Pk))
        · exact hP_not_dvd_T'
            ((hq_prime.associated_of_dvd hP_prime (hq_prime.dvd_of_dvd_pow hq_Pk)).symm.dvd.trans
              (hD'_primes q hq_prime hq_D'))
      let D_T := P ^ k * D'
      have hDT_dvd_T : D_T ∣ T := by
        obtain ⟨cT, hcT⟩ := hD'_dvd
        exact ⟨P * cT, by rw [hT_eq, he_succ, pow_succ, hcT]; ring⟩
      have hDT_dvd_pderiv : D_T ∣ pderiv j T := by
        refine hcop_Pk_D'.mul_dvd ?_ ?_
        · rw [hT_eq, he_succ, pderiv_mul]
          refine dvd_add ((pow_dvd_pderiv_pow_succ j P k).trans (dvd_mul_right _ T')) ?_
          rw [pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_right (P ^ k) P) (pderiv j T')
        · rw [hT_eq, pderiv_mul]
          exact dvd_add (dvd_mul_of_dvd_right hD'_dvd _) (dvd_mul_of_dvd_right hD'_pderiv _)
      refine ⟨insert Q₀ S', D_T, Finset.insert_subset_iff.mpr ⟨hQ₀_S, hS'_sub⟩,
        mul_ne_zero (pow_ne_zero k hP_ne) hD'_ne, hDT_dvd_T, hDT_dvd_pderiv,
        fun Q hQ_mem => (Finset.mem_insert.mp hQ_mem).elim
          (fun h => h ▸ ⟨P, hP_prime, hP_dvd_T, hPQ₀⟩)
          (fun h => by
            obtain ⟨P', hP'_p, hP'_T', hP'Q⟩ := hS'_assoc Q h
            exact ⟨P', hP'_p, hP'_T'.trans ⟨P ^ e, by rw [hT_eq, mul_comm]⟩, hP'Q⟩),
        fun q hq_prime hq_DT => (hq_prime.dvd_or_dvd hq_DT).elim
          (fun hq_Pk => by
            rcases eq_or_ne k 0 with rfl | _
            · exact False.elim (hq_prime.not_isUnit (isUnit_of_dvd_one (by simpa using hq_Pk)))
            · exact (hq_prime.dvd_of_dvd_pow hq_Pk).trans hP_dvd_T)
          (fun hq_D' => (hD'_primes q hq_prime hq_D').trans ⟨P ^ e, by rw [hT_eq, mul_comm]⟩), ?_⟩
      rw [← hT_deg, Finset.sum_insert hQ₀_notMem, ← totalDegree_eq_of_associated hPQ₀,
        totalDegree_mul_of_isDomain (pow_ne_zero k hP_ne) hD'_ne, totalDegree_pow_of_noZeroDivisors,
        hT_eq, he_succ, totalDegree_mul_of_isDomain (pow_ne_zero (k + 1) hP_ne) hT'_ne,
        totalDegree_pow_of_noZeroDivisors]
      linarith

/-- Symmetric single-branch helper for Mason–Stothers: bounds `C_poly.totalDegree + 1` whenever
`A + B + C_poly = 0`, `IsRelPrime A B`, `0 < A.totalDegree`, and `p = 0 ∨ A.totalDegree < p`. -/
private theorem deg_add_one_le_sum_of_first_pos
    {F : Type*} [Field F] (p : ℕ) [CharP F p] {n : ℕ}
    {A B C_poly : MvPolynomial (Fin n) F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C_poly ≠ 0)
    (hsum : A + B + C_poly = 0) (hcAB : IsRelPrime A B)
    (hA_pos : 0 < A.totalDegree) (hpA : p = 0 ∨ A.totalDegree < p)
    {S : Finset (MvPolynomial (Fin n) F)}
    (hSA : ∀ P, Prime P → P ∣ A → ∃ Q ∈ S, Associated P Q)
    (hSB : ∀ P, Prime P → P ∣ B → ∃ Q ∈ S, Associated P Q)
    (hSC : ∀ P, Prime P → P ∣ C_poly → ∃ Q ∈ S, Associated P Q) :
    C_poly.totalDegree + 1 ≤ ∑ Q ∈ S, Q.totalDegree := by
  classical
  have hcAC : IsRelPrime A C_poly := isRelPrime_of_add_add_eq_zero hsum hcAB
  have hcBC : IsRelPrime B C_poly :=
    isRelPrime_of_add_add_eq_zero (by rwa [add_comm B A]) hcAB.symm
  obtain ⟨j, hj_ne⟩ : ∃ j : Fin n, pderiv j A ≠ 0 := by
    obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hA)
      (fun d : Fin n →₀ ℕ => d.sum fun _ e => e)
    have hd_ne : d ≠ 0 := fun h0 => by
      have : A.totalDegree = 0 := by
        change A.support.sup (fun s : Fin n →₀ ℕ => s.sum fun _ e => e) = 0
        rw [hdeq, h0, Finsupp.sum_zero_index]
      omega
    obtain ⟨j, hj_supp⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
    have hj_pos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_supp)
    have hdj_le : d j ≤ A.totalDegree :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_supp).trans (le_totalDegree hd)
    have hcast_ne : ((d j : ℕ) : F) ≠ 0 := by
      rcases hpA with rfl | hlt_p
      · have : CharZero F := CharP.charP_to_charZero F
        exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hj_pos)
      · rw [Ne, CharP.cast_eq_zero_iff F p]
        exact fun hdvd => absurd (Nat.le_of_dvd hj_pos hdvd) (by omega)
    exact ⟨j, pderiv_ne_zero_of_coeff_ne_zero (mem_support_iff.mp hd) hcast_ne⟩
  let W := A * pderiv j B - B * pderiv j A
  have hW_ne : W ≠ 0 := fun hW0 => by
    obtain ⟨q, hq⟩ := hcAB.dvd_of_dvd_mul_left ⟨pderiv j B, (sub_eq_zero.mp hW0).symm⟩
    have hq_ne : q ≠ 0 := fun hz => hj_ne (by rw [hq, hz, mul_zero])
    have hd_eq := totalDegree_mul_of_isDomain hA hq_ne
    rw [← hq] at hd_eq
    have hlt := totalDegree_pderiv_lt hj_ne
    omega
  have hW_deg : W.totalDegree + 1 ≤ A.totalDegree + B.totalDegree := by
    have h1 : (A * pderiv j B).totalDegree + 1 ≤ A.totalDegree + B.totalDegree := by
      by_cases h0 : pderiv j B = 0
      · simp only [h0, mul_zero, totalDegree_zero]
        omega
      · rw [totalDegree_mul_of_isDomain hA h0]
        have := totalDegree_pderiv_lt h0
        omega
    have h2 : (B * pderiv j A).totalDegree + 1 ≤ A.totalDegree + B.totalDegree := by
      rw [totalDegree_mul_of_isDomain hB hj_ne]
      have := totalDegree_pderiv_lt hj_ne
      omega
    have hsub : W.totalDegree ≤ max (A * pderiv j B).totalDegree (B * pderiv j A).totalDegree :=
      totalDegree_sub _ _
    omega
  obtain ⟨SA, DA, hSA_sub, hDA_ne, hDA_dvd, hDA_p, hSA_pr, hDA_pr, hA_bd⟩ :=
    exists_radical_quotient_dvd_pderiv j hA hSA
  obtain ⟨SB, DB, hSB_sub, hDB_ne, hDB_dvd, hDB_p, hSB_pr, hDB_pr, hB_bd⟩ :=
    exists_radical_quotient_dvd_pderiv j hB hSB
  obtain ⟨SC, DC, hSC_sub, hDC_ne, hDC_dvd, hDC_p, hSC_pr, hDC_pr, hC_bd⟩ :=
    exists_radical_quotient_dvd_pderiv j hC hSC
  have hdisj_set : ∀ {S₁ S₂ : Finset (MvPolynomial (Fin n) F)} {X₁ X₂ : MvPolynomial (Fin n) F},
      IsRelPrime X₁ X₂ →
      (∀ Q ∈ S₁, ∃ P, Prime P ∧ P ∣ X₁ ∧ Associated P Q) →
      (∀ Q ∈ S₂, ∃ P, Prime P ∧ P ∣ X₂ ∧ Associated P Q) →
      Disjoint S₁ S₂ := fun hcop h1 h2 => Finset.disjoint_left.mpr fun Q hQ1 hQ2 => by
    obtain ⟨P₁, hP₁_p, hP₁_X₁, hP₁_Q⟩ := h1 Q hQ1
    obtain ⟨P₂, _, hP₂_X₂, hP₂_Q⟩ := h2 Q hQ2
    exact hP₁_p.not_isUnit (hcop hP₁_X₁ ((hP₁_Q.trans hP₂_Q.symm).dvd.trans hP₂_X₂))
  have hsum_S : (∑ Q ∈ SA, Q.totalDegree) + (∑ Q ∈ SB, Q.totalDegree) +
      (∑ Q ∈ SC, Q.totalDegree) ≤ ∑ Q ∈ S, Q.totalDegree := by
    rw [← Finset.sum_union (hdisj_set hcAB hSA_pr hSB_pr),
      ← Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨hdisj_set hcAC hSA_pr hSC_pr, hdisj_set hcBC hSB_pr hSC_pr⟩)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.union_subset hSA_sub hSB_sub) hSC_sub) fun _ _ _ => Nat.zero_le _
  have hcop_D : ∀ {D₁ D₂ X₁ X₂ : MvPolynomial (Fin n) F},
      D₁ ≠ 0 → IsRelPrime X₁ X₂ →
      (∀ P, Prime P → P ∣ D₁ → P ∣ X₁) → (∀ P, Prime P → P ∣ D₂ → P ∣ X₂) →
      IsRelPrime D₁ D₂ := fun hD₁_ne hcop hp1 hp2 =>
    (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hD₁_ne).mpr fun q hq1 hq2 hq_p =>
      hq_p.not_isUnit (hcop (hp1 q hq_p hq1) (hp2 q hq_p hq2))
  have hDA_W : DA ∣ W := dvd_sub (dvd_mul_of_dvd_left hDA_dvd _) (dvd_mul_of_dvd_right hDA_p _)
  have hDB_W : DB ∣ W := dvd_sub (dvd_mul_of_dvd_right hDB_p _) (dvd_mul_of_dvd_left hDB_dvd _)
  have hDC_W : DC ∣ W := by
    have hW_C : W = C_poly * pderiv j A - A * pderiv j C_poly := by
      dsimp only [W]
      rw [show B = -(A + C_poly) by linear_combination hsum, map_neg, map_add]
      ring
    rw [hW_C]
    exact dvd_sub (dvd_mul_of_dvd_left hDC_dvd _) (dvd_mul_of_dvd_right hDC_p _)
  obtain ⟨U_w, hUw⟩ :=
    ((hcop_D hDA_ne hcAC hDA_pr hDC_pr).mul_left (hcop_D hDB_ne hcBC hDB_pr hDC_pr)).mul_dvd
      ((hcop_D hDA_ne hcAB hDA_pr hDB_pr).mul_dvd hDA_W hDB_W) hDC_W
  have hUw_ne : U_w ≠ 0 := fun hz => hW_ne (by rw [hUw, hz, mul_zero])
  have hD_deg_le_W : DA.totalDegree + DB.totalDegree + DC.totalDegree ≤ W.totalDegree := by
    have h1 := totalDegree_mul_of_isDomain (mul_ne_zero hDA_ne hDB_ne) hDC_ne
    have h2 := totalDegree_mul_of_isDomain hDA_ne hDB_ne
    have h3 := totalDegree_mul_of_isDomain (mul_ne_zero (mul_ne_zero hDA_ne hDB_ne) hDC_ne) hUw_ne
    rw [← hUw] at h3
    omega
  omega

/-- **Multivariate Mason–Stothers radical-degree bound:** over any field `F` of characteristic `p`
with `p = 0` or `max deg(T_i) < p`, if `T₁, T₂, T₃` are nonzero, `T₁ + T₂ + T₃ = 0`,
`IsRelPrime T₁ T₂`, and at least one `T_i` has positive total degree, then any finite set `S`
containing an associate of every prime factor of `T₁ * T₂ * T₃` satisfies
`max deg(T_i) + 1 ≤ ∑_{Q ∈ S} deg(Q)`. -/
theorem max_totalDegree_lt_sum_prime_totalDegree_of_three_term
    {F : Type*} [Field F] (p : ℕ) [CharP F p] {n : ℕ}
    {T₁ T₂ T₃ : MvPolynomial (Fin n) F} (h₁ : T₁ ≠ 0) (h₂ : T₂ ≠ 0) (h₃ : T₃ ≠ 0)
    (hsum : T₁ + T₂ + T₃ = 0) (hc₁₂ : IsRelPrime T₁ T₂)
    (hpos : 0 < max T₁.totalDegree (max T₂.totalDegree T₃.totalDegree))
    (hp : p = 0 ∨ max T₁.totalDegree (max T₂.totalDegree T₃.totalDegree) < p)
    {S : Finset (MvPolynomial (Fin n) F)}
    (hS : ∀ P : MvPolynomial (Fin n) F, Prime P → P ∣ T₁ * T₂ * T₃ → ∃ Q ∈ S, Associated P Q) :
    max T₁.totalDegree (max T₂.totalDegree T₃.totalDegree) + 1 ≤ ∑ Q ∈ S, Q.totalDegree := by
  have hc₁₃ : IsRelPrime T₁ T₃ := isRelPrime_of_add_add_eq_zero hsum hc₁₂
  have hc₂₃ : IsRelPrime T₂ T₃ :=
    isRelPrime_of_add_add_eq_zero (by rwa [add_comm T₂ T₁]) hc₁₂.symm
  have hS₁ : ∀ P, Prime P → P ∣ T₁ → ∃ Q ∈ S, Associated P Q := fun P hP hd =>
    hS P hP (hd.trans ⟨T₂ * T₃, by ring⟩)
  have hS₂ : ∀ P, Prime P → P ∣ T₂ → ∃ Q ∈ S, Associated P Q := fun P hP hd =>
    hS P hP (hd.trans ⟨T₁ * T₃, by ring⟩)
  have hS₃ : ∀ P, Prime P → P ∣ T₃ → ∃ Q ∈ S, Associated P Q := fun P hP hd =>
    hS P hP (hd.trans ⟨T₁ * T₂, by ring⟩)
  -- Symmetric wrapper handling either `0 < A.totalDegree` or `0 < B.totalDegree`.
  have hsymm : ∀ {A B C_poly : MvPolynomial (Fin n) F},
      A ≠ 0 → B ≠ 0 → C_poly ≠ 0 → A + B + C_poly = 0 → IsRelPrime A B →
      0 < max A.totalDegree (max B.totalDegree C_poly.totalDegree) →
      (p = 0 ∨ A.totalDegree < p) → (p = 0 ∨ B.totalDegree < p) →
      (∀ P, Prime P → P ∣ A → ∃ Q ∈ S, Associated P Q) →
      (∀ P, Prime P → P ∣ B → ∃ Q ∈ S, Associated P Q) →
      (∀ P, Prime P → P ∣ C_poly → ∃ Q ∈ S, Associated P Q) →
      C_poly.totalDegree + 1 ≤ ∑ Q ∈ S, Q.totalDegree := by
    intro A B C_poly hA hB hC hABC hcAB hmax_pos hpA hpB hsA hsB hsC
    have hAB_pos : 0 < A.totalDegree ∨ 0 < B.totalDegree := by
      by_contra hboth0
      push Not at hboth0
      have hA0 : A.totalDegree = 0 := Nat.eq_zero_of_le_zero hboth0.1
      have hB0 : B.totalDegree = 0 := Nat.eq_zero_of_le_zero hboth0.2
      have hC_eq : C_poly = -(A + B) := by linear_combination hABC
      have hC0 : C_poly.totalDegree ≤ 0 := by total_degree [hC_eq]
      have : max A.totalDegree (max B.totalDegree C_poly.totalDegree) ≤ 0 :=
        max_le (by omega) (max_le (by omega) hC0)
      omega
    rcases hAB_pos with hAp | hBp
    · exact deg_add_one_le_sum_of_first_pos p hA hB hC hABC hcAB hAp hpA hsA hsB hsC
    · exact deg_add_one_le_sum_of_first_pos p hB hA hC (by linear_combination hABC) hcAB.symm
        hBp hpB hsB hsA hsC
  have hp₁ : p = 0 ∨ T₁.totalDegree < p := hp.imp_right fun h => (le_max_left ..).trans_lt h
  have hp₂ : p = 0 ∨ T₂.totalDegree < p :=
    hp.imp_right fun h => ((le_max_left ..).trans (le_max_right ..)).trans_lt h
  have hp₃ : p = 0 ∨ T₃.totalDegree < p :=
    hp.imp_right fun h => ((le_max_right ..).trans (le_max_right ..)).trans_lt h
  have hmax₂₃₁ : 0 < max T₂.totalDegree (max T₃.totalDegree T₁.totalDegree) := by omega
  have hmax₃₁₂ : 0 < max T₃.totalDegree (max T₁.totalDegree T₂.totalDegree) := by omega
  have hle₃ := hsymm h₁ h₂ h₃ hsum hc₁₂ hpos hp₁ hp₂ hS₁ hS₂ hS₃
  have hle₁ := hsymm h₂ h₃ h₁ (by linear_combination hsum) hc₂₃ hmax₂₃₁ hp₂ hp₃ hS₂ hS₃ hS₁
  have hle₂ := hsymm h₃ h₁ h₂ (by linear_combination hsum) hc₁₃.symm hmax₃₁₂ hp₃ hp₁ hS₃ hS₁ hS₂
  omega

end MasonStothers

end Cslib.ForMathlib.MvPolynomial
end
