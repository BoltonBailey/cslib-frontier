/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.CNF.XorCNF
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.MultilinearRestriction
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-variable affine Positivstellensatz size–degree tradeoff and exponential size lower bounds

This module proves a primal, Hahn–Banach-free size–degree tradeoff for Positivstellensatz
refutations of affine inequalities over single `0/1` variables, after
[Atserias and Hakoniemi, Theorem 1 (p. 24:6) and Corollary 2 (p. 24:7)][AtseriasHakoniemi2019],
over **every** strictly ordered field `R` (including `ℚ` and `ℝ`), and derives unconditional
`2 ^ Ω(n)` single-variable SoS/Psatz monomial-size lower bounds on sparse `3-XOR` `3-CNFs` and
expander Tseitin CNFs (after [Atserias and Hakoniemi, Corollaries 11 & 14,
pp. 24:12–24:13][AtseriasHakoniemi2019]).

## Scope relative to Atserias–Hakoniemi (CCC 2019)

Three material scope differences separate the formalized tradeoff from the full statement of
[Atserias and Hakoniemi, Theorem 1 (p. 24:6) and Corollaries 2, 11, 14][AtseriasHakoniemi2019]:

1. **Single `0/1` variables rather than twin variables:** Atserias–Hakoniemi use twin variables
   `{xᵢ, x̄ᵢ}` modulo `{xᵢ² - xᵢ, x̄ᵢ² - x̄ᵢ, xᵢ + x̄ᵢ - 1}` (needed in §2.4 so SoS monomial size
   simulates Resolution). Here refutations use single `0/1` variables `V` (`X v ^ 2 - X v` and
   `boxIneqs V R`), making the monomial-size lower bounds strictly weaker than twin-variable bounds
   (a twin monomial `∏_{i ∈ S} x̄ᵢ` expands to `2 ^ |S|` single-variable monomials).
2. **Affine inequalities only, no non-Boolean equations:** Theorem 1 handles arbitrary degree-`k`
   polynomial inequalities and equations; `exists_refutableInDegree_le_of_refutableInMonomialSize`
   requires `∀ f ∈ I₀, f.totalDegree ≤ 1` and allows only `booleanAxioms V R` as equations.
3. **Output does not preserve factor-product degree bound:** Theorem 1 maps a product-width-`w`
   Positivstellensatz refutation to a product-width-`w` refutation (keeping `w = 1` SoS inside
   SoS); `exists_refutableInDegree_le_of_refutableInMonomialSize` outputs an unrestricted-width
   `SOS.Psatz.RefutableInDegree`, so `exp_le_of_refutableInMonomialSize` requires a degree lower
   bound against all `Psatz` refutations.

## Proof outline

1. **Multilinear reduction (`SumOfSquares.MultilinearRestriction`):** any polynomial supported on
   an active variable set `S` whose multilinear normal form `mlPoly` vanishes lies in
   `eqIdeal (boolAxiomsOn S R) p.totalDegree ⊆ SOS.Psatz.cone`. Thus, once every squared polynomial
   has multilinear degree at most `b`, multilinearizing all bases yields a refutation of degree at
   most `2 b + k`.
2. **Box order-unit cone absorption:** by `exists_nonneg_const_sub_mem_cone_of_box` from
   `SumOfSquares.Positivstellensatz`, any polynomial `P` of degree at most `d` supported on `S`
   satisfies `C M - P ∈ SOS.Psatz.cone (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) d` for some
   `M ≥ 0`; multiplying by `1 - X v` via `mul_mem_cone_of_mem_I` absorbs `(1 - X v) * P` within
   degree `d + 1`.
3. **Asymmetric `(d, d + 2) ↦ d + 2` degree lifting:** multiplying a degree-`d` refutation at
   `X v = 0` by `(1 - X v)²` derives `-(1 - X v)` in `SOS.Psatz.cone` of degree `d + 2`, while
   lifting a degree-`(d + 2)` refutation at `X v = 1` incurs zero degree increase by absorbing the
   `(1 - X v) * P` remainder (`deg P ≤ d + 1`) via step 2.
4. **Greedy hit-tree induction (`wideMonoms_hitTree_induction`):** double-counting wide multilinear
   monomials (`degree > b`) selects a variable `v ∈ S` killed in at least a `b / N` fraction under
   `X v = 0` (cost `+2` degree) while `X v = 1` preserves the count over `N - 1` variables (cost
   `+0` degree).

Composing with Schoenebeck's linear `0/1` `SOS.Psatz` degree lower bound on 3-uniform
boundary-expander `3-XOR` formulas (`SumOfSquares.ThreeXORSeparation`) yields
`exists_threeXOR_psatz_exp_size_and_pc_separation`, and composing with the `0/1` `SOS.Psatz`
Tseitin degree lower bound (`SOS.Psatz.minBalancedCut_le_of_tseitinFormula` in
`SumOfSquares.Tseitin`) yields `Tseitin.exp_edgeExpansion_le_of_psatz_refutableInMonomialSize` and
`CNF.exists_forall_psatz_refutableInMonomialSize_exp_le`. Because the explicit exponents carry
large constant denominators (`n / 2 ^ 102` for `3-XOR` and `n / (1920 * 10 ^ 14)` for Tseitin),
these bounds exceed `2` once `n ≥ 2 ^ 102 * ln 2` and `n ≥ 1920 * 10 ^ 14 * ln 2`, respectively.

## Main definitions

* `Cslib.Logic.PL.SOS.Psatz.Refutation.monomialSize`: total monomial count across the equation
  multipliers and squared polynomials of a Positivstellensatz refutation.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInMonomialSize`: existence of a Positivstellensatz refutation
  with factor-product degree `∑ f ∈ t.factors, f.totalDegree ≤ k` and bounded monomial size.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.exists_refutableInDegree_le_of_refutableInMonomialSize`,
  `Cslib.Logic.PL.SOS.Psatz.exp_le_of_refutableInMonomialSize`: single-variable affine
  Positivstellensatz size–degree tradeoff over every strictly ordered field (after
  [Atserias and Hakoniemi, Theorem 1 (p. 24:6) & Corollary 2 (p. 24:7)][AtseriasHakoniemi2019]).
* `Cslib.Logic.PL.SOS.Psatz.exists_cnf_refutableInDegree_le_of_refutableInMonomialSize`,
  `Cslib.Logic.PL.SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize`: CNF specialization.
* `Cslib.Logic.PL.exists_threeXOR_psatz_exp_size_and_pc_separation`: unconditional `2 ^ Ω(n)`
  single-variable SoS/Psatz monomial-size lower bound on sparse `3-CNFs` vs `O(n)`
  `NS(char = 2)` and `O(n²)` `PC(char = 2)` size (after [Atserias and Hakoniemi, Corollary 11,
  p. 24:12][AtseriasHakoniemi2019]; [Schoenebeck][Schoenebeck2008]).
* `Cslib.Logic.PL.Tseitin.exp_edgeExpansion_le_of_psatz_refutableInMonomialSize`,
  `Cslib.Logic.PL.CNF.exists_forall_psatz_refutableInMonomialSize_exp_le`: unconditional
  `2 ^ Ω(n)` single-variable `0/1` SoS/Psatz monomial-size lower bounds on expander Tseitin
  CNFs (after [Atserias and Hakoniemi, Corollary 14, p. 24:13][AtseriasHakoniemi2019];
  [Grigoriev][Grigoriev2001]).

## References

* [A. Atserias, T. Hakoniemi, *Size-Degree Trade-Offs for Sums-of-Squares and Positivstellensatz
  Proofs*, CCC 2019, LIPIcs vol. 137, pp. 24:1–24:20][AtseriasHakoniemi2019]
* [G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*, FOCS 2008]
  [Schoenebeck2008]
* [D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*][Grigoriev2001]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL

universe u

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

namespace SOS.Psatz

/-! ### 1. Monomial size definitions -/

section SizeDefs

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- The **total monomial size** of a Positivstellensatz refutation: the sum of the numbers of
nonzero monomials across all equation multipliers `p.1` in `r.eqTerms` and all squared polynomials
`t.base` in `r.summands`. -/
@[expose] noncomputable def Refutation.monomialSize {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (r : Refutation I E d) : ℕ :=
  (r.eqTerms.map fun p => p.1.support.card).sum +
    (r.summands.map fun t => t.base.support.card).sum

/-- The constraints `(I, E)` have a **Positivstellensatz refutation of factor-product degree at
most `k` and monomial size at most `s`**: a `Psatz.Refutation I E d` (of arbitrary degree `d`)
whose summands each satisfy `∑ f ∈ t.factors, f.totalDegree ≤ k` (agreeing with a `k`-factor bound
`#t.factors ≤ k` when every inequality has degree `1`) and whose equation multipliers and squared
polynomials have total monomial size at most `s`. Taking `k = 1` on `cnfIneqs φ` recovers standard
single-variable `0/1` Sum-of-Squares refutations `∑ hᵢ gᵢ + ∑ cⱼ sⱼ² fⱼ + ∑ c'ₗ tₗ² = -1`. -/
@[expose] def RefutableInMonomialSize (I E : Set (MvPolynomial σ R)) (k s : ℕ) : Prop :=
  ∃ d, ∃ r : Refutation I E d,
    (∀ t ∈ r.summands, ∑ f ∈ t.factors, f.totalDegree ≤ k) ∧ r.monomialSize ≤ s

/-- Every Positivstellensatz refutation over a nontrivial ring has monomial size at least `1`,
since vanishing equation multipliers and squared bases would give `0 = -1`. -/
theorem Refutation.one_le_monomialSize [Nontrivial R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (r : Refutation I E d) : 1 ≤ r.monomialSize := by
  by_contra h0
  have hsz : r.monomialSize = 0 := by omega
  rw [Refutation.monomialSize, Nat.add_eq_zero_iff] at hsz
  obtain ⟨heq0, hsum0⟩ := hsz
  have h1 : (r.eqTerms.map fun p => p.1 * p.2).sum = 0 :=
    List.sum_eq_zero <| List.forall_mem_map.2 fun p hp => by
      have hp0 := List.sum_eq_zero_iff.mp heq0 _ (List.mem_map_of_mem hp)
      rw [support_eq_empty.mp (Finset.card_eq_zero.mp hp0), zero_mul]
  have h2 : (r.summands.map Summand.toPoly).sum = 0 :=
    List.sum_eq_zero <| List.forall_mem_map.2 fun t ht => by
      have ht0 := List.sum_eq_zero_iff.mp hsum0 _ (List.mem_map_of_mem ht)
      simp [Summand.toPoly_def, support_eq_empty.mp (Finset.card_eq_zero.mp ht0)]
  have h := r.eq
  simp [h1, h2] at h

theorem RefutableInMonomialSize.mono {I I' E E' : Set (MvPolynomial σ R)} {k k' s s' : ℕ}
    (h : RefutableInMonomialSize I E k s) (hI : I ⊆ I') (hE : E ⊆ E') (hk : k ≤ k') (hs : s ≤ s') :
    RefutableInMonomialSize I' E' k' s' := by
  obtain ⟨d, r, hrk, hrs⟩ := h
  refine ⟨d, { r with
    eqTerm_mem := fun p hp => hE (r.eqTerm_mem p hp)
    factors_subset := fun t ht => (r.factors_subset t ht).trans hI },
    fun t ht => (hrk t ht).trans hk, hrs.trans hs⟩

example :
    RefutableInMonomialSize (∅ : Set (MvPolynomial (Fin 1) ℤ)) {1} 0 1 ∧
      ¬ RefutableInMonomialSize (∅ : Set (MvPolynomial (Fin 1) ℤ)) {1} 0 0 :=
  ⟨⟨0, ⟨[(-1, 1)], [], by simp, by simp, by simp, by simp, by simp, by simp⟩, by simp, by
      simp [Refutation.monomialSize]⟩,
    fun ⟨_, r, _, hrs⟩ => absurd (r.one_le_monomialSize.trans hrs) (by omega)⟩

end SizeDefs

/-! ### 2. Box cone absorption and asymmetric `(d, d + 2) ↦ d + 2` degree lifting -/

section PrimalLiftField

variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma cone_mul_one_sub_X
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {d : ℕ}
    {P : MvPolynomial V R} (hPS : P.vars ⊆ S) (hPdeg : P.totalDegree ≤ d) :
    ∃ M : R, 0 ≤ M ∧
      C M * (1 - X v) - (1 - X v) * P ∈
        cone (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (d + 1) := by
  obtain ⟨M, hM, hcone⟩ := exists_nonneg_const_sub_mem_cone_of_box
    (I := I₀ ∪ boxIneqsOn S R) (E := boolAxiomsOn S R) (p := P) fun m hm u hu =>
      have huS : u ∈ S := hPS ((support_subset_vars_of_mem_support hm) hu)
      ⟨Or.inr ⟨u, huS, Or.inl rfl⟩, Or.inr ⟨u, huS, Or.inr rfl⟩⟩
  refine ⟨M, hM, ?_⟩
  rw [show C M * (1 - X v) - (1 - X v) * P = (1 - X v) * (C M - P) by ring]
  exact cone_mono le_rfl le_rfl (by have := totalDegree_one_sub_X_le (R := R) v; omega)
    (mul_mem_cone_of_mem_I (Or.inr ⟨v, hv, Or.inr rfl⟩) hcone)

private lemma filter_nonconst_summands
    {I E : Set (MvPolynomial V R)} {d : ℕ} (r : Refutation I E d)
    (hnonneg : ∀ f ∈ I, f.totalDegree = 0 → 0 ≤ f.coeff 0) :
    ∃ sums' : List (Summand V R),
      (sums'.map Summand.toPoly).sum = (r.summands.map Summand.toPoly).sum ∧
      (∀ t ∈ sums', ↑t.factors ⊆ I ∧ 0 ≤ t.weight ∧ t.degree ≤ d ∧
        ∀ f ∈ t.factors, 1 ≤ f.totalDegree) := by
  classical
  let clean (t : Summand V R) : Summand V R :=
    ⟨t.factors.filter fun f => f.totalDegree ≠ 0,
      t.weight * ∏ f ∈ t.factors.filter fun f => f.totalDegree = 0, f.coeff 0, t.base⟩
  refine ⟨r.summands.map clean, ?_, ?_⟩
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, clean, Summand.toPoly_def, map_mul]
    have hsplit : ∏ f ∈ t.factors, f =
        C (∏ f ∈ t.factors.filter fun f => f.totalDegree = 0, f.coeff 0) *
          ∏ f ∈ t.factors.filter fun f => f.totalDegree ≠ 0, f := by
      rw [← Finset.prod_filter_mul_prod_filter_not t.factors (fun f => f.totalDegree = 0), map_prod]
      congr 1
      exact Finset.prod_congr rfl fun f hf =>
        totalDegree_eq_zero_iff_eq_C.mp (Finset.mem_filter.mp hf).2
    rw [hsplit]; ring
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    refine ⟨(Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans (r.factors_subset t ht),
      mul_nonneg (r.weight_nonneg t ht) (Finset.prod_nonneg fun f hf =>
        hnonneg f (r.factors_subset t ht (Finset.mem_filter.mp hf).1) (Finset.mem_filter.mp hf).2),
      by
        have hdeg := r.degree_le t ht
        simp only [clean, Summand.degree_def] at hdeg ⊢
        exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _).trans
          hdeg,
      fun f hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp hf).2⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma exists_restricted_lift [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} {γ : Bool}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S) :
    ∃ liftF : MvPolynomial V R → MvPolynomial V R,
      ∀ g ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R,
        liftF g ∈ I₀ ∪ boxIneqsOn S R ∧ (liftF g).totalDegree ≤ 1 ∧ (liftF g).vars ⊆ S ∧
          restrictPoly v γ (liftF g) = g := by
  classical
  have hpre : ∀ g ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R,
      ∃ f ∈ I₀ ∪ boxIneqsOn S R, f.totalDegree ≤ 1 ∧ f.vars ⊆ S ∧ restrictPoly v γ f = g := by
    rintro g (⟨f, hfI₀, rfl⟩ | ⟨u, hu, rfl | rfl⟩)
    · exact ⟨f, Or.inl hfI₀, (hI₀ f hfI₀).1, (hI₀ f hfI₀).2, rfl⟩
    · exact ⟨X u, Or.inr ⟨u, Finset.mem_of_mem_erase hu, Or.inl rfl⟩, totalDegree_X_le u,
        vars_subset_of_mem_boxIneqsOn ⟨u, Finset.mem_of_mem_erase hu, Or.inl rfl⟩,
        restrictPoly_X_ne (Finset.mem_erase.1 hu).1 γ⟩
    · exact ⟨1 - X u, Or.inr ⟨u, Finset.mem_of_mem_erase hu, Or.inr rfl⟩,
        totalDegree_one_sub_X_le u,
        vars_subset_of_mem_boxIneqsOn ⟨u, Finset.mem_of_mem_erase hu, Or.inr rfl⟩,
        by rw [map_sub, map_one, restrictPoly_X_ne (Finset.mem_erase.1 hu).1 γ]⟩
  refine ⟨fun g => if hg : g ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R then
      Classical.choose (hpre g hg) else 0, fun g hg => ?_⟩
  simp only [hg, ↓reduceDIte]
  exact Classical.choose_spec (hpre g hg)

omit [IsStrictOrderedRing R] in
private lemma restrictedIneqs_const_nonneg [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} {γ : Bool}
    (hneg : ∀ f ∈ I₀, (restrictPoly v γ f).totalDegree = 0 → 0 ≤ (restrictPoly v γ f).coeff 0) :
    ∀ g ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R,
      g.totalDegree = 0 → 0 ≤ g.coeff 0 := by
  rintro g (⟨f, hfI₀, rfl⟩ | ⟨u, _, rfl | rfl⟩) hg0
  · exact hneg f hfI₀ hg0
  · exfalso; have := totalDegree_X (R := R) u; omega
  · exfalso; have := totalDegree_one_sub_X (R := R) u; omega

omit [IsStrictOrderedRing R] in
private lemma lift_factors_spec [DecidableEq V] {I : Set (MvPolynomial V R)} {S : Finset V}
    {v : V} {γ : Bool} {F : Finset (MvPolynomial V R)} {liftF : MvPolynomial V R → MvPolynomial V R}
    (hlift : ∀ g ∈ F, liftF g ∈ I ∧ (liftF g).totalDegree ≤ 1 ∧ (liftF g).vars ⊆ S ∧
      restrictPoly v γ (liftF g) = g)
    (hpos : ∀ g ∈ F, 1 ≤ g.totalDegree) :
    ((F.image liftF : Finset (MvPolynomial V R)) : Set (MvPolynomial V R)) ⊆ I ∧
    (∀ f ∈ F.image liftF, f.totalDegree ≤ 1 ∧ f.vars ⊆ S) ∧
    #(F.image liftF) = #F ∧
    #F ≤ ∑ g ∈ F, g.totalDegree ∧
    ∑ f ∈ F.image liftF, f.totalDegree ≤ ∑ g ∈ F, g.totalDegree ∧
    ∏ f ∈ F.image liftF, restrictPoly v γ f = ∏ g ∈ F, g := by
  classical
  have hinj : Set.InjOn liftF (F : Set (MvPolynomial V R)) := fun g₁ hg₁ g₂ hg₂ heq => by
    rw [← (hlift g₁ hg₁).2.2.2, ← (hlift g₂ hg₂).2.2.2, heq]
  have hT_prop : ∀ f ∈ F.image liftF, f.totalDegree ≤ 1 ∧ f.vars ⊆ S := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf; exact ⟨(hlift g hg).2.1, (hlift g hg).2.2.1⟩
  have hT_card : #(F.image liftF) = #F := Finset.card_image_of_injOn hinj
  have hsum_deg_ge : #F ≤ ∑ g ∈ F, g.totalDegree :=
    (Finset.card_eq_sum_ones F).trans_le (Finset.sum_le_sum hpos)
  refine ⟨fun f hf => by obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf; exact (hlift g hg).1,
    hT_prop, hT_card, hsum_deg_ge,
    (Finset.sum_le_sum fun f hf => (hT_prop f hf).1).trans (by simp [hT_card, hsum_deg_ge]),
    by rw [Finset.prod_image hinj]; exact Finset.prod_congr rfl fun g hg => (hlift g hg).2.2.2⟩

private lemma C_neg_inv_mul_eq_neg_one {c : R} (hc : c < 0) :
    (C (-c)⁻¹ : MvPolynomial V R) * C c = -1 := by
  have hne : -c ≠ 0 := by linarith
  rw [← map_mul, show (-c)⁻¹ * c = -((-c)⁻¹ * (-c)) by ring, inv_mul_cancel₀ hne, map_neg, map_one]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma exists_restrict_prod_diff [DecidableEq V] {S : Finset V}
    {T : Finset (MvPolynomial V R)} (hT : ∀ f ∈ T, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (v : V) (γ : Bool) :
    ∃ Q : MvPolynomial V R,
      Q.vars ⊆ S ∧ (T = ∅ → Q = 0) ∧ (T.Nonempty → Q.totalDegree + 1 ≤ #T) ∧
      (∏ f ∈ T, f) - (∏ f ∈ T, restrictPoly v γ f) = (if γ then 1 - X v else X v) * Q := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp [vars_0], fun _ => rfl, fun h => absurd h Finset.not_nonempty_empty,
      by simp⟩
  | insert f T hfT ih =>
    obtain ⟨Q', hQ'S, hQ'emp, hQ'ne, hQ'eq⟩ := ih fun g hg => hT g (Finset.mem_insert_of_mem hg)
    have hf := hT f (Finset.mem_insert_self f T)
    let c : R := if γ then -f.coeff (Finsupp.single v 1) else f.coeff (Finsupp.single v 1)
    let Q := C c * (∏ g ∈ T, g) + restrictPoly v γ f * Q'
    have hQS : Q.vars ⊆ S := (vars_add_subset _ _).trans <| Finset.union_subset
      ((vars_mul _ _).trans <| Finset.union_subset (by simp [vars_C]) <|
        (vars_prod _).trans <| Finset.biUnion_subset.2 fun g hg =>
          (hT g (Finset.mem_insert_of_mem hg)).2)
      ((vars_mul _ _).trans <| Finset.union_subset
        ((vars_restrictPoly_subset v γ f).trans ((Finset.erase_subset v _).trans hf.2)) hQ'S)
    have hQdeg : Q.totalDegree + 1 ≤ #(insert f T) := by
      have hcard : #(insert f T) = #T + 1 := Finset.card_insert_of_notMem hfT
      have hprod_deg : (∏ g ∈ T, g).totalDegree ≤ #T :=
        (totalDegree_finsetProd_le_card_mul fun g hg =>
          (hT g (Finset.mem_insert_of_mem hg)).1).trans_eq (mul_one _)
      have hd2 : (restrictPoly v γ f * Q').totalDegree ≤ #T := by
        rcases T.eq_empty_or_nonempty with rfl | hTne
        · simp [hQ'emp rfl]
        · total_degree [(totalDegree_restrictPoly_le v γ f).trans hf.1, hQ'ne hTne]
      have hQle : Q.totalDegree ≤ #T := by dsimp only [Q]; total_degree [hprod_deg, hd2]
      omega
    have hstep : f - restrictPoly v γ f = (if γ then 1 - X v else X v) * C c := by
      cases γ
      · simp only [c, Bool.false_eq_true, ↓reduceIte]; rw [affine_sub_restrict_false hf.1 v]; ring
      · simp only [c, ↓reduceIte, map_neg]; rw [affine_sub_restrict_true hf.1 v]; ring
    refine ⟨Q, hQS, fun h => absurd h (Finset.insert_nonempty f T).ne_empty, fun _ => hQdeg, ?_⟩
    rw [Finset.prod_insert hfT, Finset.prod_insert hfT]
    linear_combination (∏ g ∈ T, g) * hstep + restrictPoly v γ f * hQ'eq

private lemma cone_neg_one_sub_X_of_restrict_false
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {d : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (href : RefutableInDegree ((restrictPoly v false '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) d) :
    -(1 - X v) ∈ cone (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (d + 2) := by
  classical
  let I := I₀ ∪ boxIneqsOn S R
  let E := boolAxiomsOn S R
  by_cases hneg : ∃ f ∈ I₀, (restrictPoly v false f).totalDegree = 0 ∧
      (restrictPoly v false f).coeff 0 < 0
  · obtain ⟨f, hfI₀, hf0, hfneg⟩ := hneg
    set c₀ := (restrictPoly v false f).coeff 0
    have hsub := affine_sub_restrict_false (hI₀ f hfI₀).1 v
    rw [totalDegree_eq_zero_iff_eq_C.mp hf0] at hsub
    have ht : (-c₀)⁻¹ • ((1 - X v) * f) ∈ cone I E (d + 2) :=
      smul_mem_cone (inv_nonneg.2 (by linarith : 0 ≤ -c₀))
        (cone_mono le_rfl le_rfl (by have := totalDegree_one_sub_X_le (R := R) v; omega)
          (mul_mem_cone_of_mem_I (Or.inr ⟨v, hv, Or.inr rfl⟩)
            (mem_cone_of_mem_I (Or.inl hfI₀) (hI₀ f hfI₀).1)))
    have heq : C (f.coeff (Finsupp.single v 1) * (-c₀)⁻¹) * (X v ^ 2 - X v) ∈ cone I E (d + 2) :=
      mul_mem_cone_of_mem_E ⟨v, hv, rfl⟩ (by total_degree)
    convert add_mem_cone ht heq using 1
    rw [smul_eq_C_mul, map_mul]
    linear_combination -(C (-c₀)⁻¹ * (1 - X v)) * hsub -
      (1 - X v) * C_neg_inv_mul_eq_neg_one (V := V) hfneg
  · push Not at hneg
    obtain ⟨ref⟩ := refutableInDegree_iff.1 href
    obtain ⟨sums', hsums'_eq, hsums'_prop⟩ :=
      filter_nonconst_summands ref (restrictedIneqs_const_nonneg hneg)
    obtain ⟨liftF, hlift_spec⟩ := exists_restricted_lift (v := v) (γ := false) hI₀
    have heq_cone : (1 - X v) ^ 2 * (ref.eqTerms.map fun p => p.1 * p.2).sum ∈ cone I E (d + 2) :=
      cone_mono le_rfl le_rfl (by have := totalDegree_one_sub_X_le (R := R) v; omega) <|
        sq_mul_mem_cone (d₀ := d) <| list_sum_mem_cone <| List.forall_mem_map.2 fun p hp => by
          obtain ⟨u, hu, hpu⟩ := ref.eqTerm_mem p hp
          exact mul_mem_cone_of_mem_E ⟨u, Finset.mem_of_mem_erase hu, hpu⟩
            (ref.totalDegree_eqTerm_le p hp)
    have hsum_cone : (1 - X v) ^ 2 * (sums'.map Summand.toPoly).sum ∈ cone I E (d + 2) := by
      rw [← List.sum_map_mul_left]
      refine list_sum_mem_cone <| List.forall_mem_map.2 fun t ht => ?_
      obtain ⟨hfac, hw, hdeg, hpos⟩ := hsums'_prop t ht
      obtain ⟨hT_sub, hT_prop, hT_card, hsum_deg_ge, hT_sum_deg, hprod_eq⟩ :=
        lift_factors_spec (liftF := liftF) (fun g hg => hlift_spec g (hfac hg)) hpos
      obtain ⟨Q, -, hQemp, hQne, hQeq⟩ := exists_restrict_prod_diff hT_prop v false
      rw [ite_eq_right Bool.false_ne_true, hprod_eq] at hQeq
      have ht_new : (⟨t.factors.image liftF, t.weight, (1 - X v) * t.base⟩ : Summand V R).toPoly ∈
          cone I E (d + 2) := summand_toPoly_mem_cone hT_sub hw <| by
        simp only [Summand.degree_def] at hdeg ⊢
        have : ((1 - X v) * t.base).totalDegree ≤ t.base.totalDegree + 1 := by total_degree
        omega
      have hQ_cone : (C t.weight * t.base ^ 2 * (1 - X v) * Q) * (X v ^ 2 - X v) ∈
          cone I E (d + 2) := mul_mem_cone_of_mem_E ⟨v, hv, rfl⟩ <| by
        rcases (t.factors.image liftF).eq_empty_or_nonempty with hTemp | hTne
        · simp [hQemp hTemp]
        · total_degree [hQne hTne, hT_card, hsum_deg_ge, Summand.degree_def (t := t) ▸ hdeg]
      convert add_mem_cone ht_new hQ_cone using 1
      simp only [Summand.toPoly_def]
      linear_combination -(C t.weight * t.base ^ 2 * (1 - X v) ^ 2) * hQeq
    have hfix : (1 : MvPolynomial V R) * (X v ^ 2 - X v) ∈ cone I E (d + 2) :=
      mul_mem_cone_of_mem_E ⟨v, hv, rfl⟩ (by total_degree)
    convert add_mem_cone (add_mem_cone heq_cone hsum_cone) hfix using 1
    rw [← mul_add, hsums'_eq, ref.eq]; ring

private lemma cone_neg_one_add_mul_of_restrict_true
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {d : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (href : RefutableInDegree ((restrictPoly v true '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) (d + 2)) :
    ∃ M : R, 0 ≤ M ∧
      -1 + C M * (1 - X v) ∈ cone (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (d + 2) := by
  classical
  let I := I₀ ∪ boxIneqsOn S R
  let E := boolAxiomsOn S R
  by_cases hneg : ∃ f ∈ I₀, (restrictPoly v true f).totalDegree = 0 ∧
      (restrictPoly v true f).coeff 0 < 0
  · obtain ⟨f, hfI₀, hf0, hfneg⟩ := hneg
    set c₀ := (restrictPoly v true f).coeff 0
    have hsub := affine_sub_restrict_true (hI₀ f hfI₀).1 v
    rw [totalDegree_eq_zero_iff_eq_C.mp hf0] at hsub
    set m := f.coeff (Finsupp.single v 1) * (-c₀)⁻¹
    refine ⟨max (-m) 0, le_max_right _ _, ?_⟩
    convert add_mem_cone
      (smul_mem_cone (I := I) (E := E) (d := d + 2) (inv_nonneg.2 (by linarith : 0 ≤ -c₀))
        (mem_cone_of_mem_I (Or.inl hfI₀) ((hI₀ f hfI₀).1.trans (by omega))))
      (smul_mem_cone (I := I) (E := E) (d := d + 2) (le_max_right m 0)
        (mem_cone_of_mem_I (Or.inr ⟨v, hv, Or.inr rfl⟩)
          ((totalDegree_one_sub_X_le v).trans (by omega)))) using 1
    have hmax : (C (max (-m) 0) : MvPolynomial V R) - C (max m 0) =
        -C (f.coeff (Finsupp.single v 1)) * C (-c₀)⁻¹ := by
      have hm : max (-m) 0 - max m 0 = -m := by rcases le_total m 0 with h | h <;> simp [h]
      simpa only [m, map_sub, map_neg, map_mul, neg_mul] using congrArg (C (σ := V)) hm
    rw [smul_eq_C_mul, smul_eq_C_mul]
    linear_combination -C (-c₀)⁻¹ * hsub - C_neg_inv_mul_eq_neg_one (V := V) hfneg +
      (1 - X v) * hmax
  · push Not at hneg
    obtain ⟨ref⟩ := refutableInDegree_iff.1 href
    obtain ⟨sums', hsums'_eq, hsums'_prop⟩ :=
      filter_nonconst_summands ref (restrictedIneqs_const_nonneg hneg)
    obtain ⟨liftF, hlift_spec⟩ := exists_restricted_lift (v := v) (γ := true) hI₀
    let projS : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
      MvPolynomial.aeval fun u => if u ∈ S then X u else 0
    have hproj_deg (p : MvPolynomial V R) : (projS p).totalDegree ≤ p.totalDegree :=
      Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun u => by split_ifs <;> total_degree) p
    have hproj_supp (p : MvPolynomial V R) : (projS p).vars ⊆ S := (vars_aeval _ p).trans <|
      Finset.biUnion_subset.2 fun u _ => by
        split_ifs with hu
        · exact vars_X_subset.trans (by simp [hu])
        · simp [vars_0]
    have hproj_eqTerms : projS (ref.eqTerms.map fun p => p.1 * p.2).sum ∈ cone I E (d + 2) := by
      rw [map_list_sum, List.map_map]
      refine list_sum_mem_cone <| List.forall_mem_map.2 fun p hp => ?_
      obtain ⟨u, hu, hpu⟩ := ref.eqTerm_mem p hp
      have hp2 : projS p.2 = p.2 := by simp [projS, hpu, Finset.mem_of_mem_erase hu]
      rw [Function.comp_apply, map_mul, hp2]
      exact mul_mem_cone_of_mem_E ⟨u, Finset.mem_of_mem_erase hu, hpu⟩
        (by rw [← hp2, ← map_mul]; exact (hproj_deg _).trans (ref.totalDegree_eqTerm_le p hp))
    have hterm (i : Fin sums'.length) :
        ∃ P : MvPolynomial V R, P.vars ⊆ S ∧ P.totalDegree ≤ d + 1 ∧
          projS sums'[i.val].toPoly + (1 - X v) * P ∈ cone I E (d + 2) := by
      set t := sums'[i.val]
      obtain ⟨hfac, hw, hdeg, hpos⟩ := hsums'_prop t (List.getElem_mem i.isLt)
      obtain ⟨hT_sub, hT_prop, hT_card, hsum_deg_ge, hT_sum_deg, hprod_eq⟩ :=
        lift_factors_spec (liftF := liftF) (fun g hg => hlift_spec g (hfac hg)) hpos
      obtain ⟨Q, hQS, hQemp, hQne, hQeq⟩ := exists_restrict_prod_diff hT_prop v true
      rw [ite_eq_left rfl, hprod_eq] at hQeq
      refine ⟨C t.weight * (projS t.base) ^ 2 * Q, (vars_mul _ _).trans <| Finset.union_subset
        ((vars_mul _ _).trans <| Finset.union_subset (by simp [vars_C])
          ((vars_pow _ _).trans (hproj_supp t.base))) hQS, ?_, ?_⟩
      · rcases (t.factors.image liftF).eq_empty_or_nonempty with hTemp | hTne
        · simp [hQemp hTemp]
        · total_degree [hproj_deg t.base, hQne hTne, hT_card, hsum_deg_ge,
            Summand.degree_def (t := t) ▸ hdeg]
      · have hproj_prod : projS (∏ g ∈ t.factors, g) = ∏ g ∈ t.factors, g := by
          rw [← hprod_eq, map_prod]
          exact Finset.prod_congr rfl fun f hf => aeval_ite_mem_eq_self _ <| Finset.coe_subset.2 <|
            (vars_restrictPoly_subset v true f).trans
              ((Finset.erase_subset v _).trans (hT_prop f hf).2)
        convert summand_toPoly_mem_cone (E := E) (d := d + 2)
          (t := ⟨t.factors.image liftF, t.weight, projS t.base⟩) hT_sub hw (by
            rw [Summand.degree_def] at hdeg ⊢
            exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (hproj_deg _)) hT_sum_deg).trans hdeg)
          using 1
        simp only [Summand.toPoly_def, map_mul, map_pow, projS, aeval_C, algebraMap_eq, hproj_prod]
        linear_combination -(C t.weight * (projS t.base) ^ 2) * hQeq
    choose Pf hPf_vars hPf_deg hPf_cone using hterm
    obtain ⟨M, hM, hcone_P⟩ := cone_mul_one_sub_X (I₀ := I₀) hv (d := d + 1)
      (P := ∑ i : Fin sums'.length, Pf i)
      ((vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun i _ => hPf_vars i))
      (totalDegree_finsetSum_le fun i _ => hPf_deg i)
    refine ⟨M, hM, ?_⟩
    convert add_mem_cone
      (add_mem_cone hproj_eqTerms (sum_mem_cone Finset.univ fun i _ => hPf_cone i))
      hcone_P using 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, Fin.sum_univ_fun_getElem]
    have href_eq := congrArg projS ref.eq
    rw [map_add, ← hsums'_eq, map_neg, map_one] at href_eq
    linear_combination -href_eq

private theorem refutableInDegree_of_restrict_bool
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {d : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (h0 : RefutableInDegree ((restrictPoly v false '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) d)
    (h1 : RefutableInDegree ((restrictPoly v true '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) (d + 2)) :
    RefutableInDegree (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (d + 2) := by
  have hc0 := cone_neg_one_sub_X_of_restrict_false hv hI₀ h0
  obtain ⟨M, hM, hc1⟩ := cone_neg_one_add_mul_of_restrict_true hv hI₀ h1
  have hcomb := add_mem_cone hc1 (smul_mem_cone hM hc0)
  rw [show (-1 + C M * (1 - X v)) + M • -(1 - X v) = -1 by rw [smul_eq_C_mul]; ring] at hcomb
  exact neg_one_mem_cone_iff.1 hcomb

/-! ### 3. Greedy hit-tree induction and single-variable affine size–degree tradeoff -/

private structure ListSummand (V R : Type*) [CommRing R] where
  factors : List (MvPolynomial V R)
  weight : R
  base : MvPolynomial V R

private noncomputable def ListSummand.toPoly (t : ListSummand V R) : MvPolynomial V R :=
  C t.weight * t.base ^ 2 * t.factors.prod

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma exists_sq_mul_finset_prod (L : List (MvPolynomial V R)) :
    ∃ (e : MvPolynomial V R) (T : Finset (MvPolynomial V R)),
      (∀ f ∈ T, f ∈ L) ∧ L.prod = e ^ 2 * ∏ f ∈ T, f ∧
      2 * e.totalDegree + ∑ f ∈ T, f.totalDegree ≤ (L.map totalDegree).sum := by
  classical
  induction L with
  | nil => exact ⟨1, ∅, by simp, by simp, by simp⟩
  | cons f L ih =>
    obtain ⟨e, T, hTL, hprod, hdeg⟩ := ih
    by_cases hfT : f ∈ T
    · refine ⟨f * e, T.erase f,
        fun g hg => List.mem_cons_of_mem f (hTL g (Finset.mem_of_mem_erase hg)),
        by rw [List.prod_cons, hprod, ← Finset.mul_prod_erase _ _ hfT]; ring, ?_⟩
      have := totalDegree_mul f e
      have := Finset.sum_erase_add T totalDegree hfT
      simp only [List.map_cons, List.sum_cons]; omega
    · refine ⟨e, insert f T, fun g hg =>
        (Finset.mem_insert.mp hg).elim (fun h => h ▸ List.mem_cons_self)
          (fun hg' => List.mem_cons_of_mem f (hTL g hg')),
        by rw [List.prod_cons, hprod, Finset.prod_insert hfT]; ring,
        by rw [Finset.sum_insert hfT, List.map_cons, List.sum_cons]; omega⟩

omit [IsStrictOrderedRing R] in
private lemma refutableInDegree_of_wideMonoms_empty [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {k b : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.vars ⊆ S)
    {sums : List (ListSummand V R)}
    (hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R)
    (hw : ∀ t ∈ sums, 0 ≤ t.weight)
    (hsupp : ∀ t ∈ sums, t.base.vars ⊆ S)
    (hk : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k)
    (hml : mlPoly (sums.map ListSummand.toPoly).sum = -1)
    (hempty : wideMonoms b (sums.map ListSummand.base) = ∅) :
    RefutableInDegree (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * b + k) := by
  classical
  let polyOf (t : ListSummand V R) : MvPolynomial V R :=
    C t.weight * (mlPoly t.base) ^ 2 * t.factors.prod
  have hpoly_cone : ∀ t ∈ sums, polyOf t ∈
      cone (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * b + k) := fun t ht => by
    have hbase_deg : (mlPoly t.base).totalDegree ≤ b := Finset.sup_le fun m hm => by
      by_contra hgt; push Not at hgt
      have hmem : m ∈ wideMonoms b (sums.map ListSummand.base) :=
        mem_wideMonoms.2 ⟨⟨t.base, List.mem_map_of_mem ht, hm⟩, hgt⟩
      simp [hempty] at hmem
    obtain ⟨e, T, hTL, hprod, hTdeg⟩ := exists_sq_mul_finset_prod t.factors
    convert summand_toPoly_mem_cone (I := I₀ ∪ boxIneqsOn S R) (E := boolAxiomsOn S R)
      (d := 2 * b + k) (t := ⟨T, t.weight, mlPoly t.base * e⟩)
      (fun f hf => hfac t ht f (hTL f hf)) (hw t ht) (by
        simp only [Summand.degree_def]; have := totalDegree_mul (mlPoly t.base) e
        have := hk t ht; omega) using 1
    simp only [polyOf, Summand.toPoly_def, hprod]; ring
  have hout_cone := list_sum_mem_cone (List.forall_mem_map.2 hpoly_cone)
  have hout_ml : mlPoly (sums.map polyOf).sum = -1 := by
    rw [mlPoly_list_sum, List.map_map, ← hml, mlPoly_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ =>
      mlPoly_mul_mlPoly_sq (C t.weight) t.base t.factors.prod)
  let Δ : MvPolynomial V R := (sums.map polyOf).sum + 1
  have hΔ_supp : Δ.vars ⊆ S := (vars_add_subset _ _).trans <| Finset.union_subset
    (by
      rw [← Fin.sum_univ_fun_getElem]
      refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun i _ => ?_)
      have ht := List.getElem_mem i.isLt
      refine (vars_mul _ _).trans <| Finset.union_subset
        ((vars_mul _ _).trans <| Finset.union_subset (by simp [vars_C]) <|
          (vars_pow _ _).trans ((vars_mlPoly_subset _).trans (hsupp _ ht))) ?_
      rw [← Fin.prod_univ_getElem]
      exact (vars_prod _).trans <| Finset.biUnion_subset.2 fun j _ =>
        (hfac _ ht _ (List.getElem_mem j.isLt)).elim (hI₀ _) vars_subset_of_mem_boxIneqsOn)
    (by simp [vars_one])
  have hΔ_cone : -Δ ∈ cone (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * b + k) :=
    eqIdeal_le_cone <| neg_mem <| eqIdeal_mono Set.Subset.rfl
      (totalDegree_add_le (totalDegree_le_of_mem_cone hout_cone) (by simp)) <|
      mem_eqIdeal_of_mlPoly_eq_zero hΔ_supp (by simp [mlPoly_add, hout_ml, mlPoly_one])
  have hneg1 := add_mem_cone hout_cone hΔ_cone
  rw [show (sums.map polyOf).sum + -Δ = -1 by dsimp only [Δ]; ring] at hneg1
  exact neg_one_mem_cone_iff.1 hneg1

private noncomputable def restrictSums [DecidableEq V] (v : V) (γ : Bool)
    (sums : List (ListSummand V R)) : List (ListSummand V R) :=
  let zeroBox : MvPolynomial V R := if γ then 1 - X v else X v
  let oneBox : MvPolynomial V R := if γ then X v else 1 - X v
  (sums.filter fun t => !decide (zeroBox ∈ t.factors)).map fun t =>
    ⟨(t.factors.filter fun f => !decide (f = oneBox)).map (restrictPoly v γ),
      t.weight, restrictPoly v γ t.base⟩

omit [IsStrictOrderedRing R] in
private lemma restrictSums_spec [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} {k : ℕ} (γ : Bool)
    {sums : List (ListSummand V R)}
    (hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R)
    (hw : ∀ t ∈ sums, 0 ≤ t.weight)
    (hsupp : ∀ t ∈ sums, t.base.vars ⊆ S)
    (hk : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k)
    (hml : mlPoly (sums.map ListSummand.toPoly).sum = -1) :
    let sums' := restrictSums v γ sums
    (∀ t ∈ sums', ∀ f ∈ t.factors, f ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R) ∧
    (∀ t ∈ sums', 0 ≤ t.weight) ∧
    (∀ t ∈ sums', t.base.vars ⊆ S.erase v) ∧
    (∀ t ∈ sums', (t.factors.map totalDegree).sum ≤ k) ∧
    mlPoly (sums'.map ListSummand.toPoly).sum = -1 ∧
    (∀ t ∈ sums', ∃ s ∈ sums, t.base = restrictPoly v γ s.base) := by
  classical
  dsimp only
  let zeroBox : MvPolynomial V R := if γ then 1 - X v else X v
  let oneBox : MvPolynomial V R := if γ then X v else 1 - X v
  have hzeroBox : restrictPoly v γ zeroBox = 0 := by cases γ <;> simp [zeroBox, restrictPoly_X_eq]
  have honeBox : restrictPoly v γ oneBox = 1 := by cases γ <;> simp [oneBox, restrictPoly_X_eq]
  have hC (c : R) : restrictPoly (V := V) v γ (C c) = C c := by simp [restrictPoly]
  have hprod_filt (fs : List (MvPolynomial V R)) :
      ((fs.filter fun f => !decide (f = oneBox)).map (restrictPoly v γ)).prod =
        (fs.map (restrictPoly v γ)).prod := by
    induction fs with
    | nil => rfl
    | cons f fs ih => by_cases hf : f = oneBox <;> simp [hf, honeBox, ih]
  have hsum_eq : ((restrictSums v γ sums).map ListSummand.toPoly).sum =
      restrictPoly v γ (sums.map ListSummand.toPoly).sum := by
    clear hfac hw hsupp hk hml
    induction sums with
    | nil => simp [restrictSums]
    | cons t L ih =>
      dsimp only [restrictSums] at ih ⊢
      rw [List.filter_cons, List.map_cons, List.sum_cons, map_add, ← ih]
      by_cases hz : zeroBox ∈ t.factors
      · have ht0 : restrictPoly v γ t.toPoly = 0 := by
          rw [ListSummand.toPoly, map_mul, map_list_prod,
            List.prod_eq_zero (List.mem_map.2 ⟨zeroBox, hz, hzeroBox⟩), mul_zero]
        simp [zeroBox, hz, ht0]
      · simp only [zeroBox, hz, decide_false, Bool.not_false, ↓reduceIte, List.map_cons,
          List.sum_cons, ListSummand.toPoly, map_mul, map_pow, map_list_prod, hC, add_left_inj]
        congr 1
        exact hprod_filt t.factors
  refine ⟨?_,
    List.forall_mem_map.2 fun s hs => hw s (List.mem_filter.1 hs).1,
    List.forall_mem_map.2 fun s hs => (vars_restrictPoly_subset v γ _).trans
      (Finset.erase_subset_erase v (hsupp s (List.mem_filter.1 hs).1)),
    ?_, ?_,
    List.forall_mem_map.2 fun s hs => ⟨s, (List.mem_filter.1 hs).1, rfl⟩⟩
  · refine List.forall_mem_map.2 fun s hs => List.forall_mem_map.2 fun f hf => ?_
    have hs_nz : zeroBox ∉ s.factors := by simpa using (List.mem_filter.1 hs).2
    have hf_ne1 : f ≠ oneBox := by simpa using (List.mem_filter.1 hf).2
    rcases hfac s (List.mem_filter.1 hs).1 f (List.mem_filter.1 hf).1 with hfI₀ | ⟨u, huS, hfu⟩
    · exact Or.inl ⟨f, hfI₀, rfl⟩
    · have huv : u ≠ v := by
        rintro rfl
        rcases hfu with rfl | rfl <;> cases γ <;>
          first | exact hs_nz (List.mem_filter.1 hf).1 | exact hf_ne1 rfl
      refine Or.inr ⟨u, Finset.mem_erase.2 ⟨huv, huS⟩, ?_⟩
      rcases hfu with rfl | rfl
      · exact Or.inl (restrictPoly_X_ne huv γ)
      · exact Or.inr (by rw [map_sub, map_one, restrictPoly_X_ne huv γ])
  · refine List.forall_mem_map.2 fun s hs => ?_
    rw [List.map_map]
    exact ((List.sum_le_sum fun f _ => totalDegree_restrictPoly_le v γ f).trans
      ((List.filter_sublist.map totalDegree).sum_le_sum fun _ _ => Nat.zero_le _)).trans
      (hk s (List.mem_filter.1 hs).1)
  · rw [hsum_eq]
    cases γ
    · rw [mlPoly_restrictPoly_false, hml, map_neg, map_one]
    · rw [mlPoly_restrictPoly_true, hml, map_neg, map_one]

private theorem refutableInDegree_of_wideMonoms_mul_pow_lt [DecidableEq V]
    {N₀ b k h : ℕ} {S : Finset V} {I₀ : Set (MvPolynomial V R)}
    {sums : List (ListSummand V R)}
    (hSN₀ : S.card ≤ N₀)
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R)
    (hw : ∀ t ∈ sums, 0 ≤ t.weight)
    (hsupp : ∀ t ∈ sums, t.base.vars ⊆ S)
    (hk : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k)
    (hml : mlPoly (sums.map ListSummand.toPoly).sum = -1)
    (hlt : (wideMonoms b (sums.map ListSummand.base)).card * (N₀ - b) ^ h < N₀ ^ h) :
    RefutableInDegree (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * b + k + 2 * h) := by
  let Valid (S' : Finset V) (x : Set (MvPolynomial V R) × List (ListSummand V R)) : Prop :=
    (∀ f ∈ x.1, f.totalDegree ≤ 1 ∧ f.vars ⊆ S') ∧
    (∀ t ∈ x.2, ∀ f ∈ t.factors, f ∈ x.1 ∪ boxIneqsOn S' R) ∧
    (∀ t ∈ x.2, 0 ≤ t.weight) ∧
    (∀ t ∈ x.2, t.base.vars ⊆ S') ∧
    (∀ t ∈ x.2, (t.factors.map totalDegree).sum ≤ k) ∧
    mlPoly (x.2.map ListSummand.toPoly).sum = -1
  refine wideMonoms_hitTree_induction (Valid := Valid)
    (polys := fun x => x.2.map ListSummand.base)
    (Goal := fun S' x h' => RefutableInDegree (x.1 ∪ boxIneqsOn S' R) (boolAxiomsOn S' R)
      (2 * b + k + 2 * h'))
    (d := b) (N₀ := N₀) (h := h) (S := S) (x := (I₀, sums))
    (fun hx p hp => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp; exact hx.2.2.2.1 t ht)
    (fun hx hempty =>
      (refutableInDegree_of_wideMonoms_empty (fun f hf => (hx.1 f hf).2)
        hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 hempty).mono
        Set.Subset.rfl Set.Subset.rfl (by omega))
    (fun {S' x v h'} hx hvS => ?_) hSN₀ ⟨hI₀, hfac, hw, hsupp, hk, hml⟩ hlt
  have hbr (γ : Bool) : Valid (S'.erase v) (restrictPoly v γ '' x.1, restrictSums v γ x.2) ∧
      ∀ q ∈ (restrictSums v γ x.2).map ListSummand.base,
        ∃ p ∈ x.2.map ListSummand.base, q = restrictPoly v γ p := by
    obtain ⟨hf', hw', hs', hk', hml', hb'⟩ :=
      restrictSums_spec γ hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
    refine ⟨⟨by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨(totalDegree_restrictPoly_le v γ f).trans (hx.1 f hf).1,
          (vars_restrictPoly_subset v γ f).trans (Finset.erase_subset_erase v (hx.1 f hf).2)⟩,
      hf', hw', hs', hk', hml'⟩, fun q hq => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
        obtain ⟨s, hs, htb⟩ := hb' t ht; exact ⟨s.base, List.mem_map_of_mem hs, htb⟩⟩
  exact ⟨(restrictPoly v false '' x.1, restrictSums v false x.2),
    (restrictPoly v true '' x.1, restrictSums v true x.2),
    (hbr false).1, (hbr false).2, (hbr true).1, (hbr true).2, fun href0 href1 =>
      refutableInDegree_of_restrict_bool hvS hx.1 href0 href1⟩

private lemma not_forall_eval_zero_base
    {I : Set (MvPolynomial V R)} {d : ℕ} (r : Refutation I (booleanAxioms V R) d)
    (hzero : ∀ t ∈ r.summands, eval (fun _ : V => (0 : R)) t.base = 0) : False := by
  have hev := congrArg (eval (fun _ : V => (0 : R))) r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg, map_one] at hev
  have heq0 : (r.eqTerms.map (eval (fun _ : V => (0 : R)) ∘ fun p => p.1 * p.2)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun p hp => by
      obtain ⟨v, hv⟩ := mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      simp [← hv])
  have hsum0 : (r.summands.map (eval (fun _ : V => (0 : R)) ∘ Summand.toPoly)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun t ht => by
      rw [Function.comp_apply, Summand.toPoly_def, map_mul, map_mul, map_pow, hzero t ht]; simp)
  rw [heq0, hsum0, add_zero] at hev
  linarith [zero_lt_one (α := R)]

omit [IsStrictOrderedRing R] in
private lemma mlPoly_toListSummands_eq_neg_one
    {I₀ : Set (MvPolynomial V R)} {d₀ : ℕ}
    (r : Refutation (I₀ ∪ boxIneqs V R) (booleanAxioms V R) d₀) :
    mlPoly ((r.summands.map fun t =>
      (⟨t.factors.toList, t.weight, t.base⟩ : ListSummand V R)).map ListSummand.toPoly).sum =
      -1 := by
  have hsums_poly : ((r.summands.map fun t =>
      (⟨t.factors.toList, t.weight, t.base⟩ : ListSummand V R)).map ListSummand.toPoly).sum =
      (r.summands.map Summand.toPoly).sum := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun t _ => by
      simp [ListSummand.toPoly, Summand.toPoly_def, Finset.prod_toList]
  have h1 := congrArg mlPoly r.eq
  rw [mlPoly_add, mlPoly_list_sum, mlPoly_neg, mlPoly_one] at h1
  have heq0 : ((r.eqTerms.map fun p => p.1 * p.2).map mlPoly).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv⟩ := mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      rw [← hv, mlPoly_mul_boolAxiom])
  rw [heq0, zero_add] at h1
  rwa [hsums_poly]

/-- **Single-variable affine Positivstellensatz size–degree tradeoff** (after [Atserias and
Hakoniemi, Theorem 1, p. 24:6][AtseriasHakoniemi2019]): over every strictly ordered field `R`, if
affine inequalities `I₀` together with `boxIneqs V R` and `booleanAxioms V R` have a
Positivstellensatz refutation of factor-product degree at most `k` and monomial size `s`, then they
have an unrestricted-width Positivstellensatz refutation of degree at most
`k + 4 √(|V| log s) + 4`.

Scope relative to Theorem 1 of [AtseriasHakoniemi2019]: single `0/1` variables `V` rather than
twin variables `{xᵢ, x̄ᵢ}`, affine inequalities only with no non-Boolean equations, and output
`RefutableInDegree` without preserving the factor-product degree bound. -/
theorem exists_refutableInDegree_le_of_refutableInMonomialSize [Fintype V]
    {I₀ : Set (MvPolynomial V R)} {k s : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1)
    (hs : RefutableInMonomialSize (I₀ ∪ boxIneqs V R) (booleanAxioms V R) k s) :
    ∃ d : ℕ, RefutableInDegree (I₀ ∪ boxIneqs V R) (booleanAxioms V R) d ∧
      (d : ℝ) ≤ k + 4 * √((Fintype.card V : ℝ) * Real.log s) + 4 := by
  classical
  obtain ⟨d₀, r, hrk, hrs⟩ := hs
  have hbase_le : (r.summands.map fun t => t.base.support.card).sum ≤ s :=
    (Nat.le_add_left _ _).trans hrs
  let sums : List (ListSummand V R) := r.summands.map fun t => ⟨t.factors.toList, t.weight, t.base⟩
  have hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn (Finset.univ : Finset V) R :=
    List.forall_mem_map.2 fun t₀ ht₀ f hf =>
      boxIneqsOn_univ (V := V) (R := R).symm ▸ r.factors_subset t₀ ht₀ (Finset.mem_toList.1 hf)
  have hw : ∀ t ∈ sums, 0 ≤ t.weight := List.forall_mem_map.2 fun t₀ ht₀ => r.weight_nonneg t₀ ht₀
  have hk_sums : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k :=
    List.forall_mem_map.2 fun t₀ ht₀ => (Finset.sum_map_toList _ _).trans_le (hrk t₀ ht₀)
  by_cases htriv : Fintype.card V = 0 ∨ s ≤ 1
  · have hempty : wideMonoms 0 (sums.map ListSummand.base) = ∅ := htriv.elim
      (fun hV0 => wideMonoms_eq_empty_of_card_le (fun _ _ => Finset.subset_univ _) (by simp [hV0]))
      fun hs1' => by
        let U := Finset.univ.biUnion fun i : Fin r.summands.length =>
          (mlPoly r.summands[i.val].base).support
        have hU_card : U.card ≤ 1 := Finset.card_biUnion_le.trans <|
          (Finset.sum_le_sum fun i _ => card_support_mlPoly_le _).trans <|
            (Fin.sum_univ_fun_getElem (l := r.summands)
              (f := fun t => t.base.support.card)).trans_le (hbase_le.trans hs1')
        have h0U : 0 ∈ U := by
          by_contra h0
          refine not_forall_eval_zero_base r fun t ht => ?_
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
          rw [← eval_zero_mlPoly, show (fun _ : V => (0 : R)) = 0 from rfl, eval_zero,
            constantCoeff_eq, ← MvPolynomial.notMem_support_iff]
          exact fun hm0 => h0 (Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_univ _, hm0⟩)
        refine Finset.eq_empty_iff_forall_notMem.2 fun m hm => ?_
        obtain ⟨⟨_, hps, hmp⟩, hdeg⟩ := mem_wideMonoms.1 hm
        simp only [sums, List.map_map, Function.comp_def, List.mem_map] at hps
        obtain ⟨t₁, ht₁, rfl⟩ := hps
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht₁
        have hm0 := Finset.card_le_one.1 hU_card m
          (Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_univ _, hmp⟩) 0 h0U
        simp [hm0] at hdeg
    have href := refutableInDegree_of_wideMonoms_empty (fun _ _ => Finset.subset_univ _)
      hfac hw (fun _ _ => Finset.subset_univ _) hk_sums (mlPoly_toListSummands_eq_neg_one r) hempty
    rw [boxIneqsOn_univ, boolAxiomsOn_univ, mul_zero, zero_add] at href
    exact ⟨k, href, by linarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * Real.log s)]⟩
  push Not at htriv
  obtain ⟨hVpos, hs2⟩ := htriv
  set N := Fintype.card V
  set L : ℝ := (N : ℝ) * Real.log s
  have hLpos : 0 < L :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hVpos) (Real.log_pos (by exact_mod_cast hs2))
  set b := ⌈√L⌉₊
  set h := ⌊L / b⌋₊ + 1
  have hsqrt : 0 < √L := Real.sqrt_pos.2 hLpos
  have hbpos : (0 : ℝ) < b := hsqrt.trans_le (Nat.le_ceil _)
  have hsbh : s * (N - b) ^ h < N ^ h := by
    rcases le_or_gt N b with hbN | hbN
    · rw [Nat.sub_eq_zero_of_le hbN, zero_pow (by omega), mul_zero]
      exact Nat.pow_pos (Nat.pos_of_ne_zero hVpos)
    · refine Nat.mul_sub_pow_lt_pow_of_mul_log_lt hbN.le ?_
      rw [← div_lt_iff₀' hbpos]
      exact_mod_cast Nat.lt_floor_add_one (L / b)
  have hwide_le : (wideMonoms b (sums.map ListSummand.base)).card ≤ s :=
    (card_wideMonoms_le_sum_support b (sums.map ListSummand.base)).trans
      (by simpa only [sums, List.map_map, Function.comp_def] using hbase_le)
  have href := refutableInDegree_of_wideMonoms_mul_pow_lt (S := Finset.univ) le_rfl
    (fun f hf => ⟨hI₀ f hf, Finset.subset_univ _⟩) hfac hw (fun _ _ => Finset.subset_univ _)
    hk_sums (mlPoly_toListSummands_eq_neg_one r)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hwide_le) hsbh)
  rw [boxIneqsOn_univ, boolAxiomsOn_univ] at href
  refine ⟨2 * b + k + 2 * h, href, ?_⟩
  have hLb : L / b ≤ √L := (div_le_iff₀ hbpos).2 <|
    (Real.mul_self_sqrt hLpos.le).symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hsqrt.le)
  have hb' : (b : ℝ) ≤ √L + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg L)).le
  have hh' : (h : ℝ) ≤ √L + 1 := by
    rw [show (h : ℝ) = (⌊L / b⌋₊ : ℝ) + 1 by simp only [h, Nat.cast_add, Nat.cast_one]]
    linarith [(Nat.floor_le (div_nonneg hLpos.le hbpos.le)).trans hLb]
  cast_linarith

/-- **Single-variable affine degree lower bounds imply exponential SoS/Psatz monomial-size lower
bounds** (after [Atserias and Hakoniemi, Corollary 2, p. 24:7][AtseriasHakoniemi2019]): over every
strictly ordered field `R`, if every unrestricted-width Positivstellensatz refutation of
`(I₀ ∪ boxIneqs V R, booleanAxioms V R)` has degree at least `D ≥ k + 4`, then every
single-variable refutation of factor-product degree at most `k` has monomial size at least
`exp ((D - k - 4)² / (16 |V|))`. -/
theorem exp_le_of_refutableInMonomialSize [Fintype V]
    {I₀ : Set (MvPolynomial V R)} {k D s : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1)
    (hD : ∀ d, RefutableInDegree (I₀ ∪ boxIneqs V R) (booleanAxioms V R) d → D ≤ d)
    (hkD : k + 4 ≤ D)
    (hs : RefutableInMonomialSize (I₀ ∪ boxIneqs V R) (booleanAxioms V R) k s) :
    Real.exp (((D : ℝ) - k - 4) ^ 2 / (16 * Fintype.card V)) ≤ s := by
  obtain ⟨d, hd, hdle⟩ := exists_refutableInDegree_le_of_refutableInMonomialSize hI₀ hs
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast hD d hd
  have hs1 : (1 : ℝ) ≤ s := by
    obtain ⟨_, r, -, hrs⟩ := hs
    exact_mod_cast r.one_le_monomialSize.trans hrs
  have hkD' : (k : ℝ) + 4 ≤ D := by exact_mod_cast hkD
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · simp only [hV0, Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hdle
    have h0 : (D : ℝ) - k - 4 = 0 := by linarith
    simpa [hV0, h0] using hs1
  have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs1
  rw [← Real.exp_log (by linarith : (0 : ℝ) < s), Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have hdiff : (D : ℝ) - k - 4 ≤ 4 * √((Fintype.card V : ℝ) * Real.log s) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith) hdiff 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma cnfIneqs_eq_clauseIneqs_union_boxIneqs [DecidableEq V] (φ : CNF V) :
    (cnfIneqs φ : Set (MvPolynomial V R)) =
      ((fun c : Clause V => (c.toIneq.toPoly : MvPolynomial V R)) '' {c | c ∈ φ}) ∪
        boxIneqs V R :=
  Set.Subset.antisymm
    (forall_mem_cnfIneqs_iff.2 ⟨fun c hc => Or.inl ⟨c, hc, rfl⟩,
      fun v => Or.inr (X_mem_boxIneqs v), fun v => Or.inr (one_sub_X_mem_boxIneqs v)⟩)
    (fun _ hp => hp.elim (fun ⟨_, hc, h⟩ => h ▸ toPoly_mem_cnfIneqs hc)
      (fun hp => boxIneqs_subset_cnfIneqs (R := R) φ hp))

/-- **CNF specialization of the single-variable affine Positivstellensatz size–degree tradeoff**
(after [Atserias and Hakoniemi, Theorem 1, p. 24:6][AtseriasHakoniemi2019]): over every strictly
ordered field `R`, any single-variable refutation of `(cnfIneqs φ, booleanAxioms)` of
factor-product degree at most `k` and monomial size `s` implies an unrestricted-width refutation of
degree at most `k + 4 √(|V| log s) + 4`. -/
theorem exists_cnf_refutableInDegree_le_of_refutableInMonomialSize [Fintype V] [DecidableEq V]
    {φ : CNF V} {k s : ℕ}
    (hs : RefutableInMonomialSize (cnfIneqs φ) (booleanAxioms V R) k s) :
    ∃ d : ℕ, RefutableInDegree (cnfIneqs φ) (booleanAxioms V R) d ∧
      (d : ℝ) ≤ k + 4 * √((Fintype.card V : ℝ) * Real.log s) + 4 := by
  rw [cnfIneqs_eq_clauseIneqs_union_boxIneqs] at hs ⊢
  exact exists_refutableInDegree_le_of_refutableInMonomialSize
    (by rintro _ ⟨c, _, rfl⟩; exact c.toIneq.totalDegree_toPoly_le) hs

/-- **CNF exponential single-variable SoS/Psatz monomial-size lower bound from degree** (after
[Atserias and Hakoniemi, Corollary 2, p. 24:7][AtseriasHakoniemi2019]): if every Positivstellensatz
refutation of `φ` needs degree `D ≥ k + 4`, then every single-variable refutation of `φ` of
factor-product degree at most `k` needs monomial size at least `exp ((D - k - 4)² / (16 |V|))`. -/
theorem exp_le_of_cnf_refutableInMonomialSize [Fintype V] [DecidableEq V]
    {φ : CNF V} {k D s : ℕ}
    (hD : ∀ d, RefutableInDegree (cnfIneqs φ) (booleanAxioms V R) d → D ≤ d)
    (hkD : k + 4 ≤ D)
    (hs : RefutableInMonomialSize (cnfIneqs φ) (booleanAxioms V R) k s) :
    Real.exp (((D : ℝ) - k - 4) ^ 2 / (16 * Fintype.card V)) ≤ s := by
  rw [cnfIneqs_eq_clauseIneqs_union_boxIneqs] at hs
  exact exp_le_of_refutableInMonomialSize
    (I₀ := (fun c : Clause V => (c.toIneq.toPoly : MvPolynomial V R)) '' {c | c ∈ φ})
    (by rintro _ ⟨c, _, rfl⟩; exact c.toIneq.totalDegree_toPoly_le)
    (fun d hd => hD d (by rwa [cnfIneqs_eq_clauseIneqs_union_boxIneqs])) hkD hs

end PrimalLiftField

end SOS.Psatz

/-! ### 4. Unconditional `2 ^ Ω(n)` sparse `3-CNF` SoS size LBs & `NS/PC(𝔽₂)` separation -/

/-- **Unconditional `2 ^ Ω(n)` single-variable `0/1` SoS/Psatz monomial-size lower bound on sparse
`3-CNFs` and exponential separation from `NS(𝔽₂)` and `PC(𝔽₂)`** (after [Atserias and Hakoniemi,
Corollary 11, p. 24:12][AtseriasHakoniemi2019]; [Schoenebeck][Schoenebeck2008]): for every
`n ≥ 2 ^ 53`, there is an unsatisfiable 3-uniform `3-XOR` `3-CNF` formula `xorCNF H b` of
`4 * (n + 1)` clauses on `Fin n` such that:
1. Over every commutative ring `R` of characteristic `2`, `xorCNF H b` has a single Nullstellensatz
   refutation of degree `≤ 3` and linear monomial size `≤ 32 * (n + 1)` (and over every nontrivial
   `[CharP R 2]` ring, a single Polynomial Calculus refutation of degree `≤ 3` and quadratic
   monomial size `≤ (32 * (n + 1))² + 4 * (32 * (n + 1))`).
2. Over every strictly ordered field `R`, every single-variable `0/1` Positivstellensatz refutation
   of `(cnfIneqs (xorCNF H b), booleanAxioms (Fin n) R)` of factor-product degree `k ≤ n / 2 ^ 50`
   (in particular, every standard `k = 1` single-variable Sum-of-Squares refutation) requires
   monomial size at least `exp (n / 2 ^ 102)`. Note that this bound uses single `0/1` variables
   rather than the twin variables of [AtseriasHakoniemi2019, Corollary 11]. -/
theorem exists_threeXOR_psatz_exp_size_and_pc_separation (n : ℕ) (hn : 2 ^ 53 ≤ n) :
    ∃ (H : Fin (n + 1) → Finset (Fin n)) (b : Fin (n + 1) → Bool),
      (∀ e, #(H e) = 3) ∧
      (xorCNF H b).length = 4 * (n + 1) ∧
      (∀ c ∈ xorCNF H b, c.length = 3) ∧
      ¬ (xorCNF H b).Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        ∃ P, NS.IsProof ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P 1 ∧
          NS.degree ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P ≤ 3 ∧
          NS.size ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P ≤ 32 * (n + 1)) ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R] [CharP R 2],
        ∃ ls, PC.IsProof ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) ls ∧
          1 ∈ ls ∧
          PC.degree ls ≤ 3 ∧
          PC.size ls ≤ (32 * (n + 1)) ^ 2 + 4 * (32 * (n + 1))) ∧
      (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (k s : ℕ),
        k ≤ n / 2 ^ 50 →
        SOS.Psatz.RefutableInMonomialSize
          (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R))
          (SOS.Psatz.booleanAxioms (Fin n) R) k s →
        Real.exp ((n : ℝ) / (2 ^ 102 : ℝ)) ≤ s) := by
  obtain ⟨H, hk3, hExp⟩ := exists_threeXOR_boundaryExpander n (by omega)
  obtain ⟨b, s, hunsat, hAT, hbs⟩ := exists_unsat_rhs_of_lt (Nat.lt_succ_self n) H
  refine ⟨H, b, hk3, length_xorCNF_eq_four_mul hk3 b,
    fun c hc => length_of_mem_xorCNF hk3 b hc,
    fun ⟨a, ha⟩ => hunsat ⟨a, (eval_xorCNF_eq_true_iff H b a).1 ha⟩,
    fun R _ _ =>
      let ⟨P, hP, hsz, hdeg⟩ := exists_ns_refutation_xorCNF_of_charP_two (R := R) hk3 hAT hbs
      ⟨P, hP, hdeg, hsz⟩,
    fun R _ _ _ =>
      let ⟨P, hP, hsz, hdeg⟩ := exists_ns_refutation_xorCNF_of_charP_two (R := R) hk3 hAT hbs
      let ⟨ls, hls, h1, hls_sz, hls_deg⟩ := PC.exists_refutation_of_ns hP hsz hdeg
      ⟨ls, hls, h1, hls_deg, hls_sz⟩,
    fun R _ _ _ k sz hk hs => ?_⟩
  set D : ℕ := n / 2 ^ 48 + 1
  have hD : ∀ d, SOS.Psatz.RefutableInDegree
      (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R))
      (SOS.Psatz.booleanAxioms (Fin n) R) d → D ≤ d := fun d hd => by
    by_contra hlt
    exact not_psatz_refutableInDegree_xorCNF (d := n / 2 ^ 48) hk3 hExp (by omega) b
      (hd.mono Set.Subset.rfl Set.Subset.rfl (by omega))
  have hsz := SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize hD (by dsimp only [D]; omega) hs
  refine le_trans (Real.exp_le_exp.mpr ?_) hsz
  rw [Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hD_ge : (n : ℝ) / 2 ^ 48 ≤ D := by
    have : n ≤ 2 ^ 48 * D := by dsimp only [D]; omega
    cast_linarith
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 ^ 50 := by
    have : k * 2 ^ 50 ≤ n := by have := Nat.div_mul_le_self n (2 ^ 50); nlinarith
    cast_linarith
  have hx : (n : ℝ) / 2 ^ 49 ≤ (D : ℝ) - k - 4 := by cast_linarith
  have hsq := pow_le_pow_left₀ (by positivity) hx 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hident : (n : ℝ) * (16 * n) = ((n : ℝ) / 2 ^ 49) ^ 2 * (2 ^ 102 : ℝ) := by ring
  nlinarith

/-! ### 5. Bounded-degree Tseitin single-variable `0/1` `SOS.Psatz` exponential size lower bounds -/

namespace Tseitin

/-- **Exponential single-variable `0/1` SoS/Psatz monomial-size lower bound for Tseitin CNF
formulas on rotation maps** (after [Atserias and Hakoniemi, Corollary 14,
p. 24:13][AtseriasHakoniemi2019]; [Grigoriev][Grigoriev2001]): over every strictly ordered field
`R`, for a rotation map `G` on `(V, D)` with `1 ≤ |D|` and
`(k : ℝ) + 4 ≤ h(G) * |V| / (6 * |D|)`, every single-variable Positivstellensatz refutation of
`CNF.tseitinFormula G.edgeEnds χ` of factor-product degree at most `k` has monomial size at least
`exp ((h(G) * |V| / (6 * |D|) - k - 4)² / (16 * |V| * |D|))`. Note that this uses single `0/1`
variables rather than the twin variables of [AtseriasHakoniemi2019, Corollary 14]. -/
theorem exp_edgeExpansion_le_of_psatz_refutableInMonomialSize {V D : Type*} [Fintype V]
    [DecidableEq V] [Fintype D] [DecidableEq D] (G : RotationMap V D)
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hD1 : 1 ≤ Fintype.card D) {χ : V → Bool} {k s : ℕ}
    (hG : (k : ℝ) + 4 ≤ G.edgeExpansion * Fintype.card V / (6 * Fintype.card D))
    (hs : SOS.Psatz.RefutableInMonomialSize
      (SOS.Psatz.cnfIneqs (CNF.tseitinFormula G.edgeEnds χ) : Set (MvPolynomial G.edges R))
      (SOS.Psatz.booleanAxioms G.edges R) k s) :
    Real.exp ((G.edgeExpansion * Fintype.card V / (6 * Fintype.card D) - k - 4) ^ 2 /
      (16 * Fintype.card V * Fintype.card D)) ≤ s := by
  have hh : 0 < G.edgeExpansion := lt_of_le_of_ne G.edgeExpansion_nonneg fun h => by
    rw [← h, zero_mul, zero_div] at hG; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hV2 : 2 ≤ Fintype.card V := G.two_le_card_of_edgeExpansion_pos hh
  have hconn : (Multigraph.toSimpleGraph G.edgeEnds).Connected :=
    G.toSimpleGraph_edgeEnds ▸ G.connected_toSimpleGraph_of_edgeExpansion_pos hh
  let Δ := Fintype.card D
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hD1
  let D₀ : ℕ := ⌈G.edgeExpansion * Fintype.card V / (6 * Δ)⌉₊
  have hD₀ : ∀ d, SOS.Psatz.RefutableInDegree
      (SOS.Psatz.cnfIneqs (CNF.tseitinFormula G.edgeEnds χ) : Set (MvPolynomial G.edges R))
      (SOS.Psatz.booleanAxioms G.edges R) d → D₀ ≤ d := fun d hd => by
    have hcut : G.edgeExpansion * Fintype.card V / 3 ≤ ((2 * Δ * d : ℕ) : ℝ) :=
      G.edgeExpansion_mul_card_div_three_le_of_minBalancedCut_le <|
        SOS.Psatz.minBalancedCut_le_of_tseitinFormula hconn hV2 G.card_incidence_edgeEnds_le hd
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ (by positivity)]
    cast_nlinarith
  have hD₀_ge : G.edgeExpansion * Fintype.card V / (6 * Δ) ≤ D₀ := Nat.le_ceil _
  have hkD : k + 4 ≤ D₀ := by exact_mod_cast (hG.trans hD₀_ge : (k : ℝ) + 4 ≤ D₀)
  have hsz := SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize hD₀ hkD hs
  refine le_trans (Real.exp_le_exp.mpr ?_) hsz
  have hEpos : 0 < Fintype.card G.edges := by
    by_contra h0
    have : IsEmpty G.edges := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut G.edgeEnds hV2
    have hcut0 : Multigraph.minBalancedCut G.edgeEnds ≤ (0 : ℕ) := by
      rw [← hS, Finset.eq_empty_of_isEmpty (Multigraph.edgeCut G.edgeEnds S)]; simp
    have hle := G.edgeExpansion_mul_card_div_three_le_of_minBalancedCut_le hcut0
    cast_nlinarith
  have hcard : (Fintype.card G.edges : ℝ) ≤ Fintype.card V * Δ := by
    exact_mod_cast
      (by rw [Fintype.card_coe]; exact G.card_edges_le : Fintype.card G.edges ≤ Fintype.card V * Δ)
  have hnum : (G.edgeExpansion * Fintype.card V / (6 * Δ) - k - 4) ^ 2 ≤
      ((D₀ : ℝ) - k - 4) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hVDpos : (0 : ℝ) < 16 * Fintype.card V * Δ := by cast_linarith
  calc (G.edgeExpansion * Fintype.card V / (6 * Δ) - k - 4) ^ 2 / (16 * Fintype.card V * Δ)
      ≤ ((D₀ : ℝ) - k - 4) ^ 2 / (16 * Fintype.card V * Δ) :=
        div_le_div_of_nonneg_right hnum hVDpos.le
    _ ≤ ((D₀ : ℝ) - k - 4) ^ 2 / (16 * Fintype.card G.edges) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

end Tseitin

namespace CNF

/-- **Unconditional `2 ^ Ω(n)` single-variable `0/1` SoS/Psatz monomial-size lower bound on
constant-degree expander Tseitin CNF formulas** (after [Atserias and Hakoniemi, Corollary 14,
p. 24:13][AtseriasHakoniemi2019]; [Grigoriev][Grigoriev2001]): for every `n ≥ 5 * 10 ^ 8`, there is
an unsatisfiable formula with at most `120 * n` variables and at most `2 ^ 120 * n` clauses of
length at most `120` whose single-variable `0/1` Positivstellensatz refutations of factor-product
degree `k ≤ n / 10 ^ 7` (including standard `k = 1` single-variable Sum-of-Squares) over every
strictly ordered field `R` require monomial size at least `exp (n / (1920 * 10 ^ 14))`. Note that
this uses single `0/1` variables rather than the twin variables of
[AtseriasHakoniemi2019, Corollary 14]. -/
theorem exists_forall_psatz_refutableInMonomialSize_exp_le :
    ∀ n ≥ 5 * 10 ^ 8, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (k s : ℕ),
        k ≤ n / 10 ^ 7 →
        SOS.Psatz.RefutableInMonomialSize
          (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin m) R))
          (SOS.Psatz.booleanAxioms (Fin m) R) k s →
        Real.exp ((n : ℝ) / (1920 * (10 ^ 7 : ℝ) ^ 2)) ≤ s := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ends, hdeg, hG, hcut⟩ := Multigraph.exists_expander n (by omega)
  let χ : Fin n → Bool := fun v => decide (v = 0)
  let φ : CNF (Fin m) := tseitinFormula ends χ
  have hodd : parityOn univ χ = true := by simp [χ, parityOn, Finset.filter_eq']
  refine ⟨m, hm, φ, ?_, fun c hc => length_le_of_mem_tseitinFormula hdeg hc,
    not_satisfiable_tseitinFormula hodd, fun R _ _ _ k s hk hs => ?_⟩
  · simpa only [Fintype.card_fin, mul_comm] using length_tseitinFormula_le (χ := χ) hdeg
  · set D₀ : ℕ := n / 4320000
    have hD₀ : ∀ d, SOS.Psatz.RefutableInDegree
        (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin m) R))
        (SOS.Psatz.booleanAxioms (Fin m) R) d → D₀ ≤ d := fun d hd => by
      have hle := SOS.Psatz.minBalancedCut_le_of_tseitinFormula hG
        (by simpa using (by omega : 2 ≤ n)) hdeg hd
      have hbound : (n : ℕ∞) ≤ ((4320000 * d : ℕ) : ℕ∞) := by
        calc (n : ℕ∞) ≤ 18000 * Multigraph.minBalancedCut ends := hcut
          _ ≤ 18000 * (2 * (120 : ℕ∞) * d) := by
            gcongr; simpa only [Nat.cast_ofNat] using hle
          _ = ((4320000 * d : ℕ) : ℕ∞) := by push_cast; ring
      have hnat : n ≤ 4320000 * d := Nat.cast_le.1 hbound
      exact Nat.div_le_of_le_mul hnat
    have hsz := SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize hD₀ (by dsimp only [D₀]; omega) hs
    refine le_trans (Real.exp_le_exp.mpr ?_) hsz
    have hm_pos : 0 < m := by
      by_contra h0
      have : IsEmpty (Fin m) := Fintype.card_eq_zero_iff.mp (by simp; omega)
      obtain ⟨S, -, -, hS⟩ :=
        Multigraph.exists_card_edgeCut_eq_minBalancedCut ends (by simpa using (by omega : 2 ≤ n))
      rw [← hS, Finset.eq_empty_of_isEmpty (Multigraph.edgeCut ends S), Finset.card_empty] at hcut
      simp at hcut; omega
    rw [Fintype.card_fin]
    have hD₀_R : (n : ℝ) / 4500000 - 3 ≤ D₀ := by
      have h1 : (n / 4320000 : ℕ) * 4320000 + 4320000 > n := by
        have := Nat.lt_div_mul_add (a := n) (b := 4320000) (by decide); omega
      cast_linarith
    have hkR : (k : ℝ) ≤ (n : ℝ) / 10 ^ 7 := by
      have : k * 10 ^ 7 ≤ n := by have := Nat.div_mul_le_self n (10 ^ 7); nlinarith
      cast_linarith
    have hx : (n : ℝ) / (10 ^ 7 : ℝ) ≤ (D₀ : ℝ) - k - 4 := by cast_linarith
    have hsq := pow_le_pow_left₀ (by positivity) hx 2
    have hmR : (m : ℝ) ≤ 120 * n := by exact_mod_cast hm
    have hmposR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) * (16 * m) ≤ 1920 * n ^ 2 := by nlinarith
    have h2 : 1920 * (n : ℝ) ^ 2 = ((n : ℝ) / 10 ^ 7) ^ 2 * (1920 * (10 ^ 7 : ℝ) ^ 2) := by ring
    nlinarith

end CNF
end Cslib.Logic.PL
