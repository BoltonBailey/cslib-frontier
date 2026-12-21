/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.HasseDeriv
public import Mathlib.Algebra.Polynomial.Roots
import CslibFrontier.Foundations.Algebra.BigOperators.PiFinset
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.AffineTaylor
import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension

/-!
# Vanishing Multiplicity, Extended Schwartz–Zippel, and Interpolation

This module develops vanishing multiplicity and the two core multiplicity-method engines atop
`HasseDeriv`:

* **Vanishing multiplicity and curve root-multiplicity** (`VanishesToOrder`, `vanishingMult`,
  `pow_X_sub_C_dvd_aeval_of_vanishesToOrder`, `vanishingMult_le_rootMultiplicity_aeval`):
  characteristic-free vanishing order and univariate curve divisibility over any commutative ring
  [DvirKoppartySarafSudan2013].
* **Extended Schwartz–Zippel with multiplicities** (`sum_vanishingMult_piFinset_le`): over any
  integral domain, the sum of vanishing multiplicities of a nonzero polynomial over a finite grid
  `S ^ n` is at most `P.totalDegree * S.card ^ (n - 1)`, extending [Schwartz1980] and [Zippel1979].
* **Multiplicity interpolation** (`exists_ne_zero_forall_vanishesToOrder`): linear algebra over
  `MvPolynomial.restrictTotalDegree` yields a nonzero bounded-degree polynomial vanishing to order
  `m` on `K`.

## Main definitions

* `Cslib.Combinatorics.Kakeya.VanishesToOrder`: vanishing to multiplicity at least `m` at `a`.
* `Cslib.Combinatorics.Kakeya.vanishingMult`: exact vanishing multiplicity of `P` at `a`.

## Main results

* `Cslib.Combinatorics.Kakeya.le_vanishingMult_iff`: characterization of `vanishingMult` for
  nonzero polynomials.
* `Cslib.Combinatorics.Kakeya.pow_X_sub_C_dvd_aeval_of_vanishesToOrder`: curve divisibility lemma.
* `Cslib.Combinatorics.Kakeya.vanishingMult_le_rootMultiplicity_aeval`: curve root-multiplicity
  bound.
* `Cslib.Combinatorics.Kakeya.sum_vanishingMult_piFinset_le`: Extended Schwartz–Zippel lemma.
* `Cslib.Combinatorics.Kakeya.exists_ne_zero_forall_vanishesToOrder`: multiplicity interpolation.

## References

* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* [J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial
  Identities*][Schwartz1980]
* [R. Zippel, *Probabilistic Algorithms for Sparse Polynomials*][Zippel1979]
-/

public section

open Cslib.ForMathlib.MvPolynomial (boundedExpEquivSym card_sym_option finrank_restrictTotalDegree)

namespace Cslib.Combinatorics.Kakeya

open scoped BigOperators
open Finset

/-! ### 1. Vanishing multiplicity and curve root-multiplicity -/

section VanishingMult

/-- `P` vanishes to multiplicity at least `m` at `a`: all multivariate Hasse derivatives of order
strictly less than `m` vanish at `a`. -/
@[expose] def VanishesToOrder {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) : Prop :=
  ∀ α : σ →₀ ℕ, α.sum (fun _ k => k) < m → MvPolynomial.eval a (mvHasseDeriv α P) = 0

/-- Exact vanishing multiplicity of `P` at `a` (defined as `0` for `P = 0`). -/
@[expose] noncomputable def vanishingMult {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (a : σ → R) : ℕ :=
  letI := Classical.propDecidable
  if P = 0 then 0 else Nat.findGreatest (VanishesToOrder P a) P.totalDegree

theorem vanishesToOrder_zero {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) (a : σ → R) :
    VanishesToOrder P a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanishesToOrder_mono {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {a : σ → R}
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (hP : VanishesToOrder P a m₂) : VanishesToOrder P a m₁ :=
  fun α hα => hP α (hα.trans_le h)

theorem vanishesToOrder_mvHasseDeriv {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {a : σ → R} {m : ℕ} (hP : VanishesToOrder P a m) (α : σ →₀ ℕ) :
    VanishesToOrder (mvHasseDeriv α P) a (m - α.sum (fun _ k => k)) := by
  intro β hβ
  rw [mvHasseDeriv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hlt : (α + β).sum (fun _ k => k) < m := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  rw [hP (α + β) hlt, mul_zero]

private theorem not_vanishesToOrder_succ_totalDegree {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) :
    ¬ VanishesToOrder P a (P.totalDegree + 1) := by
  intro hvan
  have hshift_ne : MvPolynomial.shift a P ≠ 0 := fun h0 =>
    hP (by rw [← MvPolynomial.shift_neg_shift a P, h0, map_zero])
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hshift_ne
  have hdeg : α.sum (fun _ k => k) ≤ P.totalDegree :=
    (MvPolynomial.le_totalDegree hα).trans (MvPolynomial.totalDegree_shift_le a P)
  have hev := hvan α (Nat.lt_succ_of_le hdeg)
  rw [← coeff_shift_eq_eval_mvHasseDeriv] at hev
  exact MvPolynomial.mem_support_iff.mp hα hev

@[simp]
theorem vanishingMult_zero {σ R : Type*} [CommRing R] (a : σ → R) :
    vanishingMult (0 : MvPolynomial σ R) a = 0 := by
  simp only [vanishingMult, ite_true]

theorem vanishingMult_le_totalDegree {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (a : σ → R) :
    vanishingMult P a ≤ P.totalDegree := by
  classical
  unfold vanishingMult
  split_ifs
  exacts [Nat.zero_le _, Nat.findGreatest_le P.totalDegree]

theorem vanishesToOrder_vanishingMult {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (a : σ → R) :
    VanishesToOrder P a (vanishingMult P a) := by
  classical
  unfold vanishingMult
  split_ifs
  exacts [vanishesToOrder_zero P a,
    Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (vanishesToOrder_zero P a)]

/-- Characterization of `vanishingMult` for nonzero polynomials: `m ≤ vanishingMult P a` if and
only if `P` vanishes to order `m` at `a`. -/
theorem le_vanishingMult_iff {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) (m : ℕ) :
    m ≤ vanishingMult P a ↔ VanishesToOrder P a m := by
  classical
  constructor
  · exact fun hle => vanishesToOrder_mono hle (vanishesToOrder_vanishingMult P a)
  · intro hvan
    have hm : m ≤ P.totalDegree := by
      by_contra hgt
      exact not_vanishesToOrder_succ_totalDegree hP a (vanishesToOrder_mono (by omega) hvan)
    simp only [vanishingMult, ite_eq_right hP]
    exact Nat.le_findGreatest hm hvan

/-- Every nonzero polynomial has a nonvanishing Hasse derivative of order equal to its vanishing
multiplicity at `a`. -/
theorem exists_eval_mvHasseDeriv_ne_zero {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) :
    ∃ α : σ →₀ ℕ, α.sum (fun _ k => k) = vanishingMult P a ∧
      MvPolynomial.eval a (mvHasseDeriv α P) ≠ 0 := by
  have hnot : ¬ VanishesToOrder P a (vanishingMult P a + 1) := fun hvan => by
    have hle := (le_vanishingMult_iff hP a (vanishingMult P a + 1)).mpr hvan
    omega
  unfold VanishesToOrder at hnot
  push Not at hnot
  obtain ⟨α, hlt, hne⟩ := hnot
  refine ⟨α, ?_, hne⟩
  by_contra hne_deg
  exact hne (vanishesToOrder_vanishingMult P a α (by omega))

/-- Taking the `α`-th Hasse derivative drops vanishing multiplicity by at most `|α|`. -/
theorem vanishingMult_mvHasseDeriv_ge {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} {a : σ → R} {α : σ →₀ ℕ} (hα : mvHasseDeriv α P ≠ 0) :
    vanishingMult P a - α.sum (fun _ k => k) ≤ vanishingMult (mvHasseDeriv α P) a := by
  rw [le_vanishingMult_iff hα]
  exact vanishesToOrder_mvHasseDeriv (vanishesToOrder_vanishingMult P a) α

private theorem taylor_aeval_eq_aeval_shift {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (C : σ → Polynomial R) (t₀ : R) :
    Polynomial.taylor t₀ (MvPolynomial.aeval C P) =
      MvPolynomial.aeval (fun i => Polynomial.taylor t₀ (C i) - Polynomial.C ((C i).eval t₀))
        (MvPolynomial.shift (fun i => (C i).eval t₀) P) := by
  change ((Polynomial.taylorAlgHom t₀).comp (MvPolynomial.aeval C)) P =
    ((MvPolynomial.aeval fun i => Polynomial.taylor t₀ (C i) - Polynomial.C ((C i).eval t₀)).comp
      (MvPolynomial.shift fun i => (C i).eval t₀)) P
  congr 1
  ext i
  simp [MvPolynomial.shift_X]

/-- Polynomial curve multiplicity lemma: if `P` vanishes to order `m` at `C(t₀)`, then
`(X - C t₀) ^ m` divides `aeval C P`. -/
theorem pow_X_sub_C_dvd_aeval_of_vanishesToOrder {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (C : σ → Polynomial R) (t₀ : R) {m : ℕ}
    (hvan : VanishesToOrder P (fun i => (C i).eval t₀) m) :
    (Polynomial.X - Polynomial.C t₀) ^ m ∣ MvPolynomial.aeval C P := by
  classical
  have hdvd_X : Polynomial.X ^ m ∣ Polynomial.taylor t₀ (MvPolynomial.aeval C P) := by
    rw [taylor_aeval_eq_aeval_shift, (MvPolynomial.shift (fun i => (C i).eval t₀) P).as_sum,
      map_sum]
    refine Finset.dvd_sum fun α hα => ?_
    have hα_ge : m ≤ α.sum (fun _ k => k) := by
      by_contra hlt
      exact MvPolynomial.mem_support_iff.mp hα
        ((coeff_shift_eq_eval_mvHasseDeriv _ _ _).trans (hvan α (Nat.lt_of_not_ge hlt)))
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    refine dvd_mul_of_dvd_right ((pow_dvd_pow Polynomial.X hα_ge).trans ?_) _
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    exact pow_dvd_pow_of_dvd (Cslib.AffineTaylor.X_dvd_taylor_sub_C_eval t₀ (C i)) (α i)
  obtain ⟨q, hq⟩ := hdvd_X
  refine ⟨Polynomial.taylor (-t₀) q, ?_⟩
  simpa only [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
    Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X, map_neg,
    ← sub_eq_add_neg] using congrArg (Polynomial.taylor (-t₀)) hq

/-- Along any polynomial curve `C` with `aeval C P ≠ 0`, the vanishing multiplicity of `P` at
`C(t₀)` is bounded by the univariate root multiplicity of `aeval C P` at `t₀`. -/
theorem vanishingMult_le_rootMultiplicity_aeval {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (C : σ → Polynomial R) (t₀ : R) (hC : MvPolynomial.aeval C P ≠ 0) :
    vanishingMult P (fun i => (C i).eval t₀) ≤ (MvPolynomial.aeval C P).rootMultiplicity t₀ := by
  rw [Polynomial.le_rootMultiplicity_iff hC]
  exact pow_X_sub_C_dvd_aeval_of_vanishesToOrder P C t₀
    (vanishesToOrder_vanishingMult P (fun i => (C i).eval t₀))

end VanishingMult

/-! ### 2. Extended Schwartz–Zippel with multiplicities -/

section ExtendedSchwartzZippel

private theorem lastVariableEquiv_coeff_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (Q : MvPolynomial (Fin (n + 1)) R) (j : ℕ) (δ' : Fin n →₀ ℕ) :
    ((MvPolynomial.lastVariableEquiv R n Q).coeff j).coeff δ' =
      Q.coeff (δ'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) j) := by
  classical
  rw [Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have hlast : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
      simp [Fin.range_castSucc]
    simp [Finsupp.mapDomain_of_notMem_range _ _ hlast]
  · simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k),
      Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]

private theorem lastVariableEquiv_mvHasseDeriv_castSucc {R : Type*} [CommSemiring R] {n : ℕ}
    (α' : Fin n →₀ ℕ) (P : MvPolynomial (Fin (n + 1)) R) (j : ℕ) :
    (MvPolynomial.lastVariableEquiv R n
        (mvHasseDeriv (α'.mapDomain Fin.castSucc) P)).coeff j =
      mvHasseDeriv α' ((MvPolynomial.lastVariableEquiv R n P).coeff j) := by
  classical
  ext γ'
  rw [coeff_mvHasseDeriv, lastVariableEquiv_coeff_coeff, lastVariableEquiv_coeff_coeff,
    coeff_mvHasseDeriv, Finsupp.mapDomain_add, add_right_comm]
  congr 2
  rw [show (α'.mapDomain Fin.castSucc).support = α'.support.map Fin.castSuccEmb from
      Finsupp.support_mapDomain_embedding Fin.castSuccEmb α', Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.castSuccEmb_apply, add_apply,
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero,
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]

private theorem totalDegree_leadingCoeff_lastVariableEquiv_add_le {R : Type*} [CommSemiring R]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R) :
    (MvPolynomial.lastVariableEquiv R n P).leadingCoeff.totalDegree +
      (MvPolynomial.lastVariableEquiv R n P).natDegree ≤ P.totalDegree := by
  classical
  set q := MvPolynomial.lastVariableEquiv R n P
  set d := q.natDegree
  by_cases hq : q = 0
  · simp [d, hq]
  · obtain ⟨δ', hδ'⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hsup : ∀ β' ∈ q.leadingCoeff.support, β'.sum (fun _ k => k) + d ≤ P.totalDegree := by
      intro β' hβ'
      have hne : P.coeff (β'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) d) ≠ 0 := by
        rw [← lastVariableEquiv_coeff_coeff P d β']
        exact MvPolynomial.mem_support_iff.mp hβ'
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at hle
      exact hle
    have htd : q.leadingCoeff.totalDegree ≤ P.totalDegree - d :=
      Finset.sup_le fun β' hβ' => Nat.le_sub_of_add_le (hsup β' hβ')
    have hd_le : d ≤ P.totalDegree := (Nat.le_add_left d _).trans (hsup δ' hδ')
    omega

private theorem sum_vanishingMult_fiber_le {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    {P : MvPolynomial (Fin (m + 1)) R}
    (hlead_ne : (MvPolynomial.lastVariableEquiv R m P).leadingCoeff ≠ 0)
    (S : Finset R) (a' : Fin m → R) :
    ∑ b ∈ S, vanishingMult P (Fin.snoc a' b) ≤
      S.card * vanishingMult (MvPolynomial.lastVariableEquiv R m P).leadingCoeff a' +
        (MvPolynomial.lastVariableEquiv R m P).natDegree := by
  classical
  set q := MvPolynomial.lastVariableEquiv R m P
  obtain ⟨α', hα'_deg, hα'_ne⟩ := exists_eval_mvHasseDeriv_ne_zero hlead_ne a'
  set Q : MvPolynomial (Fin (m + 1)) R := mvHasseDeriv (α'.mapDomain Fin.castSucc) P
  set g : Polynomial R := (MvPolynomial.lastVariableEquiv R m Q).map (MvPolynomial.eval a')
  have hg_coeff : ∀ j, g.coeff j = MvPolynomial.eval a' (mvHasseDeriv α' (q.coeff j)) := fun j => by
    rw [Polynomial.coeff_map, lastVariableEquiv_mvHasseDeriv_castSucc]
  have hg_ne : g ≠ 0 := fun h0 => hα'_ne (by
    rw [Polynomial.leadingCoeff, ← hg_coeff, h0, Polynomial.coeff_zero])
  have hg_deg : g.natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hg_coeff j, Polynomial.coeff_eq_zero_of_natDegree_lt hj, mvHasseDeriv_zero, map_zero]
  have hQ_ne : Q ≠ 0 := fun h0 => hg_ne (by simp [g, h0])
  set C : Fin (m + 1) → Polynomial R :=
    Fin.snoc (fun i : Fin m => Polynomial.C (a' i)) Polynomial.X
  have hg_eq : g = MvPolynomial.aeval C Q :=
    RingHom.congr_fun
      (show (Polynomial.mapRingHom (MvPolynomial.eval a')).comp
          (MvPolynomial.lastVariableEquiv R m).toRingHom = (MvPolynomial.aeval C).toRingHom from
        MvPolynomial.ringHom_ext (fun _ => by simp) fun i =>
          Fin.lastCases (by simp [C]) (fun _ => by simp [C]) i) Q
  have hα_sum : (α'.mapDomain Fin.castSucc).sum (fun _ k => k) = vanishingMult q.leadingCoeff a' :=
    (Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl).trans hα'_deg
  have hpt : ∀ b ∈ S,
      vanishingMult P (Fin.snoc a' b) ≤ vanishingMult q.leadingCoeff a' + g.rootMultiplicity b := by
    intro b _
    have h1 : vanishingMult P (Fin.snoc a' b) - vanishingMult q.leadingCoeff a' ≤
        vanishingMult Q (Fin.snoc a' b) :=
      hα_sum ▸ vanishingMult_mvHasseDeriv_ge (a := Fin.snoc a' b) hQ_ne
    have hCev : (fun i => (C i).eval b) = Fin.snoc a' b := funext fun i =>
      Fin.lastCases (by simp [C]) (fun _ => by simp [C]) i
    have h2 : vanishingMult Q (Fin.snoc a' b) ≤ g.rootMultiplicity b := by
      simpa only [hCev, ← hg_eq] using
        vanishingMult_le_rootMultiplicity_aeval Q C b (hg_eq ▸ hg_ne)
    omega
  calc
    ∑ b ∈ S, vanishingMult P (Fin.snoc a' b)
        ≤ ∑ b ∈ S, (vanishingMult q.leadingCoeff a' + g.rootMultiplicity b) := Finset.sum_le_sum hpt
    _ = S.card * vanishingMult q.leadingCoeff a' + ∑ b ∈ S, g.rootMultiplicity b := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ S.card * vanishingMult q.leadingCoeff a' + q.natDegree :=
      Nat.add_le_add_left
        ((Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree g S).trans hg_deg) _

/-- **Extended Schwartz–Zippel lemma with multiplicities** ([DvirKoppartySarafSudan2013];
extending [Schwartz1980] and [Zippel1979]): over any integral domain `R`, the sum of vanishing
multiplicities of a nonzero polynomial `P` over a finite grid `S ^ n` is at most
`P.totalDegree * S.card ^ (n - 1)`. -/
theorem sum_vanishingMult_piFinset_le {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (S : Finset R) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n => S), vanishingMult P a ≤
      P.totalDegree * S.card ^ (n - 1) := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    set q := MvPolynomial.lastVariableEquiv R m P
    have hq_ne : q ≠ 0 := fun h0 =>
      hP ((MvPolynomial.lastVariableEquiv R m).injective (by simpa [q] using h0))
    have hlead_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hlead_bound : S.card *
        (∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), vanishingMult q.leadingCoeff a') ≤
        q.leadingCoeff.totalDegree * S.card ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h0 : ∀ a' : Fin 0 → R, vanishingMult q.leadingCoeff a' = 0 := fun a' =>
          Nat.le_zero.mp ((vanishingMult_le_totalDegree _ _).trans (Finset.sup_le fun s _ => by
            simp [Finsupp.sum_fintype]))
        simp [h0]
      · calc
          S.card * ∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), vanishingMult q.leadingCoeff a'
              ≤ S.card * (q.leadingCoeff.totalDegree * S.card ^ (m - 1)) :=
            Nat.mul_le_mul_left _ (ih hm hlead_ne)
          _ = q.leadingCoeff.totalDegree * S.card ^ m := by
            rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]
    rw [Cslib.ForMathlib.Fin.sum_piFinset_const_snoc, Finset.sum_comm, Nat.add_sub_cancel]
    calc
      ∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), ∑ b ∈ S, vanishingMult P (Fin.snoc a' b)
          ≤ ∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S),
              (S.card * vanishingMult q.leadingCoeff a' + q.natDegree) :=
        Finset.sum_le_sum fun a' _ => sum_vanishingMult_fiber_le hlead_ne S a'
      _ = S.card * (∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), vanishingMult q.leadingCoeff a') +
            q.natDegree * S.card ^ m := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Fintype.card_piFinset_const,
          smul_eq_mul, mul_comm (S.card ^ m)]
      _ ≤ (q.leadingCoeff.totalDegree + q.natDegree) * S.card ^ m := by
        rw [add_mul]
        exact Nat.add_le_add_right hlead_bound _
      _ ≤ P.totalDegree * S.card ^ m :=
        Nat.mul_le_mul_right _ (totalDegree_leadingCoeff_lastVariableEquiv_add_le P)

end ExtendedSchwartzZippel

/-! ### 3. Multiplicity interpolation via linear algebra -/

section Interpolation

/-- **Multiplicity interpolation lemma**: whenever `K.card * Nat.choose (m + n - 1) n < Nat.choose
(d + n) n`, there exists a nonzero polynomial of total degree at most `d` vanishing to order `m` at
every point of `K`. -/
theorem exists_ne_zero_forall_vanishesToOrder {F : Type*} [Field F] {n d m : ℕ} (hn : 1 ≤ n)
    (K : Finset (Fin n → F))
    (hcard : K.card * Nat.choose (m + n - 1) n < Nat.choose (d + n) n) :
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ a ∈ K, VanishesToOrder P a m := by
  classical
  cases m with
  | zero => exact ⟨1, one_ne_zero, by simp, fun a _ => vanishesToOrder_zero 1 a⟩
  | succ m' =>
    let eExps : {α : Fin n →₀ ℕ // α.sum (fun _ k => k) ≤ m'} ≃ Sym (Option (Fin n)) m' :=
      ((Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).subtypeEquiv
        (fun f => by simp [Finsupp.sum_fintype])).trans (boundedExpEquivSym (Fin n) m')
    let _ : Fintype {α : Fin n →₀ ℕ // α.sum (fun _ k => k) ≤ m'} := Fintype.ofEquiv _ eExps.symm
    let evalMap : MvPolynomial.restrictTotalDegree (Fin n) F d →ₗ[F]
        ({a : Fin n → F // a ∈ K} × {α : Fin n →₀ ℕ // α.sum (fun _ k => k) ≤ m'}) → F :=
      { toFun := fun P p => MvPolynomial.eval p.1.val (mvHasseDeriv p.2.val P.val)
        map_add' := fun _ _ => funext fun _ => by
          rw [Submodule.coe_add, mvHasseDeriv_add, map_add]
          rfl
        map_smul' := fun _ _ => funext fun _ => by
          rw [SetLike.val_smul, mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul,
            MvPolynomial.eval_C]
          rfl }
    have hker : LinearMap.ker evalMap ≠ ⊥ := fun hbot => by
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      rw [finrank_restrictTotalDegree, Module.finrank_fintype_fun_eq_card,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_congr eExps, card_sym_option,
        Fintype.card_fin] at hle
      rw [show m' + 1 + n - 1 = m' + n by omega] at hcard
      omega
    obtain ⟨P, hP_mem, hP_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨P.val, Subtype.coe_ne_coe.mpr hP_ne,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.property, fun a ha α hα =>
        congrFun (LinearMap.mem_ker.mp hP_mem) (⟨a, ha⟩, ⟨α, Nat.lt_succ_iff.mp hα⟩)⟩

end Interpolation

end Cslib.Combinatorics.Kakeya
