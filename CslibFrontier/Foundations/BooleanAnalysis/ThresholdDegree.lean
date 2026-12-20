/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.BooleanAnalysis.ParityPTF
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean threshold degree, dual polynomials, and orbit symmetrization

This module provides a foundational API for the *threshold degree* (also called *sign
degree*) of Boolean functions on the finite cube `ι → Bool`, complete linear-programming dual
polynomial characterizations for both threshold degree and approximate degree, and generalized
group/orbit symmetrization [MinskyPapert1969], [ODonnell2014], [NisanSzegedy1994],
[BuhrmanDeWolf2002], [Sherstov2011PatternMatrix].

## Overview

1. **Threshold degree (`Cslib.BooleanAnalysis.thresholdDegree`):** Defined directly over the
   canonical `Cslib.BitString.IsPTF` predicate as `sInf {k | IsPTF k f}`. Establishes attainment
   (`isPTF_thresholdDegree`), monotonicity characterization (`thresholdDegree_le_iff`,
   `lt_thresholdDegree_iff`), invariance under output negation, input negation, and coordinate
   reindexing, non-increase under coordinate restrictions, exact values for constants, parities,
   literals, thresholds, conjunctions, disjunctions, and majority, bridges to
   `Cslib.QueryComplexity.degree` (`thresholdDegree_le_degree`) and
   `Cslib.QueryComplexity.approxDegree` (`thresholdDegree_le_approxDegree` for `ε < 1 / 2`), and
   equivalence with `Cslib.BitString.signRound` (both nowhere-vanishing and zeros-allowed).
2. **Dual polynomial LP certificates (`HasPureHighDegree`, `HasSignDual`, `HasApproxDual`):**
   * *Sign-degree duality (Gordan / Hahn–Banach):* `d < thresholdDegree f ↔ ∃ ψ, HasSignDual d f ψ`
     (`lt_thresholdDegree_iff_exists_hasSignDual`), recovering `parity` via the explicit dual
     `χ_univ` (`hasSignDual_parity`).
   * *Approximate-degree duality (Hahn–Banach):* matching `QueryComplexity.approxDegree`'s
     `{0, 1}` normalization (`bitVal ℝ`), proves both soundness and completeness
     `d < approxDegree ε f ↔ ∃ ψ, HasApproxDual (ε : ℝ) d f ψ`
     (`lt_approxDegree_iff_exists_hasApproxDual`), together with `ℓ¹`-unit normalization
     (`HasApproxDual.exists_norm_one`) and the sign-dual implication for `ε < 1 / 2`
     (`HasSignDual.hasApproxDual`).
3. **Generalized group / orbit symmetrization (`orbitAverage`, `symmetrize`):** Averaging any real
   function `p : (ι → Bool) → ℝ` over a subgroup `G ≤ Equiv.Perm ι` preserves Fourier degree `≤ d`,
   `HasPureHighDegree d`, `IsPTF d f`, uniform `ℓ^∞` approximation error (in both `{0, 1}` and
   `{±1}` encodings), `HasSignDual d f`, and `HasApproxDual ε d f` whenever `f` is `G`-invariant.
   Specializing to `⊤ : Subgroup (Equiv.Perm (Fin n))` yields weight-dependent witnesses achieving
   `thresholdDegree f`, `approxDegree ε f`, and both dual certificates for every symmetric
   `f : BooleanFunction n`.

## Main definitions

* `Cslib.BooleanAnalysis.thresholdDegree`: the least degree `k` such that `IsPTF k f`.
* `Cslib.BooleanAnalysis.HasPureHighDegree`: vanishing of all Fourier coefficients of degree `≤ d`.
* `Cslib.BooleanAnalysis.HasSignDual`: sign-degree (PTF) dual polynomial certificate.
* `Cslib.BooleanAnalysis.HasApproxDual`: `ε`-approximate-degree dual polynomial certificate in
  `bitVal ℝ` normalization matching `Cslib.QueryComplexity.approxDegree`.
* `Cslib.BooleanAnalysis.orbitAverage`: average of a real cube function over a subgroup of
  coordinate permutations.
* `Cslib.BooleanAnalysis.symmetrize`: full-symmetric-group orbit average over `Equiv.Perm ι`.

## Main results

* `Cslib.BooleanAnalysis.isPTF_thresholdDegree`, `Cslib.BooleanAnalysis.thresholdDegree_le_iff`,
  `Cslib.BooleanAnalysis.lt_thresholdDegree_iff`: characterization of `thresholdDegree`.
* `Cslib.BooleanAnalysis.thresholdDegree_eq_zero_iff`, `Cslib.BooleanAnalysis.thresholdDegree_not`,
  `Cslib.BooleanAnalysis.thresholdDegree_comp_not`,
  `Cslib.BooleanAnalysis.thresholdDegree_comp_equiv`,
  `Cslib.BooleanAnalysis.thresholdDegree_le_of_restriction`: algebraic invariance and restrictions.
* `Cslib.BooleanAnalysis.thresholdDegree_parityOn`, `Cslib.BooleanAnalysis.thresholdDegree_parity`,
  `Cslib.BooleanAnalysis.thresholdDegree_threshold_eq_one`,
  `Cslib.BooleanAnalysis.thresholdDegree_and_eq_one`,
  `Cslib.BooleanAnalysis.thresholdDegree_or_eq_one`,
  `Cslib.BooleanAnalysis.thresholdDegree_xor_eq_one`: exact threshold degrees.
* `Cslib.BooleanAnalysis.thresholdDegree_le_degree`,
  `Cslib.BooleanAnalysis.thresholdDegree_le_approxDegree`,
  `Cslib.BooleanAnalysis.isPTF_iff_exists_signRound`,
  `Cslib.BooleanAnalysis.isPTF_iff_exists_signRound_weak`: bridges to `degree`, `approxDegree`,
  and `signRound`.
* `Cslib.BooleanAnalysis.lt_thresholdDegree_iff_exists_hasSignDual`: complete Gordan / Hahn–Banach
  LP duality for `thresholdDegree`.
* `Cslib.BooleanAnalysis.lt_approxDegree_iff_exists_hasApproxDual`: complete Hahn–Banach LP duality
  for `approxDegree`.
* `Cslib.BooleanAnalysis.fourierCoeff_orbitAverage`,
  `Cslib.BooleanAnalysis.orbitAverage_mem_lowDegree`,
  `Cslib.BooleanAnalysis.HasSignDual.orbitAverage`,
  `Cslib.BooleanAnalysis.HasApproxDual.orbitAverage`: orbit symmetrization laws.
* `Cslib.BooleanAnalysis.exists_symmetric_ptf_thresholdDegree`,
  `Cslib.BooleanAnalysis.exists_symmetric_approx_approxDegree`,
  `Cslib.BooleanAnalysis.exists_symmetric_hasSignDual_of_lt_thresholdDegree`,
  `Cslib.BooleanAnalysis.exists_symmetric_hasApproxDual_of_lt_approxDegree`: symmetric primal and
  dual witnesses for symmetric Boolean functions.


## References

* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
-/

public section

namespace Cslib.BooleanAnalysis

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators NNReal Pointwise

/-! ### Section 1: Threshold degree (`thresholdDegree`) -/

section ThresholdDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *threshold degree* (or *sign degree*) of a Boolean function `f : (ι → Bool) → Bool`: the
least `k : ℕ` such that `f` is a polynomial threshold function of degree at most `k`
(`Cslib.BitString.IsPTF k f`) [O'Donnell, Definition 5.4][ODonnell2014]. -/
noncomputable def thresholdDegree (f : (ι → Bool) → Bool) : ℕ :=
  sInf {k | IsPTF k f}

/-- Every Boolean function is a polynomial threshold function of degree `thresholdDegree f`. -/
theorem isPTF_thresholdDegree (f : (ι → Bool) → Bool) : IsPTF (thresholdDegree f) f :=
  Nat.sInf_mem (s := {k | IsPTF k f}) ⟨Fintype.card ι, isPTF_card f⟩

/-- Any degree-`d` PTF witness bounds `thresholdDegree f` above by `d`. -/
theorem thresholdDegree_le_of_isPTF {d : ℕ} {f : (ι → Bool) → Bool} (h : IsPTF d f) :
    thresholdDegree f ≤ d :=
  Nat.sInf_le h

/-- `thresholdDegree f ≤ d` if and only if `f` is a polynomial threshold function of degree at most
`d`. -/
theorem thresholdDegree_le_iff {d : ℕ} {f : (ι → Bool) → Bool} :
    thresholdDegree f ≤ d ↔ IsPTF d f :=
  ⟨fun h => (isPTF_thresholdDegree f).mono h, thresholdDegree_le_of_isPTF⟩

/-- `d < thresholdDegree f` if and only if `f` is not a polynomial threshold function of degree at
most `d`. -/
theorem lt_thresholdDegree_iff {d : ℕ} {f : (ι → Bool) → Bool} :
    d < thresholdDegree f ↔ ¬ IsPTF d f := by
  rw [← not_le, thresholdDegree_le_iff]

/-- Every Boolean function on `ι` has threshold degree at most `Fintype.card ι`. -/
theorem thresholdDegree_le_card (f : (ι → Bool) → Bool) :
    thresholdDegree f ≤ Fintype.card ι :=
  thresholdDegree_le_of_isPTF (isPTF_card f)

/-- A constant Boolean function has threshold degree `0`. -/
theorem thresholdDegree_const (b : Bool) : thresholdDegree (fun _ : ι → Bool => b) = 0 :=
  Nat.le_zero.1 <| thresholdDegree_le_iff.2 <| isPTF_iff.2 ⟨fun _ => signVal b,
    fun S hS => by rw [fourierCoeff_const, ite_eq_right (card_pos.1 hS).ne_empty],
    fun _ => (signVal_mul_self b).symm ▸ one_pos⟩

/-- A Boolean function has threshold degree `0` if and only if it is constant. -/
theorem thresholdDegree_eq_zero_iff {f : (ι → Bool) → Bool} :
    thresholdDegree f = 0 ↔ ∃ b : Bool, ∀ x, f x = b := by
  constructor
  · intro h0
    obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 (h0 ▸ isPTF_thresholdDegree f)
    have hpconst (x : ι → Bool) : p x = fourierCoeff p ∅ := by
      rw [← sum_fourierCoeff_mul_chi p x, sum_eq_single (∅ : Finset ι)
          (fun S _ hSne => by rw [hpdeg S (card_pos.2 (ne_empty_iff_nonempty.1 hSne)), zero_mul])
          (fun h => absurd (mem_univ _) h), chi_empty, mul_one]
    refine ⟨f (fun _ => false), fun x => by_contra fun hne => ?_⟩
    have h0' := hpconst (fun _ => false) ▸ hpsign (fun _ => false)
    have hx' := hpconst x ▸ hpsign x
    rw [Bool.eq_not_of_ne hne, signVal_not, neg_mul] at hx'
    linarith
  · rintro ⟨b, hb⟩
    exact funext hb ▸ thresholdDegree_const b

/-- Output negation preserves `thresholdDegree`. -/
theorem thresholdDegree_not (f : (ι → Bool) → Bool) :
    thresholdDegree (fun x => !f x) = thresholdDegree f :=
  le_antisymm (thresholdDegree_le_iff.2 (isPTF_thresholdDegree f).not) <| by
    simpa only [Bool.not_not] using
      thresholdDegree_le_iff.2 (isPTF_thresholdDegree fun x => !f x).not

/-- Complementing every input bit preserves `thresholdDegree`. -/
theorem thresholdDegree_comp_not (f : (ι → Bool) → Bool) :
    thresholdDegree (fun x => f fun i => !x i) = thresholdDegree f := by
  have step (g : (ι → Bool) → Bool) :
      thresholdDegree (fun x => g fun i => !x i) ≤ thresholdDegree g := by
    have h : (fun x : ι → Bool => g fun i => !x i) =
        fun x => g ((fun _ => true) + fun i => x (id i)) :=
      funext fun x => congrArg g (funext fun i => by simp [Bool.add_eq_xor])
    exact h ▸ thresholdDegree_le_of_isPTF
      ((isPTF_thresholdDegree g).comp_add_comp (fun _ => true) id)
  exact le_antisymm (step f) (by simpa only [Bool.not_not] using step fun x => f fun i => !x i)

/-- Identifying or pulling back input coordinates along any map `π : ι' → ι` does not increase
`thresholdDegree`. -/
theorem thresholdDegree_comp_le {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (π : ι' → ι)
    (f : (ι' → Bool) → Bool) :
    thresholdDegree (fun x : ι → Bool => f (x ∘ π)) ≤ thresholdDegree f :=
  thresholdDegree_le_of_isPTF <| by
    simpa only [zero_add, Function.comp_def] using (isPTF_thresholdDegree f).comp_add_comp 0 π

/-- Reindexing coordinates along a bijection `e : ι' ≃ ι` preserves `thresholdDegree`. -/
theorem thresholdDegree_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (f : (ι' → Bool) → Bool) :
    thresholdDegree (fun x : ι → Bool => f (x ∘ e)) = thresholdDegree f :=
  le_antisymm (thresholdDegree_comp_le e f) <| by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
      thresholdDegree_comp_le e.symm (fun x : ι → Bool => f (x ∘ e))

/-- Fixing the coordinates outside a set `J` to `z` cannot increase `thresholdDegree`. -/
theorem thresholdDegree_piecewise_le (f : (ι → Bool) → Bool) (J : Finset ι) (z : ι → Bool) :
    thresholdDegree (fun x => f (J.piecewise x z)) ≤ thresholdDegree f := by
  obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 (isPTF_thresholdDegree f)
  exact thresholdDegree_le_of_isPTF <| isPTF_iff.2 ⟨fun x => p (J.piecewise x z),
    mem_lowDegree_iff_fourierCoeff_eq_zero.1 <| by
      simpa only [piecewise_compl] using
        piecewise_mem_lowDegree (mem_lowDegree_iff_fourierCoeff_eq_zero.2 hpdeg) Jᶜ z,
    fun x => hpsign _⟩

/-- Fixing coordinate `i` to `b` does not increase `thresholdDegree`. -/
theorem thresholdDegree_le_of_restriction (f : (ι → Bool) → Bool) (i : ι) (b : Bool) :
    thresholdDegree (fun x => f (Function.update x i b)) ≤ thresholdDegree f := by
  have hfun : (fun x : ι → Bool => f (Function.update x i b)) =
      fun x => f ((univ.erase i).piecewise x (fun _ => b)) :=
    funext fun x => congrArg f (funext fun j => by
      by_cases hji : j = i <;> simp [hji, Finset.piecewise])
  exact hfun ▸ thresholdDegree_piecewise_le f (univ.erase i) (fun _ => b)

/-! ### Exact values for canonical Boolean functions -/

/-- `parityOn S` has exact threshold degree `#S`. -/
theorem thresholdDegree_parityOn (S : Finset ι) : thresholdDegree (parityOn S) = #S :=
  le_antisymm (thresholdDegree_le_iff.2 (isPTF_parityOn_iff.2 le_rfl))
    (isPTF_parityOn_iff.1 (isPTF_thresholdDegree (parityOn S)))

/-- `parity n` has exact threshold degree `n`. -/
theorem thresholdDegree_parity (n : ℕ) : thresholdDegree (parity n) = n := by
  simpa only [parity, card_univ, Fintype.card_fin] using
    thresholdDegree_parityOn (univ : Finset (Fin n))

/-- Every threshold function `threshold n j` has threshold degree at most `1`. -/
theorem thresholdDegree_threshold_le_one (n j : ℕ) : thresholdDegree (threshold n j) ≤ 1 :=
  thresholdDegree_le_of_isPTF (isPTF_one_threshold n j)

/-- Every nontrivial threshold function `threshold n j` (`1 ≤ j ≤ n`) has threshold degree `1`. -/
theorem thresholdDegree_threshold_eq_one {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    thresholdDegree (threshold n j) = 1 := by
  refine le_antisymm (thresholdDegree_threshold_le_one n j) (Nat.pos_of_ne_zero fun h0 => ?_)
  obtain ⟨b, hb⟩ := thresholdDegree_eq_zero_iff.1 h0
  have hfalse : threshold n j (fun _ => false) = false := by
    rw [threshold_apply, show weight (fun _ : Fin n => false) = 0 by simp [weight]]
    exact decide_eq_false (by omega)
  have htrue : threshold n j (fun _ => true) = true := by
    rw [threshold_apply, show weight (fun _ : Fin n => true) = n by simp [weight]]
    exact decide_eq_true hjn
  exact Bool.false_ne_true (hfalse ▸ htrue ▸ (hb (fun _ => false)).trans (hb (fun _ => true)).symm)

/-- Conjunction `threshold n n` has threshold degree at most `1`. -/
theorem thresholdDegree_and_le_one (n : ℕ) : thresholdDegree (threshold n n) ≤ 1 :=
  thresholdDegree_threshold_le_one n n

/-- Conjunction `threshold n n` on `n ≥ 1` bits has exact threshold degree `1`. -/
theorem thresholdDegree_and_eq_one {n : ℕ} (hn : 1 ≤ n) : thresholdDegree (threshold n n) = 1 :=
  thresholdDegree_threshold_eq_one hn le_rfl

/-- Disjunction `threshold n 1` has threshold degree at most `1`. -/
theorem thresholdDegree_or_le_one (n : ℕ) : thresholdDegree (threshold n 1) ≤ 1 :=
  thresholdDegree_threshold_le_one n 1

/-- Disjunction `threshold n 1` on `n ≥ 1` bits has exact threshold degree `1`. -/
theorem thresholdDegree_or_eq_one {n : ℕ} (hn : 1 ≤ n) : thresholdDegree (threshold n 1) = 1 :=
  thresholdDegree_threshold_eq_one le_rfl hn

/-- Majority `majority n` has threshold degree at most `1`. -/
theorem thresholdDegree_majority_le_one (n : ℕ) : thresholdDegree (majority n) ≤ 1 :=
  thresholdDegree_threshold_le_one n ((n + 1) / 2)

/-- Majority `majority n` on `n ≥ 1` bits has exact threshold degree `1`. -/
theorem thresholdDegree_majority_eq_one {n : ℕ} (hn : 1 ≤ n) :
    thresholdDegree (majority n) = 1 :=
  thresholdDegree_threshold_eq_one (by omega) (by omega)

/-- Every literal `x ↦ b ^^ x i` has threshold degree at most `1`. -/
theorem thresholdDegree_xor_le_one (b : Bool) (i : ι) :
    thresholdDegree (fun x : ι → Bool => b ^^ x i) ≤ 1 :=
  thresholdDegree_le_of_isPTF (isPTF_one_xor b i)

/-- Every literal `x ↦ b ^^ x i` has exact threshold degree `1`. -/
theorem thresholdDegree_xor_eq_one (b : Bool) (i : ι) :
    thresholdDegree (fun x : ι → Bool => b ^^ x i) = 1 := by
  refine le_antisymm (thresholdDegree_xor_le_one b i) (Nat.pos_of_ne_zero fun h0 => ?_)
  obtain ⟨c, hc⟩ := thresholdDegree_eq_zero_iff.1 h0
  have h1 := hc (fun _ => false)
  have h2 := hc (fun _ => true)
  cases b <;> cases c <;> simp at h1 h2

/-! ### Bridges to `QueryComplexity.degree`, `QueryComplexity.approxDegree`, and `signRound` -/

/-- Threshold degree is at most exact polynomial degree: `thresholdDegree f ≤ degree f`. -/
theorem thresholdDegree_le_degree {n : ℕ} (f : BooleanFunction n) :
    thresholdDegree f ≤ degree f :=
  thresholdDegree_le_of_isPTF <| isPTF_iff.2 ⟨fun x => signVal (f x),
    totalDegree_le_iff_fourierCoeff_eq_zero.1 (degree_eq_totalDegree_signVal f).symm.le,
    fun x => (signVal_mul_self (f x)).symm ▸ one_pos⟩

/-- For any error budget `ε < 1 / 2`, threshold degree is at most `ε`-approximate degree:
`thresholdDegree f ≤ approxDegree ε f`. -/
theorem thresholdDegree_le_approxDegree {n : ℕ} {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    (f : BooleanFunction n) : thresholdDegree f ≤ approxDegree ε f := by
  obtain ⟨p, hp_mem, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  have hq_mem : 1 - (2 : ℝ) • p ∈ lowDegree ℝ (Fin n) (approxDegree ε f) :=
    one_sub_mem_lowDegree (Submodule.smul_mem _ (2 : ℝ) hp_mem)
  refine thresholdDegree_le_of_isPTF
    (isPTF_iff.2 ⟨1 - (2 : ℝ) • p, mem_lowDegree_iff_fourierCoeff_eq_zero.1 hq_mem, fun x => ?_⟩)
  have hdiff : signVal (f x) - (1 - (2 : ℝ) • p) x = 2 * (p x - bitVal ℝ (f x)) := by
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      signVal_eq_one_sub_two_mul_bitVal]
    ring
  have hprod := signVal_mul_le_abs (f x) (signVal (f x) - (1 - (2 : ℝ) • p) x)
  rw [mul_sub, signVal_mul_self, hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hprod
  linarith [hp_err x]

omit [Fintype ι] [DecidableEq ι] in
/-- Pointwise equivalence between strict sign agreement `0 < signVal (f x) * p x` and
nonvanishing `signRound` agreement (`p x ≠ 0 ∧ signRound p x = f x`). -/
theorem pos_signVal_mul_iff_signRound (f : (ι → Bool) → Bool) (p : (ι → Bool) → ℝ)
    (x : ι → Bool) : 0 < signVal (f x) * p x ↔ p x ≠ 0 ∧ signRound p x = f x := by
  cases hf : f x <;> simp only [signVal_false, signVal_true, one_mul, neg_one_mul, signRound_apply,
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  · exact ⟨fun h => ⟨h.ne', h.le⟩, fun ⟨hne, hle⟩ => lt_of_le_of_ne hle hne.symm⟩
  · exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨_, hlt⟩ => by linarith⟩

/-- Exact bridge between `IsPTF d f` and nowhere-vanishing `signRound` representations. -/
theorem isPTF_iff_exists_signRound {d : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF d f ↔ ∃ p : (ι → Bool) → ℝ,
      (∀ S : Finset ι, d < #S → fourierCoeff p S = 0) ∧
      (∀ x, p x ≠ 0) ∧ ∀ x, signRound p x = f x := by
  simp only [isPTF_iff, pos_signVal_mul_iff_signRound, forall_and]

/-- **O'Donnell zeros-allowed equivalence**: for degree bounds `d`, allowing `p` to vanish
(`signRound p x = false` when `p x = 0`) defines the exact same class as `IsPTF d f`, since adding
a small positive constant removes all zeros without altering signs or degree
[O'Donnell, Section 5.1][ODonnell2014]. -/
theorem isPTF_iff_exists_signRound_weak {d : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF d f ↔ ∃ p : (ι → Bool) → ℝ,
      (∀ S : Finset ι, d < #S → fourierCoeff p S = 0) ∧ ∀ x, signRound p x = f x := by
  constructor
  · intro hf
    obtain ⟨p, hpdeg, _, hpround⟩ := isPTF_iff_exists_signRound.1 hf
    exact ⟨p, hpdeg, hpround⟩
  · rintro ⟨p, hpdeg, hpround⟩
    let Sneg : Finset (ι → Bool) := univ.filter fun x => p x < 0
    have hshift (δ : ℝ) (hδpos : 0 < δ) (hδlt : ∀ x ∈ Sneg, δ < -p x) : IsPTF d f := by
      refine isPTF_iff.2 ⟨fun x => p x + δ, fun S hS => by
        rw [fourierCoeff_add, hpdeg S hS, fourierCoeff_const, zero_add,
          ite_eq_right (card_pos.1 (Nat.zero_lt_of_lt hS)).ne_empty], fun x => ?_⟩
      have hr := signRound_apply p x ▸ hpround x
      cases hf : f x
      · rw [hf, decide_eq_false_iff_not, not_lt] at hr
        rw [signVal_false, one_mul]
        linarith
      · rw [hf, decide_eq_true_eq] at hr
        have := hδlt x (mem_filter.2 ⟨mem_univ x, hr⟩)
        rw [signVal_true, neg_one_mul]
        linarith
    rcases Sneg.eq_empty_or_nonempty with hempty | hne
    · exact hshift 1 one_pos fun x hx => absurd (hempty ▸ hx) (notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := Sneg.exists_min_image (fun x => -p x) hne
      have hx₀lt : p x₀ < 0 := (mem_filter.1 hx₀).2
      exact hshift ((-p x₀) / 2) (by linarith) fun x hx => by linarith [hmin x hx]

end ThresholdDegree

/-! ### Section 2: Dual polynomial LP certificates (`HasPureHighDegree`, `HasSignDual`,
`HasApproxDual`) -/

section DualPolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ψ : (ι → Bool) → ℝ` has *pure high degree* strictly greater than `d`: every Fourier
coefficient of `ψ` on a set of size at most `d` vanishes. -/
def HasPureHighDegree (d : ℕ) (ψ : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι, #S ≤ d → fourierCoeff ψ S = 0

/-- Unfolding characterization of `HasPureHighDegree`. -/
theorem hasPureHighDegree_iff {d : ℕ} {ψ : (ι → Bool) → ℝ} :
    HasPureHighDegree d ψ ↔ ∀ S : Finset ι, #S ≤ d → fourierCoeff ψ S = 0 :=
  Iff.rfl

/-- Lowering the degree bound preserves `HasPureHighDegree`. -/
theorem HasPureHighDegree.anti {d d' : ℕ} {ψ : (ι → Bool) → ℝ} (hdd' : d' ≤ d)
    (hψ : HasPureHighDegree d ψ) : HasPureHighDegree d' ψ :=
  fun S hS => hψ S (hS.trans hdd')

/-- Pure high degree implies orthogonality to every function whose Fourier coefficients vanish
above degree `d`. -/
theorem HasPureHighDegree.expect_mul_eq_zero {d : ℕ} {ψ p : (ι → Bool) → ℝ}
    (hψ : HasPureHighDegree d ψ) (hp : ∀ S : Finset ι, d < #S → fourierCoeff p S = 0) :
    𝔼 x, ψ x * p x = 0 := by
  rw [expect_mul_eq_sum_fourierCoeff_mul]
  refine sum_eq_zero fun S _ => ?_
  rcases le_or_gt #S d with hle | hgt
  · rw [hψ S hle, zero_mul]
  · rw [hp S hgt, mul_zero]

/-- Sum form of pure-high-degree orthogonality against any function of Fourier degree at most
`d`. -/
theorem HasPureHighDegree.sum_mul_eq_zero {d : ℕ} {ψ p : (ι → Bool) → ℝ}
    (hψ : HasPureHighDegree d ψ) (hp : ∀ S : Finset ι, d < #S → fourierCoeff p S = 0) :
    ∑ x, ψ x * p x = 0 := by
  have h := hψ.expect_mul_eq_zero hp
  rw [expect_eq_sum_div_card, div_eq_zero_iff] at h
  exact h.resolve_right (Nat.cast_ne_zero.2 univ_nonempty.card_ne_zero)

/-- Pure high degree implies orthogonality to every `p ∈ lowDegree ℝ ι d`. -/
theorem HasPureHighDegree.sum_mul_eq_zero_of_mem_lowDegree {d : ℕ} {ψ p : (ι → Bool) → ℝ}
    (hψ : HasPureHighDegree d ψ) (hp : p ∈ lowDegree ℝ ι d) : ∑ x, ψ x * p x = 0 :=
  hψ.sum_mul_eq_zero (mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp)

/-- Pure high degree implies zero total sum `∑ x, ψ x = 0`. -/
theorem HasPureHighDegree.sum_eq_zero {d : ℕ} {ψ : (ι → Bool) → ℝ}
    (hψ : HasPureHighDegree d ψ) : ∑ x, ψ x = 0 := by
  simpa only [Pi.one_apply, mul_one] using
    hψ.sum_mul_eq_zero_of_mem_lowDegree (one_mem_lowDegree d)

/-- `ψ` has pure high degree `> d` if and only if `ψ` is orthogonal to `lowDegree ℝ ι d`. -/
theorem hasPureHighDegree_iff_forall_lowDegree_sum_mul_eq_zero {d : ℕ} {ψ : (ι → Bool) → ℝ} :
    HasPureHighDegree d ψ ↔ ∀ p ∈ lowDegree ℝ ι d, ∑ x, ψ x * p x = 0 :=
  ⟨fun hψ _ hp => hψ.sum_mul_eq_zero_of_mem_lowDegree hp, fun h S hS => by
    rw [fourierCoeff_eq_sum, h (chi ℝ S) (lowDegree_mono hS (chi_mem_lowDegree S)), zero_div]⟩

/-- A character `chi ℝ S` has pure high degree `> d` whenever `d < #S`. -/
theorem hasPureHighDegree_chi {S : Finset ι} {d : ℕ} (h : d < #S) :
    HasPureHighDegree d (chi ℝ S) := fun T hT => by
  rw [fourierCoeff_chi, ite_eq_right (ne_of_apply_ne Finset.card (by omega))]

/-- Pure high degree is closed under addition. -/
theorem HasPureHighDegree.add {d : ℕ} {ψ₁ ψ₂ : (ι → Bool) → ℝ}
    (h₁ : HasPureHighDegree d ψ₁) (h₂ : HasPureHighDegree d ψ₂) :
    HasPureHighDegree d (fun x => ψ₁ x + ψ₂ x) := fun S hS => by
  rw [fourierCoeff_add, h₁ S hS, h₂ S hS, add_zero]

/-- Pure high degree is closed under negation. -/
theorem HasPureHighDegree.neg {d : ℕ} {ψ : (ι → Bool) → ℝ} (hψ : HasPureHighDegree d ψ) :
    HasPureHighDegree d (fun x => -ψ x) := fun S hS => by
  simpa only [neg_one_mul, hψ S hS, mul_zero] using fourierCoeff_const_mul (-1 : ℝ) ψ S

/-- Pure high degree is closed under scalar multiplication. -/
theorem HasPureHighDegree.smul {d : ℕ} {ψ : (ι → Bool) → ℝ} (c : ℝ)
    (hψ : HasPureHighDegree d ψ) : HasPureHighDegree d (fun x => c * ψ x) := fun S hS => by
  rw [fourierCoeff_const_mul, hψ S hS, mul_zero]

/-- For a pure-high-degree function `ψ`, sign correlation is `-2` times `{0, 1}` correlation. -/
theorem HasPureHighDegree.sum_signVal_mul_eq_neg_two_mul_bitVal {d : ℕ}
    {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ} (hψ : HasPureHighDegree d ψ) :
    ∑ x, signVal (f x) * ψ x = -2 * ∑ x, bitVal ℝ (f x) * ψ x := by
  rw [← zero_add (-2 * _), ← hψ.sum_eq_zero]
  sum_ring [signVal_eq_one_sub_two_mul_bitVal]

/-! #### Sign-degree dual certificates (`HasSignDual`) -/

/-- `ψ` is a *sign-degree (PTF) dual polynomial* of degree `> d` for `f`: `ψ` has pure high degree
strictly greater than `d`, agrees weakly in sign with `signVal ∘ f` everywhere, and has strictly
positive total correlation `0 < ∑ x, signVal (f x) * ψ x`. -/
def HasSignDual (d : ℕ) (f : (ι → Bool) → Bool) (ψ : (ι → Bool) → ℝ) : Prop :=
  HasPureHighDegree d ψ ∧ (∀ x, 0 ≤ signVal (f x) * ψ x) ∧ 0 < ∑ x, signVal (f x) * ψ x

/-- Unfolding characterization of `HasSignDual`. -/
theorem hasSignDual_iff {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ} :
    HasSignDual d f ψ ↔
      HasPureHighDegree d ψ ∧ (∀ x, 0 ≤ signVal (f x) * ψ x) ∧ 0 < ∑ x, signVal (f x) * ψ x :=
  Iff.rfl

/-- Equivalent characterization of `HasSignDual` with existential strict positivity at a point. -/
theorem hasSignDual_iff_exists_pos {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ} :
    HasSignDual d f ψ ↔
      HasPureHighDegree d ψ ∧ (∀ x, 0 ≤ signVal (f x) * ψ x) ∧ ∃ x, 0 < signVal (f x) * ψ x :=
  ⟨fun ⟨hdeg, hnn, hpos⟩ => ⟨hdeg, hnn, by_contra fun hall => by
    push Not at hall
    linarith [sum_eq_zero (s := univ) fun x _ => le_antisymm (hall x) (hnn x)]⟩,
   fun ⟨hdeg, hnn, x₀, hx₀⟩ => ⟨hdeg, hnn, sum_pos' (fun x _ => hnn x) ⟨x₀, mem_univ x₀, hx₀⟩⟩⟩

/-- Extract pure high degree from `HasSignDual`. -/
theorem HasSignDual.pureHighDegree {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) : HasPureHighDegree d ψ :=
  h.1

/-- Extract pointwise sign nonnegativity from `HasSignDual`. -/
theorem HasSignDual.nonneg {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) (x : ι → Bool) : 0 ≤ signVal (f x) * ψ x :=
  h.2.1 x

/-- Extract strict positive correlation from `HasSignDual`. -/
theorem HasSignDual.sum_pos {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) : 0 < ∑ x, signVal (f x) * ψ x :=
  h.2.2

/-- A sign dual has at least one input with strictly positive product `signVal (f x) * ψ x`. -/
theorem HasSignDual.exists_pos {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) : ∃ x, 0 < signVal (f x) * ψ x :=
  (hasSignDual_iff_exists_pos.1 h).2.2

/-- For a sign dual `ψ`, `∑ x, |ψ x| = ∑ x, signVal (f x) * ψ x`. -/
theorem HasSignDual.sum_abs_eq {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) : ∑ x, |ψ x| = ∑ x, signVal (f x) * ψ x :=
  sum_congr rfl fun x _ => (signVal_mul_eq_abs h.nonneg x).symm

/-- **Sign-degree dual soundness**: a sign-degree dual polynomial of degree `> d` refutes
`IsPTF d f`. -/
theorem HasSignDual.not_isPTF {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) : ¬ IsPTF d f := by
  intro hptf
  obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 hptf
  have hprod (x : ι → Bool) : ψ x * p x = (signVal (f x) * ψ x) * (signVal (f x) * p x) := by
    linear_combination -(ψ x * p x) * signVal_mul_self (f x)
  obtain ⟨x₀, hx₀⟩ := h.exists_pos
  have hpos : 0 < ∑ x, ψ x * p x :=
    sum_pos' (fun x _ => hprod x ▸ mul_nonneg (h.nonneg x) (hpsign x).le)
      ⟨x₀, mem_univ x₀, hprod x₀ ▸ mul_pos hx₀ (hpsign x₀)⟩
  linarith [h.pureHighDegree.sum_mul_eq_zero hpdeg]

/-- **Sign-degree dual soundness (degree form)**: `HasSignDual d f ψ → d < thresholdDegree f`. -/
theorem HasSignDual.lt_thresholdDegree {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    (h : HasSignDual d f ψ) : d < thresholdDegree f :=
  lt_thresholdDegree_iff.2 h.not_isPTF

/-- Explicit 3-line sign-degree dual certificate for `parityOn S`: `ψ = chi ℝ S`. -/
theorem hasSignDual_parityOn {S : Finset ι} {d : ℕ} (h : d < #S) :
    HasSignDual d (parityOn S) (chi ℝ S) := by
  refine ⟨hasPureHighDegree_chi h, fun x => ?_, ?_⟩
  · rw [chi_eq_signVal_parityOn, signVal_mul_self]
    exact zero_le_one
  · simp only [chi_eq_signVal_parityOn, signVal_mul_self, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    positivity

/-- Explicit sign-degree dual certificate for `parity n`: `ψ = chi ℝ univ`. -/
theorem hasSignDual_parity {n d : ℕ} (h : d < n) : HasSignDual d (parity n) (chi ℝ univ) :=
  hasSignDual_parityOn (by simpa only [card_univ, Fintype.card_fin] using h)

/-! #### Hahn–Banach helpers shared by sign-degree and approximate-degree completeness -/

/-- Any continuous linear functional on `(ι → Bool) → ℝ` acts as inner product with its values on
standard basis indicators `Pi.single x 1`. -/
private theorem strongDual_apply_eq_sum (L : StrongDual ℝ ((ι → Bool) → ℝ))
    (g : (ι → Bool) → ℝ) : L g = ∑ x, g x * L (Pi.single x 1) := by
  conv_lhs => rw [show g = ∑ x : ι → Bool, g x • Pi.single x (1 : ℝ) from funext fun y => by
    simp [Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- A linear functional bounded above on every real multiple of `p` vanishes on `p`. -/
private theorem strongDual_eq_zero_of_forall_smul_le (L : StrongDual ℝ ((ι → Bool) → ℝ))
    {p : (ι → Bool) → ℝ} {u : ℝ} (h : ∀ t : ℝ, L (t • p) ≤ u) : L p = 0 := by
  by_contra hne
  have h1 := h ((u + 1) / L p)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
  linarith

/-- Dual cone of the open sign orthant: if `0 < ∑ x, ψ x * g x` for every `g` strictly agreeing
in sign with `f`, then `0 ≤ signVal (f x) * ψ x` for every `x`. -/
private theorem signVal_mul_nonneg_of_forall_signOrthant_pos {f : (ι → Bool) → Bool}
    {ψ : (ι → Bool) → ℝ}
    (hpos : ∀ g : (ι → Bool) → ℝ, (∀ x, 0 < signVal (f x) * g x) → 0 < ∑ x, ψ x * g x)
    (x₀ : ι → Bool) : 0 ≤ signVal (f x₀) * ψ x₀ := by
  by_contra hneg
  push Not at hneg
  let B : ℝ := ∑ x, |ψ x|
  let M : ℝ := (B + 1) / -(signVal (f x₀) * ψ x₀)
  have hMpos : 0 < M := div_pos (by positivity) (by linarith)
  let gM : (ι → Bool) → ℝ := fun x => if x = x₀ then M * signVal (f x₀) else signVal (f x)
  have hgM (x : ι → Bool) : 0 < signVal (f x) * gM x := by
    dsimp only [gM]
    split_ifs with hx
    · rw [hx, mul_left_comm, signVal_mul_self, mul_one]
      exact hMpos
    · exact (signVal_mul_self (f x)).symm ▸ one_pos
  have hsplit : ∑ x, ψ x * gM x =
      M * (signVal (f x₀) * ψ x₀) + ∑ x ∈ univ.erase x₀, signVal (f x) * ψ x := by
    rw [← add_sum_erase _ _ (mem_univ x₀)]
    congr 1
    · dsimp only [gM]
      rw [ite_eq_left rfl]
      ring
    · exact sum_congr rfl fun x hx => by
        dsimp only [gM]
        rw [ite_eq_right (mem_erase.1 hx).1, mul_comm]
  have hMval : M * (signVal (f x₀) * ψ x₀) = -(B + 1) := by
    dsimp only [M]
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
  have hrest : ∑ x ∈ univ.erase x₀, signVal (f x) * ψ x ≤ B :=
    (sum_le_sum fun x _ => signVal_mul_le_abs (f x) (ψ x)).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _)
  linarith [hpos gM hgM]

/-- **Sign-degree dual completeness (Gordan / Hahn–Banach)**: if `¬ IsPTF d f`, then there exists
a sign-degree dual polynomial `ψ` with `HasSignDual d f ψ`. -/
theorem exists_hasSignDual_of_not_isPTF {d : ℕ} {f : (ι → Bool) → Bool} (h : ¬ IsPTF d f) :
    ∃ ψ : (ι → Bool) → ℝ, HasSignDual d f ψ := by
  let C : Set ((ι → Bool) → ℝ) := {g | ∀ x, 0 < signVal (f x) * g x}
  have hC_conv : Convex ℝ C := fun g₁ hg₁ g₂ hg₂ a b ha hb hab x => by
    have hlin : signVal (f x) * (a • g₁ + b • g₂) x =
        a * (signVal (f x) * g₁ x) + b * (signVal (f x) * g₂ x) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    rcases ha.lt_or_eq with hap | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hap (hg₁ x)) (mul_nonneg hb (hg₂ x).le)
    · nlinarith [hg₂ x]
  have hC_open : IsOpen C := by
    rw [show C = ⋂ x : ι → Bool, (fun g : (ι → Bool) → ℝ => signVal (f x) * g x) ⁻¹' Set.Ioi 0
      from Set.ext fun g => by simp [C]]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_Ioi.preimage (continuous_const.mul (continuous_apply x))
  have hdisj : Disjoint C (lowDegree ℝ ι d : Set ((ι → Bool) → ℝ)) :=
    Set.disjoint_left.2 fun p hpC hpV =>
      h (isPTF_iff.2 ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.1 hpV, hpC⟩)
  obtain ⟨L, u, hLC, hLV⟩ :=
    geometric_hahn_banach_open hC_conv hC_open (lowDegree ℝ ι d).convex hdisj
  let ψ : (ι → Bool) → ℝ := fun x => -(L (Pi.single x 1))
  have hLsum (g : (ι → Bool) → ℝ) : ∑ x, ψ x * g x = -L g := by
    sum_ring [strongDual_apply_eq_sum L g, ψ]
  have hLzero (p : (ι → Bool) → ℝ) (hp : p ∈ lowDegree ℝ ι d) : L p = 0 :=
    neg_eq_zero.1 <| strongDual_eq_zero_of_forall_smul_le (-L) fun t =>
      neg_le_neg (hLV (t • p) (Submodule.smul_mem _ t hp))
  have hu : u ≤ 0 := map_zero L ▸ hLV 0 (lowDegree ℝ ι d).zero_mem
  have hCpos : ∀ g : (ι → Bool) → ℝ, (∀ x, 0 < signVal (f x) * g x) → 0 < ∑ x, ψ x * g x :=
    fun g hg => by linarith [hLsum g, hLC g hg]
  refine ⟨ψ, hasPureHighDegree_iff_forall_lowDegree_sum_mul_eq_zero.2 fun p hp => by
      rw [hLsum p, hLzero p hp, neg_zero],
    signVal_mul_nonneg_of_forall_signOrthant_pos hCpos, ?_⟩
  simpa only [mul_comm] using hCpos (fun x => signVal (f x)) fun x =>
    (signVal_mul_self (f x)).symm ▸ one_pos

/-- **Complete LP duality for threshold degree**: `d < thresholdDegree f` if and only if there
exists a sign-degree dual polynomial `ψ` with `HasSignDual d f ψ`. -/
theorem lt_thresholdDegree_iff_exists_hasSignDual {d : ℕ} {f : (ι → Bool) → Bool} :
    d < thresholdDegree f ↔ ∃ ψ : (ι → Bool) → ℝ, HasSignDual d f ψ :=
  ⟨fun h => exists_hasSignDual_of_not_isPTF (lt_thresholdDegree_iff.1 h),
    fun ⟨_, hψ⟩ => hψ.lt_thresholdDegree⟩

/-! #### Approximate-degree dual certificates (`HasApproxDual`) -/

/-- `ψ` is an *`ε`-approximate-degree dual polynomial* of degree `> d` for `f` (in the `{0, 1}`
normalization `bitVal ℝ` matching `Cslib.QueryComplexity.approxDegree`): `ψ` has pure high degree
`> d`, is nonzero (`0 < ∑ x, |ψ x|`), and correlates with `bitVal ℝ ∘ f` by strictly more than
`ε * ∑ x, |ψ x|`. -/
def HasApproxDual (ε : ℝ) (d : ℕ) (f : (ι → Bool) → Bool) (ψ : (ι → Bool) → ℝ) : Prop :=
  HasPureHighDegree d ψ ∧ 0 < ∑ x, |ψ x| ∧ ε * ∑ x, |ψ x| < ∑ x, bitVal ℝ (f x) * ψ x

/-- Unfolding characterization of `HasApproxDual`. -/
theorem hasApproxDual_iff {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ} :
    HasApproxDual ε d f ψ ↔
      HasPureHighDegree d ψ ∧ 0 < ∑ x, |ψ x| ∧ ε * ∑ x, |ψ x| < ∑ x, bitVal ℝ (f x) * ψ x :=
  Iff.rfl

/-- Extract pure high degree from `HasApproxDual`. -/
theorem HasApproxDual.pureHighDegree {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool}
    {ψ : (ι → Bool) → ℝ} (h : HasApproxDual ε d f ψ) : HasPureHighDegree d ψ :=
  h.1

/-- Extract strict `ℓ¹` positivity from `HasApproxDual`. -/
theorem HasApproxDual.sum_abs_pos {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool}
    {ψ : (ι → Bool) → ℝ} (h : HasApproxDual ε d f ψ) : 0 < ∑ x, |ψ x| :=
  h.2.1

/-- Extract strict correlation advantage from `HasApproxDual`. -/
theorem HasApproxDual.corr_gt {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool}
    {ψ : (ι → Bool) → ℝ} (h : HasApproxDual ε d f ψ) :
    ε * ∑ x, |ψ x| < ∑ x, bitVal ℝ (f x) * ψ x :=
  h.2.2

/-- Any `HasApproxDual` witness rescales to an `ℓ¹`-unit witness (`∑ x, |ψ' x| = 1`). -/
theorem HasApproxDual.exists_norm_one {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool}
    {ψ : (ι → Bool) → ℝ} (h : HasApproxDual ε d f ψ) :
    ∃ ψ' : (ι → Bool) → ℝ, HasApproxDual ε d f ψ' ∧ ∑ x, |ψ' x| = 1 := by
  let s : ℝ := ∑ x, |ψ x|
  have hs : 0 < s := h.sum_abs_pos
  have hnorm : ∑ x, |s⁻¹ * ψ x| = 1 := by
    simp only [abs_mul, abs_of_pos (inv_pos.2 hs), ← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  refine ⟨fun x => s⁻¹ * ψ x, ⟨h.pureHighDegree.smul s⁻¹, by linarith, ?_⟩, hnorm⟩
  rw [hnorm, mul_one,
    show ∑ x, bitVal ℝ (f x) * (s⁻¹ * ψ x) = s⁻¹ * ∑ x, bitVal ℝ (f x) * ψ x by sum_ring]
  calc ε = s⁻¹ * (ε * s) := by rw [mul_left_comm, inv_mul_cancel₀ hs.ne', mul_one]
    _ < s⁻¹ * ∑ x, bitVal ℝ (f x) * ψ x := mul_lt_mul_of_pos_left h.corr_gt (inv_pos.2 hs)

/-- Every sign-degree dual polynomial induces an `ε`-approximate-degree dual polynomial (via `-ψ`)
for every `ε < 1 / 2`. -/
theorem HasSignDual.hasApproxDual {d : ℕ} {f : (ι → Bool) → Bool} {ψ : (ι → Bool) → ℝ}
    {ε : ℝ} (hε : ε < 1 / 2) (h : HasSignDual d f ψ) :
    HasApproxDual ε d f (fun x => -ψ x) := by
  have habs : ∑ x, |-ψ x| = ∑ x, signVal (f x) * ψ x := by
    simpa only [abs_neg] using h.sum_abs_eq
  have hcorr : ∑ x, bitVal ℝ (f x) * -ψ x = (1 / 2 : ℝ) * ∑ x, signVal (f x) * ψ x := by
    have hrel := h.pureHighDegree.sum_signVal_mul_eq_neg_two_mul_bitVal (f := f)
    simp only [mul_neg, sum_neg_distrib]
    linarith
  refine ⟨h.pureHighDegree.neg, habs.symm ▸ h.sum_pos, ?_⟩
  rw [habs, hcorr]
  exact mul_lt_mul_of_pos_right hε h.sum_pos

/-- **Approximate-degree dual soundness (general cube)**: `HasApproxDual ε d f ψ` refutes any
degree-`d` polynomial uniformly `ε`-approximating `bitVal ℝ ∘ f`. -/
theorem HasApproxDual.not_exists_approx {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool}
    {ψ : (ι → Bool) → ℝ} (h : HasApproxDual ε d f ψ) :
    ¬ ∃ p ∈ lowDegree ℝ ι d, ∀ x, |p x - bitVal ℝ (f x)| ≤ ε := by
  rintro ⟨p, hp_mem, hp_err⟩
  have horth : ∑ x, p x * ψ x = 0 := by
    simpa only [mul_comm] using h.pureHighDegree.sum_mul_eq_zero_of_mem_lowDegree hp_mem
  have hle : ∑ x, bitVal ℝ (f x) * ψ x ≤ ε * ∑ x, |ψ x| := by
    calc ∑ x, bitVal ℝ (f x) * ψ x
        = ∑ x, (bitVal ℝ (f x) - p x) * ψ x := by
          simp only [sub_mul, sum_sub_distrib, horth, sub_zero]
      _ ≤ ∑ x, ε * |ψ x| := sum_le_sum fun x _ =>
          (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
            mul_le_mul_of_nonneg_right
              (abs_sub_comm (bitVal ℝ (f x)) (p x) ▸ hp_err x) (abs_nonneg _)
      _ = ε * ∑ x, |ψ x| := (mul_sum ..).symm
  linarith [h.corr_gt]

/-- **Approximate-degree dual soundness**: `HasApproxDual (ε : ℝ) d f ψ → d < approxDegree ε f`. -/
theorem HasApproxDual.lt_approxDegree {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    {ψ : BitString n → ℝ} (h : HasApproxDual (ε : ℝ) d f ψ) : d < approxDegree ε f :=
  by_contra fun hle =>
    let ⟨p, hp_mem, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    h.not_exists_approx ⟨p, lowDegree_mono (not_lt.1 hle) hp_mem, hp_err⟩

/-- **Approximate-degree dual completeness (Hahn–Banach, general cube)**: for `0 ≤ ε`, if no
polynomial in `lowDegree ℝ ι d` uniformly `ε`-approximates `bitVal ℝ ∘ f`, then there exists a
dual polynomial `ψ` with `HasApproxDual ε d f ψ`. -/
theorem exists_hasApproxDual_of_not_exists_approx {ε : ℝ} {d : ℕ} {f : (ι → Bool) → Bool}
    (hε : 0 ≤ ε) (hnot : ¬ ∃ p ∈ lowDegree ℝ ι d, ∀ x, |p x - bitVal ℝ (f x)| ≤ ε) :
    ∃ ψ : (ι → Bool) → ℝ, HasApproxDual ε d f ψ := by
  let E := (ι → Bool) → ℝ
  let B : Set E := Set.pi Set.univ fun _ : ι → Bool => Set.Icc (-ε) ε
  let K : Set E := (lowDegree ℝ ι d : Set E) + B
  have hK_conv : Convex ℝ K :=
    (lowDegree ℝ ι d).convex.add (convex_pi fun _ _ => convex_Icc (-ε) ε)
  have hK_closed : IsClosed K :=
    (Submodule.isClosed_of_finiteDimensional (lowDegree ℝ ι d)).add_right_of_isCompact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hf_not_mem : (fun x => bitVal ℝ (f x)) ∉ K := by
    rintro ⟨p, hpV, r, hrB, hpr⟩
    refine hnot ⟨p, hpV, fun x => ?_⟩
    have hfx : p x + r x = bitVal ℝ (f x) := congrFun hpr x
    rw [show p x - bitVal ℝ (f x) = -r x by linarith, abs_neg, abs_le]
    exact hrB x (Set.mem_univ x)
  obtain ⟨L, u, hLK, huLf⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hf_not_mem
  let ψ : (ι → Bool) → ℝ := fun x => L (Pi.single x 1)
  have hB0 : (0 : E) ∈ B := fun _ _ => ⟨neg_nonpos.2 hε, hε⟩
  have hLzero (p : E) (hp : p ∈ lowDegree ℝ ι d) : L p = 0 :=
    strongDual_eq_zero_of_forall_smul_le L fun t =>
      (hLK _ ⟨t • p, Submodule.smul_mem _ t hp, 0, hB0, add_zero _⟩).le
  let rmax : E := fun x => if 0 ≤ ψ x then ε else -ε
  have hLrmax : L rmax = ε * ∑ x, |ψ x| := by
    rw [strongDual_apply_eq_sum L rmax, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [rmax, ψ]
    split_ifs with hnn
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg (not_le.1 hnn)]
      ring
  have hgt : ε * ∑ x, |ψ x| < ∑ x, bitVal ℝ (f x) * ψ x := by
    have hrmax : rmax ∈ K := ⟨0, (lowDegree ℝ ι d).zero_mem, rmax, fun x _ => by
      dsimp only [rmax]
      split_ifs <;> exact ⟨by linarith, by linarith⟩, zero_add rmax⟩
    have h1 := (hLK rmax hrmax).trans huLf
    rwa [hLrmax, strongDual_apply_eq_sum L (fun x => bitVal ℝ (f x))] at h1
  have hpos : 0 < ∑ x, |ψ x| := by
    refine lt_of_le_of_ne (sum_nonneg fun x _ => abs_nonneg (ψ x)) fun heq => ?_
    have hψ0 (x : ι → Bool) : ψ x = 0 :=
      abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (ψ y)).1 heq.symm x
        (mem_univ x))
    simp only [hψ0, abs_zero, sum_const_zero, mul_zero, lt_self_iff_false] at hgt
  refine ⟨ψ, hasPureHighDegree_iff_forall_lowDegree_sum_mul_eq_zero.2 fun p hp => ?_, hpos, hgt⟩
  simpa only [strongDual_apply_eq_sum L p, mul_comm] using hLzero p hp

/-- **Complete LP duality for approximate degree**: `d < approxDegree ε f` if and only if there
exists an `ε`-approximate-degree dual polynomial `ψ` with `HasApproxDual (ε : ℝ) d f ψ`. -/
theorem lt_approxDegree_iff_exists_hasApproxDual {n d : ℕ} {ε : ℝ≥0} {f : BooleanFunction n} :
    d < approxDegree ε f ↔ ∃ ψ : BitString n → ℝ, HasApproxDual (ε : ℝ) d f ψ :=
  ⟨fun h => exists_hasApproxDual_of_not_exists_approx ε.coe_nonneg fun ⟨_, hp_mem, hp_err⟩ =>
      (not_le.2 h) (approxDegree_le_of_mem_lowDegree hp_mem hp_err),
    fun ⟨_, hψ⟩ => hψ.lt_approxDegree⟩

end DualPolynomials

/-! ### Section 3: Generalized group / orbit symmetrization (`orbitAverage`, `symmetrize`) -/

section OrbitSymmetrization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The average of a real function `p : (ι → Bool) → ℝ` over the coordinate permutations in a
subgroup `G ≤ Equiv.Perm ι`. -/
noncomputable def orbitAverage (G : Subgroup (Equiv.Perm ι)) (p : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  open scoped Classical in
  𝔼 π ∈ univ.filter (· ∈ G), p (fun i => x (π i))

/-- Defining formula for `orbitAverage` with any `DecidablePred` instance for `G`. -/
theorem orbitAverage_apply (G : Subgroup (Equiv.Perm ι)) [DecidablePred (· ∈ G)]
    (p : (ι → Bool) → ℝ) (x : ι → Bool) :
    orbitAverage G p x = 𝔼 π ∈ univ.filter (· ∈ G), p (fun i => x (π i)) := by
  classical
  exact congrArg (fun s : Finset (Equiv.Perm ι) => 𝔼 π ∈ s, p fun i => x (π i))
    (filter_congr_decidable _ _ _)

/-- The finite set of elements of a subgroup `G ≤ Equiv.Perm ι` is nonempty (contains `1`). -/
private theorem filter_subgroup_nonempty (G : Subgroup (Equiv.Perm ι))
    [DecidablePred (· ∈ G)] : (univ.filter (· ∈ G)).Nonempty :=
  ⟨1, mem_filter.2 ⟨mem_univ 1, G.one_mem⟩⟩

/-- `orbitAverage G p` is invariant under every permutation `σ ∈ G`. -/
theorem orbitAverage_perm (G : Subgroup (Equiv.Perm ι)) (p : (ι → Bool) → ℝ)
    {σ : Equiv.Perm ι} (hσ : σ ∈ G) (x : ι → Bool) :
    orbitAverage G p (fun i => x (σ i)) = orbitAverage G p x := by
  classical
  simp only [orbitAverage_apply]
  refine Finset.expect_equiv (Equiv.mulLeft σ) (fun π => ?_) (fun _ _ => rfl)
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, G.mul_mem_cancel_left hσ]

/-- `orbitAverage G` fixes constant functions. -/
theorem orbitAverage_const (G : Subgroup (Equiv.Perm ι)) (c : ℝ) (x : ι → Bool) :
    orbitAverage G (fun _ => c) x = c := by
  classical
  exact orbitAverage_apply G _ x ▸ expect_const (filter_subgroup_nonempty G) c

/-- `orbitAverage G` is additive. -/
theorem orbitAverage_add (G : Subgroup (Equiv.Perm ι)) (p q : (ι → Bool) → ℝ) (x : ι → Bool) :
    orbitAverage G (fun y => p y + q y) x = orbitAverage G p x + orbitAverage G q x := by
  classical
  simp only [orbitAverage_apply, expect_add_distrib]

/-- `orbitAverage G` commutes with scalar multiplication. -/
theorem orbitAverage_smul (G : Subgroup (Equiv.Perm ι)) (c : ℝ) (p : (ι → Bool) → ℝ)
    (x : ι → Bool) : orbitAverage G (fun y => c * p y) x = c * orbitAverage G p x := by
  classical
  simp only [orbitAverage_apply, mul_expect]

/-- `orbitAverage G` fixes every `G`-invariant function. -/
theorem orbitAverage_eq_of_invariant (G : Subgroup (Equiv.Perm ι)) {p : (ι → Bool) → ℝ}
    (hp : ∀ π ∈ G, ∀ x, p (fun i => x (π i)) = p x) (x : ι → Bool) :
    orbitAverage G p x = p x := by
  classical
  rw [orbitAverage_apply, expect_congr rfl fun π hπ => hp π (mem_filter.1 hπ).2 x]
  exact expect_const (filter_subgroup_nonempty G) (p x)

/-- `orbitAverage G` is idempotent. -/
theorem orbitAverage_idempotent (G : Subgroup (Equiv.Perm ι)) (p : (ι → Bool) → ℝ) :
    orbitAverage G (orbitAverage G p) = orbitAverage G p :=
  funext fun x => orbitAverage_eq_of_invariant G (fun _ hπ y => orbitAverage_perm G p hπ y) x

/-- **Fourier coefficients of an orbit average**: `fourierCoeff (orbitAverage G p) S` is the
average of `fourierCoeff p (S.map π.symm.toEmbedding)` over `π ∈ G`. -/
theorem fourierCoeff_orbitAverage (G : Subgroup (Equiv.Perm ι)) [DecidablePred (· ∈ G)]
    (p : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (orbitAverage G p) S =
      𝔼 π ∈ univ.filter (· ∈ G), fourierCoeff p (S.map π.symm.toEmbedding) := by
  rw [fourierCoeff]
  simp only [orbitAverage_apply, expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun π _ => ?_
  change fourierCoeff (fun y => p fun j => y (π j)) S = _
  simpa only [Equiv.symm_symm] using fourierCoeff_comp_arrowCongr π.symm p S

/-- `orbitAverage G` preserves Fourier degree `≤ d`. -/
theorem fourierCoeff_orbitAverage_eq_zero (G : Subgroup (Equiv.Perm ι)) {d : ℕ}
    {p : (ι → Bool) → ℝ} (hp : ∀ S : Finset ι, d < #S → fourierCoeff p S = 0)
    {S : Finset ι} (hS : d < #S) : fourierCoeff (orbitAverage G p) S = 0 := by
  classical
  rw [fourierCoeff_orbitAverage]
  exact expect_eq_zero fun _ _ => hp _ (by simpa only [card_map] using hS)

/-- `orbitAverage G` preserves membership in `lowDegree ℝ ι d`. -/
theorem orbitAverage_mem_lowDegree (G : Subgroup (Equiv.Perm ι)) {d : ℕ}
    {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) :
    orbitAverage G p ∈ lowDegree ℝ ι d :=
  mem_lowDegree_iff_fourierCoeff_eq_zero.2 fun _ hS =>
    fourierCoeff_orbitAverage_eq_zero G (mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp) hS

/-- `orbitAverage G` preserves `HasPureHighDegree d`. -/
theorem HasPureHighDegree.orbitAverage (G : Subgroup (Equiv.Perm ι)) {d : ℕ}
    {ψ : (ι → Bool) → ℝ} (hψ : HasPureHighDegree d ψ) :
    HasPureHighDegree d (orbitAverage G ψ) := by
  classical
  intro S hS
  rw [fourierCoeff_orbitAverage]
  exact expect_eq_zero fun _ _ => hψ _ (by simpa only [card_map] using hS)

/-- `orbitAverage G` preserves strict sign agreement `0 < signVal (f x) * p x` whenever `f` is
`G`-invariant. -/
theorem orbitAverage_pos_signVal_mul (G : Subgroup (Equiv.Perm ι)) {f : (ι → Bool) → Bool}
    (hf : ∀ π ∈ G, ∀ x, f (fun i => x (π i)) = f x) {p : (ι → Bool) → ℝ}
    (hp : ∀ x, 0 < signVal (f x) * p x) (x : ι → Bool) :
    0 < signVal (f x) * orbitAverage G p x := by
  classical
  rw [orbitAverage_apply, mul_expect]
  have hpt : ∀ π ∈ univ.filter (· ∈ G), 0 < signVal (f x) * p (fun i => x (π i)) := fun π hπ =>
    hf π (mem_filter.1 hπ).2 x ▸ hp _
  obtain ⟨π₀, hπ₀⟩ := filter_subgroup_nonempty G
  exact expect_pos' (fun π hπ => (hpt π hπ).le) ⟨π₀, hπ₀, hpt π₀ hπ₀⟩

/-- Every `G`-invariant degree-`d` PTF admits a `G`-invariant degree-`d` witness polynomial. -/
theorem exists_invariant_ptf_of_isPTF (G : Subgroup (Equiv.Perm ι)) {d : ℕ}
    {f : (ι → Bool) → Bool} (hf : ∀ π ∈ G, ∀ x, f (fun i => x (π i)) = f x)
    (hptf : IsPTF d f) :
    ∃ p : (ι → Bool) → ℝ,
      (∀ π ∈ G, ∀ x, p (fun i => x (π i)) = p x) ∧
      (∀ S : Finset ι, d < #S → fourierCoeff p S = 0) ∧
      ∀ x, 0 < signVal (f x) * p x := by
  obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 hptf
  exact ⟨orbitAverage G p, fun _ hπ y => orbitAverage_perm G p hπ y,
    fun _ hS => fourierCoeff_orbitAverage_eq_zero G hpdeg hS,
    orbitAverage_pos_signVal_mul G hf hpsign⟩

/-- `orbitAverage G` preserves uniform `ℓ^∞` approximation error `≤ ε` to any `G`-invariant
target function `g`. -/
private theorem abs_orbitAverage_sub_le (G : Subgroup (Equiv.Perm ι)) {g p : (ι → Bool) → ℝ}
    (hg : ∀ π ∈ G, ∀ x, g (fun i => x (π i)) = g x) {ε : ℝ}
    (hp : ∀ x, |p x - g x| ≤ ε) (x : ι → Bool) :
    |orbitAverage G p x - g x| ≤ ε := by
  classical
  have hne := filter_subgroup_nonempty G
  rw [orbitAverage_apply, ← expect_const hne (g x), ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le hne fun π hπ => hg π (mem_filter.1 hπ).2 x ▸ hp _)

/-- `orbitAverage G` preserves uniform `ℓ^∞` approximation error `≤ ε` to `bitVal ℝ ∘ f` whenever
`f` is `G`-invariant. -/
theorem abs_orbitAverage_sub_bitVal_le (G : Subgroup (Equiv.Perm ι)) {f : (ι → Bool) → Bool}
    (hf : ∀ π ∈ G, ∀ x, f (fun i => x (π i)) = f x) {p : (ι → Bool) → ℝ} {ε : ℝ}
    (hp : ∀ x, |p x - bitVal ℝ (f x)| ≤ ε) (x : ι → Bool) :
    |orbitAverage G p x - bitVal ℝ (f x)| ≤ ε :=
  abs_orbitAverage_sub_le G (fun π hπ y => congrArg (bitVal ℝ) (hf π hπ y)) hp x

/-- `orbitAverage G` preserves uniform `ℓ^∞` approximation error `≤ ε` to `signVal ∘ f` whenever
`f` is `G`-invariant. -/
theorem abs_orbitAverage_sub_signVal_le (G : Subgroup (Equiv.Perm ι)) {f : (ι → Bool) → Bool}
    (hf : ∀ π ∈ G, ∀ x, f (fun i => x (π i)) = f x) {p : (ι → Bool) → ℝ} {ε : ℝ}
    (hp : ∀ x, |p x - signVal (f x)| ≤ ε) (x : ι → Bool) :
    |orbitAverage G p x - signVal (f x)| ≤ ε :=
  abs_orbitAverage_sub_le G (fun π hπ y => congrArg signVal (hf π hπ y)) hp x

/-- Orbit averaging preserves inner product with any `G`-invariant function `g`. -/
private theorem sum_mul_orbitAverage_eq (G : Subgroup (Equiv.Perm ι)) {g : (ι → Bool) → ℝ}
    (hg : ∀ π ∈ G, ∀ x, g (fun i => x (π i)) = g x) (ψ : (ι → Bool) → ℝ) :
    ∑ x, g x * orbitAverage G ψ x = ∑ x, g x * ψ x := by
  classical
  simp only [orbitAverage_apply, mul_expect]
  rw [← expect_sum_comm, expect_congr rfl fun π hπ =>
    Fintype.sum_equiv (π.symm.arrowCongr (Equiv.refl Bool)) _ (fun x => g x * ψ x) fun x => by
      rw [← hg π (mem_filter.1 hπ).2 x]
      rfl]
  exact expect_const (filter_subgroup_nonempty G) _

/-- Orbit averaging cannot increase the `ℓ¹` norm `∑ x, |ψ x|`. -/
theorem sum_abs_orbitAverage_le (G : Subgroup (Equiv.Perm ι)) (ψ : (ι → Bool) → ℝ) :
    ∑ x, |orbitAverage G ψ x| ≤ ∑ x, |ψ x| := by
  classical
  calc ∑ x, |orbitAverage G ψ x|
      ≤ ∑ x, orbitAverage G (fun y => |ψ y|) x :=
        sum_le_sum fun x _ => by
          rw [orbitAverage_apply, orbitAverage_apply]
          exact abs_expect_le _ _
    _ = ∑ x, |ψ x| := by
        simpa only [one_mul] using
          sum_mul_orbitAverage_eq G (g := fun _ => 1) (fun _ _ _ => rfl) (fun y => |ψ y|)

/-- `orbitAverage G` preserves `HasSignDual d f` whenever `f` is `G`-invariant. -/
theorem HasSignDual.orbitAverage (G : Subgroup (Equiv.Perm ι)) {d : ℕ} {f : (ι → Bool) → Bool}
    (hf : ∀ π ∈ G, ∀ x, f (fun i => x (π i)) = f x) {ψ : (ι → Bool) → ℝ}
    (hψ : HasSignDual d f ψ) : HasSignDual d f (BooleanAnalysis.orbitAverage G ψ) := by
  classical
  exact ⟨hψ.pureHighDegree.orbitAverage G, fun x => by
      rw [orbitAverage_apply, mul_expect]
      exact expect_nonneg fun π hπ => hf π (mem_filter.1 hπ).2 x ▸ hψ.nonneg _,
    (sum_mul_orbitAverage_eq G (g := fun x => signVal (f x))
      (fun π hπ x => congrArg signVal (hf π hπ x)) ψ).symm ▸ hψ.sum_pos⟩

/-- `orbitAverage G` preserves `HasApproxDual ε d f` whenever `0 ≤ ε` and `f` is `G`-invariant. -/
theorem HasApproxDual.orbitAverage (G : Subgroup (Equiv.Perm ι)) {ε : ℝ} (hε : 0 ≤ ε) {d : ℕ}
    {f : (ι → Bool) → Bool} (hf : ∀ π ∈ G, ∀ x, f (fun i => x (π i)) = f x)
    {ψ : (ι → Bool) → ℝ} (hψ : HasApproxDual ε d f ψ) :
    HasApproxDual ε d f (BooleanAnalysis.orbitAverage G ψ) := by
  have hcorr := sum_mul_orbitAverage_eq G (g := fun x => bitVal ℝ (f x))
    (fun π hπ x => congrArg (bitVal ℝ) (hf π hπ x)) ψ
  have hgt : ε * ∑ x, |BooleanAnalysis.orbitAverage G ψ x| <
      ∑ x, bitVal ℝ (f x) * BooleanAnalysis.orbitAverage G ψ x :=
    hcorr ▸ (mul_le_mul_of_nonneg_left (sum_abs_orbitAverage_le G ψ) hε).trans_lt hψ.corr_gt
  have hle_abs : ∑ x, bitVal ℝ (f x) * BooleanAnalysis.orbitAverage G ψ x ≤
      ∑ x, |BooleanAnalysis.orbitAverage G ψ x| := sum_le_sum fun x _ => by
    cases f x <;> simp [abs_nonneg, le_abs_self]
  have h0le : 0 ≤ ε * ∑ x, |BooleanAnalysis.orbitAverage G ψ x| :=
    mul_nonneg hε (sum_nonneg fun _ _ => abs_nonneg _)
  exact ⟨hψ.pureHighDegree.orbitAverage G, by linarith, hgt⟩

/-! #### Full symmetric-group symmetrization (`symmetrize`) -/

/-- Full symmetrization of `p : (ι → Bool) → ℝ` over the symmetric group `Equiv.Perm ι`. -/
noncomputable def symmetrize (p : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  orbitAverage (⊤ : Subgroup (Equiv.Perm ι)) p

/-- Defining formula for `symmetrize`: uniform expectation over all `π : Equiv.Perm ι`. -/
theorem symmetrize_apply (p : (ι → Bool) → ℝ) (x : ι → Bool) :
    symmetrize p x = 𝔼 π : Equiv.Perm ι, p (fun i => x (π i)) := by
  classical
  rw [symmetrize, orbitAverage_apply,
    filter_true_of_mem fun _ _ => Subgroup.mem_top _]

/-- `symmetrize p` is invariant under every coordinate permutation. -/
theorem symmetrize_perm (p : (ι → Bool) → ℝ) (σ : Equiv.Perm ι) (x : ι → Bool) :
    symmetrize p (fun i => x (σ i)) = symmetrize p x :=
  orbitAverage_perm ⊤ p (Subgroup.mem_top σ) x

/-- `symmetrize p` depends only on the Hamming weight of its input. -/
theorem symmetrize_eq_of_weight_eq (p : (ι → Bool) → ℝ) {x y : ι → Bool}
    (h : weight x = weight y) : symmetrize p x = symmetrize p y := by
  have htrue : Fintype.card {i : ι // y i = true} = Fintype.card {i : ι // x i = true} := by
    rw [← weight_eq_card_subtype, ← weight_eq_card_subtype, h]
  have hfalse : Fintype.card {i : ι // ¬ y i = true} = Fintype.card {i : ι // ¬ x i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, htrue]
  obtain ⟨e₁⟩ := Fintype.card_eq.1 htrue
  obtain ⟨e₂⟩ := Fintype.card_eq.1 hfalse
  let σ : Equiv.Perm ι := e₁.subtypeCongr e₂
  rw [← symmetrize_perm p σ x]
  refine congrArg (symmetrize p) (funext fun i => ?_)
  by_cases hi : y i = true
  · have h1 : σ i = (e₁ ⟨i, hi⟩ : ι) := by
      simp only [σ, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.sumCompl_symm_apply_of_pos (p := fun j => y j = true) hi]
      rfl
    rw [hi, h1]
    exact (e₁ ⟨i, hi⟩).property
  · have h2 : σ i = (e₂ ⟨i, hi⟩ : ι) := by
      simp only [σ, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun j => y j = true) hi]
      rfl
    have hfalse' : ¬ x (σ i) = true := h2.symm ▸ (e₂ ⟨i, hi⟩).property
    rw [Bool.eq_false_iff.2 hi, Bool.eq_false_iff.2 hfalse']

/-- Every symmetric `f : BooleanFunction n` is invariant under every permutation in `⊤`. -/
private theorem isSymmetric_perm_invariant {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric)
    (π : Equiv.Perm (Fin n)) (x : BitString n) : f (fun i => x (π i)) = f x :=
  hf (fun i => x (π i)) x (weight_comp_equiv x π)

/-- **Symmetric witness for `thresholdDegree`**: every symmetric Boolean function admits a
weight-dependent polynomial of degree `thresholdDegree f` representing its sign. -/
theorem exists_symmetric_ptf_thresholdDegree {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) :
    ∃ p : BitString n → ℝ,
      (∀ x y, weight x = weight y → p x = p y) ∧
      (∀ S : Finset (Fin n), thresholdDegree f < #S → fourierCoeff p S = 0) ∧
      ∀ x, 0 < signVal (f x) * p x := by
  obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 (isPTF_thresholdDegree f)
  refine ⟨symmetrize p, fun _ _ h => symmetrize_eq_of_weight_eq p h,
    fun _ hS => fourierCoeff_orbitAverage_eq_zero ⊤ hpdeg hS,
    orbitAverage_pos_signVal_mul ⊤ (fun π _ => isSymmetric_perm_invariant hf π) hpsign⟩

/-- **Symmetric witness for `approxDegree`**: every symmetric Boolean function admits a
weight-dependent polynomial of degree `approxDegree ε f` uniformly `ε`-approximating
`bitVal ℝ ∘ f`. -/
theorem exists_symmetric_approx_approxDegree {n : ℕ} {ε : ℝ≥0} {f : BooleanFunction n}
    (hf : f.IsSymmetric) :
    ∃ p : BitString n → ℝ,
      (∀ x y, weight x = weight y → p x = p y) ∧
      p ∈ lowDegree ℝ (Fin n) (approxDegree ε f) ∧
      ∀ x, |p x - bitVal ℝ (f x)| ≤ ε := by
  obtain ⟨p, hp_mem, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  refine ⟨symmetrize p, fun _ _ h => symmetrize_eq_of_weight_eq p h,
    orbitAverage_mem_lowDegree ⊤ hp_mem,
    abs_orbitAverage_sub_bitVal_le ⊤ (fun π _ => isSymmetric_perm_invariant hf π) hp_err⟩

/-- Every symmetric Boolean function with `d < thresholdDegree f` admits a weight-dependent
sign-degree dual polynomial. -/
theorem exists_symmetric_hasSignDual_of_lt_thresholdDegree {n d : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) (hd : d < thresholdDegree f) :
    ∃ ψ : BitString n → ℝ,
      (∀ x y, weight x = weight y → ψ x = ψ y) ∧ HasSignDual d f ψ := by
  obtain ⟨ψ, hψ⟩ := lt_thresholdDegree_iff_exists_hasSignDual.1 hd
  exact ⟨symmetrize ψ, fun _ _ h => symmetrize_eq_of_weight_eq ψ h,
    hψ.orbitAverage ⊤ (fun π _ => isSymmetric_perm_invariant hf π)⟩

/-- Every symmetric Boolean function with `d < approxDegree ε f` admits a weight-dependent
`ε`-approximate-degree dual polynomial. -/
theorem exists_symmetric_hasApproxDual_of_lt_approxDegree {n d : ℕ} {ε : ℝ≥0}
    {f : BooleanFunction n} (hf : f.IsSymmetric) (hd : d < approxDegree ε f) :
    ∃ ψ : BitString n → ℝ,
      (∀ x y, weight x = weight y → ψ x = ψ y) ∧ HasApproxDual (ε : ℝ) d f ψ := by
  obtain ⟨ψ, hψ⟩ := lt_approxDegree_iff_exists_hasApproxDual.1 hd
  exact ⟨symmetrize ψ, fun _ _ h => symmetrize_eq_of_weight_eq ψ h,
    hψ.orbitAverage ⊤ ε.coe_nonneg (fun π _ => isSymmetric_perm_invariant hf π)⟩

end OrbitSymmetrization

end Cslib.BooleanAnalysis
