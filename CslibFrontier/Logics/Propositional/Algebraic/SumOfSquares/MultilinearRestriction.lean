/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finsupp.Weight
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Boolean box inequalities, single-variable restriction, and multilinear normal form

Algebraic primitives over the Boolean cube `{0, 1} ^ V` used by the primal Positivstellensatz
size–degree tradeoff (`SumOfSquares.SizeDegree`):

* **Restricted box and Boolean constraints:** `boxIneqsOn` and `boolAxiomsOn` (complementing
  `SOS.Psatz.boxIneqs` and `SOS.Psatz.booleanAxioms`), with variable-support bounds via
  `MvPolynomial.vars`, together with bounded-degree equation-ideal derivations `eqIdeal E d`
  embedding into `SOS.Psatz.cone I E d` (`eqIdeal_le_cone`).
* **Single-variable Boolean restriction:** `restrictPoly v b` substituting `0` or `1` for `X v`,
  built over `Foundations.Data.MvPolynomial.SubstituteOne`, with degree bounds, variable-support
  contraction (`vars_restrictPoly_subset`), and affine restriction identities
  (`affine_sub_restrict_false`, `affine_sub_restrict_true`).
* **Multilinear normal form modulo `X v ^ 2 - X v`:** `mlMonom` and `mlPoly` (defined over any
  commutative semiring `R`, preserving total degree `totalDegree_mlPoly_le`, variables
  `vars_mlPoly_subset`, and Boolean evaluation `eval_mlPoly_bitVal`), commuting with `restrictPoly`,
  annihilating multiples of Boolean axioms, and admitting bounded-degree reduction modulo active
  Boolean axioms (`sub_mlPoly_mem_eqIdeal`, `mem_eqIdeal_of_mlPoly_eq_zero`).
* **Wide multilinear monomials and greedy hit-tree induction:** `wideMonoms` and
  `wideMonoms_hitTree_induction` (after [Impagliazzo, Pudlák and Sgall, Theorem 5.2 in ECCC
  preprint TR97-042 / Theorem 6.2 in the journal version][ImpagliazzoPudlakSgall1999] and
  [Atserias and Hakoniemi, Theorem 1, p. 24:6][AtseriasHakoniemi2019]).

## Main definitions

* `Cslib.Logic.PL.SOS.Psatz.boxIneqsOn`, `Cslib.Logic.PL.SOS.Psatz.boolAxiomsOn`: restricted box
  and Boolean constraint sets on an active variable set `S`.
* `Cslib.Logic.PL.SOS.Psatz.eqIdeal`: additive subgroup of degree-`≤ d` equation-ideal
  combinations from `E`.
* `Cslib.Logic.PL.SOS.Psatz.restrictPoly`: single-variable Boolean restriction homomorphism.
* `Cslib.Logic.PL.SOS.Psatz.mlMonom`, `Cslib.Logic.PL.SOS.Psatz.mlPoly`: squarefree monomial core
  and multilinear normal form modulo `X v ^ 2 - X v`.
* `Cslib.Logic.PL.SOS.Psatz.wideMonoms`: squarefree monomials of degree `> d` occurring in the
  multilinearized supports of a polynomial list.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.eqIdeal_le_cone`: bounded-degree equation-ideal combinations lie in
  `SOS.Psatz.cone`.
* `Cslib.Logic.PL.SOS.Psatz.sub_mlPoly_mem_eqIdeal`,
  `Cslib.Logic.PL.SOS.Psatz.mem_eqIdeal_of_mlPoly_eq_zero`: bounded-degree reduction to `mlPoly`
  modulo active Boolean axioms.
* `Cslib.Logic.PL.SOS.Psatz.wideMonoms_hitTree_induction`: abstract greedy pigeonhole hit-tree
  induction over wide multilinear monomials.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [A. Atserias, T. Hakoniemi, *Size-Degree Trade-Offs for Sums-of-Squares and Positivstellensatz
  Proofs*, CCC 2019][AtseriasHakoniemi2019]
-/

public section

namespace Cslib.Logic.PL

open Finset MvPolynomial

namespace SOS.Psatz

/-! ### 1. Boolean box inequalities, active-variable support, and bounded-degree equation ideal -/

section BoxAndSupport

variable {V R : Type*} [CommRing R]

/-- Boolean box inequalities `X u ≥ 0`, `1 - X u ≥ 0` restricted to variables `u ∈ S`. -/
@[expose] noncomputable def boxIneqsOn (S : Finset V) (R : Type*) [CommRing R] :
    Set (MvPolynomial V R) :=
  {p | ∃ u ∈ S, p = X u ∨ p = 1 - X u}

/-- Boolean axioms `X u ^ 2 - X u = 0` restricted to variables `u ∈ S`. -/
@[expose] noncomputable def boolAxiomsOn (S : Finset V) (R : Type*) [CommRing R] :
    Set (MvPolynomial V R) :=
  {p | ∃ u ∈ S, p = X u ^ 2 - X u}

theorem boxIneqsOn_univ [Fintype V] :
    boxIneqsOn (Finset.univ : Finset V) R = boxIneqs V R := by
  ext p
  rw [mem_boxIneqs]
  simp only [boxIneqsOn, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, h⟩ => h.imp (fun h => ⟨u, h.symm⟩) (fun h => ⟨u, h.symm⟩),
    fun h => h.elim (fun ⟨u, h⟩ => ⟨u, Or.inl h.symm⟩) (fun ⟨u, h⟩ => ⟨u, Or.inr h.symm⟩)⟩

theorem boolAxiomsOn_univ [Fintype V] :
    boolAxiomsOn (Finset.univ : Finset V) R = booleanAxioms V R := by
  ext p
  rw [mem_booleanAxioms]
  simp only [boolAxiomsOn, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩

theorem vars_subset_of_mem_boxIneqsOn {S : Finset V} {f : MvPolynomial V R}
    (hf : f ∈ boxIneqsOn S R) : f.vars ⊆ S := by
  classical
  obtain ⟨u, hu, rfl | rfl⟩ := hf
  · exact vars_X_subset.trans (Finset.singleton_subset_iff.mpr hu)
  · exact (vars_sub_subset (p := 1) (q := X u)).trans (Finset.union_subset (by simp [vars_one])
      (vars_X_subset.trans (Finset.singleton_subset_iff.mpr hu)))

/-- The additive subgroup of degree-`≤ d` equation-ideal combinations generated by
`{h * g | g ∈ E ∧ (h * g).totalDegree ≤ d}`. -/
noncomputable def eqIdeal (E : Set (MvPolynomial V R)) (d : ℕ) : AddSubgroup (MvPolynomial V R) :=
  AddSubgroup.closure {p | ∃ g ∈ E, ∃ h : MvPolynomial V R, (h * g).totalDegree ≤ d ∧ h * g = p}

theorem mul_mem_eqIdeal_of_mem {E : Set (MvPolynomial V R)} {d : ℕ} {h g : MvPolynomial V R}
    (hg : g ∈ E) (hdeg : (h * g).totalDegree ≤ d) : h * g ∈ eqIdeal E d :=
  AddSubgroup.subset_closure ⟨g, hg, h, hdeg, rfl⟩

theorem eqIdeal_mono {E E' : Set (MvPolynomial V R)} {d d' : ℕ} (hE : E ⊆ E') (hd : d ≤ d') :
    eqIdeal E d ≤ eqIdeal E' d' :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h, hdeg, hp⟩ => ⟨g, hE hg, h, hdeg.trans hd, hp⟩

/-- Multiplying a degree-`≤ d₀` equation-ideal combination by `a` raises the degree bound by at
most `a.totalDegree`. -/
theorem mul_mem_eqIdeal {E : Set (MvPolynomial V R)} {d₀ : ℕ} (a : MvPolynomial V R)
    {p : MvPolynomial V R} (hp : p ∈ eqIdeal E d₀) :
    a * p ∈ eqIdeal E (a.totalDegree + d₀) := by
  induction hp using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨g, hg, h', hdeg, rfl⟩
    rw [← mul_assoc]
    exact mul_mem_eqIdeal_of_mem hg <| by
      rw [mul_assoc]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_left hdeg _)
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
  | neg _ _ ih => rw [mul_neg]; exact neg_mem ih

/-- Every degree-`≤ d` equation-ideal combination lies in `SOS.Psatz.cone I E d`. -/
theorem eqIdeal_le_cone [LinearOrder R] {I E : Set (MvPolynomial V R)} {d : ℕ}
    {p : MvPolynomial V R} (hp : p ∈ eqIdeal E d) : p ∈ cone I E d := by
  suffices p ∈ cone I E d ∧ -p ∈ cone I E d from this.1
  induction hp using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨g, hg, h', hdeg, rfl⟩
    refine ⟨mul_mem_cone_of_mem_E hg hdeg, ?_⟩
    rw [← neg_mul]
    exact mul_mem_cone_of_mem_E hg (by simpa [neg_mul] using hdeg)
  | zero => exact ⟨zero_mem_cone, by simpa using zero_mem_cone⟩
  | add _ _ _ _ ih₁ ih₂ =>
    exact ⟨add_mem_cone ih₁.1 ih₂.1, by rw [neg_add]; exact add_mem_cone ih₁.2 ih₂.2⟩
  | neg _ _ ih => exact ⟨ih.2, by simpa using ih.1⟩

end BoxAndSupport

/-! ### 2. Single-variable Boolean restriction -/

section RestrictPoly

variable {V R : Type*} [CommRing R]

/-- Substituting `0` (`false`) or `1` (`true`) for a single variable `v`. -/
@[expose] noncomputable def restrictPoly [DecidableEq V] (v : V) (b : Bool) :
    MvPolynomial V R →ₐ[R] MvPolynomial V R :=
  MvPolynomial.aeval (Function.update X v (if b then 1 else 0))

theorem restrictPoly_X_eq [DecidableEq V] (v : V) (b : Bool) :
    restrictPoly (R := R) v b (X v) = if b then 1 else 0 := by
  simp [restrictPoly]

theorem restrictPoly_X_ne [DecidableEq V] {v u : V} (h : u ≠ v) (b : Bool) :
    restrictPoly (R := R) v b (X u) = X u := by
  simp [restrictPoly, h]

theorem totalDegree_restrictPoly_le [DecidableEq V] (v : V) (b : Bool)
    (p : MvPolynomial V R) : (restrictPoly v b p).totalDegree ≤ p.totalDegree := by
  refine Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun u => ?_) p
  by_cases huv : u = v
  · subst huv
    cases b <;> simp
  · simpa [Function.update_of_ne huv] using totalDegree_X_le u

private theorem restrictPoly_monomial_false [DecidableEq V] (v : V) (m : V →₀ ℕ) (a : R) :
    restrictPoly v false (monomial m a) = if v ∈ m.support then 0 else monomial m a := by
  have h0 := aeval_update_X_C_monomial (R := R) v 0 m a
  rw [C_0] at h0
  rw [restrictPoly, ite_eq_right Bool.false_ne_true, h0]
  split_ifs with hv
  · rw [zero_pow (Finsupp.mem_support_iff.mp hv), mul_zero, monomial_zero]
  · rw [Finsupp.notMem_support_iff.mp hv, pow_zero, mul_one, Finsupp.erase_of_notMem_support hv]

private theorem restrictPoly_monomial_true [DecidableEq V] (v : V) (m : V →₀ ℕ) (a : R) :
    restrictPoly v true (monomial m a) = monomial (m.erase v) a := by
  simpa [restrictPoly] using aeval_update_X_one_monomial (R := R) v m a

private theorem restrictPoly_false_eq_sum [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    restrictPoly v false p =
      ∑ m ∈ p.support, if v ∈ m.support then 0 else monomial m (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => restrictPoly_monomial_false v m (p.coeff m)

private theorem support_restrictPoly_false_subset [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    (restrictPoly v false p).support ⊆ p.support.filter fun m => v ∉ m.support := by
  intro m hm
  rw [restrictPoly, ite_eq_right Bool.false_ne_true, ← C_0] at hm
  obtain ⟨m', hm', rfl, hc⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm
  have hv : v ∉ m'.support := fun hv => hc (zero_pow (Finsupp.mem_support_iff.mp hv))
  rw [Finsupp.erase_of_notMem_support hv]
  exact Finset.mem_filter.mpr ⟨hm', hv⟩

private theorem support_restrictPoly_true_subset [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    (restrictPoly v true p).support ⊆ p.support.image fun m => m.erase v := by
  intro m hm
  rw [restrictPoly, ite_eq_left rfl, ← C_1] at hm
  obtain ⟨m', hm', rfl, -⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm
  exact Finset.mem_image.mpr ⟨m', hm', rfl⟩

theorem vars_restrictPoly_subset [DecidableEq V] (v : V) (b : Bool) (p : MvPolynomial V R) :
    (restrictPoly v b p).vars ⊆ p.vars.erase v := by
  intro u hu
  obtain ⟨m, hm, hum⟩ := (mem_vars_iff_mem_support u).mp hu
  have hm' : m ∈ (aeval (Function.update X v (C (if b then (1 : R) else 0))) p).support := by
    cases b <;> simpa [restrictPoly] using hm
  obtain ⟨m', hm's, rfl, -⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm'
  rw [Finsupp.support_erase, Finset.mem_erase] at hum
  exact Finset.mem_erase.mpr ⟨hum.1, (mem_vars_iff_mem_support u).mpr ⟨m', hm's, hum.2⟩⟩

/-- For an affine polynomial `f` (`f.totalDegree ≤ 1`),
`f - restrictPoly v false f = C (f.coeff (single v 1)) * X v`. -/
theorem affine_sub_restrict_false [DecidableEq V] {f : MvPolynomial V R}
    (hf : f.totalDegree ≤ 1) (v : V) :
    f - restrictPoly v false f = C (f.coeff (Finsupp.single v 1)) * X v := by
  have h1 : f - restrictPoly v false f =
      ∑ m ∈ f.support, if v ∈ m.support then monomial m (f.coeff m) else 0 := by
    conv_lhs => arg 1; rw [f.as_sum]
    rw [restrictPoly_false_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have honly : ∀ m ∈ f.support, v ∈ m.support → m = Finsupp.single v 1 := fun m hm hvm => by
    have hdeg : m.degree ≤ 1 := (le_totalDegree hm).trans hf
    have hmv : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
    ext u
    by_cases huv : u = v
    · subst huv
      have hle : m u ≤ m.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvm
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne huv]
      by_contra hne
      have hum : u ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have hsub : ({u, v} : Finset V) ⊆ m.support := by
        intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hum
        · exact (Finset.mem_singleton.1 hw) ▸ hvm
      have hsum := Finset.sum_le_sum_of_subset (f := fun w => m w) hsub
      rw [Finset.sum_pair huv] at hsum
      have hu1 : 1 ≤ m u := Nat.pos_of_ne_zero hne
      change m u + m v ≤ m.degree at hsum
      omega
  rw [h1]
  by_cases hmem : Finsupp.single v 1 ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.single v 1)
      (fun m hm hne => by
        by_cases hvm : v ∈ m.support
        · exact absurd (honly m hm hvm) hne
        · simp only [hvm, ↓reduceIte])
      (fun hnot => absurd hmem hnot)]
    have hv1 : v ∈ (Finsupp.single v (1 : ℕ)).support := Finsupp.mem_support_iff.mpr (by simp)
    rw [ite_eq_left hv1, X, C_mul_monomial, mul_one]
  · rw [MvPolynomial.notMem_support_iff.mp hmem, map_zero, zero_mul]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hvm : v ∈ m.support
    · exact absurd (honly m hm hvm ▸ hm) hmem
    · simp only [hvm, ↓reduceIte]

/-- For an affine polynomial `f` (`f.totalDegree ≤ 1`),
`f - restrictPoly v true f = -C (f.coeff (single v 1)) * (1 - X v)`. -/
theorem affine_sub_restrict_true [DecidableEq V] {f : MvPolynomial V R}
    (hf : f.totalDegree ≤ 1) (v : V) :
    f - restrictPoly v true f = -C (f.coeff (Finsupp.single v 1)) * (1 - X v) := by
  have h0 := affine_sub_restrict_false hf v
  have hrf : restrictPoly v true (restrictPoly v false f) = restrictPoly v false f := by
    rw [restrictPoly_false_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hv
    · exact map_zero _
    · rw [restrictPoly_monomial_true, Finsupp.erase_of_notMem_support hv]
  have h1 : restrictPoly v true f - restrictPoly v false f = C (f.coeff (Finsupp.single v 1)) := by
    have htr := congrArg (restrictPoly v true) h0
    rw [map_sub, map_mul, restrictPoly_X_eq, ite_eq_left rfl, mul_one, hrf] at htr
    simpa [restrictPoly] using htr
  linear_combination h0 - h1

end RestrictPoly

/-! ### 3. Squarefree monomial core and multilinear normal form -/

section MultilinearSemiring

variable {V R : Type*} [CommSemiring R]

/-- Squarefree core of a monomial exponent vector. -/
@[expose] noncomputable def mlMonom (m : V →₀ ℕ) : V →₀ ℕ :=
  m.support.sum fun v => Finsupp.single v 1

private theorem mlMonom_apply [DecidableEq V] (m : V →₀ ℕ) (v : V) :
    mlMonom m v = if v ∈ m.support then 1 else 0 := by
  simp [mlMonom, Finsupp.single_apply]

private theorem support_mlMonom (m : V →₀ ℕ) : (mlMonom m).support = m.support := by
  classical
  ext v
  simp only [Finsupp.mem_support_iff, mlMonom_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, Classical.not_not]

private theorem degree_mlMonom (m : V →₀ ℕ) : (mlMonom m).degree = m.support.card := by
  classical
  change ∑ v ∈ (mlMonom m).support, mlMonom m v = m.support.card
  rw [support_mlMonom, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun v hv => by rw [mlMonom_apply, ite_eq_left hv]

private theorem degree_mlMonom_le (m : V →₀ ℕ) : (mlMonom m).degree ≤ m.degree := by
  rw [degree_mlMonom, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

private theorem mlMonom_add_mlMonom (m₁ m₂ : V →₀ ℕ) :
    mlMonom (mlMonom m₁ + m₂) = mlMonom (m₁ + m₂) := by
  classical
  ext v
  by_cases h1 : m₁ v = 0 <;> by_cases h2 : m₂ v = 0 <;> simp [mlMonom_apply, h1, h2]

private theorem mlMonom_add_single_two (m : V →₀ ℕ) (v : V) :
    mlMonom (m + Finsupp.single v 2) = mlMonom (m + Finsupp.single v 1) := by
  classical
  ext u
  simp only [mlMonom_apply, Finsupp.mem_support_iff, add_apply, Finsupp.single_apply]
  by_cases huv : v = u
  · subst huv; simp
  · simp [Ne.symm huv]

private theorem mlMonom_erase (v : V) (m : V →₀ ℕ) :
    mlMonom (m.erase v) = (mlMonom m).erase v := by
  classical
  ext u
  by_cases h : u = v
  · subst h; simp [mlMonom_apply]
  · simp [mlMonom_apply, h]

private theorem degree_erase_le (v : V) (m : V →₀ ℕ) : (m.erase v).degree ≤ m.degree := by
  classical
  change ∑ u ∈ (m.erase v).support, (m.erase v) u ≤ ∑ u ∈ m.support, m u
  rw [Finsupp.support_erase]
  exact (Finset.sum_congr rfl fun u hu => Finsupp.erase_ne (Finset.mem_erase.mp hu).1).trans_le
    (Finset.sum_le_sum_of_subset (Finset.erase_subset v m.support))

/-- Multilinear normal form modulo `X v ^ 2 - X v`. -/
@[expose] noncomputable def mlPoly (p : MvPolynomial V R) : MvPolynomial V R :=
  ∑ m ∈ p.support, monomial (mlMonom m) (p.coeff m)

private theorem mlPoly_eq_sum_subset {p : MvPolynomial V R} {s : Finset (V →₀ ℕ)}
    (hs : p.support ⊆ s) : mlPoly p = ∑ m ∈ s, monomial (mlMonom m) (p.coeff m) :=
  Finset.sum_subset hs fun _ _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

private theorem mlPoly_zero : mlPoly (0 : MvPolynomial V R) = 0 := by
  simp [mlPoly]

private theorem mlPoly_monomial (m : V →₀ ℕ) (a : R) :
    mlPoly (monomial m a) = monomial (mlMonom m) a := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [mlPoly_zero]
  · rw [mlPoly_eq_sum_subset (s := {m}) support_monomial_subset, Finset.sum_singleton,
      coeff_monomial, ite_eq_left rfl]

theorem mlPoly_one : mlPoly (1 : MvPolynomial V R) = 1 := by
  rw [← C_1, ← monomial_zero', mlPoly_monomial]
  have h0 : mlMonom (0 : V →₀ ℕ) = 0 := by simp [mlMonom]
  rw [h0]

theorem mlPoly_add (p q : MvPolynomial V R) : mlPoly (p + q) = mlPoly p + mlPoly q := by
  classical
  rw [mlPoly_eq_sum_subset (s := p.support ∪ q.support) support_add,
    mlPoly_eq_sum_subset (s := p.support ∪ q.support) Finset.subset_union_left,
    mlPoly_eq_sum_subset (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by
    change monomial (mlMonom m) (p.coeff m + q.coeff m) = _; rw [map_add]

theorem mlPoly_list_sum (L : List (MvPolynomial V R)) :
    mlPoly L.sum = (L.map mlPoly).sum := by
  induction L with
  | nil => simp [mlPoly_zero]
  | cons p L ih => simp [mlPoly_add, ih]

private theorem mlPoly_mul_mlPoly_left (p q : MvPolynomial V R) :
    mlPoly (mlPoly p * q) = mlPoly (p * q) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [mlPoly_add, add_mul, ih₁, ih₂]
  | monomial m₁ a₁ =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp only [mul_add, mlPoly_add, ih₁, ih₂]
    | monomial m₂ a₂ =>
      rw [mlPoly_monomial, monomial_mul_monomial, monomial_mul_monomial, mlPoly_monomial,
        mlPoly_monomial, mlMonom_add_mlMonom]

private theorem support_mlPoly_subset [DecidableEq V] (p : MvPolynomial V R) :
    (mlPoly p).support ⊆ p.support.image mlMonom := by
  intro m hm
  obtain ⟨m₀, hm₀, hmm⟩ := Finset.mem_biUnion.mp (support_sum hm)
  rw [Finset.mem_singleton.mp (support_monomial_subset hmm)]
  exact Finset.mem_image.mpr ⟨m₀, hm₀, rfl⟩

theorem card_support_mlPoly_le (p : MvPolynomial V R) :
    (mlPoly p).support.card ≤ p.support.card := by
  classical
  exact (Finset.card_le_card (support_mlPoly_subset p)).trans Finset.card_image_le

private theorem degree_eq_card_support_of_mem_support_mlPoly {p : MvPolynomial V R} {m : V →₀ ℕ}
    (hm : m ∈ (mlPoly p).support) : m.degree = m.support.card := by
  classical
  obtain ⟨m₀, _, rfl⟩ := Finset.mem_image.mp (support_mlPoly_subset p hm)
  rw [degree_mlMonom, support_mlMonom]

/-- Multilinear reduction cannot increase total degree. -/
theorem totalDegree_mlPoly_le (p : MvPolynomial V R) :
    (mlPoly p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (support_mlPoly_subset p hm)
  exact (degree_mlMonom_le m₀).trans (MvPolynomial.le_totalDegree hm₀)

/-- Evaluating `mlPoly p` on any Boolean assignment `x : V → Bool` (read as `0`/`1` in any
commutative semiring `R`) agrees with evaluating `p`. -/
theorem eval_mlPoly_bitVal (p : MvPolynomial V R) (x : V → Bool) :
    eval (fun v => Cslib.BitString.bitVal R (x v)) (mlPoly p) =
      eval (fun v => Cslib.BitString.bitVal R (x v)) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [mlPoly_add, map_add, ihp, ihq]
  | monomial m a =>
    rw [mlPoly_monomial, eval_monomial, eval_monomial]
    congr 1
    classical
    simp only [Finsupp.prod, support_mlMonom]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [mlMonom_apply, ite_eq_left hv, pow_one]
    have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    cases hx : x v <;> simp [Cslib.BitString.bitVal, hne]

/-- Evaluation at the all-zeros point ignores multilinearization. -/
theorem eval_zero_mlPoly (p : MvPolynomial V R) :
    eval (fun _ : V => (0 : R)) (mlPoly p) = eval (fun _ : V => (0 : R)) p := by
  simpa [Cslib.BitString.bitVal] using eval_mlPoly_bitVal p (fun _ => false)

/-- Multilinear reduction cannot introduce new variables. -/
theorem vars_mlPoly_subset (p : MvPolynomial V R) : (mlPoly p).vars ⊆ p.vars := by
  classical
  intro u hu
  obtain ⟨m, hm, hum⟩ := (mem_vars_iff_mem_support u).mp hu
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (support_mlPoly_subset p hm)
  rw [support_mlMonom] at hum
  exact (mem_vars_iff_mem_support u).mpr ⟨m₀, hm₀, hum⟩

end MultilinearSemiring

section MultilinearRing

variable {V R : Type*} [CommRing R]

theorem mlPoly_neg (p : MvPolynomial V R) : mlPoly (-p) = -mlPoly p :=
  eq_neg_of_add_eq_zero_right (by rw [← mlPoly_add, add_neg_cancel, mlPoly_zero])

theorem mlPoly_mul_boolAxiom (q : MvPolynomial V R) (v : V) :
    mlPoly (q * (X v ^ 2 - X v)) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => rw [add_mul, mlPoly_add, ih₁, ih₂, add_zero]
  | monomial m a =>
    rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, mul_one,
      sub_eq_add_neg, mlPoly_add, mlPoly_neg, mlPoly_monomial, mlPoly_monomial,
      mlMonom_add_single_two, add_neg_cancel]

theorem mlPoly_restrictPoly_false [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    mlPoly (restrictPoly v false p) = restrictPoly v false (mlPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, mlPoly_add, ihp, ihq]
  | monomial m a =>
    rw [restrictPoly_monomial_false, mlPoly_monomial, restrictPoly_monomial_false, support_mlMonom]
    split_ifs <;> [exact mlPoly_zero; exact mlPoly_monomial m a]

theorem mlPoly_restrictPoly_true [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    mlPoly (restrictPoly v true p) = restrictPoly v true (mlPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, mlPoly_add, ihp, ihq]
  | monomial m a =>
    rw [restrictPoly_monomial_true, mlPoly_monomial, mlPoly_monomial,
      restrictPoly_monomial_true, mlMonom_erase]

theorem mlPoly_mul_mlPoly_sq (a b c : MvPolynomial V R) :
    mlPoly (a * (mlPoly b) ^ 2 * c) = mlPoly (a * b ^ 2 * c) := by
  calc mlPoly (a * (mlPoly b) ^ 2 * c)
      = mlPoly (mlPoly b * (a * mlPoly b * c)) := by ring_nf
    _ = mlPoly (b * (a * mlPoly b * c)) := mlPoly_mul_mlPoly_left _ _
    _ = mlPoly (mlPoly b * (a * b * c)) := by ring_nf
    _ = mlPoly (b * (a * b * c)) := mlPoly_mul_mlPoly_left _ _
    _ = mlPoly (a * b ^ 2 * c) := by ring_nf

/-- Reducing a single monomial to its squarefree core modulo `boolAxiomsOn S R` within its own
degree. -/
private theorem monomial_sub_mlMonom_mem_eqIdeal {S : Finset V} (m : V →₀ ℕ)
    (hmS : m.support ⊆ S) (a : R) :
    monomial m a - monomial (mlMonom m) a ∈ eqIdeal (boolAxiomsOn S R) m.degree := by
  classical
  have hpow {u : V} (hu : u ∈ S) {k : ℕ} (hk : 1 ≤ k) :
      (X u : MvPolynomial V R) ^ k - X u ∈ eqIdeal (boolAxiomsOn S R) k := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [zero_mem]
    have hid : (X u : MvPolynomial V R) ^ k - X u =
        (∑ i ∈ Finset.range (k - 1), X u ^ i) * (X u ^ 2 - X u) := by
      have h1 : (X u : MvPolynomial V R) * X u ^ (k - 1) = X u ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      linear_combination -h1 - X u * geom_sum_mul (X u : MvPolynomial V R) (k - 1)
    rw [hid]
    refine mul_mem_eqIdeal_of_mem ⟨u, hu, rfl⟩ ?_
    have hsum : (∑ i ∈ Finset.range (k - 1), (X u : MvPolynomial V R) ^ i).totalDegree ≤ k - 2 :=
      totalDegree_finsetSum_le fun i hi => by
        have := Finset.mem_range.1 hi
        total_degree
    total_degree [hsum]
  have hprod : ∀ T : Finset V, T ⊆ m.support →
      (∏ u ∈ T, (X u : MvPolynomial V R) ^ m u) - ∏ u ∈ T, X u ∈
        eqIdeal (boolAxiomsOn S R) (∑ u ∈ T, m u) := fun T => by
    induction T using Finset.induction_on with
    | empty => intro _; simp [zero_mem]
    | insert u T hu ih =>
      intro hTm
      have hmu : 1 ≤ m u :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (hTm (mem_insert_self u T)))
      rw [prod_insert hu, prod_insert hu, sum_insert hu,
        show (X u : MvPolynomial V R) ^ m u * (∏ w ∈ T, X w ^ m w) - X u * ∏ w ∈ T, X w =
          (∏ w ∈ T, X w ^ m w) * (X u ^ m u - X u) +
            X u * ((∏ w ∈ T, X w ^ m w) - ∏ w ∈ T, X w) by ring]
      have hb : (∏ w ∈ T, (X w : MvPolynomial V R) ^ m w).totalDegree ≤ ∑ w ∈ T, m w :=
        totalDegree_finsetProd_le fun w _ => by total_degree
      exact add_mem
        (eqIdeal_mono Set.Subset.rfl (by omega)
          (mul_mem_eqIdeal _ (hpow (hmS (hTm (mem_insert_self u T))) hmu)))
        (eqIdeal_mono Set.Subset.rfl (by have := totalDegree_X_le (R := R) u; omega)
          (mul_mem_eqIdeal _ (ih ((subset_insert u T).trans hTm))))
  have hml : monomial (mlMonom m) a = C a * ∏ u ∈ m.support, (X u : MvPolynomial V R) := by
    rw [monomial_eq, Finsupp.prod, support_mlMonom]
    exact congrArg (C a * ·)
      (prod_congr rfl fun u hu => by rw [mlMonom_apply, ite_eq_left hu, pow_one])
  rw [monomial_eq, Finsupp.prod, hml, ← mul_sub]
  exact eqIdeal_mono Set.Subset.rfl (by rw [totalDegree_C, zero_add]; rfl)
    (mul_mem_eqIdeal (C a) (hprod m.support Subset.rfl))

/-- Every polynomial `p` with variables in `S` differs from `mlPoly p` by an element of
`eqIdeal (boolAxiomsOn S R) p.totalDegree`. -/
theorem sub_mlPoly_mem_eqIdeal {S : Finset V} {p : MvPolynomial V R} (hp : p.vars ⊆ S) :
    p - mlPoly p ∈ eqIdeal (boolAxiomsOn S R) p.totalDegree := by
  have hdiff : p - mlPoly p =
      ∑ m ∈ p.support, (monomial m (p.coeff m) - monomial (mlMonom m) (p.coeff m)) := by
    rw [Finset.sum_sub_distrib, ← p.as_sum, mlPoly]
  rw [hdiff]
  exact sum_mem fun m hm => eqIdeal_mono Set.Subset.rfl (le_totalDegree hm)
    (monomial_sub_mlMonom_mem_eqIdeal m ((support_subset_vars_of_mem_support hm).trans hp)
      (p.coeff m))

/-- Any polynomial `p` with variables in `S` and `mlPoly p = 0` lies in
`eqIdeal (boolAxiomsOn S R) p.totalDegree`. -/
theorem mem_eqIdeal_of_mlPoly_eq_zero {S : Finset V} {p : MvPolynomial V R}
    (hp : p.vars ⊆ S) (hml : mlPoly p = 0) :
    p ∈ eqIdeal (boolAxiomsOn S R) p.totalDegree := by
  simpa [hml] using sub_mlPoly_mem_eqIdeal hp

end MultilinearRing

/-! ### 4. Wide multilinear monomials and greedy hit-tree induction -/

section WideMonoms

variable {V R : Type*} [CommRing R]

/-- Distinct squarefree monomials of degree `> d` occurring in the multilinearized supports of
the polynomials in `ps`. -/
@[expose] noncomputable def wideMonoms [DecidableEq V] (d : ℕ)
    (ps : List (MvPolynomial V R)) : Finset (V →₀ ℕ) :=
  (ps.foldr (fun p acc => (mlPoly p).support ∪ acc) ∅).filter fun m => d < m.degree

theorem mem_wideMonoms [DecidableEq V] {d : ℕ} {ps : List (MvPolynomial V R)} {m : V →₀ ℕ} :
    m ∈ wideMonoms d ps ↔ (∃ p ∈ ps, m ∈ (mlPoly p).support) ∧ d < m.degree := by
  unfold wideMonoms
  rw [Finset.mem_filter]
  refine and_congr_left fun _ => ?_
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem card_wideMonoms_le_sum_support [DecidableEq V] (d : ℕ) (ps : List (MvPolynomial V R)) :
    (wideMonoms d ps).card ≤ (ps.map fun p => p.support.card).sum := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_support_mlPoly_le p) ih)

theorem wideMonoms_eq_empty_of_card_le [DecidableEq V] {d : ℕ} {S : Finset V}
    {ps : List (MvPolynomial V R)} (hsupp : ∀ p ∈ ps, p.vars ⊆ S) (hd : S.card ≤ d) :
    wideMonoms d ps = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  obtain ⟨⟨p, hp, hmp⟩, hdeg⟩ := mem_wideMonoms.mp hm
  have hcard : m.support.card ≤ d :=
    (Finset.card_le_card ((support_subset_vars_of_mem_support hmp).trans
      ((vars_mlPoly_subset p).trans (hsupp p hp)))).trans hd
  have hm_eq := degree_eq_card_support_of_mem_support_mlPoly hmp
  omega

/-- Double counting on heavy multilinear monomials: if `M` is nonempty and every `m ∈ M` has
`m.support ⊆ S` and `d < m.support.card`, then some `v ∈ S` lies in strictly more than a `d / |S|`
fraction of `M`. -/
private theorem exists_var_in_many_wide [DecidableEq V] {S : Finset V} {M : Finset (V →₀ ℕ)} {d : ℕ}
    (hMne : M.Nonempty) (hMsub : ∀ m ∈ M, m.support ⊆ S)
    (hMd : ∀ m ∈ M, d < m.support.card) :
    ∃ v ∈ S, d * M.card < (M.filter fun m => v ∈ m.support).card * S.card := by
  have hS : S.Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hMne
    exact (card_pos.1 (Nat.zero_lt_of_lt (hMd m₀ hm₀))).mono (hMsub m₀ hm₀)
  have hsum : M.card * (d + 1) ≤ ∑ v ∈ S, (M.filter fun m => v ∈ m.support).card := by
    calc M.card * (d + 1) = ∑ _m ∈ M, (d + 1) := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ m ∈ M, #{v ∈ S | v ∈ m.support} := sum_le_sum fun m hm => by
          rw [filter_mem_eq_inter, inter_eq_right.2 (hMsub m hm)]; exact hMd m hm
      _ = ∑ m ∈ M, ∑ v ∈ S, if v ∈ m.support then 1 else 0 := by simp_rw [card_filter]
      _ = ∑ v ∈ S, ∑ m ∈ M, if v ∈ m.support then 1 else 0 := sum_comm
      _ = ∑ v ∈ S, (M.filter fun m => v ∈ m.support).card := by simp_rw [card_filter]
  have hbound :
      ∑ _v ∈ S, (d + 1) * M.card ≤ ∑ v ∈ S, S.card * (M.filter fun m => v ∈ m.support).card := by
    rw [sum_const, smul_eq_mul, ← mul_sum, Nat.mul_comm (d + 1)]
    exact Nat.mul_le_mul_left _ hsum
  obtain ⟨v, hvS, hv⟩ := exists_le_of_sum_le hS hbound
  have hMpos : 0 < M.card := card_pos.2 hMne
  have hSpos : 0 < S.card := card_pos.2 hS
  exact ⟨v, hvS, by nlinarith⟩

/-- **Greedy pigeonhole hit-tree induction on wide multilinear monomials** (after [Impagliazzo,
Pudlák and Sgall, Theorem 5.2 in ECCC TR97-042 / Theorem 6.2 in the journal
version][ImpagliazzoPudlakSgall1999]; [Atserias and Hakoniemi, Theorem 1,
p. 24:6][AtseriasHakoniemi2019]): given an abstract proof state `α` over an active variable set `S`
(`S.card ≤ N₀`) whose tracked polynomials `polys x` are supported on `S`, if empty
`wideMonoms d (polys x)` establishes `Goal S x h` for every hit budget `h` and branching on any
`v ∈ S` produces restricted states `x₀` (`X v = 0`, budget `h`) and `x₁` (`X v = 1`, budget
`h + 1`) that lift to `Goal S x (h + 1)`, then
`(wideMonoms d (polys x)).card * (N₀ - d) ^ h < N₀ ^ h` implies `Goal S x h`. -/
theorem wideMonoms_hitTree_induction [DecidableEq V]
    {α : Type*} {Valid : Finset V → α → Prop}
    {polys : α → List (MvPolynomial V R)}
    {Goal : Finset V → α → ℕ → Prop} {d : ℕ}
    (hsupp : ∀ {S x}, Valid S x → ∀ p ∈ polys x, p.vars ⊆ S)
    (hbase : ∀ {S x h}, Valid S x → wideMonoms d (polys x) = ∅ → Goal S x h)
    (hstep : ∀ {S x v h}, Valid S x → v ∈ S →
      ∃ x₀ x₁,
        Valid (S.erase v) x₀ ∧
        (∀ q ∈ polys x₀, ∃ p ∈ polys x, q = restrictPoly v false p) ∧
        Valid (S.erase v) x₁ ∧
        (∀ q ∈ polys x₁, ∃ p ∈ polys x, q = restrictPoly v true p) ∧
        (Goal (S.erase v) x₀ h → Goal (S.erase v) x₁ (h + 1) → Goal S x (h + 1)))
    {N₀ h : ℕ} {S : Finset V} {x : α}
    (hSN₀ : S.card ≤ N₀) (hx : Valid S x)
    (hlt : (wideMonoms d (polys x)).card * (N₀ - d) ^ h < N₀ ^ h) :
    Goal S x h := by
  suffices ∀ n (S : Finset V), S.card ≤ n → n ≤ N₀ → ∀ h x, Valid S x →
      (wideMonoms d (polys x)).card * (N₀ - d) ^ h < N₀ ^ h → Goal S x h from
    this S.card S le_rfl hSN₀ h x hx hlt
  intro n
  induction n with
  | zero =>
    intro S hSn _ h x hx _
    exact hbase hx (wideMonoms_eq_empty_of_card_le (hsupp hx) (hSn.trans (Nat.zero_le d)))
  | succ n ih =>
    intro S hSn hnN₀ h x hx hlt
    set M := wideMonoms d (polys x)
    by_cases htriv : M.card = 0 ∨ N₀ ≤ d
    · exact hbase hx (htriv.elim Finset.card_eq_zero.mp fun hdN =>
        wideMonoms_eq_empty_of_card_le (hsupp hx) ((hSn.trans hnN₀).trans hdN))
    push Not at htriv
    obtain ⟨hMpos, hdN⟩ := htriv
    obtain ⟨h', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
      (Nat.ne_zero_of_mul_sub_pow_lt_pow (Nat.pos_of_ne_zero hMpos) hlt).2
    have hMsub : ∀ m ∈ M, m.support ⊆ S := fun m hm => by
      obtain ⟨⟨p, hp, hmp⟩, _⟩ := mem_wideMonoms.mp hm
      exact (support_subset_vars_of_mem_support hmp).trans
        ((vars_mlPoly_subset p).trans (hsupp hx p hp))
    have hMd : ∀ m ∈ M, d < m.support.card := fun m hm => by
      obtain ⟨⟨_, _, hmp⟩, hdeg⟩ := mem_wideMonoms.mp hm
      rwa [← degree_eq_card_support_of_mem_support_mlPoly hmp]
    obtain ⟨v, hvS, hmany⟩ :=
      exists_var_in_many_wide (Finset.card_pos.mp (Nat.pos_of_ne_zero hMpos)) hMsub hMd
    have hS_er : (S.erase v).card ≤ n := by have := Finset.card_erase_of_mem hvS; omega
    obtain ⟨x₀, x₁, hx₀, hsub₀, hx₁, hsub₁, hlift⟩ := hstep (h := h') hx hvS
    have hM0_sub : wideMonoms d (polys x₀) ⊆ M.filter fun m => v ∉ m.support := by
      intro m hm
      obtain ⟨⟨q, hq, hmq⟩, hdeg⟩ := mem_wideMonoms.mp hm
      obtain ⟨p, hp, rfl⟩ := hsub₀ q hq
      rw [mlPoly_restrictPoly_false] at hmq
      have hfilt := Finset.mem_filter.mp (support_restrictPoly_false_subset v (mlPoly p) hmq)
      exact Finset.mem_filter.mpr ⟨mem_wideMonoms.mpr ⟨⟨p, hp, hfilt.1⟩, hdeg⟩, hfilt.2⟩
    have hlt0 : (wideMonoms d (polys x₀)).card * (N₀ - d) ^ h' < N₀ ^ h' := by
      refine Nat.mul_pow_lt_pow_of_mul_le ?_ hlt
      have hpart := Finset.card_filter_add_card_filter_not (s := M) fun m => v ∈ m.support
      have hle0 := Finset.card_le_card hM0_sub
      have hmany' : d * M.card < (M.filter fun m => v ∈ m.support).card * N₀ :=
        lt_of_lt_of_le hmany (Nat.mul_le_mul_left _ (hSn.trans hnN₀))
      rw [Nat.sub_mul, Nat.le_sub_iff_add_le (Nat.mul_le_mul_right _ hdN.le)]
      nlinarith
    have hM1_card : (wideMonoms d (polys x₁)).card ≤ M.card := by
      refine (Finset.card_le_card (t := M.image fun m => m.erase v) fun m hm => ?_).trans
        Finset.card_image_le
      obtain ⟨⟨q, hq, hmq⟩, hdeg⟩ := mem_wideMonoms.mp hm
      obtain ⟨p, hp, rfl⟩ := hsub₁ q hq
      rw [mlPoly_restrictPoly_true] at hmq
      obtain ⟨m', hm', rfl⟩ :=
        Finset.mem_image.mp (support_restrictPoly_true_subset v (mlPoly p) hmq)
      have := degree_erase_le v m'
      exact Finset.mem_image.mpr ⟨m', mem_wideMonoms.mpr ⟨⟨p, hp, hm'⟩, by omega⟩, rfl⟩
    exact hlift (ih (S.erase v) hS_er (by omega) h' x₀ hx₀ hlt0)
      (ih (S.erase v) hS_er (by omega) (h' + 1) x₁ hx₁
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hM1_card) hlt))

end WideMonoms

end SOS.Psatz

end Cslib.Logic.PL
