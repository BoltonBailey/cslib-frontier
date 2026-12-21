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

/-!
# Boolean box inequalities, single-variable restriction, and multilinear normal form

Algebraic primitives over the Boolean cube `{0, 1} ^ V` used by the primal Positivstellensatz
size–degree tradeoff (`SumOfSquares.SizeDegree`):

* **Restricted box and Boolean constraints:** `boxIneqsOn` and `boolAxiomsOn` (complementing
  `SOS.Psatz.boxIneqs` and `SOS.Psatz.booleanAxioms`), with variable-support bounds via
  `MvPolynomial.vars`.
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
* `Cslib.Logic.PL.SOS.Psatz.restrictPoly`: single-variable Boolean restriction homomorphism.
* `Cslib.Logic.PL.SOS.Psatz.mlMonom`, `Cslib.Logic.PL.SOS.Psatz.mlPoly`: squarefree monomial core
  and multilinear normal form modulo `X v ^ 2 - X v`.
* `Cslib.Logic.PL.SOS.Psatz.wideMonoms`: squarefree monomials of degree `> d` occurring in the
  multilinearized supports of a polynomial list.

## Main results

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
open Cslib.ForMathlib.MvPolynomial (aeval_update_X_C_monomial aeval_update_X_one_monomial
  exists_mem_support_of_mem_support_aeval_update_X_C)
open Cslib.ForMathlib.Nat (mul_pow_lt_pow_of_mul_le ne_zero_of_mul_sub_pow_lt_pow)

namespace SOS.Psatz

/-! ### 1. Boolean box inequalities and active-variable support -/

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
    boxIneqsOn (Finset.univ : Finset V) R = boxIneqs V R :=
  Set.ext fun _ => by simp [boxIneqsOn, mem_boxIneqs, eq_comm, exists_or]

theorem boolAxiomsOn_univ [Fintype V] :
    boolAxiomsOn (Finset.univ : Finset V) R = booleanAxioms V R :=
  Set.ext fun _ => by simp [boolAxiomsOn, mem_booleanAxioms, eq_comm]

theorem vars_subset_of_mem_boxIneqsOn {S : Finset V} {f : MvPolynomial V R}
    (hf : f ∈ boxIneqsOn S R) : f.vars ⊆ S := by
  classical
  obtain ⟨u, hu, rfl | rfl⟩ := hf
  · exact vars_X_subset.trans (singleton_subset_iff.2 hu)
  · exact (vars_sub_subset _).trans
      (union_subset (by simp) (vars_X_subset.trans (singleton_subset_iff.2 hu)))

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
    (p : MvPolynomial V R) : (restrictPoly v b p).totalDegree ≤ p.totalDegree :=
  Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun u => by
    by_cases h : u = v <;> cases b <;> simp [h, totalDegree_X_le]) p

private theorem restrictPoly_monomial_false [DecidableEq V] (v : V) (m : V →₀ ℕ) (a : R) :
    restrictPoly v false (monomial m a) = if v ∈ m.support then 0 else monomial m a := by
  rw [restrictPoly, ite_eq_right Bool.false_ne_true, ← C_0, aeval_update_X_C_monomial]
  split_ifs with hv <;> simp [Finsupp.mem_support_iff.1, Finsupp.notMem_support_iff.1, hv, zero_pow]

private theorem restrictPoly_monomial_true [DecidableEq V] (v : V) (m : V →₀ ℕ) (a : R) :
    restrictPoly v true (monomial m a) = monomial (m.erase v) a := by
  simpa [restrictPoly] using aeval_update_X_one_monomial (R := R) v m a

private theorem exists_mem_support_of_restrictPoly [DecidableEq V] {v : V} {b : Bool}
    {p : MvPolynomial V R} {m : V →₀ ℕ} (hm : m ∈ (restrictPoly v b p).support) :
    ∃ m' ∈ p.support, m'.erase v = m ∧ (b = false → v ∉ m'.support) := by
  obtain ⟨m', hm's, rfl, hc⟩ := exists_mem_support_of_mem_support_aeval_update_X_C
    (c := if b then (1 : R) else 0) (by cases b <;> simpa [restrictPoly] using hm)
  exact ⟨m', hm's, rfl, fun hb hv => hc (by simp [hb, zero_pow (Finsupp.mem_support_iff.1 hv)])⟩

theorem vars_restrictPoly_subset [DecidableEq V] (v : V) (b : Bool) (p : MvPolynomial V R) :
    (restrictPoly v b p).vars ⊆ p.vars.erase v := fun u hu =>
  let ⟨_, hm, hum⟩ := (mem_vars_iff_mem_support u).1 hu
  let ⟨m', hm's, heq, _⟩ := exists_mem_support_of_restrictPoly hm
  let ⟨hne, hu'⟩ := mem_erase.1 (Finsupp.support_erase (a := v) (f := m') ▸ heq.symm ▸ hum)
  mem_erase.2 ⟨hne, (mem_vars_iff_mem_support u).2 ⟨m', hm's, hu'⟩⟩

/-- For an affine polynomial `f` (`f.totalDegree ≤ 1`),
`f - restrictPoly v false f = C (f.coeff (single v 1)) * X v`. -/
theorem affine_sub_restrict_false [DecidableEq V] {f : MvPolynomial V R}
    (hf : f.totalDegree ≤ 1) (v : V) :
    f - restrictPoly v false f = C (f.coeff (Finsupp.single v 1)) * X v := by
  conv_lhs => rw [f.as_sum, map_sum, ← sum_sub_distrib]
  rw [X, C_mul_monomial, mul_one, sum_eq_single (Finsupp.single v 1)]
  · simp [restrictPoly_monomial_false]
  · intro m hm hne
    rw [restrictPoly_monomial_false, ite_eq_right fun hv => hne ?_, sub_self]
    have hle : Finsupp.single v 1 ≤ m :=
      Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))
    have hdeg : (Finsupp.single v 1 + (m - Finsupp.single v 1)).degree ≤ 1 :=
      (add_tsub_cancel_of_le hle).symm ▸ (le_totalDegree hm).trans hf
    rw [map_add, Finsupp.degree_single] at hdeg
    rw [← add_tsub_cancel_of_le hle,
      (Finsupp.degree_eq_zero_iff (m - Finsupp.single v 1)).1 (by omega), add_zero]
  · exact fun h => by simp [notMem_support_iff.1 h]

/-- For an affine polynomial `f` (`f.totalDegree ≤ 1`),
`f - restrictPoly v true f = -C (f.coeff (single v 1)) * (1 - X v)`. -/
theorem affine_sub_restrict_true [DecidableEq V] {f : MvPolynomial V R}
    (hf : f.totalDegree ≤ 1) (v : V) :
    f - restrictPoly v true f = -C (f.coeff (Finsupp.single v 1)) * (1 - X v) := by
  have h0 := affine_sub_restrict_false hf v
  have h1 := congrArg (restrictPoly v true) h0
  rw [map_sub, map_mul, restrictPoly_X_eq, ite_eq_left rfl, mul_one, ← AlgHom.comp_apply,
    AlgHom.congr_fun ((algHom_ext fun u => by by_cases h : u = v <;> simp [restrictPoly, h]) :
      (restrictPoly (R := R) v true).comp (restrictPoly v false) = restrictPoly v false) f,
    ← algebraMap_eq, AlgHom.commutes, algebraMap_eq] at h1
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

open Classical in
private theorem support_mlMonom (m : V →₀ ℕ) : (mlMonom m).support = m.support :=
  Finset.ext fun _ => by simp [mlMonom_apply]

private theorem degree_mlMonom (m : V →₀ ℕ) : (mlMonom m).degree = m.support.card := by
  simp [mlMonom, map_sum, Finsupp.degree_single]

private theorem degree_mlMonom_le (m : V →₀ ℕ) : (mlMonom m).degree ≤ m.degree :=
  (degree_mlMonom m).trans_le <| card_eq_sum_ones m.support ▸
    sum_le_sum fun _ hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)

open Classical in
private theorem mlMonom_add_mlMonom (m₁ m₂ : V →₀ ℕ) :
    mlMonom (mlMonom m₁ + m₂) = mlMonom (m₁ + m₂) :=
  Finsupp.ext fun _ => by simp [mlMonom_apply, Finsupp.mem_support_iff]

open Classical in
private theorem mlMonom_add_single_two (m : V →₀ ℕ) (v : V) :
    mlMonom (m + Finsupp.single v 2) = mlMonom (m + Finsupp.single v 1) :=
  Finsupp.ext fun u => by by_cases huv : v = u <;> simp [mlMonom_apply, huv]

open Classical in
private theorem mlMonom_erase (v : V) (m : V →₀ ℕ) :
    mlMonom (m.erase v) = (mlMonom m).erase v :=
  Finsupp.ext fun u => by by_cases h : u = v <;> simp [mlMonom_apply, h]

private theorem degree_erase_le (v : V) (m : V →₀ ℕ) : (m.erase v).degree ≤ m.degree :=
  (Nat.le_add_right _ _).trans_eq (by rw [← map_add, Finsupp.erase_add_single])

/-- Multilinear normal form modulo `X v ^ 2 - X v`. -/
@[expose] noncomputable def mlPoly (p : MvPolynomial V R) : MvPolynomial V R :=
  ∑ m ∈ p.support, monomial (mlMonom m) (p.coeff m)

private theorem mlPoly_eq_sum_subset {p : MvPolynomial V R} {s : Finset (V →₀ ℕ)}
    (hs : p.support ⊆ s) : mlPoly p = ∑ m ∈ s, monomial (mlMonom m) (p.coeff m) :=
  sum_subset hs fun _ _ hm => by rw [notMem_support_iff.1 hm, map_zero]

private theorem mlPoly_zero : mlPoly (0 : MvPolynomial V R) = 0 := by
  simp [mlPoly]

open Classical in
private theorem mlPoly_monomial (m : V →₀ ℕ) (a : R) :
    mlPoly (monomial m a) = monomial (mlMonom m) a := by
  by_cases ha : a = 0 <;> simp [mlPoly, support_monomial, ha]

theorem mlPoly_one : mlPoly (1 : MvPolynomial V R) = 1 := by
  simpa [← C_1, ← monomial_zero', mlMonom] using mlPoly_monomial (0 : V →₀ ℕ) (1 : R)

theorem mlPoly_add (p q : MvPolynomial V R) : mlPoly (p + q) = mlPoly p + mlPoly q := by
  classical
  rw [mlPoly_eq_sum_subset (s := p.support ∪ q.support) support_add,
    mlPoly_eq_sum_subset subset_union_left, mlPoly_eq_sum_subset subset_union_right,
    ← sum_add_distrib]
  exact sum_congr rfl fun m _ => (monomial (mlMonom m)).map_add _ _

theorem mlPoly_list_sum (L : List (MvPolynomial V R)) :
    mlPoly L.sum = (L.map mlPoly).sum :=
  List.rec mlPoly_zero (fun _ _ ih => by simp [mlPoly_add, ih]) L

private theorem mlPoly_mul_mlPoly_left (p q : MvPolynomial V R) :
    mlPoly (mlPoly p * q) = mlPoly (p * q) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp only [mlPoly_add, add_mul, ih₁, ih₂]
  | monomial _ _ =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ ih₁ ih₂ => simp only [mul_add, mlPoly_add, ih₁, ih₂]
    | monomial _ _ => simp only [mlPoly_monomial, monomial_mul_monomial, mlMonom_add_mlMonom]

open Classical in
private theorem exists_mem_support_of_mem_support_mlPoly {p : MvPolynomial V R} {m : V →₀ ℕ}
    (hm : m ∈ (mlPoly p).support) : ∃ m₀ ∈ p.support, mlMonom m₀ = m :=
  let ⟨m₀, hm₀, hmm⟩ := mem_biUnion.1 (support_sum hm)
  ⟨m₀, hm₀, (mem_singleton.1 (support_monomial_subset hmm)).symm⟩

theorem card_support_mlPoly_le (p : MvPolynomial V R) :
    (mlPoly p).support.card ≤ p.support.card := by
  classical
  exact (card_le_card (t := p.support.image mlMonom) fun _ hm =>
    let ⟨m₀, hm₀, h⟩ := exists_mem_support_of_mem_support_mlPoly hm
    mem_image.2 ⟨m₀, hm₀, h⟩).trans card_image_le

private theorem degree_eq_card_support_of_mem_support_mlPoly {p : MvPolynomial V R} {m : V →₀ ℕ}
    (hm : m ∈ (mlPoly p).support) : m.degree = m.support.card :=
  let ⟨m₀, _, h⟩ := exists_mem_support_of_mem_support_mlPoly hm
  h ▸ (degree_mlMonom m₀).trans (congrArg Finset.card (support_mlMonom m₀).symm)

/-- Multilinear reduction cannot increase total degree. -/
theorem totalDegree_mlPoly_le (p : MvPolynomial V R) :
    (mlPoly p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ hm =>
    let ⟨m₀, hm₀, h⟩ := exists_mem_support_of_mem_support_mlPoly hm
    h ▸ (degree_mlMonom_le m₀).trans (le_totalDegree hm₀)

/-- Evaluating `mlPoly p` on any Boolean assignment `x : V → Bool` (read as `0`/`1` in any
commutative semiring `R`) agrees with evaluating `p`. -/
theorem eval_mlPoly_bitVal (p : MvPolynomial V R) (x : V → Bool) :
    eval (fun v => Cslib.BitString.bitVal R (x v)) (mlPoly p) =
      eval (fun v => Cslib.BitString.bitVal R (x v)) p := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ihp ihq => simp only [mlPoly_add, map_add, ihp, ihq]
  | monomial m a =>
    classical
    simp only [mlPoly_monomial, eval_monomial, Finsupp.prod, support_mlMonom]
    exact congrArg (a * ·) (prod_congr rfl fun v hv => by
      cases x v <;> simp [mlMonom_apply, hv, Cslib.BitString.bitVal, Finsupp.mem_support_iff.1 hv])

/-- Evaluation at the all-zeros point ignores multilinearization. -/
theorem eval_zero_mlPoly (p : MvPolynomial V R) :
    eval (fun _ : V => (0 : R)) (mlPoly p) = eval (fun _ : V => (0 : R)) p := by
  simpa [Cslib.BitString.bitVal] using eval_mlPoly_bitVal p (fun _ => false)

/-- Multilinear reduction cannot introduce new variables. -/
theorem vars_mlPoly_subset (p : MvPolynomial V R) : (mlPoly p).vars ⊆ p.vars := fun u hu =>
  let ⟨_, hm, hum⟩ := (mem_vars_iff_mem_support u).1 hu
  let ⟨m₀, hm₀, h⟩ := exists_mem_support_of_mem_support_mlPoly hm
  (mem_vars_iff_mem_support u).2 ⟨m₀, hm₀, support_mlMonom m₀ ▸ h ▸ hum⟩

end MultilinearSemiring

section MultilinearRing

variable {V R : Type*} [CommRing R]

theorem mlPoly_neg (p : MvPolynomial V R) : mlPoly (-p) = -mlPoly p :=
  eq_neg_of_add_eq_zero_right (by rw [← mlPoly_add, add_neg_cancel, mlPoly_zero])

theorem mlPoly_mul_boolAxiom (q : MvPolynomial V R) (v : V) :
    mlPoly (q * (X v ^ 2 - X v)) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp only [add_mul, mlPoly_add, ih₁, ih₂, add_zero]
  | monomial _ _ =>
    rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, mul_one,
      sub_eq_add_neg, mlPoly_add, mlPoly_neg, mlPoly_monomial, mlPoly_monomial,
      mlMonom_add_single_two, add_neg_cancel]

theorem mlPoly_restrictPoly_false [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    mlPoly (restrictPoly v false p) = restrictPoly v false (mlPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ihp ihq => simp only [map_add, mlPoly_add, ihp, ihq]
  | monomial _ _ =>
    rw [restrictPoly_monomial_false, mlPoly_monomial, restrictPoly_monomial_false, support_mlMonom]
    split_ifs <;> simp only [mlPoly_zero, mlPoly_monomial]

theorem mlPoly_restrictPoly_true [DecidableEq V] (v : V) (p : MvPolynomial V R) :
    mlPoly (restrictPoly v true p) = restrictPoly v true (mlPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ ihp ihq => simp only [map_add, mlPoly_add, ihp, ihq]
  | monomial _ _ => simp only [restrictPoly_monomial_true, mlPoly_monomial, mlMonom_erase]

theorem mlPoly_mul_mlPoly_sq (a b c : MvPolynomial V R) :
    mlPoly (a * (mlPoly b) ^ 2 * c) = mlPoly (a * b ^ 2 * c) := by
  rw [show a * (mlPoly b) ^ 2 * c = mlPoly b * (a * mlPoly b * c) by ring, mlPoly_mul_mlPoly_left,
    show b * (a * mlPoly b * c) = mlPoly b * (a * b * c) by ring, mlPoly_mul_mlPoly_left,
    show b * (a * b * c) = a * b ^ 2 * c by ring]

/-- Reducing a single monomial to its squarefree core modulo `boolAxiomsOn S R` within its own
degree. -/
private theorem monomial_sub_mlMonom_mem_eqIdeal {S : Finset V} (m : V →₀ ℕ)
    (hmS : m.support ⊆ S) (a : R) :
    monomial m a - monomial (mlMonom m) a ∈ eqIdeal (boolAxiomsOn S R) m.degree := by
  classical
  induction hd : m.degree generalizing m with
  | zero => simp [(Finsupp.degree_eq_zero_iff m).1 hd, mlMonom, zero_mem]
  | succ d ih =>
    by_cases hsq : ∀ u, m u ≤ 1
    · rw [show mlMonom m = m from Finsupp.ext fun u => by
        have := hsq u
        simp only [mlMonom_apply, Finsupp.mem_support_iff]
        split_ifs <;> omega, sub_self]
      exact zero_mem _
    · obtain ⟨u, h2⟩ : ∃ u, 1 < m u := by simpa using hsq
      set m₀ := m - Finsupp.single u 2
      have hm : m₀ + Finsupp.single u 2 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h2)
      have hml : mlMonom (m₀ + Finsupp.single u 1) = mlMonom m :=
        hm ▸ (mlMonom_add_single_two m₀ u).symm
      rw [← hm, map_add, Finsupp.degree_single] at hd
      rw [← sub_add_sub_cancel (monomial m a) (monomial (m₀ + Finsupp.single u 1) a), ← hml]
      refine add_mem ?_ (eqIdeal_mono Set.Subset.rfl (Nat.le_succ d)
        (ih _ (by rwa [← support_mlMonom, hml, support_mlMonom]) <| by
          rw [map_add, Finsupp.degree_single]
          omega))
      have hdm : (monomial m₀ a).totalDegree ≤ m₀.degree := totalDegree_monomial_le m₀ a
      convert mul_mem_eqIdeal_of_mem (E := boolAxiomsOn S R) (d := d + 1) (h := monomial m₀ a)
        ⟨u, hmS (Finsupp.mem_support_iff.2 (by omega)), rfl⟩ (by total_degree [hdm]) using 1
      rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, hm]

/-- Every polynomial `p` with variables in `S` differs from `mlPoly p` by an element of
`eqIdeal (boolAxiomsOn S R) p.totalDegree`. -/
theorem sub_mlPoly_mem_eqIdeal {S : Finset V} {p : MvPolynomial V R} (hp : p.vars ⊆ S) :
    p - mlPoly p ∈ eqIdeal (boolAxiomsOn S R) p.totalDegree := by
  rw [show p - mlPoly p =
      ∑ m ∈ p.support, (monomial m (p.coeff m) - monomial (mlMonom m) (p.coeff m)) by
    rw [sum_sub_distrib, ← p.as_sum, mlPoly]]
  exact sum_mem fun m hm => eqIdeal_mono Set.Subset.rfl (le_totalDegree hm)
    (monomial_sub_mlMonom_mem_eqIdeal m ((support_subset_vars_of_mem_support hm).trans hp) _)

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
  rw [wideMonoms, mem_filter]
  exact and_congr_left fun _ => List.rec (by simp) (fun _ _ ih => by simp [ih]) ps

theorem card_wideMonoms_le_sum_support [DecidableEq V] (d : ℕ) (ps : List (MvPolynomial V R)) :
    (wideMonoms d ps).card ≤ (ps.map fun p => p.support.card).sum :=
  (card_le_card (filter_subset _ _)).trans <| List.rec (by simp)
    (fun p _ ih => (card_union_le _ _).trans (Nat.add_le_add (card_support_mlPoly_le p) ih)) ps

theorem wideMonoms_eq_empty_of_card_le [DecidableEq V] {d : ℕ} {S : Finset V}
    {ps : List (MvPolynomial V R)} (hsupp : ∀ p ∈ ps, p.vars ⊆ S) (hd : S.card ≤ d) :
    wideMonoms d ps = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hm =>
    let ⟨⟨p, hp, hmp⟩, hdeg⟩ := mem_wideMonoms.1 hm
    not_lt_of_ge ((degree_eq_card_support_of_mem_support_mlPoly hmp).trans_le <|
      (card_le_card ((support_subset_vars_of_mem_support hmp).trans
        ((vars_mlPoly_subset p).trans (hsupp p hp)))).trans hd) hdeg

/-- Double counting on heavy multilinear monomials: if `M` is nonempty and every `m ∈ M` has
`m.support ⊆ S` and `d < m.support.card`, then some `v ∈ S` lies in strictly more than a `d / |S|`
fraction of `M`. -/
private theorem exists_var_in_many_wide [DecidableEq V] {S : Finset V} {M : Finset (V →₀ ℕ)} {d : ℕ}
    (hMne : M.Nonempty) (hMsub : ∀ m ∈ M, m.support ⊆ S)
    (hMd : ∀ m ∈ M, d < m.support.card) :
    ∃ v ∈ S, d * M.card < (M.filter fun m => v ∈ m.support).card * S.card := by
  obtain ⟨m₀, hm₀⟩ := hMne
  have hsum : M.card * (d + 1) ≤ ∑ v ∈ S, #{m ∈ M | v ∈ m.support} := by
    simp_rw [card_filter]
    rw [sum_comm]
    simpa only [sum_const, smul_eq_mul] using
      sum_le_sum (s := M) (f := fun _ => d + 1) fun m hm => by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hMsub m hm)]
      exact hMd m hm
  obtain ⟨v, hvS, hv⟩ := exists_le_of_sum_le
    ((card_pos.1 (Nat.zero_lt_of_lt (hMd m₀ hm₀))).mono (hMsub m₀ hm₀))
    (by
      simpa [sum_const, smul_eq_mul, ← mul_sum, Nat.mul_comm (d + 1)] using
        Nat.mul_le_mul_left S.card hsum :
      ∑ _ ∈ S, (d + 1) * M.card ≤ ∑ v ∈ S, S.card * #{m ∈ M | v ∈ m.support})
  exact ⟨v, hvS, (Nat.lt_add_of_pos_right (card_pos.2 ⟨m₀, hm₀⟩)).trans_le
    (Nat.add_one_mul d M.card ▸ Nat.mul_comm S.card _ ▸ hv)⟩

private theorem exists_wideMonom_of_restrict [DecidableEq V] {d : ℕ} {v : V} {b : Bool}
    {ps qs : List (MvPolynomial V R)} (hsub : ∀ q ∈ qs, ∃ p ∈ ps, q = restrictPoly v b p)
    {m : V →₀ ℕ} (hm : m ∈ wideMonoms d qs) :
    ∃ m' ∈ wideMonoms d ps, m'.erase v = m ∧ (b = false → v ∉ m'.support) := by
  obtain ⟨⟨q, hq, hmq⟩, hdeg⟩ := mem_wideMonoms.1 hm
  obtain ⟨p, hp, rfl⟩ := hsub q hq
  obtain ⟨m', hm', rfl, hv⟩ := exists_mem_support_of_restrictPoly
    ((b.casesOn (mlPoly_restrictPoly_false v p) (mlPoly_restrictPoly_true v p) :
      mlPoly (restrictPoly v b p) = restrictPoly v b (mlPoly p)) ▸ hmq)
  exact ⟨m', mem_wideMonoms.2 ⟨⟨p, hp, hm'⟩, hdeg.trans_le (degree_erase_le v m')⟩, rfl, hv⟩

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
  induction hcard : S.card generalizing S h x with
  | zero => exact hbase hx (wideMonoms_eq_empty_of_card_le (hsupp hx) (by omega))
  | succ n ih =>
    set M := wideMonoms d (polys x)
    by_cases hM0 : M.card = 0
    · exact hbase hx (card_eq_zero.1 hM0)
    obtain ⟨h', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
      (ne_zero_of_mul_sub_pow_lt_pow (Nat.pos_of_ne_zero hM0) hlt).2
    obtain ⟨v, hvS, hmany⟩ := exists_var_in_many_wide (card_pos.1 (Nat.pos_of_ne_zero hM0))
      (fun _ hm => let ⟨⟨p, hp, hmp⟩, _⟩ := mem_wideMonoms.1 hm
        (support_subset_vars_of_mem_support hmp).trans
          ((vars_mlPoly_subset p).trans (hsupp hx p hp)))
      (fun _ hm => let ⟨⟨_, _, hmp⟩, hdeg⟩ := mem_wideMonoms.1 hm
        degree_eq_card_support_of_mem_support_mlPoly hmp ▸ hdeg)
    obtain ⟨x₀, x₁, hx₀, hsub₀, hx₁, hsub₁, hlift⟩ := hstep (h := h') hx hvS
    have hS_er : (S.erase v).card = n := by rw [card_erase_of_mem hvS, hcard, Nat.add_sub_cancel]
    have hM0_sub : wideMonoms d (polys x₀) ⊆ M.filter fun m => v ∉ m.support := fun _ hm =>
      let ⟨m', hm', heq, hv⟩ := exists_wideMonom_of_restrict hsub₀ hm
      heq ▸ (Finsupp.erase_of_notMem_support (hv rfl)).symm ▸ mem_filter.2 ⟨hm', hv rfl⟩
    have hlt0 : (wideMonoms d (polys x₀)).card * (N₀ - d) ^ h' < N₀ ^ h' :=
      mul_pow_lt_pow_of_mul_le ((Nat.sub_mul N₀ d M.card).symm ▸ Nat.le_sub_of_add_le (by
        have h1 := Nat.mul_le_mul_right N₀ <|
          (Nat.add_le_add_right (card_le_card hM0_sub) _).trans_eq
          ((add_comm _ _).trans (card_filter_add_card_filter_not _))
        have h2 := hmany.trans_le (Nat.mul_le_mul_left _ hSN₀)
        rw [Nat.add_mul, Nat.mul_comm M.card N₀] at h1
        omega)) hlt
    exact hlift (ih (card_erase_le.trans hSN₀) hx₀ hlt0 hS_er)
      (ih (card_erase_le.trans hSN₀) hx₁ (lt_of_le_of_lt (Nat.mul_le_mul_right _ <|
        (card_le_card (t := M.image (·.erase v)) fun _ hm =>
          let ⟨m', hm', heq, _⟩ := exists_wideMonom_of_restrict hsub₁ hm
          mem_image.2 ⟨m', hm', heq⟩).trans card_image_le) hlt) hS_er)

end WideMonoms

end SOS.Psatz

end Cslib.Logic.PL
