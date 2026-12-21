/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Multilinearity
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.Fin.Counting
import CslibFrontier.Foundations.Data.Hamming.Expansion
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polynomial soundness of the individual-degree-`d` axis-parallel test

This module generalizes Babai–Fortnow–Lund's polynomial soundness theorem for the axis-parallel
multilinearity test (Section 5 of [BabaiFortnowLund1991], `d = 1`) to arbitrary individual degree
`d : ℕ`, unifying both the general-`d` low-degree test and `d = 1` multilinearity soundness
(`CslibFrontier.Foundations.Data.Code.MultilinearitySoundness`):

1. **Univariate and multivariate degree-`d` predicates (`Cslib.Code.IsPolyDeg`,
   `Cslib.Code.IsIndividualDeg`):** a function `g : (Fin n → F) → F` over a field `F`
   satisfies `IsIndividualDeg d g` iff every axis-parallel restriction agrees with a univariate
   polynomial of degree at most `d`, iff `g` is the evaluation of some
   `P ∈ MvPolynomial.restrictDegree (Fin n) F d`
   (`Cslib.Code.isIndividualDeg_eval_of_mem_restrictDegree`,
   `Cslib.Code.exists_mem_restrictDegree_of_isIndividualDeg`). At `d = 1` these coincide with
   `Cslib.Code.IsAffineFun` and `Cslib.Code.IsMultilinear`
   (`Cslib.Code.isPolyDeg_one_iff_isAffineFun`,
   `Cslib.Code.isIndividualDeg_one_iff_isMultilinear`).
2. **Self-improvement lemma (`Cslib.Code.IsIndividualDeg.hammingDist_le_of_two_mul_le_approx`):**
   generalizing BFL Lemma 5.10 from `1` to `d` intersection points per distinct axis-parallel
   degree-`≤ d` line: if `IsIndividualDeg d g` and `2 * hammingDist f g ≤ |F| ^ n`, then
   `hammingDist f g ≤ (2 n + 1) (∑ᵢ |Wᵢ| + n δ |F| ^ n) + 2 n ^ 2 d |F| ^ (n - 1)`.
3. **Dimension induction via `(d + 1)`-slice Lagrange interpolation
   (`Cslib.Code.exists_isIndividualDeg_hammingDist_lt_of_approx`,
   `Cslib.Code.exists_restrictDegree_hammingDist_lt_of_lineOracle`):**
   when `|F| ≥ 20 n ^ 2 d (d + 1)`, `δ ≤ 1 / (200 n ^ 2 (d + 1))`, and
   `ε ≤ 1 / (400 n ^ 3 (d + 1))` (reducing at `d = 1` to the exact BFL constants `40 n ^ 2`,
   `1 / (400 n ^ 2)`, `1 / (800 n ^ 3)`), if in every direction fewer than an `ε` fraction of
   lines fail `IsApproxPolyDeg d δ` (which forces `0 ≤ δ`), or if `0 ≤ δ` and a degree-`≤ d`
   axis-line oracle agrees with `f` with expected rejection probability `< ε * δ / n`, then `f`
   agrees with a degree-`≤ d` polynomial outside fewer than a `3 n ^ 2 (ε + δ + d / |F|)` fraction
   of `F ^ n`.
4. **Schwartz–Zippel bound (`Cslib.Code.card_eval_eq_zero_le_of_restrictDegree`):**
   any nonzero polynomial in `MvPolynomial.restrictDegree (Fin n) F d` has at most
   `n * d * |F| ^ (n - 1)` zeros in `F ^ n`.

*Note on citations*: the primary PDF for [BabaiFortnowLund1991] was not re-verified on disk here;
the section/lemma/theorem numbers follow `CslibFrontier.Foundations.Data.Code.Multilinearity`
(locator not re-verified against primary PDF). The general-`d` extension is an original formal
generalization of that argument.

## Main definitions

* `Cslib.Code.IsPolyDeg`: univariate function agreeing with a polynomial of degree at most `d`.
* `Cslib.Code.IsIndividualDeg`: multivariate function whose every axis-parallel restriction has
  `IsPolyDeg d`.
* `Cslib.Code.IsApproxPolyDeg`, `Cslib.Code.wrongPointsApproxDeg`: `δ`-approximate degree-`≤ d`
  axis lines.

## Main results

* `Cslib.Code.isPolyDeg_one_iff_isAffineFun`, `Cslib.Code.isIndividualDeg_one_iff_isMultilinear`:
  exact equivalence with `IsAffineFun` and `IsMultilinear` at `d = 1`.
* `Cslib.Code.exists_mem_restrictDegree_of_isIndividualDeg`: equivalence with
  `MvPolynomial.restrictDegree (Fin n) F d`.
* `Cslib.Code.card_eval_eq_zero_le_of_restrictDegree`: Schwartz–Zippel bound for
  `MvPolynomial.restrictDegree (Fin n) F d`.
* `Cslib.Code.IsIndividualDeg.hammingDist_le_of_two_mul_le_approx`: general-`d` self-improvement.
* `Cslib.Code.exists_isIndividualDeg_hammingDist_lt_of_approx`,
  `Cslib.Code.exists_restrictDegree_hammingDist_lt_of_lineOracle`: polynomial soundness of the
  individual-degree-`d` axis-line test.

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*, Section 5][BabaiFortnowLund1991]
-/

public section

open Cslib.ForMathlib.Fin (card_filter_zero_tail)

namespace Cslib.Code

open Finset Function MvPolynomial Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Univariate and multivariate individual-degree-`d` predicates -/

/-- A univariate function `g : F → F` has degree at most `d` when it equals `P.eval` for some
univariate polynomial `P` with `P.natDegree ≤ d`. -/
@[expose] def IsPolyDeg (d : ℕ) (g : F → F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = g t

/-- A multivariate function `f : (ι → F) → F` has individual degree at most `d` when its
restriction to every axis-parallel line has `IsPolyDeg d`. -/
@[expose] def IsIndividualDeg {ι : Type*} [DecidableEq ι] (d : ℕ) (f : (ι → F) → F) : Prop :=
  ∀ x i, IsPolyDeg d (lineRestrict f x i)

omit [Fintype F] [DecidableEq F] in
/-- Univariate degree at most `1` coincides with `Cslib.Code.IsAffineFun`. -/
theorem isPolyDeg_one_iff_isAffineFun {g : F → F} : IsPolyDeg 1 g ↔ IsAffineFun g := by
  refine ⟨fun ⟨P, hP, hPeval⟩ => ⟨P.coeff 1, P.coeff 0, fun t => ?_⟩,
    fun ⟨a, b, hg⟩ => ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, by compute_degree!,
      fun t => by simp [hg t]⟩⟩
  rw [← hPeval t, Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hP)]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Individual degree at most `1` coincides with `Cslib.Code.IsMultilinear`. -/
theorem isIndividualDeg_one_iff_isMultilinear {ι : Type*} [DecidableEq ι] {f : (ι → F) → F} :
    IsIndividualDeg 1 f ↔ IsMultilinear f :=
  forall₂_congr fun _ _ => isPolyDeg_one_iff_isAffineFun

omit [Fintype F] [DecidableEq F] in
private theorem card_le_of_eqOn_isPolyDeg_ne {d : ℕ} {g₁ g₂ : F → F} {S : Finset F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂) (hne : g₁ ≠ g₂)
    (heq : ∀ t ∈ S, g₁ t = g₂ t) : #S ≤ d := by
  classical
  obtain ⟨P₁, hP₁, he₁⟩ := h₁
  obtain ⟨P₂, hP₂, he₂⟩ := h₂
  have hsub_ne : P₁ - P₂ ≠ 0 := fun h0 => hne <| funext fun t => by
    rw [← he₁, ← he₂, sub_eq_zero.mp h0]
  refine (card_le_card (t := (P₁ - P₂).roots.toFinset) fun t ht => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le P₁ P₂).trans (max_le hP₁ hP₂))))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
    Polynomial.eval_sub, he₁ t, he₂ t, heq t ht, sub_self]

omit [Fintype F] [DecidableEq F] in
private theorem IsPolyDeg.eq_of_eqOn {d : ℕ} {g₁ g₂ : F → F} {S : Finset F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂) (hcard : d < #S)
    (heq : ∀ t ∈ S, g₁ t = g₂ t) : g₁ = g₂ :=
  by_contra fun hne => not_le_of_gt hcard (card_le_of_eqOn_isPolyDeg_ne h₁ h₂ hne heq)

/-- Two distinct degree-`≤ d` univariate functions agree on at most `d` points. -/
theorem card_eq_le_of_isPolyDeg_ne {d : ℕ} {g₁ g₂ : F → F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂) (hne : g₁ ≠ g₂) :
    #{t : F | g₁ t = g₂ t} ≤ d :=
  card_le_of_eqOn_isPolyDeg_ne h₁ h₂ hne fun _ ht => (mem_filter.mp ht).2

/-- Two degree-`≤ d` univariate functions agreeing on `d + 1` distinct points are equal. -/
theorem isPolyDeg_eq_of_card_eq_gt {d : ℕ} {g₁ g₂ : F → F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂)
    (hcard : d < #{t : F | g₁ t = g₂ t}) : g₁ = g₂ :=
  h₁.eq_of_eqOn h₂ hcard fun _ ht => (mem_filter.mp ht).2

omit [Fintype F] [DecidableEq F] in
/-- Every polynomial in `MvPolynomial.restrictDegree ι F d` evaluates to an `IsIndividualDeg d`
function. -/
theorem isIndividualDeg_eval_of_mem_restrictDegree {ι : Type*} [DecidableEq ι] {d : ℕ}
    {P : MvPolynomial ι F} (hP : P ∈ MvPolynomial.restrictDegree ι F d) :
    IsIndividualDeg d (fun x => MvPolynomial.eval x P) := by
  classical
  intro x i
  refine ⟨MvPolynomial.eval₂ Polynomial.C
    (fun j : ι => if j = i then Polynomial.X else Polynomial.C (x j)) P, ?_, fun t => ?_⟩
  · rw [MvPolynomial.eval₂_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm =>
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_))
    calc ∑ j ∈ m.support, ((if j = i then Polynomial.X else Polynomial.C (x j)) ^ m j).natDegree
        ≤ ∑ j ∈ m.support, if j = i then m i else 0 := Finset.sum_le_sum fun j _ => by
          split_ifs with hj <;> simp [hj]
      _ ≤ d := by
          have hm_le := (MvPolynomial.mem_restrictDegree ι P d).mp hP m hm i
          rw [Finset.sum_ite_eq']
          split_ifs <;> omega
  · change Polynomial.evalRingHom t _ = _
    rw [MvPolynomial.hom_eval₂]
    simp only [MvPolynomial.eval]
    congr 1
    · exact RingHom.ext fun _ => Polynomial.eval_C
    · exact funext fun j => by split_ifs with hj <;> simp [hj]

omit [Fintype F] [DecidableEq F] in
/-- Any `IsIndividualDeg d` function over a field `F` is the evaluation of a polynomial
in `MvPolynomial.restrictDegree (Fin n) F d`. -/
theorem exists_mem_restrictDegree_of_isIndividualDeg {n d : ℕ}
    {f : (Fin n → F) → F} (hf : IsIndividualDeg d f) :
    ∃ P ∈ MvPolynomial.restrictDegree (Fin n) F d, ∀ x, MvPolynomial.eval x P = f x := by
  classical
  have to_mem {P : MvPolynomial (Fin n) F} (hPdeg : ∀ i, P.degreeOf i ≤ d) :
      P ∈ MvPolynomial.restrictDegree (Fin n) F d :=
    (MvPolynomial.mem_restrictDegree _ _ _).mpr fun m hm i =>
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (hPdeg i)
  by_cases hS : ∃ S : Finset F, #S = d + 1
  · obtain ⟨S, hScard⟩ := hS
    let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
    let h : Fin (d + 1) ↪ F := ⟨fun k => (e k).val, fun _ _ hab => e.injective (Subtype.ext hab)⟩
    obtain ⟨P, hPdeg, -, hPgrid⟩ :=
      exists_degreeOf_le_eval_eq_lowDegreeExtension h (fun u => f (fun i => h (u i)))
    have hPmem := to_mem fun i => by simpa using hPdeg i
    have hPind := isIndividualDeg_eval_of_mem_restrictDegree hPmem
    have hagree : ∀ (k : ℕ) (x : Fin n → F),
        (∀ i : Fin n, k ≤ i.val → x i ∈ S) → MvPolynomial.eval x P = f x := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [show x = fun i => h (e.symm ⟨x i, hx i (Nat.zero_le _)⟩) from funext fun i =>
          (congrArg Subtype.val (e.apply_symm_apply ⟨x i, hx i (Nat.zero_le _)⟩)).symm, hPgrid]
      | succ k ih =>
        intro x hx
        by_cases hk : k < n
        · have hline := (hPind x ⟨k, hk⟩).eq_of_eqOn (S := S) (hf x ⟨k, hk⟩) (by omega) fun t ht =>
            ih (update x ⟨k, hk⟩ t) fun j hj => by
              rcases eq_or_ne j ⟨k, hk⟩ with rfl | hji
              · simpa using ht
              · simpa [hji] using hx j (lt_of_le_of_ne hj (Fin.val_ne_of_ne hji).symm)
          simpa [lineRestrict] using congrFun hline (x ⟨k, hk⟩)
        · exact ih x fun i hi => hx i (by omega)
    exact ⟨P, hPmem, fun x => hagree n x fun i hi => absurd i.isLt (not_lt_of_ge hi)⟩
  · have : Finite F := not_infinite_iff_finite.mp fun _ =>
      hS (Infinite.exists_subset_card_eq F (d + 1))
    have := Fintype.ofFinite F
    have hd : Fintype.card F ≤ d := not_lt.mp fun hlt =>
      let ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) hlt
      hS ⟨S, hScard⟩
    obtain ⟨P, hPdeg, -, hPeval⟩ :=
      exists_degreeOf_le_eval_eq_lowDegreeExtension (Function.Embedding.refl F) f
    exact ⟨P, to_mem fun i => (hPdeg i).trans ((Nat.sub_le _ _).trans hd), hPeval⟩

/-- **Schwartz–Zippel bound** for polynomials in `MvPolynomial.restrictDegree (Fin n) F d`:
a nonzero polynomial of individual degree at most `d` has at most `n * d * |F| ^ (n - 1)` roots
in `F ^ n`. -/
theorem card_eval_eq_zero_le_of_restrictDegree {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P ∈ MvPolynomial.restrictDegree (Fin n) F d)
    (hP0 : P ≠ 0) :
    #{x : Fin n → F | MvPolynomial.eval x P = 0} ≤ n * d * Fintype.card F ^ (n - 1) := by
  have htot : P.totalDegree ≤ n * d := Finset.sup_le fun m hm =>
    (Finsupp.sum_fintype _ _ fun _ => rfl).trans_le <|
      (Finset.sum_le_sum fun i _ => (MvPolynomial.mem_restrictDegree _ P d).mp hP m hm i).trans_eq
        (by simp)
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hP0 htot
  cases n with
  | zero =>
    have hne : MvPolynomial.eval default P ≠ 0 := by simpa using hsz
    simp [hne]
  | succ m =>
    rw [pow_succ, ← mul_assoc] at hsz
    exact Nat.le_of_mul_le_mul_right hsz Fintype.card_pos

/-! ### `δ`-approximate degree-`d` axis-line testing (generalized BFL Theorem 5.13) -/

/-- A univariate function is `δ`-approximately of degree at most `d` when some degree-`≤ d`
function agrees with it outside at most `δ * |F|` points. -/
@[expose] def IsApproxPolyDeg (d : ℕ) (δ : ℝ) (g : F → F) : Prop :=
  ∃ ℓ : F → F, IsPolyDeg d ℓ ∧ (#(univ.filter fun t => g t ≠ ℓ t) : ℝ) ≤ δ * Fintype.card F

/-- `0`-approximate degree `≤ d` is exact degree `≤ d`. -/
@[simp] theorem isApproxPolyDeg_zero {d : ℕ} {g : F → F} :
    IsApproxPolyDeg d (0 : ℝ) g ↔ IsPolyDeg d g := by
  refine ⟨fun ⟨ℓ, hℓ, hle⟩ => ?_, fun hg => ⟨g, hg, by simp⟩⟩
  simp only [zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff, mem_univ,
    true_implies, not_not] at hle
  rwa [funext hle]

open Classical in
/-- Points whose axis-parallel line in direction `i` is not `δ`-approximately of degree `≤ d`. -/
@[expose] noncomputable def wrongPointsApproxDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | ¬IsApproxPolyDeg d δ (lineRestrict f x i)}

omit [Field F] [Fintype F] [DecidableEq F] in
@[local simp] private theorem lineRestrict_update {n : ℕ} (f : (Fin n → F) → F) (x : Fin n → F)
    (i : Fin n) (t : F) : lineRestrict f (update x i t) i = lineRestrict f x i :=
  funext fun _ => by simp [lineRestrict]

open Classical in
@[local simp] private theorem mem_wrongPointsApproxDeg_update {n : ℕ} (f : (Fin n → F) → F)
    (d : ℕ) (δ : ℝ) (x : Fin n → F) (i : Fin n) (t : F) :
    update x i t ∈ wrongPointsApproxDeg f d δ i ↔ x ∈ wrongPointsApproxDeg f d δ i := by
  simp [wrongPointsApproxDeg]

open Classical in
private noncomputable def lineApproxDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ) (i : Fin n)
    (x : Fin n → F) : F → F :=
  if h : IsApproxPolyDeg d δ (lineRestrict f (update x i 0) i) then h.choose else fun _ => 0

open Classical in
@[local simp] private theorem lineApproxDeg_update {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) (x : Fin n → F) (t : F) :
    lineApproxDeg f d δ i (update x i t) = lineApproxDeg f d δ i x := by
  simp [lineApproxDeg]

open Classical in
private theorem lineApproxDeg_spec {n : ℕ} {f : (Fin n → F) → F} {d : ℕ} {δ : ℝ} {i : Fin n}
    {x : Fin n → F} (hx : x ∉ wrongPointsApproxDeg f d δ i) :
    IsPolyDeg d (lineApproxDeg f d δ i x) ∧
      (#(univ.filter fun t => lineRestrict f x i t ≠ lineApproxDeg f d δ i x t) : ℝ) ≤
        δ * Fintype.card F := by
  have hx' : IsApproxPolyDeg d δ (lineRestrict f (update x i 0) i) := by
    simpa [wrongPointsApproxDeg] using hx
  simpa only [lineApproxDeg, hx', ↓reduceDIte, ← lineRestrict_update f x i 0] using hx'.choose_spec

open Classical in
private noncomputable def corruptPointsDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | x ∉ wrongPointsApproxDeg f d δ i ∧ f x ≠ lineApproxDeg f d δ i x (x i)}

open Classical in
private theorem eq_lineApproxDeg_of_not_mem {n d : ℕ} {f : (Fin n → F) → F} {δ : ℝ} {i : Fin n}
    {x : Fin n → F} (hW : x ∉ wrongPointsApproxDeg f d δ i)
    (hC : x ∉ corruptPointsDeg f d δ i) :
    f x = lineApproxDeg f d δ i x (x i) := by
  simpa [corruptPointsDeg, hW] using hC

/-- Decompose `#S` into fibers along axis-parallel lines in direction `i`, indexed by base points
`u` with `u i = 0`. -/
private theorem card_eq_sum_axisFibers {n : ℕ} (S : Finset (Fin n → F)) (i : Fin n) :
    #S = ∑ u ∈ (univ.filter fun u : Fin n → F => u i = 0), #{t : F | update u i t ∈ S} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => update x i 0)
    (t := univ.filter fun u : Fin n → F => u i = 0) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun u hu => Finset.card_bij (fun x _ => x i) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    simpa only [← hx.2, update_idem, update_eq_self] using hx.1
  · intro x₁ hx₁ x₂ hx₂ h
    calc x₁ = update (update x₁ i 0) i (x₁ i) := by simp
      _ = update (update x₂ i 0) i (x₂ i) := by
          rw [(mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2, h]
      _ = x₂ := by simp
  · intro t ht
    exact ⟨update u i t, by simp [(mem_filter.mp ht).2, (mem_filter.mp hu).2], by simp⟩

private theorem card_le_of_axisFibers_le {n : ℕ} {S : Finset (Fin n → F)} (i : Fin n) {c : ℝ}
    (h : ∀ u : Fin n → F, (#{t : F | update u i t ∈ S} : ℝ) ≤ c) :
    (#S : ℝ) ≤ c * (Fintype.card F : ℝ) ^ (n - 1) := by
  rw [card_eq_sum_axisFibers S i, Nat.cast_sum]
  refine (sum_le_sum fun u _ => h u).trans_eq ?_
  have hbase : #(univ.filter fun u : Fin n → F => u i = 0) = Fintype.card F ^ (n - 1) := by
    simpa [Fintype.piFinset_univ] using
      Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset F) i (mem_univ 0)
  rw [sum_const, nsmul_eq_mul, hbase, Nat.cast_pow, mul_comm]

open Classical in
private theorem card_corruptPointsDeg_le {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (i : Fin n) :
    (#(corruptPointsDeg f d δ i) : ℝ) ≤ δ * (Fintype.card F : ℝ) ^ n := by
  refine (card_le_of_axisFibers_le i (c := δ * Fintype.card F) fun u => ?_).trans_eq ?_
  · by_cases hu : u ∈ wrongPointsApproxDeg f d δ i
    · simpa [corruptPointsDeg, hu] using mul_nonneg hδ (Nat.cast_nonneg _)
    · rw [show ({t : F | update u i t ∈ corruptPointsDeg f d δ i} : Finset F) =
          univ.filter fun t => lineRestrict f u i t ≠ lineApproxDeg f d δ i u t from
        Finset.ext fun _ => by
          simp only [mem_filter, mem_univ, true_and]
          simp [corruptPointsDeg, lineRestrict, hu]]
      exact (lineApproxDeg_spec hu).2
  · rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fin.pos i)]

open Classical in
private noncomputable def agreePointsApproxDeg {n : ℕ} (f g : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | x ∉ wrongPointsApproxDeg f d δ i ∧ lineApproxDeg f d δ i x ≠ lineRestrict g x i ∧
    lineApproxDeg f d δ i x (x i) = g x}

open Classical in
/-- Each line in direction `i` has at most `d` points where two distinct degree-`≤ d` fits agree,
so `agreePointsApproxDeg` has size at most `d * |F| ^ (n - 1)`. -/
private theorem card_agreePointsApproxDeg_le {n d : ℕ} {f g : (Fin n → F) → F}
    (hg : IsIndividualDeg d g) (δ : ℝ) (i : Fin n) :
    (#(agreePointsApproxDeg f g d δ i) : ℝ) ≤ (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
  refine card_le_of_axisFibers_le i fun u => ?_
  by_cases hu : u ∉ wrongPointsApproxDeg f d δ i ∧ lineApproxDeg f d δ i u ≠ lineRestrict g u i
  · rw [show ({t : F | update u i t ∈ agreePointsApproxDeg f g d δ i} : Finset F) =
        univ.filter fun t => lineApproxDeg f d δ i u t = lineRestrict g u i t from
      Finset.ext fun _ => by
        simp only [mem_filter, mem_univ, true_and]
        simp [agreePointsApproxDeg, lineRestrict, hu.1, hu.2]]
    exact_mod_cast card_eq_le_of_isPolyDeg_ne (lineApproxDeg_spec hu.1).1 (hg u i) hu.2
  · rw [filter_eq_empty_iff.mpr fun t _ => by
      simp only [agreePointsApproxDeg, mem_filter, mem_univ, true_and,
        mem_wrongPointsApproxDeg_update, lineApproxDeg_update, lineRestrict_update]
      exact fun h => hu ⟨h.1, h.2.1⟩]
    simp

/-- **Self-improvement lemma for individual degree `d`** (generalizing BFL Lemma 5.10):
if `IsIndividualDeg d g` and `2 * hammingDist f g ≤ |F| ^ n`, then
`hammingDist f g ≤ (2 n + 1) (∑ᵢ |Wᵢ| + n δ |F| ^ n) + 2 n ^ 2 d |F| ^ (n - 1)`. -/
theorem IsIndividualDeg.hammingDist_le_of_two_mul_le_approx {n d : ℕ} {f g : (Fin n → F) → F}
    (hg : IsIndividualDeg d g) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : 2 * hammingDist f g ≤ Fintype.card F ^ n) :
    (hammingDist f g : ℝ) ≤ (2 * (n : ℝ) + 1) * (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
        n * δ * (Fintype.card F : ℝ) ^ n) +
      2 * (n : ℝ) ^ 2 * (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
  classical
  let B : Finset (Fin n → F) := {x | f x ≠ g x}
  let W : Finset (Fin n → F) := univ.biUnion (wrongPointsApproxDeg f d δ)
  let C : Finset (Fin n → F) := univ.biUnion (corruptPointsDeg f d δ)
  let I : Finset (Fin n → F) := univ.biUnion (agreePointsApproxDeg f g d δ)
  let S : Finset (Fin n → F) := B \ (W ∪ C)
  have hcl : lineClosure S \ S ⊆ (W ∪ C) ∪ I := by
    intro y hy
    obtain ⟨⟨i, t, hs⟩, hyS⟩ := by simpa only [mem_sdiff, mem_lineClosure] using hy
    simp only [S, B, W, C, I, agreePointsApproxDeg, mem_sdiff, mem_filter, mem_univ, true_and,
      mem_union, mem_biUnion, not_or, not_exists] at hs hyS ⊢
    refine or_iff_not_imp_left.mpr fun hWC => ?_
    push Not at hWC
    have hfy : f y = g y := not_ne_iff.mp fun hne => hyS ⟨hne, hWC⟩
    have hxC : f (update y i t) = lineApproxDeg f d δ i y t := by
      simpa using eq_lineApproxDeg_of_not_mem (by simpa using hs.2.1 i) (hs.2.2 i)
    exact ⟨i, hWC.1 i, fun heq => hs.1 (hxC.trans (congrFun heq t)),
      (eq_lineApproxDeg_of_not_mem (hWC.1 i) (hWC.2 i)).symm.trans hfy⟩
  have hexp : #S ≤ 2 * n * #(lineClosure S \ S) :=
    card_le_two_mul_card_lineClosure_sdiff
      ((Nat.mul_le_mul_left 2 (card_le_card sdiff_subset)).trans h)
  have hWC : (#(W ∪ C) : ℝ) ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
      n * δ * (Fintype.card F : ℝ) ^ n := by
    have hW : (#W : ℝ) ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) := mod_cast card_biUnion_le
    have hC : (#C : ℝ) ≤ n * δ * (Fintype.card F : ℝ) ^ n :=
      (show (#C : ℝ) ≤ ∑ i, _ from mod_cast card_biUnion_le).trans
        ((sum_le_sum fun i _ => card_corruptPointsDeg_le f d hδ i).trans_eq (by simp [mul_assoc]))
    have hU : (#(W ∪ C) : ℝ) ≤ #W + #C := mod_cast card_union_le W C
    linarith
  have hI : (#I : ℝ) ≤ n * ((d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1)) :=
    (show (#I : ℝ) ≤ ∑ i, _ from mod_cast card_biUnion_le).trans
      ((sum_le_sum fun i _ => card_agreePointsApproxDeg_le hg δ i).trans_eq (by simp))
  have hnat : #B ≤ (2 * n + 1) * #(W ∪ C) + 2 * n * #I := by
    have := Finset.card_le_card_sdiff_add_card (s := B) (t := W ∪ C)
    have := (card_le_card hcl).trans (card_union_le (W ∪ C) I)
    nlinarith
  calc (hammingDist f g : ℝ) ≤ (2 * (n : ℝ) + 1) * #(W ∪ C) + 2 * (n : ℝ) * #I := mod_cast hnat
    _ ≤ (2 * (n : ℝ) + 1) * (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
          n * δ * (Fintype.card F : ℝ) ^ n) +
        2 * (n : ℝ) * ((n : ℝ) * ((d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1))) := by gcongr
    _ = _ := by ring

private theorem IsIndividualDeg.hammingDist_le_of_le_mul_approx {k d : ℕ} {f g : (Fin k → F) → F}
    (hg : IsIndividualDeg d g) {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 2 * c ≤ 1)
    (h : (hammingDist f g : ℝ) ≤ c * (Fintype.card F : ℝ) ^ k) :
    (hammingDist f g : ℝ) ≤ (2 * (k : ℝ) + 1) * (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
        k * δ * (Fintype.card F : ℝ) ^ k) +
      (2 * (k : ℝ) ^ 2 * (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ k := by
  refine (hg.hammingDist_le_of_two_mul_le_approx hδ <| Nat.cast_le (α := ℝ).mp <| by
    cast_nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card F)) k]).trans_eq ?_
  cases k <;> simp [pow_succ]
  field_simp

open Classical in
private theorem card_wrongPointsApproxDeg_succ {n : ℕ} (f : (Fin (n + 1) → F) → F) (d : ℕ) (δ : ℝ)
    (j : Fin n) :
    #(wrongPointsApproxDeg f d δ j.succ) =
      ∑ t, #(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) := by
  have hline (x : Fin (n + 1) → F) :
      lineRestrict f x j.succ = lineRestrict (fun y => f (Fin.cons (x 0) y)) (Fin.tail x) j :=
    funext fun _ => by simp [lineRestrict, Fin.cons_update]
  simpa only [wrongPointsApproxDeg, hline] using card_filter_zero_tail
    (fun t y => ¬IsApproxPolyDeg d δ (lineRestrict (fun y => f (Fin.cons t y)) y j))

private theorem sum_sum_card_wrongPointsApproxDeg_le {n : ℕ} (f : (Fin (n + 1) → F) → F) (d : ℕ)
    (δ : ℝ) :
    ∑ t, ∑ j : Fin n, #(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) ≤
      ∑ i, #(wrongPointsApproxDeg f d δ i) := by
  rw [Fin.sum_univ_succ, sum_comm]
  simpa only [← card_wrongPointsApproxDeg_succ] using Nat.le_add_left _ _

/-- Lagrange interpolation of `d + 1` slice functions along coordinate `0`. -/
private noncomputable def lagrangeSlices {n d : ℕ} (nodes : Fin (d + 1) ↪ F)
    (gs : Fin (d + 1) → (Fin n → F) → F) : (Fin (n + 1) → F) → F :=
  fun x => ∑ r : Fin (d + 1), (Lagrange.basis univ nodes r).eval (x 0) * gs r (Fin.tail x)

omit [Fintype F] [DecidableEq F] in
private theorem isIndividualDeg_lagrangeSlices {n d : ℕ} (nodes : Fin (d + 1) ↪ F)
    {gs : Fin (d + 1) → (Fin n → F) → F} (hgs : ∀ r, IsIndividualDeg d (gs r)) :
    IsIndividualDeg d (lagrangeSlices nodes gs) := by
  classical
  intro x i
  refine Fin.cases ?_ ?_ i
  · refine ⟨∑ r : Fin (d + 1), Polynomial.C (gs r (Fin.tail x)) * Lagrange.basis univ nodes r,
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans ?_), fun t => by
          simp [lagrangeSlices, lineRestrict, Polynomial.eval_finsetSum, mul_comm]⟩
    rw [Lagrange.natDegree_basis nodes.injective.injOn (mem_univ r), card_univ, Fintype.card_fin]
    omega
  · intro j
    choose Pr hPr_deg hPr_eval using fun r => hgs r (Fin.tail x) j
    exact ⟨∑ r : Fin (d + 1), Polynomial.C ((Lagrange.basis univ nodes r).eval (x 0)) * Pr r,
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans (hPr_deg r)),
      fun t => by
        simp [lagrangeSlices, lineRestrict, Polynomial.eval_finsetSum,
          Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ, hPr_eval]⟩

omit [Fintype F] [DecidableEq F] in
private theorem lagrangeSlices_cons_node {n d : ℕ} (nodes : Fin (d + 1) ↪ F)
    (gs : Fin (d + 1) → (Fin n → F) → F) (r : Fin (d + 1)) (y : Fin n → F) :
    lagrangeSlices nodes gs (Fin.cons (nodes r) y) = gs r y := by
  classical
  rw [lagrangeSlices, Finset.sum_eq_single r]
  · simp [Lagrange.eval_basis_self nodes.injective.injOn (mem_univ r)]
  · exact fun r' _ hr' => by simp [Lagrange.eval_basis_of_ne hr' (mem_univ r)]
  · exact fun h => absurd (mem_univ r) h

open Classical in
/-- Slice interpolation for `δ`-approximate degree-`d` lines using `d + 1` distinct slices. -/
private theorem exists_isIndividualDeg_hammingDist_le_of_slices_approx {n d : ℕ}
    (f : (Fin (n + 1) → F) → F) {δ B : ℝ} (hδ : 0 ≤ δ) (nodes : Fin (d + 1) ↪ F)
    {gs : Fin (d + 1) → (Fin n → F) → F} (hgs : ∀ r, IsIndividualDeg d (gs r))
    (hB : ∀ r, (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) +
      (#{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0} : ℝ) ≤ B) :
    ∃ g, IsIndividualDeg d g ∧ (hammingDist f g : ℝ) ≤
      (#(wrongPointsApproxDeg f d δ 0) : ℝ) + δ * (Fintype.card F : ℝ) ^ (n + 1) +
        (Fintype.card F : ℝ) * (((d : ℝ) + 1) * B) := by
  let g := lagrangeSlices nodes gs
  have hg : IsIndividualDeg d g := isIndividualDeg_lagrangeSlices nodes hgs
  refine ⟨g, hg, ?_⟩
  let bad (r : Fin (d + 1)) : Finset (Fin (n + 1) → F) :=
    (univ.filter fun x => f (Fin.cons (nodes r) (Fin.tail x)) ≠ gs r (Fin.tail x)) ∪
      (univ.filter fun x => Fin.cons (nodes r) (Fin.tail x) ∈ corruptPointsDeg f d δ 0)
  have hsub : ({x | f x ≠ g x} : Finset (Fin (n + 1) → F)) ⊆
      (wrongPointsApproxDeg f d δ 0 ∪ corruptPointsDeg f d δ 0) ∪ univ.biUnion bad := by
    intro x hx
    simp only [bad, mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hx ⊢
    by_contra! hc
    obtain ⟨⟨hnotW, hnotC⟩, hgood⟩ := hc
    have hcons (t : F) : update x 0 t = Fin.cons t (Fin.tail x) := by
      rw [← Fin.update_cons_zero (x 0) (Fin.tail x) t, Fin.cons_self_tail]
    have hline := (lineApproxDeg_spec hnotW).1.eq_of_eqOn (S := univ.image nodes) (hg x 0)
      (by simp [card_image_of_injective _ nodes.injective]) fun t ht => by
        obtain ⟨r, -, rfl⟩ := mem_image.mp ht
        have htr : f (Fin.cons (nodes r) (Fin.tail x)) = lineApproxDeg f d δ 0 x (nodes r) := by
          simpa [← hcons] using eq_lineApproxDeg_of_not_mem (by simpa [← hcons] using hnotW)
            (hgood r).2
        simpa [lineRestrict, hcons, g, lagrangeSlices_cons_node] using htr.symm.trans (hgood r).1
    exact hx ((eq_lineApproxDeg_of_not_mem hnotW hnotC).trans
      (by simpa [lineRestrict] using congrFun hline (x 0)))
  have hbi : #(univ.biUnion bad) ≤ Fintype.card F * ∑ r : Fin (d + 1),
      (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
        #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) := by
    rw [Finset.mul_sum]
    refine card_biUnion_le.trans (Finset.sum_le_sum fun r _ => (card_union_le _ _).trans_eq ?_)
    rw [card_filter_zero_tail (fun _ y => f (Fin.cons (nodes r) y) ≠ gs r y),
      card_filter_zero_tail (fun _ y => Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0)]
    simp [hammingDist, mul_add]
  have hnat : hammingDist f g ≤ #(wrongPointsApproxDeg f d δ 0) + #(corruptPointsDeg f d δ 0) +
      Fintype.card F * ∑ r : Fin (d + 1),
        (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
          #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) :=
    ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add (card_union_le _ _) hbi)
  have hreal : (hammingDist f g : ℝ) ≤ (#(wrongPointsApproxDeg f d δ 0) : ℝ) +
      (#(corruptPointsDeg f d δ 0) : ℝ) + (Fintype.card F : ℝ) * ∑ r : Fin (d + 1),
        ((hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) +
          (#{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0} : ℝ)) := by
    exact_mod_cast hnat
  have hsumB : ∑ r : Fin (d + 1),
        ((hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) +
          (#{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0} : ℝ)) ≤
      ((d : ℝ) + 1) * B :=
    (sum_le_sum fun r _ => hB r).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
  linarith [card_corruptPointsDeg_le f d hδ 0,
    mul_le_mul_of_nonneg_left hsumB (Nat.cast_nonneg (α := ℝ) (Fintype.card F))]

omit [Field F] [DecidableEq F] in
private theorem card_filter_ge_mul_le_sum {v : F → ℝ} {c : ℝ} (hv : ∀ t, 0 ≤ v t) :
    (#({t | c ≤ v t} : Finset F) : ℝ) * c ≤ ∑ t, v t := by
  refine le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ ({t | c ≤ v t} : Finset F)) fun t _ _ => hv t)
  simpa only [nsmul_eq_mul] using
    card_nsmul_le_sum {t | c ≤ v t} v c fun _ ht => (mem_filter.1 ht).2

open Classical in
/-- Dimension induction for `δ`-approximate individual-degree-`d` testing. -/
private theorem exists_isIndividualDeg_hammingDist_le_mul_approx {m d : ℕ} (hm : 0 < m)
    {δ ε₀ γ : ℝ} (hδ0 : 0 ≤ δ)
    (hgap : (d : ℝ) + 20 * ((d : ℝ) + 1) * δ * Fintype.card F ≤ Fintype.card F / (2 * m))
    (hε₀ : 0 ≤ ε₀) (hγ : ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ ≤ 1 / 2) :
    ∀ k : ℕ, (2 * (k : ℝ) + 1) * (ε₀ + k * δ) + 2 * (k : ℝ) ^ 2 * (d : ℝ) / Fintype.card F ≤ γ →
      ∀ h : (Fin k → F) → F, (∑ i, (#(wrongPointsApproxDeg h d δ i) : ℝ)) <
        (1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * (Fintype.card F : ℝ) ^ k →
        ∃ g, IsIndividualDeg d g ∧ (hammingDist h g : ℝ) ≤ γ * (Fintype.card F : ℝ) ^ k := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hr_nonneg : 0 ≤ 1 - 1 / (2 * (m : ℝ)) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 (by cast_linarith only [hm]))
  intro k
  induction k with
  | zero =>
    exact fun hk h _ => ⟨h, fun _ i => i.elim0,
      by simpa [hammingDist_self] using hε₀.trans (by simpa using hk)⟩
  | succ k ih =>
    intro hk f hf
    have hk' : (2 * (k : ℝ) + 1) * (ε₀ + k * δ) + 2 * (k : ℝ) ^ 2 * (d : ℝ) / q ≤ γ :=
      le_trans (by gcongr <;> cast_linarith only []) hk
    set θ : ℝ := (1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * q ^ k
    have hT : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) < ((1 - 1 / (2 * (m : ℝ))) * q) * θ := by
      refine hf.trans_eq ?_
      dsimp only [θ]
      ring
    have hθpos : 0 < θ := pos_of_mul_pos_right
      ((Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans_lt hT) (mul_nonneg hr_nonneg hq.le)
    let wSlice (t : F) : ℝ := ∑ j, (#(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) : ℝ)
    let cSlice (t : F) : ℝ := (#{y : Fin k → F | Fin.cons t y ∈ corruptPointsDeg f d δ 0} : ℝ)
    let badW : Finset F := {t | θ ≤ wSlice t}
    let badC : Finset F := {t | (1 / (20 * ((d : ℝ) + 1))) * q ^ k ≤ cSlice t}
    have hbadW_lt : (#badW : ℝ) < (1 - 1 / (2 * (m : ℝ))) * q :=
      lt_of_mul_lt_mul_right ((card_filter_ge_mul_le_sum fun _ => sum_nonneg fun _ _ =>
        by positivity).trans_lt ((show ∑ t, wSlice t ≤ _ by
          simpa only [wSlice, ← Nat.cast_sum] using
            Nat.cast_le (α := ℝ).mpr (sum_sum_card_wrongPointsApproxDeg_le f d δ)).trans_lt hT))
        hθpos.le
    have hbadC_le : (#badC : ℝ) ≤ 20 * ((d : ℝ) + 1) * δ * q := by
      have hsumC : ∑ t, cSlice t = (#(corruptPointsDeg f d δ 0) : ℝ) := by
        simpa only [cSlice, ← Nat.cast_sum, Fin.cons_self_tail, filter_mem_eq_inter, univ_inter]
          using congrArg (Nat.cast (R := ℝ)) (card_filter_zero_tail
            (fun t y => Fin.cons t y ∈ corruptPointsDeg f d δ 0)).symm
      refine le_of_mul_le_mul_right ((card_filter_ge_mul_le_sum fun _ => Nat.cast_nonneg _).trans
        ((hsumC.trans_le (card_corruptPointsDeg_le f d hδ0 0)).trans_eq ?_)) (by positivity)
      dsimp only [q]
      rw [pow_succ]
      field_simp
    have hgood_ge : d + 1 ≤ #(badW ∪ badC)ᶜ := by
      have hlt : ((#badW + #badC + d : ℕ) : ℝ) < q := by
        have hsub : (1 - 1 / (2 * (m : ℝ))) * q = q - q / (2 * m) := by ring
        cast_linarith only [hbadW_lt, hbadC_le, hgap, hsub]
      rw [card_compl]
      exact Nat.le_sub_of_add_le'
        ((Nat.add_le_add_right (card_union_le badW badC) _).trans (Nat.cast_lt.mp hlt))
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hgood_ge
    let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
    let nodes : Fin (d + 1) ↪ F :=
      ⟨fun r => (e r).val, fun _ _ hab => e.injective (Subtype.ext hab)⟩
    have hnode_good (r : Fin (d + 1)) :
        wSlice (nodes r) < θ ∧ cSlice (nodes r) < (1 / (20 * ((d : ℝ) + 1))) * q ^ k := by
      simpa only [badW, badC, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or,
        not_le] using (hSsub (e r).property : nodes r ∈ (badW ∪ badC)ᶜ)
    choose gs hgs_ind hgs_dist using fun r => ih hk' _ (hnode_good r).1
    obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_le_of_slices_approx f hδ0 nodes
      hgs_ind (B := (γ + 1 / (20 * ((d : ℝ) + 1))) * q ^ k) fun r => by
        linarith [hgs_dist r, (hnode_good r).2]
    refine ⟨g, hg, ?_⟩
    have hTle : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) ≤ ε₀ * q ^ (k + 1) :=
      hf.le.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hε₀
        (pow_le_one₀ hr_nonneg (sub_le_self _ (by positivity)))) (by positivity))
    have hhalf : (hammingDist f g : ℝ) ≤ (ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ) * q ^ (k + 1) := by
      have hW0 : (#(wrongPointsApproxDeg f d δ 0) : ℝ) ≤ ε₀ * q ^ (k + 1) :=
        (single_le_sum (f := fun i => (#(wrongPointsApproxDeg f d δ i) : ℝ))
          (fun _ _ => by positivity) (mem_univ 0)).trans hTle
      have hqmul : q * (((d : ℝ) + 1) * ((γ + 1 / (20 * ((d : ℝ) + 1))) * q ^ k)) =
          (1 / 20 + ((d : ℝ) + 1) * γ) * q ^ (k + 1) := by
        rw [pow_succ]
        field_simp
        ring
      linarith [hfg, hW0, hqmul]
    calc (hammingDist f g : ℝ)
      _ ≤ _ := hg.hammingDist_le_of_le_mul_approx hδ0 (by linarith only [hε₀, hδ0, hγ]) hhalf
      _ ≤ ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (ε₀ + ((k + 1 : ℕ) : ℝ) * δ) +
            2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) / q) * q ^ (k + 1) := by
          have := mul_le_mul_of_nonneg_left hTle (by positivity : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1)
          linarith
      _ ≤ γ * q ^ (k + 1) := by gcongr

/-- **Polynomial soundness of the individual-degree-`d` axis test (`δ`-approximate lines)**:
if in every direction fewer than an `ε` fraction of axis lines fail `IsApproxPolyDeg d δ`,
`|F| ≥ 20 * n ^ 2 * d * (d + 1)`, `δ ≤ 1 / (200 * n ^ 2 * (d + 1))`, and
`ε ≤ 1 / (400 * n ^ 3 * (d + 1))`, then some `IsIndividualDeg d` function agrees with `f`
outside fewer than a `3 * n ^ 2 * (ε + δ + d / |F|)` fraction of `F ^ n`. At `d = 1` the
hypotheses reduce to `|F| ≥ 40 * n ^ 2`, `δ ≤ 1 / (400 * n ^ 2)`, and `ε ≤ 1 / (800 * n ^ 3)`. -/
theorem exists_isIndividualDeg_hammingDist_lt_of_approx {n d : ℕ} (f : (Fin n → F) → F)
    {ε δ : ℝ} (hn : 0 < n)
    (hq : 20 * n ^ 2 * d * (d + 1) ≤ Fintype.card F)
    (hδ : δ ≤ 1 / (200 * (n : ℝ) ^ 2 * ((d : ℝ) + 1)))
    (hε : ε ≤ 1 / (400 * (n : ℝ) ^ 3 * ((d : ℝ) + 1)))
    (hW : ∀ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) < ε * Fintype.card F ^ n) :
    ∃ g, IsIndividualDeg d g ∧
      (hammingDist f g : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqr : 20 * (n : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 1) ≤ q :=
    show 20 * (n : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 1) ≤ (Fintype.card F : ℝ) from mod_cast hq
  have hεpos : 0 < ε := pos_of_mul_pos_left
    ((Nat.cast_nonneg _).trans_lt (hW ⟨0, hn⟩)) (pow_nonneg hq0.le n)
  have hsum : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) < n * ε * q ^ n :=
    (sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ => hW i).trans_eq (by simp [mul_assoc])
  let γ : ℝ := 2 / (5 * ((d : ℝ) + 1))
  have hε_raw : 400 * (n : ℝ) ^ 3 * ((d : ℝ) + 1) * ε ≤ 1 := by
    rwa [le_div_iff₀' (by positivity)] at hε
  have hδ_raw : 200 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) * δ ≤ 1 := by
    rwa [le_div_iff₀' (by positivity)] at hδ
  have hn2 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ hnr two_ne_zero
  have hεn : (n : ℝ) ^ 2 * ((d : ℝ) + 1) * ε ≤ 1 / 400 := by
    nlinarith [pow_le_pow_right₀ hnr (by decide : 2 ≤ 3)]
  have hnd : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((d : ℝ) + 1) := by nlinarith
  have hδ0 : 0 ≤ δ := by
    by_contra! hδneg
    have huniv : wrongPointsApproxDeg f d δ ⟨0, hn⟩ = univ := eq_univ_iff_forall.mpr fun _ => by
      simp only [wrongPointsApproxDeg, mem_filter, mem_univ, true_and]
      rintro ⟨_, _, hle⟩
      exact (mul_neg_of_neg_of_pos hδneg hq0).not_ge ((Nat.cast_nonneg _).trans hle)
    have hW0 := hW ⟨0, hn⟩
    rw [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hW0
    nlinarith [pow_pos hq0 n]
  have hgap : (d : ℝ) + 20 * ((d : ℝ) + 1) * δ * q ≤ q / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have : 2 * (n : ℝ) * (d : ℝ) ≤ q / 10 := by
      nlinarith [mul_le_mul_of_nonneg_right hn2 (Nat.cast_nonneg (α := ℝ) d)]
    have : 40 * (n : ℝ) * ((d : ℝ) + 1) * δ ≤ 1 / 5 := by
      nlinarith [mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ ((d : ℝ) + 1) * δ)]
    nlinarith
  have hpow : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
    have h1n : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hnr])
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [h1n]) n)
    field_simp
    linarith
  have hγ1 : 3 * (n : ℝ) * ε + δ + 1 / 20 + ((d : ℝ) + 1) * γ ≤ 1 / 2 := by
    dsimp only [γ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ ((d : ℝ) + 1) * ε)]
  have hγ2 : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) + 2 * (n : ℝ) ^ 2 * (d : ℝ) / q ≤ γ := by
    dsimp only [γ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (by linarith only [hnr] : 2 * (n : ℝ) + 1 ≤ 3 * n)
      (by positivity : 0 ≤ (3 * n * ε + n * δ) * ((d : ℝ) + 1) * q)]
  obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_le_mul_approx (F := F) (d := d)
    hn hδ0 hgap (by positivity) hγ1 n hγ2 f (hsum.trans_le (by
      have : (n : ℝ) * ε ≤ (1 - 1 / (2 * (n : ℝ))) ^ n * (3 * n * ε) := by
        nlinarith [mul_pos (by linarith only [hnr] : (0 : ℝ) < n) hεpos]
      gcongr))
  refine ⟨g, hg, ?_⟩
  have h2γ : 2 * γ ≤ 1 := by
    dsimp only [γ]
    rw [← mul_div_assoc, div_le_one (by positivity)]
    linarith
  have hlt : (hammingDist f g : ℝ) < (2 * n + 1) * (n * ε * q ^ n + n * δ * q ^ n) +
      (2 * (n : ℝ) ^ 2 * (d : ℝ) / q) * q ^ n :=
    (hg.hammingDist_le_of_le_mul_approx hδ0 h2γ hfg).trans_lt (by gcongr)
  rw [mul_div_assoc] at hlt
  nlinarith [mul_nonneg (sub_nonneg.mpr hnr) (by positivity : 0 ≤ (n : ℝ) * (ε + δ) * q ^ n),
    mul_nonneg (sq_nonneg (n : ℝ)) (by positivity : 0 ≤ (d : ℝ) / q * q ^ n)]

/-- **Line-oracle soundness for individual-degree-`d` testing**:
if a degree-`≤ d` axis-line oracle `L` agrees with a point oracle `f` with expected rejection
probability `< ε * δ / n`, then `f` is within relative distance `3 n ^ 2 (ε + δ + d / |F|)` of a
polynomial in `MvPolynomial.restrictDegree (Fin n) F d`. -/
theorem exists_restrictDegree_hammingDist_lt_of_lineOracle {n d : ℕ}
    (f : (Fin n → F) → F) (L : Fin n → (Fin n → F) → (F → F))
    (hL : ∀ i x, IsPolyDeg d (L i x))
    {ε δ : ℝ} (hn : 0 < n)
    (hq : 20 * n ^ 2 * d * (d + 1) ≤ Fintype.card F)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (200 * (n : ℝ) ^ 2 * ((d : ℝ) + 1)))
    (hε : ε ≤ 1 / (400 * (n : ℝ) ^ 3 * ((d : ℝ) + 1)))
    (hrej : (𝔼 i : Fin n, 𝔼 x : Fin n → F,
      if L i (update x i 0) (x i) = f x then (0 : ℝ) else 1) < ε * δ / n) :
    ∃ P ∈ MvPolynomial.restrictDegree (Fin n) F d,
      (hammingDist f (fun x => MvPolynomial.eval x P) : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
  classical
  have hsum_rej : (∑ i : Fin n, (#({x | L i (update x i 0) (x i) ≠ f x} :
      Finset (Fin n → F)) : ℝ)) < ε * δ * (Fintype.card F : ℝ) ^ n := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow, ← sum_div, div_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ n * n)] at hrej
    have hcnt (i : Fin n) :
        (∑ x : Fin n → F, if L i (update x i 0) (x i) = f x then (0 : ℝ) else 1) =
          (#({x | L i (update x i 0) (x i) ≠ f x} : Finset (Fin n → F)) : ℝ) := by
      rw [Finset.natCast_card_filter]
      exact Finset.sum_congr rfl fun _ _ => by simp [ite_not]
    simp_rw [hcnt] at hrej
    rwa [mul_comm (_ ^ n) (n : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hrej
  obtain ⟨g, hg, hfg⟩ :=
    exists_isIndividualDeg_hammingDist_lt_of_approx f hn hq hδ hε fun i => by
    let D : Finset (Fin n → F) := {x | L i (update x i 0) (x i) ≠ f x}
    have hDi : (#D : ℝ) < ε * δ * (Fintype.card F : ℝ) ^ n :=
      (Finset.single_le_sum (f := fun j => (#({x | L j (update x j 0) (x j) ≠ f x} :
        Finset (Fin n → F)) : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i)).trans_lt hsum_rej
    have hδW : δ * (#(wrongPointsApproxDeg f d δ i) : ℝ) ≤ (#D : ℝ) := by
      rw [card_eq_sum_axisFibers (wrongPointsApproxDeg f d δ i) i, card_eq_sum_axisFibers D i,
        Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      by_cases huW : u ∈ wrongPointsApproxDeg f d δ i
      · have hDfib : ({t : F | update u i t ∈ D} : Finset F) =
            univ.filter fun t => lineRestrict f u i t ≠ L i u t :=
          Finset.ext fun t => by
            simp [D, lineRestrict, ← (mem_filter.mp hu).2, update_eq_self, ne_comm]
        rw [show #{t : F | update u i t ∈ wrongPointsApproxDeg f d δ i} = Fintype.card F by
          simp [huW], hDfib]
        by_contra! hlt
        exact (by simpa [wrongPointsApproxDeg] using huW :
          ¬IsApproxPolyDeg d δ (lineRestrict f u i)) ⟨L i u, hL i u, hlt.le⟩
      · simp [huW]
    exact lt_of_mul_lt_mul_left
      (by linarith only [hδW, hDi, mul_left_comm δ ε ((Fintype.card F : ℝ) ^ n)]) hδ0
  obtain ⟨P, hP, hPeval⟩ := exists_mem_restrictDegree_of_isIndividualDeg hg
  exact ⟨P, hP, (funext hPeval : (fun x => MvPolynomial.eval x P) = g) ▸ hfg⟩

end Cslib.Code
