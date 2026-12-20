/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier Entropy and Disjoint Composition on the Boolean Cube

This module defines the binary entropy atom `etaBits`, the Fourier entropy
`fourierEntropy` (in bits) of a real function on the Boolean cube `ι → Bool`,
bridges canonical balancedness (`IsBalanced`), and defines the raw and asymptotic
Fourier Entropy-Influence (FEI) ratios (`feiRatio`, `feiAsympRatio`) for the Friedgut-Kalai
conjecture [FriedgutKalai1996] [ODonnell2014].

It proves the exact entropy and total-influence composition identities for balanced
inner functions:

* Single-coordinate substitution `substCoord g i₀ h` on `{i : ι // i ≠ i₀} ⊕ κ`,
  satisfying `H(g ∘_{i₀} h) = H(g) + I_{i₀}(g) * H(h)` and
  `I(g ∘_{i₀} h) - 1 = (I(g) - 1) + I_{i₀}(g) * (I(h) - 1)`.
* Full disjoint composition `composeAll g h` on `ι × κ`, satisfying
  `H(g ∘ h) = H(g) + I(g) * H(h)` and `I(g ∘ h) = I(g) * I(h)`
  [ODonnellWrightZhou2011] [ODonnellTan2013].
* Iterated disjoint composition `iterCompose g k` on `IterCoord ι k` (representing the
  `(k + 1)`-fold iterate `g^{(k+1)}` on `|ι|^(k+1)` variables), yielding
  `feiRatio (iterCompose g k) = feiAsympRatio g * (1 - (I(g) ^ (k + 1))⁻¹)`.

Conventions match `Cslib.BitString.Fourier` and `Cslib.BitString.Influence`: bits are
read as signs via `signVal false = 1`, `signVal true = -1`, and monotonicity is
coordinatewise with `false < true`.

## Main definitions

* `Cslib.BitString.etaBits`: `x ↦ -x log₂ x` (with `etaBits 0 = 0`), matching
  `Real.negMulLog x / Real.log 2`.
* `Cslib.BitString.fourierEntropy`: `∑ S, etaBits (fourierCoeff f S ^ 2)`.
* `Cslib.BitString.isBalanced_iff_fourierCoeff_empty`: bridges canonical
  `Cslib.BitString.IsBalanced` with `fourierCoeff (fun x => signVal (f x)) ∅ = 0`.
* `Cslib.BitString.feiRatio`: raw FEI ratio `H(f) / I(f)`.
* `Cslib.BitString.feiAsympRatio`: asymptotic composition ratio `H(f) / (I(f) - 1)`.
* `Cslib.BitString.substCoord`: single-coordinate substitution on disjoint variables.
* `Cslib.BitString.composeAll`: full disjoint composition on `ι × κ`.
* `Cslib.BitString.IterCoord`, `Cslib.BitString.iterCompose`: `(k + 1)`-fold disjoint
  iterated composition.

## Main results

* `Cslib.BitString.etaBits_mul`, `Cslib.BitString.etaBits_div_two_pow`,
  `Cslib.BitString.etaBits_prod`: algebraic identities for `etaBits`.
* `Cslib.BitString.fourierEntropy_nonneg_signVal`,
  `Cslib.BitString.fourierEntropy_comp_arrowCongr`,
  `Cslib.BitString.totalInfluence_comp_arrowCongr`: basic properties and relabelling.
* `Cslib.BitString.fourierCoeff_substCoord`, `Cslib.BitString.fourierEntropy_substCoord`,
  `Cslib.BitString.totalInfluence_substCoord`: single-coordinate substitution formulas.
* `Cslib.BitString.fourierCoeff_composeAll`, `Cslib.BitString.fourierEntropy_composeAll`,
  `Cslib.BitString.totalInfluence_composeAll`: O'Donnell-Tan composition formulas.
* `Cslib.BitString.feiRatio_iterCompose`: finite iterated composition ratio formula.

## References

* [E. Friedgut and G. Kalai, *Every monotone graph property has a sharp
  threshold*][FriedgutKalai1996]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [R. O'Donnell, J. Wright, and Y. Zhou, *The Fourier Entropy-Influence Conjecture for
  Certain Classes of Boolean Functions*][ODonnellWrightZhou2011]
* [R. O'Donnell and L.-Y. Tan, *A Composition Theorem for the Fourier Entropy-Influence
  Conjecture*][ODonnellTan2013]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

/-! ### Binary entropy atom `etaBits` -/

/-- The base-2 entropy atom `x ↦ -x log₂ x`, with `etaBits 0 = 0`. -/
@[expose] noncomputable def etaBits (x : ℝ) : ℝ :=
  Real.negMulLog x / Real.log 2

/-- `etaBits` vanishes at `0`. -/
@[simp] theorem etaBits_zero : etaBits 0 = 0 := by
  simp only [etaBits, Real.negMulLog_zero, zero_div]

/-- `etaBits` vanishes at `1`. -/
@[simp] theorem etaBits_one : etaBits 1 = 0 := by
  simp only [etaBits, Real.negMulLog_one, zero_div]

/-- Explicit representation `etaBits x = -(x * Real.logb 2 x)`. -/
theorem etaBits_eq_neg_mul_logb (x : ℝ) : etaBits x = -(x * Real.logb 2 x) := by
  simp only [etaBits, Real.negMulLog, Real.logb, neg_mul, mul_div_assoc, neg_div]

/-- Multiplicative expansion `etaBits (x * y) = y * etaBits x + x * etaBits y`. -/
theorem etaBits_mul (x y : ℝ) : etaBits (x * y) = y * etaBits x + x * etaBits y := by
  simp only [etaBits, Real.negMulLog_mul, add_div, mul_div_assoc]

/-- Nonnegativity of `etaBits` on `[0, 1]`. -/
theorem etaBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ etaBits x :=
  div_nonneg (Real.negMulLog_nonneg hx0 hx1) (Real.log_nonneg (by norm_num))

/-- `etaBits` at a reciprocal power of two: `etaBits (1 / 2 ^ m) = m / 2 ^ m`. -/
theorem etaBits_inv_two_pow (m : ℕ) :
    etaBits (((2 : ℝ) ^ m)⁻¹) = (m : ℝ) / (2 : ℝ) ^ m := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp only [etaBits, Real.negMulLog, Real.log_inv, Real.log_pow, neg_mul, mul_neg, neg_neg]
  field_simp [hlog2]

/-- Scaling by a negative power of two:
`etaBits (x / 2 ^ m) = etaBits x / 2 ^ m + m * (x / 2 ^ m)`. -/
theorem etaBits_div_two_pow (m : ℕ) (x : ℝ) :
    etaBits (x / (2 : ℝ) ^ m) = etaBits x / (2 : ℝ) ^ m + (m : ℝ) * (x / (2 : ℝ) ^ m) := by
  rw [div_eq_mul_inv, etaBits_mul, etaBits_inv_two_pow]
  ring

/-- Scaling by a positive power of two:
`etaBits (2 ^ m * x) = 2 ^ m * etaBits x - m * (2 ^ m * x)`. -/
theorem etaBits_two_pow_mul (m : ℕ) (x : ℝ) :
    etaBits ((2 : ℝ) ^ m * x) = (2 : ℝ) ^ m * etaBits x - (m : ℝ) * ((2 : ℝ) ^ m * x) := by
  have h := etaBits_div_two_pow m ((2 : ℝ) ^ m * x)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero m two_ne_zero)] at h
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp at h
  linarith

/-- Product rule for `etaBits` over a finite set. -/
theorem etaBits_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    etaBits (∏ i ∈ s, f i) = ∑ i ∈ s, etaBits (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, etaBits_one, sum_empty]
  | insert a s ha ih =>
    rw [prod_insert ha, etaBits_mul, ih, sum_insert ha, erase_insert ha, mul_sum,
      mul_comm (etaBits (f a))]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      prod_insert fun h => ha (mem_of_mem_erase h)]
    ring

/-! ### Fourier entropy, balance, and FEI ratios -/

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Fourier entropy** of a real function `f : (ι → Bool) → ℝ`, measured in bits:
`H(f) = ∑ S, -f̂(S)² log₂(f̂(S)²)`. -/
@[expose] noncomputable def fourierEntropy (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, etaBits (fourierCoeff f S ^ 2)

/-- A Boolean function is balanced (`Cslib.BitString.IsBalanced`) iff its empty Fourier coefficient
(signed mean) vanishes. -/
theorem isBalanced_iff_fourierCoeff_empty {f : (ι → Bool) → Bool} :
    IsBalanced f ↔ fourierCoeff (fun x => signVal (f x)) ∅ = 0 := by
  rw [← sum_signVal_eq_zero_iff, fourierCoeff_eq_sum]
  simp only [chi_empty, mul_one, div_eq_zero_iff, pow_eq_zero_iff', two_ne_zero, false_and,
    or_false]

/-- The raw Fourier Entropy-Influence ratio `H(f) / I(f)` of a Boolean function. -/
@[expose] noncomputable def feiRatio (f : (ι → Bool) → Bool) : ℝ :=
  fourierEntropy (fun x => signVal (f x)) / totalInfluence (fun x => signVal (f x))

/-- The asymptotic composition FEI ratio `H(f) / (I(f) - 1)` of a Boolean function. -/
@[expose] noncomputable def feiAsympRatio (f : (ι → Bool) → Bool) : ℝ :=
  fourierEntropy (fun x => signVal (f x)) / (totalInfluence (fun x => signVal (f x)) - 1)

/-- The Fourier entropy of a Boolean function read as signs is nonnegative. -/
theorem fourierEntropy_nonneg_signVal (f : (ι → Bool) → Bool) :
    0 ≤ fourierEntropy (fun x => signVal (f x)) :=
  sum_nonneg fun S _ => etaBits_nonneg (sq_nonneg _) (fourierCoeff_sq_signVal_le_one f S)

/-- Relabelling coordinates preserves Fourier entropy. -/
theorem fourierEntropy_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) :
    fourierEntropy (fun y : ι → Bool => g fun j => y (e.symm j)) = fourierEntropy g := by
  simp only [fourierEntropy, fourierCoeff_comp_arrowCongr]
  exact Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => rfl

/-- Relabelling coordinates preserves total influence. -/
theorem totalInfluence_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) :
    totalInfluence (fun y : ι → Bool => g fun j => y (e.symm j)) = totalInfluence g := by
  simp only [totalInfluence, influence_comp_arrowCongr]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Relabelling coordinates preserves balancedness. -/
theorem isBalanced_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {g : (κ → Bool) → Bool} (hg : IsBalanced g) :
    IsBalanced (fun y : ι → Bool => g fun j => y (e.symm j)) := by
  rw [isBalanced_iff_fourierCoeff_empty,
    fourierCoeff_comp_arrowCongr e (fun z => signVal (g z)) ∅, Finset.map_empty]
  exact isBalanced_iff_fourierCoeff_empty.mp hg

omit [Fintype ι] [DecidableEq ι] in
/-- Relabelling coordinates preserves monotonicity. -/
theorem monotone_comp_arrowCongr {κ : Type*} (e : ι ≃ κ) {g : (κ → Bool) → Bool}
    (hg : Monotone g) : Monotone (fun y : ι → Bool => g fun j => y (e.symm j)) :=
  fun _ _ hxy => hg fun j => hxy (e.symm j)

/-- Relabelling coordinates preserves `feiRatio`. -/
theorem feiRatio_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → Bool) :
    feiRatio (fun y : ι → Bool => g fun j => y (e.symm j)) = feiRatio g := by
  rw [feiRatio, feiRatio, fourierEntropy_comp_arrowCongr e (fun z => signVal (g z)),
    totalInfluence_comp_arrowCongr e (fun z => signVal (g z))]

/-- Relabelling coordinates preserves `feiAsympRatio`. -/
theorem feiAsympRatio_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → Bool) :
    feiAsympRatio (fun y : ι → Bool => g fun j => y (e.symm j)) = feiAsympRatio g := by
  rw [feiAsympRatio, feiAsympRatio, fourierEntropy_comp_arrowCongr e (fun z => signVal (g z)),
    totalInfluence_comp_arrowCongr e (fun z => signVal (g z))]

end Basic

/-! ### Single-coordinate substitution `substCoord` -/

section SubstCoord

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Substitute a disjoint Boolean function `h` into coordinate `i₀` of `g`. -/
@[expose] def substCoord (g : (ι → Bool) → Bool) (i₀ : ι) (h : (κ → Bool) → Bool)
    (x : {i : ι // i ≠ i₀} ⊕ κ → Bool) : Bool :=
  g fun i => if hi : i = i₀ then h (fun j => x (Sum.inr j)) else x (Sum.inl ⟨i, hi⟩)

/-- Embed a set of outer coordinates (avoiding `i₀`) into `{i : ι // i ≠ i₀} ⊕ κ`. -/
@[expose] def substInl (i₀ : ι) (S : Finset ι) : Finset ({i : ι // i ≠ i₀} ⊕ κ) :=
  (S.subtype (· ≠ i₀)).map ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed a set of inner coordinates into `{i : ι // i ≠ i₀} ⊕ κ`. -/
@[expose] def substInr (i₀ : ι) (T : Finset κ) : Finset ({i : ι // i ≠ i₀} ⊕ κ) :=
  T.map ⟨Sum.inr, Sum.inr_injective⟩

/-- Combine an outer set avoiding `i₀` and an inner set into a subset of `{i // i ≠ i₀} ⊕ κ`. -/
@[expose] def substCombine (i₀ : ι) (S : Finset ι) (T : Finset κ) :
    Finset ({i : ι // i ≠ i₀} ⊕ κ) :=
  substInl i₀ S ∪ substInr i₀ T

/-- Outer coordinates present in `U ⊆ {i // i ≠ i₀} ⊕ κ` (never contains `i₀`). -/
@[expose] def substLeft (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) : Finset ι :=
  univ.filter fun i => ∃ hi : i ≠ i₀, Sum.inl ⟨i, hi⟩ ∈ U

/-- Inner coordinates present in `U ⊆ {i // i ≠ i₀} ⊕ κ`. -/
@[expose] def substRight (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) : Finset κ :=
  univ.filter fun j => Sum.inr j ∈ U

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Membership of `Sum.inl p` in `substInl i₀ S`. -/
@[simp] theorem mem_substInl_inl (i₀ : ι) (S : Finset ι) (p : {i : ι // i ≠ i₀}) :
    (Sum.inl p : {i : ι // i ≠ i₀} ⊕ κ) ∈ substInl i₀ S ↔ p.val ∈ S := by
  simp only [substInl, mem_map, mem_subtype, Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- `Sum.inr j` never lies in `substInl i₀ S`. -/
@[simp] theorem notMem_substInl_inr (i₀ : ι) (S : Finset ι) (j : κ) :
    (Sum.inr j : {i : ι // i ≠ i₀} ⊕ κ) ∉ substInl i₀ S := by
  simp only [substInl, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
    not_false_eq_true]

omit [Fintype κ] in
/-- `substLeft i₀ U` never contains `i₀`. -/
theorem notMem_substLeft (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) :
    i₀ ∉ substLeft i₀ U := by
  simp only [substLeft, mem_filter, mem_univ, true_and, not_exists]
  exact fun h => (h rfl).elim

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- `substInl` and `substInr` are always disjoint. -/
theorem disjoint_substInl_substInr (i₀ : ι) (S : Finset ι) (T : Finset κ) :
    Disjoint (substInl i₀ S) (substInr i₀ T) :=
  Finset.disjoint_left.2 fun _ hL hR => by
    obtain ⟨j, _, rfl⟩ := mem_map.1 hR
    exact notMem_substInl_inr i₀ S j hL

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Cardinality of `substInl i₀ S` when `i₀ ∉ S`. -/
theorem card_substInl {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S) :
    #(substInl (κ := κ) i₀ S) = #S := by
  rw [substInl, card_map, card_subtype]
  congr 1
  exact filter_eq_self.mpr fun i hi heq => hS (heq ▸ hi)

omit [Fintype ι] [Fintype κ] in
/-- Cardinality of `substCombine i₀ S T` when `i₀ ∉ S`. -/
theorem card_substCombine {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S) (T : Finset κ) :
    #(substCombine i₀ S T) = #S + #T := by
  rw [substCombine, card_union_of_disjoint (disjoint_substInl_substInr i₀ S T),
    card_substInl hS, substInr, card_map]

/-- Equivalence splitting subsets of `{i // i ≠ i₀} ⊕ κ` into `(outer avoiding i₀, inner)`. -/
@[expose] def substFinsetEquiv (i₀ : ι) :
    Finset ({i : ι // i ≠ i₀} ⊕ κ) ≃ {S : Finset ι // i₀ ∉ S} × Finset κ where
  toFun U := (⟨substLeft i₀ U, notMem_substLeft i₀ U⟩, substRight i₀ U)
  invFun := fun ⟨⟨S, _⟩, T⟩ => substCombine i₀ S T
  left_inv U := by
    ext u
    cases u with
    | inl p =>
      simp only [substCombine, substInr, substLeft, mem_union, mem_substInl_inl, mem_filter,
        mem_univ, true_and, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        or_false]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨p.property, h⟩⟩
    | inr j =>
      simp only [substCombine, substInr, substRight, mem_union, notMem_substInl_inr, mem_filter,
        mem_univ, true_and, mem_map, Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, false_or]
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, T⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i
      simp only [substLeft, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
        mem_substInl_inl, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        or_false]
      exact ⟨fun ⟨_, h⟩ => h, fun hi => ⟨fun heq => hS (heq ▸ hi), hi⟩⟩
    · ext j
      simp only [substRight, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
        notMem_substInl_inr, mem_map, Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, false_or]

/-- Recombining `substLeft` and `substRight` recovers `U`. -/
@[simp] theorem substCombine_left_right (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) :
    substCombine i₀ (substLeft i₀ U) (substRight i₀ U) = U :=
  (substFinsetEquiv i₀).left_inv U

omit [Fintype κ] in
/-- `substLeft` of a combined set `substCombine i₀ S T` is `S` when `i₀ ∉ S`. -/
theorem substLeft_substCombine {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S) (T : Finset κ) :
    substLeft i₀ (substCombine i₀ S T) = S := by
  ext i
  simp only [substLeft, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
    mem_substInl_inl, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
  exact ⟨fun ⟨_, h⟩ => h, fun hi => ⟨fun heq => hS (heq ▸ hi), hi⟩⟩

omit [Fintype ι] in
/-- `substRight` of a combined set `substCombine i₀ S T` is `T` when `i₀ ∉ S`. -/
theorem substRight_substCombine {i₀ : ι} {S : Finset ι} (T : Finset κ) :
    substRight i₀ (substCombine i₀ S T) = T := by
  ext j
  simp only [substRight, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
    notMem_substInl_inr, mem_map, Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, false_or]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Character evaluation on `substInl i₀ S` for `i₀ ∉ S`. -/
theorem chi_substInl {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S)
    (x : {i : ι // i ≠ i₀} ⊕ κ → Bool) (b : Bool) :
    chi ℝ (substInl i₀ S) x =
      chi ℝ S (fun i => if hi : i = i₀ then b else x (Sum.inl ⟨i, hi⟩)) := by
  simp only [chi, substInl, prod_map, Embedding.coeFn_mk]
  refine prod_bij (fun p _ => p.val) (fun p hp => (mem_subtype.mp hp))
    (fun _ _ _ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, fun heq => hS (heq ▸ hi)⟩, mem_subtype.mpr hi, rfl⟩)
    (fun p _ => by simp only [dite_eq_right p.property])

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Character evaluation on `substInr i₀ T`. -/
theorem chi_substInr (i₀ : ι) (T : Finset κ) (x : {i : ι // i ≠ i₀} ⊕ κ → Bool) :
    chi ℝ (substInr i₀ T) x = chi ℝ T (fun j => x (Sum.inr j)) := by
  simp only [chi, substInr, prod_map, Embedding.coeFn_mk]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Monotonicity of single-coordinate substitution. -/
theorem substCoord_monotone {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool} (i₀ : ι)
    (hg : Monotone g) (hh : Monotone h) : Monotone (substCoord g i₀ h) := by
  intro x y hxy
  refine hg fun i => ?_
  split_ifs with hi
  · exact hh fun j => hxy (Sum.inr j)
  · exact hxy (Sum.inl ⟨i, hi⟩)

private theorem sum_filter_mem_eq_notMem (i₀ : ι) (F : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset ι => i₀ ∈ S), F S =
      ∑ S ∈ univ.filter (fun S : Finset ι => i₀ ∉ S), F (insert i₀ S) :=
  sum_nbij' (·.erase i₀) (insert i₀)
    (fun S _ => mem_filter.mpr ⟨mem_univ _, notMem_erase i₀ S⟩)
    (fun S _ => mem_filter.mpr ⟨mem_univ _, mem_insert_self i₀ S⟩)
    (fun S hS => insert_erase (mem_filter.mp hS).2)
    (fun S hS => erase_insert (mem_filter.mp hS).2)
    (fun S hS => by rw [insert_erase (mem_filter.mp hS).2])

private theorem sum_filter_notMem_eq_subtype (i₀ : ι) (F : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset ι => i₀ ∉ S), F S =
      ∑ S : {S : Finset ι // i₀ ∉ S}, F S.val :=
  sum_subtype (univ.filter fun S : Finset ι => i₀ ∉ S)
    (fun _ => by simp only [mem_filter, mem_univ, true_and]) F

/-- Helper splitting a sum over `Finset ι` into `i₀ ∉ S` and `insert i₀ S`. -/
theorem sum_finset_split_mem (i₀ : ι) (F : Finset ι → ℝ) :
    ∑ S : Finset ι, F S =
      ∑ S : {S : Finset ι // i₀ ∉ S}, (F S.val + F (insert i₀ S.val)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset ι => i₀ ∈ S), add_comm,
    sum_filter_mem_eq_notMem i₀, ← sum_add_distrib, sum_filter_notMem_eq_subtype]

private theorem sum_substCombine (i₀ : ι) (F : Finset ({i : ι // i ≠ i₀} ⊕ κ) → ℝ) :
    ∑ U, F U = ∑ S : {S : Finset ι // i₀ ∉ S}, ∑ T : Finset κ, F (substCombine i₀ S.val T) := by
  rw [Fintype.sum_equiv (substFinsetEquiv i₀) F (fun p => F (substCombine i₀ p.1.val p.2))
      fun U => by
        dsimp only [substFinsetEquiv, Equiv.coe_fn_mk]
        rw [substCombine_left_right],
    Fintype.sum_prod_type]

/-- Exact Fourier coefficients of `substCoord g i₀ h` when `h` is balanced. -/
theorem fourierCoeff_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h)
    (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) :
    fourierCoeff (fun x => signVal (substCoord g i₀ h x)) U =
      if substRight i₀ U = ∅ then
        fourierCoeff (fun y => signVal (g y)) (substLeft i₀ U)
      else
        fourierCoeff (fun y => signVal (g y)) (insert i₀ (substLeft i₀ U)) *
          fourierCoeff (fun z => signVal (h z)) (substRight i₀ U) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hh0 : fourierCoeff fh ∅ = 0 := isBalanced_iff_fourierCoeff_empty.mp hh
  suffices hexp : (fun x => signVal (substCoord g i₀ h x)) = fun x =>
      ∑ V : Finset ({i : ι // i ≠ i₀} ⊕ κ),
        (if substRight i₀ V = ∅ then fourierCoeff fg (substLeft i₀ V)
         else fourierCoeff fg (insert i₀ (substLeft i₀ V)) *
           fourierCoeff fh (substRight i₀ V)) * chi ℝ V x by
    rw [hexp, fourierCoeff_sum_mul_chi]
  funext x
  let y : ι → Bool := fun i =>
    if hi : i = i₀ then h (fun j => x (Sum.inr j)) else x (Sum.inl ⟨i, hi⟩)
  change fg y = _
  rw [← sum_fourierCoeff_mul_chi fg y, sum_finset_split_mem i₀, sum_substCombine i₀]
  refine sum_congr rfl fun S _ => ?_
  have hchiL : chi ℝ (substInl i₀ S.val) x = chi ℝ S.val y := chi_substInl S.property x _
  have hchiI : chi ℝ (insert i₀ S.val) y = fh (fun j => x (Sum.inr j)) * chi ℝ S.val y := by
    rw [chi, prod_insert S.property, ← chi, ← signVal_eq_neg_one_pow]
    simp only [y, dite_eq_left rfl, fh]
  have hT (T : Finset κ) :
      (if substRight i₀ (substCombine i₀ S.val T) = ∅ then
          fourierCoeff fg (substLeft i₀ (substCombine i₀ S.val T))
       else fourierCoeff fg (insert i₀ (substLeft i₀ (substCombine i₀ S.val T))) *
          fourierCoeff fh (substRight i₀ (substCombine i₀ S.val T))) *
        chi ℝ (substCombine i₀ S.val T) x =
      (if T = ∅ then fourierCoeff fg S.val * chi ℝ S.val y else 0) +
        fourierCoeff fg (insert i₀ S.val) * chi ℝ S.val y *
          (fourierCoeff fh T * chi ℝ T (fun j => x (Sum.inr j))) := by
    rw [substLeft_substCombine S.property, substRight_substCombine, substCombine,
      chi_union (disjoint_substInl_substInr i₀ S.val T), hchiL, chi_substInr]
    split_ifs with hT0
    · simp only [hT0, hh0, chi_empty, mul_zero, mul_one, add_zero]
    · ring
  simp only [hT, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum,
    sum_fourierCoeff_mul_chi, hchiI]
  ring

/-- Exact Fourier coefficient on a combined set `substCombine i₀ S T` (`i₀ ∉ S`). -/
theorem fourierCoeff_substCoord_combine (g : (ι → Bool) → Bool) {i₀ : ι}
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) {S : Finset ι} (hS : i₀ ∉ S) (T : Finset κ) :
    fourierCoeff (fun x => signVal (substCoord g i₀ h x)) (substCombine i₀ S T) =
      if T = ∅ then fourierCoeff (fun y => signVal (g y)) S
      else fourierCoeff (fun y => signVal (g y)) (insert i₀ S) *
        fourierCoeff (fun z => signVal (h z)) T := by
  rw [fourierCoeff_substCoord g i₀ hh, substLeft_substCombine hS T,
    substRight_substCombine T]

/-- Single-coordinate substitution preserves balancedness. -/
theorem substCoord_isBalanced {g : (ι → Bool) → Bool} (i₀ : ι) {h : (κ → Bool) → Bool}
    (hg : IsBalanced g) (hh : IsBalanced h) : IsBalanced (substCoord g i₀ h) := by
  rw [isBalanced_iff_fourierCoeff_empty, fourierCoeff_substCoord g i₀ hh,
    show substRight (κ := κ) i₀ ∅ = ∅ by simp [substRight], ite_eq_left rfl,
    show substLeft (κ := κ) i₀ ∅ = ∅ by simp [substLeft]]
  exact isBalanced_iff_fourierCoeff_empty.mp hg

/-- Exact entropy formula for single-coordinate substitution with balanced `h`:
`H(g ∘_{i₀} h) = H(g) + I_{i₀}(g) * H(h)`. -/
theorem fourierEntropy_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    fourierEntropy (fun x => signVal (substCoord g i₀ h x)) =
      fourierEntropy (fun y => signVal (g y)) +
        influence i₀ (fun y => signVal (g y)) *
          fourierEntropy (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hh0 : fourierCoeff fh ∅ = 0 := isBalanced_iff_fourierCoeff_empty.mp hh
  rw [fourierEntropy, sum_substCombine i₀, fourierEntropy, sum_finset_split_mem i₀,
    influence_eq_sum_fourierCoeff_sq, sum_filter_mem_eq_notMem i₀, sum_filter_notMem_eq_subtype,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hT (T : Finset κ) :
      etaBits (fourierCoeff (fun x => signVal (substCoord g i₀ h x))
          (substCombine i₀ S.val T) ^ 2) =
      (if T = ∅ then etaBits (fourierCoeff fg S.val ^ 2) else 0) +
        etaBits (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) := by
    rw [fourierCoeff_substCoord_combine g hh S.property]
    split_ifs with hT0
    · simp only [hT0, hh0, zero_pow two_ne_zero, mul_zero, etaBits_zero, add_zero, fg]
    · rw [zero_add, mul_pow]
  rw [sum_congr rfl fun T _ => hT T]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [← mul_one (etaBits (fourierCoeff fg (insert i₀ S.val) ^ 2)), ← sum_fourierCoeff_sq_signVal h]
  sum_ring [etaBits_mul, fourierEntropy, fg, fh]

/-- Exact total-influence formula for single-coordinate substitution with balanced `h`:
`I(g ∘_{i₀} h) = I(g) - I_{i₀}(g) + I_{i₀}(g) * I(h)`. -/
theorem totalInfluence_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    totalInfluence (fun x => signVal (substCoord g i₀ h x)) =
      totalInfluence (fun y => signVal (g y)) -
        influence i₀ (fun y => signVal (g y)) +
        influence i₀ (fun y => signVal (g y)) *
          totalInfluence (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hh0 : fourierCoeff fh ∅ = 0 := isBalanced_iff_fourierCoeff_empty.mp hh
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sum_substCombine i₀,
    totalInfluence_eq_sum_card_mul_fourierCoeff_sq fg, sum_finset_split_mem i₀,
    influence_eq_sum_fourierCoeff_sq, sum_filter_mem_eq_notMem i₀, sum_filter_notMem_eq_subtype,
    sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hT (T : Finset κ) :
      (#(substCombine i₀ S.val T) : ℝ) *
        fourierCoeff (fun x => signVal (substCoord g i₀ h x)) (substCombine i₀ S.val T) ^ 2 =
      (if T = ∅ then (#S.val : ℝ) * fourierCoeff fg S.val ^ 2 else 0) +
        ((#S.val : ℝ) + (#T : ℝ)) *
          (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) := by
    rw [card_substCombine S.property, Nat.cast_add, fourierCoeff_substCoord_combine g hh S.property]
    split_ifs with hT0
    · simp only [hT0, hh0, card_empty, Nat.cast_zero, add_zero, zero_pow two_ne_zero, mul_zero, fg]
    · rw [zero_add, mul_pow]
  rw [sum_congr rfl fun T _ => hT T]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
    card_insert_of_notMem S.property, Nat.cast_add, Nat.cast_one]
  rw [show (#S.val : ℝ) * fourierCoeff fg S.val ^ 2 +
      ((#S.val : ℝ) + 1) * fourierCoeff fg (insert i₀ S.val) ^ 2 -
      fourierCoeff fg (insert i₀ S.val) ^ 2 =
      (#S.val : ℝ) * fourierCoeff fg S.val ^ 2 +
        (#S.val : ℝ) * fourierCoeff fg (insert i₀ S.val) ^ 2 * 1 by ring,
    ← sum_fourierCoeff_sq_signVal h]
  sum_ring [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, fh]

/-- Shifted influence identity for single-coordinate substitution:
`I(g ∘_{i₀} h) - 1 = (I(g) - 1) + I_{i₀}(g) * (I(h) - 1)`. -/
theorem totalInfluence_sub_one_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    totalInfluence (fun x => signVal (substCoord g i₀ h x)) - 1 =
      (totalInfluence (fun y => signVal (g y)) - 1) +
        influence i₀ (fun y => signVal (g y)) *
          (totalInfluence (fun z => signVal (h z)) - 1) := by
  rw [totalInfluence_substCoord g i₀ hh]
  ring

end SubstCoord

/-! ### Full disjoint composition `composeAll` and iterated composition `iterCompose` -/

section ComposeAll

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Full disjoint composition `(g ∘ h)(x) = g(i ↦ h(j ↦ x(i, j)))` on `ι × κ`. -/
@[expose] def composeAll (g : (ι → Bool) → Bool) (h : (κ → Bool) → Bool)
    (x : ι × κ → Bool) : Bool :=
  g fun i => h fun j => x (i, j)

/-- Fiber of `U ⊆ ι × κ` at outer coordinate `i`. -/
@[expose] def fiberSnd (U : Finset (ι × κ)) (i : ι) : Finset κ :=
  univ.filter fun j => (i, j) ∈ U

/-- Reconstruct `U ⊆ ι × κ` from its family of fibers `T : ι → Finset κ`. -/
@[expose] def ofFibers (T : ι → Finset κ) : Finset (ι × κ) :=
  univ.filter fun p => p.2 ∈ T p.1

/-- Equivalence between `Finset (ι × κ)` and fiber families `ι → Finset κ`. -/
@[expose] def finsetProdEquivFibers : Finset (ι × κ) ≃ (ι → Finset κ) where
  toFun := fiberSnd
  invFun := ofFibers
  left_inv U := by
    ext ⟨i, j⟩
    simp only [ofFibers, fiberSnd, mem_filter, mem_univ, true_and]
  right_inv T := by
    funext i
    ext j
    simp only [fiberSnd, ofFibers, mem_filter, mem_univ, true_and]

/-- Support projection `{i : ι | fiberSnd U i ≠ ∅}` of `U ⊆ ι × κ`. -/
@[expose] def fiberSupp (T : ι → Finset κ) : Finset ι :=
  univ.filter fun i => T i ≠ ∅

omit [DecidableEq ι] in
/-- Cardinality of `ofFibers T` is the sum of its fiber sizes. -/
theorem card_ofFibers (T : ι → Finset κ) :
    #(ofFibers T) = ∑ i : ι, #(T i) := by
  rw [ofFibers, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by simp only [← card_filter, filter_mem_eq_inter, univ_inter]

omit [DecidableEq ι] in
/-- Character evaluation on `ofFibers T` factorizes across coordinates. -/
theorem chi_ofFibers (T : ι → Finset κ) (x : ι × κ → Bool) :
    chi ℝ (ofFibers T) x = ∏ i : ι, chi ℝ (T i) (fun j => x (i, j)) := by
  classical
  rw [chi_eq_prod_univ, Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => by
    simp only [chi_eq_prod_univ, ofFibers, mem_filter, mem_univ, true_and]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Monotonicity of full disjoint composition. -/
theorem composeAll_monotone {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool}
    (hg : Monotone g) (hh : Monotone h) : Monotone (composeAll g h) :=
  fun _ _ hxy => hg fun i => hh fun j => hxy (i, j)

private theorem sum_over_fibers_by_supp {F : (S : Finset ι) → (S → Finset κ) → ℝ}
    (hzero : ∀ (S : Finset ι) (T : S → Finset κ), (∃ i, T i = ∅) → F S T = 0) :
    ∑ U : Finset (ι × κ), F (fiberSupp (fiberSnd U)) (fun i => fiberSnd U i.val) =
      ∑ S : Finset ι, ∑ T : S → Finset κ, F S T := by
  have hmem (T : ι → Finset κ) (i : ι) : i ∈ fiberSupp T ↔ T i ≠ ∅ := by
    simp only [fiberSupp, mem_filter, mem_univ, true_and]
  rw [Fintype.sum_equiv finsetProdEquivFibers
      (fun U => F (fiberSupp (fiberSnd U)) (fun i => fiberSnd U i.val))
      (fun T => F (fiberSupp T) (fun i => T i.val)) fun _ => rfl,
    ← sum_fiberwise_of_maps_to (g := fiberSupp) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_subset (filter_subset (fun T : S → Finset κ => ∀ i, T i ≠ ∅) univ) fun T _ hT => by
    simp only [mem_filter, mem_univ, true_and, not_forall, not_not] at hT
    exact hzero S T hT]
  refine sum_nbij' (fun T i => T i.val) (fun T i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅)
    (fun T hT => by
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      exact fun ⟨i, hi⟩ => (hmem T i).1 (hT ▸ hi))
    (fun T hT => by
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      ext i
      rw [hmem]
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => hT ⟨i, hi⟩⟩
      · simp only [ne_eq, not_true_eq_false, hi])
    (fun T hT => funext fun i => by
      simp only [mem_filter, mem_univ, true_and] at hT
      split_ifs with hi
      · rfl
      · exact (not_not.1 (mt (hmem T i).2 (hT ▸ hi))).symm)
    (fun _ _ => funext fun ⟨_, hi⟩ => dite_eq_left hi)
    (fun T hT => by
      rcases (mem_filter.mp hT).2 with rfl
      rfl)

omit [Fintype ι] in
private theorem sum_sum_mul_prod_erase {S : Finset ι} (h : (κ → Bool) → Bool)
    (w : Finset κ → ℝ) :
    ∑ T : S → Finset κ, ∑ i : S, w (T i) *
        ∏ j ∈ univ.erase i, fourierCoeff (fun z => signVal (h z)) (T j) ^ 2 =
      (#S : ℝ) * ∑ U : Finset κ, w U := by
  let p : Finset κ → ℝ := fun U => fourierCoeff (fun z => signVal (h z)) U ^ 2
  rw [sum_comm]
  have hi (i : S) : ∑ T : S → Finset κ, w (T i) * ∏ j ∈ univ.erase i, p (T j) = ∑ U, w U := by
    have hprod (T : S → Finset κ) :
        w (T i) * ∏ j ∈ univ.erase i, p (T j) = ∏ j : S, if j = i then w (T j) else p (T j) := by
      rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
      exact congrArg (w (T i) * ·)
        (prod_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm)
    rw [sum_congr rfl fun T _ => hprod T,
      ← Fintype.prod_sum (fun (j : S) (U : Finset κ) => if j = i then w U else p U),
      ← mul_prod_erase univ _ (mem_univ i),
      prod_eq_one fun j hj => by
        simpa only [ite_eq_right (ne_of_mem_erase hj)] using sum_fourierCoeff_sq_signVal h,
      mul_one]
    simp only [ite_true]
  rw [sum_congr rfl fun i _ => hi i, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Exact Fourier coefficients of `composeAll g h` for balanced `h`
[ODonnellTan2013]. -/
theorem fourierCoeff_composeAll (g : (ι → Bool) → Bool)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) (U : Finset (ι × κ)) :
    fourierCoeff (fun x => signVal (composeAll g h x)) U =
      fourierCoeff (fun y => signVal (g y)) (fiberSupp (fiberSnd U)) *
        ∏ i ∈ fiberSupp (fiberSnd U), fourierCoeff (fun z => signVal (h z)) (fiberSnd U i) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hh0 : fourierCoeff fh ∅ = 0 := isBalanced_iff_fourierCoeff_empty.mp hh
  suffices hexp : (fun x => signVal (composeAll g h x)) = fun x =>
      ∑ V : Finset (ι × κ),
        (fourierCoeff fg (fiberSupp (fiberSnd V)) *
          ∏ i ∈ fiberSupp (fiberSnd V), fourierCoeff fh (fiberSnd V i)) * chi ℝ V x by
    rw [hexp, fourierCoeff_sum_mul_chi]
  funext x
  let F : (S : Finset ι) → (S → Finset κ) → ℝ := fun S T =>
    fourierCoeff fg S * ∏ i : S, (fourierCoeff fh (T i) * chi ℝ (T i) (fun j => x (i.val, j)))
  have hRHS : ∑ V : Finset (ι × κ),
        (fourierCoeff fg (fiberSupp (fiberSnd V)) *
          ∏ i ∈ fiberSupp (fiberSnd V), fourierCoeff fh (fiberSnd V i)) * chi ℝ V x =
      ∑ V : Finset (ι × κ), F (fiberSupp (fiberSnd V)) (fun i => fiberSnd V i.val) :=
    sum_congr rfl fun V _ => by
      have hV : chi ℝ V x =
          ∏ i ∈ fiberSupp (fiberSnd V), chi ℝ (fiberSnd V i) (fun j => x (i, j)) := by
        conv_lhs => rw [← show ofFibers (fiberSnd V) = V from finsetProdEquivFibers.left_inv V]
        rw [chi_ofFibers, ← prod_subset (subset_univ (fiberSupp (fiberSnd V)))]
        intro i _ hi
        simp only [fiberSupp, mem_filter, mem_univ, true_and, not_not] at hi
        rw [hi, chi_empty]
      simp only [hV, F, mul_assoc, ← prod_mul_distrib]
      rw [← prod_coe_sort (fiberSupp (fiberSnd V))]
  rw [hRHS, sum_over_fibers_by_supp (F := F) fun S T ⟨i, hTi⟩ => by
    dsimp only [F]
    rw [prod_eq_zero (mem_univ i) (by rw [hTi, hh0, zero_mul]), mul_zero]]
  change fg (fun i => h fun j => x (i, j)) = _
  rw [← sum_fourierCoeff_mul_chi fg]
  refine sum_congr rfl fun S _ => ?_
  rw [chi_eq_prod_signVal, ← prod_coe_sort S,
    prod_congr rfl fun i _ => (sum_fourierCoeff_mul_chi fh _).symm,
    Fintype.prod_sum, mul_sum]

/-- Balancedness is preserved by full disjoint composition. -/
theorem composeAll_isBalanced {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool}
    (hg : IsBalanced g) (hh : IsBalanced h) : IsBalanced (composeAll g h) := by
  have hsupp : fiberSupp (fiberSnd (∅ : Finset (ι × κ))) = ∅ := by
    ext i
    simp [fiberSupp, fiberSnd]
  rw [isBalanced_iff_fourierCoeff_empty, fourierCoeff_composeAll g hh, hsupp, prod_empty, mul_one]
  exact isBalanced_iff_fourierCoeff_empty.mp hg

/-- **O'Donnell-Tan entropy composition identity** [ODonnellTan2013]: for balanced `h`,
`H(g ∘ h) = H(g) + I(g) * H(h)`. -/
theorem fourierEntropy_composeAll (g : (ι → Bool) → Bool)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    fourierEntropy (fun x => signVal (composeAll g h x)) =
      fourierEntropy (fun y => signVal (g y)) +
        totalInfluence (fun y => signVal (g y)) *
          fourierEntropy (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hh0 : fourierCoeff fh ∅ = 0 := isBalanced_iff_fourierCoeff_empty.mp hh
  let F : (S : Finset ι) → (S → Finset κ) → ℝ := fun S T =>
    etaBits (fourierCoeff fg S ^ 2 * ∏ i : S, fourierCoeff fh (T i) ^ 2)
  rw [fourierEntropy,
    show (∑ U : Finset (ι × κ),
        etaBits (fourierCoeff (fun x => signVal (composeAll g h x)) U ^ 2)) =
        ∑ U : Finset (ι × κ), F (fiberSupp (fiberSnd U)) (fun i => fiberSnd U i.val) from
      sum_congr rfl fun U _ => by
        simp only [fourierCoeff_composeAll g hh, F, mul_pow, prod_pow, fg, fh]
        rw [← prod_coe_sort (fiberSupp (fiberSnd U))],
    sum_over_fibers_by_supp (F := F) fun S T ⟨i, hTi⟩ => by
      dsimp only [F]
      rw [prod_eq_zero (mem_univ i) (by rw [hTi, hh0, zero_pow two_ne_zero]), mul_zero,
        etaBits_zero],
    fourierEntropy, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [F, etaBits_mul, etaBits_prod, sum_add_distrib, ← sum_mul, ← mul_sum,
    ← Fintype.prod_sum (fun (_ : S) (U : Finset κ) => fourierCoeff fh U ^ 2),
    prod_eq_one fun _ _ => sum_fourierCoeff_sq_signVal h, one_mul,
    sum_sum_mul_prod_erase h fun U => etaBits (fourierCoeff fh U ^ 2), fourierEntropy, fg, fh]
  ring

/-- **O'Donnell-Tan total-influence composition identity** [ODonnellTan2013]: for balanced `h`,
`I(g ∘ h) = I(g) * I(h)`. -/
theorem totalInfluence_composeAll (g : (ι → Bool) → Bool)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    totalInfluence (fun x => signVal (composeAll g h x)) =
      totalInfluence (fun y => signVal (g y)) *
        totalInfluence (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hh0 : fourierCoeff fh ∅ = 0 := isBalanced_iff_fourierCoeff_empty.mp hh
  let F : (S : Finset ι) → (S → Finset κ) → ℝ := fun S T =>
    (∑ i : S, (#(T i) : ℝ)) * (fourierCoeff fg S ^ 2 * ∏ i : S, fourierCoeff fh (T i) ^ 2)
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq,
    show (∑ U : Finset (ι × κ),
          (#U : ℝ) * fourierCoeff (fun x => signVal (composeAll g h x)) U ^ 2) =
        ∑ U : Finset (ι × κ), F (fiberSupp (fiberSnd U)) (fun i => fiberSnd U i.val) from
      sum_congr rfl fun U _ => by
        have hcard : #U = ∑ i ∈ fiberSupp (fiberSnd U), #(fiberSnd U i) := by
          conv_lhs => rw [← show ofFibers (fiberSnd U) = U from finsetProdEquivFibers.left_inv U]
          rw [card_ofFibers, ← sum_subset (subset_univ (fiberSupp (fiberSnd U)))]
          intro i _ hi
          simp only [fiberSupp, mem_filter, mem_univ, true_and, not_not] at hi
          rw [hi, card_empty]
        simp only [fourierCoeff_composeAll g hh, F, mul_pow, prod_pow, hcard, Nat.cast_sum, fg, fh]
        rw [← sum_coe_sort (fiberSupp (fiberSnd U)), ← prod_coe_sort (fiberSupp (fiberSnd U))],
    sum_over_fibers_by_supp (F := F) fun S T ⟨i, hTi⟩ => by
      dsimp only [F]
      rw [prod_eq_zero (mem_univ i) (by rw [hTi, hh0, zero_pow two_ne_zero]), mul_zero, mul_zero],
    totalInfluence_eq_sum_card_mul_fourierCoeff_sq fg, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  have hterm (T : S → Finset κ) :
      F S T = fourierCoeff fg S ^ 2 * ∑ i : S,
        (#(T i) : ℝ) * fourierCoeff fh (T i) ^ 2 *
          ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 := by
    simp only [F, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ (fun j : S => fourierCoeff fh (T j) ^ 2) (mem_univ i)]
    ring
  rw [sum_congr rfl fun T _ => hterm T, ← mul_sum,
    sum_sum_mul_prod_erase h fun U => (#U : ℝ) * fourierCoeff fh U ^ 2,
    ← totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  ring

/-! ### Iterated disjoint composition `iterCompose` -/

/-- Coordinate index type for the `(k + 1)`-fold disjoint iterated composition of a function on
`ι`: `IterCoord ι 0 = ι`, `IterCoord ι (k + 1) = ι × IterCoord ι k`. -/
@[expose] def IterCoord (ι : Type*) : ℕ → Type _
  | 0 => ι
  | k + 1 => ι × IterCoord ι k

instance instFintypeIterCoord (k : ℕ) : Fintype (IterCoord ι k) :=
  match k with
  | 0 => inferInstanceAs (Fintype ι)
  | k + 1 => let _ := instFintypeIterCoord k; inferInstanceAs (Fintype (ι × IterCoord ι k))

instance instDecidableEqIterCoord (k : ℕ) : DecidableEq (IterCoord ι k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq ι)
  | k + 1 => let _ := instDecidableEqIterCoord k; inferInstanceAs (DecidableEq (ι × IterCoord ι k))

omit [DecidableEq ι] in
/-- Cardinality of `IterCoord ι k` is `|ι| ^ (k + 1)`. -/
theorem card_iterCoord (k : ℕ) :
    Fintype.card (IterCoord ι k) = Fintype.card ι ^ (k + 1) := by
  induction k with
  | zero => simp only [IterCoord, zero_add, pow_one]; rfl
  | succ k ih =>
    change Fintype.card (ι × IterCoord ι k) = _
    rw [Fintype.card_prod, ih, ← pow_succ']

/-- The `(k + 1)`-fold disjoint iterated composition `g^{(k+1)}` on `IterCoord ι k`. -/
@[expose] def iterCompose (g : (ι → Bool) → Bool) : (k : ℕ) → (IterCoord ι k → Bool) → Bool
  | 0 => g
  | k + 1 => composeAll g (iterCompose g k)

/-- `iterCompose g k` is balanced whenever `g` is balanced. -/
theorem iterCompose_isBalanced {g : (ι → Bool) → Bool} (hg : IsBalanced g) :
    ∀ k : ℕ, IsBalanced (iterCompose g k)
  | 0 => hg
  | k + 1 => composeAll_isBalanced hg (iterCompose_isBalanced hg k)

omit [Fintype ι] [DecidableEq ι] in
/-- `iterCompose g k` is monotone whenever `g` is monotone. -/
theorem iterCompose_monotone {g : (ι → Bool) → Bool} (hg : Monotone g) :
    ∀ k : ℕ, Monotone (iterCompose g k)
  | 0 => hg
  | k + 1 => composeAll_monotone hg (iterCompose_monotone hg k)

/-- Total influence of the `(k + 1)`-fold iterated disjoint composition:
`I(g^{(k+1)}) = I(g) ^ (k + 1)`. -/
theorem totalInfluence_iterCompose {g : (ι → Bool) → Bool} (hg : IsBalanced g) :
    ∀ k : ℕ, totalInfluence (fun x => signVal (iterCompose g k x)) =
      totalInfluence (fun y => signVal (g y)) ^ (k + 1)
  | 0 => by
    simp only [iterCompose, zero_add, pow_one]
    rfl
  | k + 1 => by
    change totalInfluence (fun x => signVal (composeAll g (iterCompose g k) x)) = _
    rw [totalInfluence_composeAll g (iterCompose_isBalanced hg k),
      totalInfluence_iterCompose hg k, ← pow_succ']

/-- Fourier entropy of the `(k + 1)`-fold iterated disjoint composition (in multiplicative form):
`H(g^{(k+1)}) * (I(g) - 1) = H(g) * (I(g) ^ (k + 1) - 1)`. -/
theorem fourierEntropy_iterCompose_mul {g : (ι → Bool) → Bool} (hg : IsBalanced g) :
    ∀ k : ℕ,
      fourierEntropy (fun x => signVal (iterCompose g k x)) *
          (totalInfluence (fun y => signVal (g y)) - 1) =
        fourierEntropy (fun y => signVal (g y)) *
          (totalInfluence (fun y => signVal (g y)) ^ (k + 1) - 1)
  | 0 => by
    simp only [iterCompose, zero_add, pow_one]
    rfl
  | k + 1 => by
    change fourierEntropy (fun x => signVal (composeAll g (iterCompose g k) x)) * _ = _
    rw [fourierEntropy_composeAll g (iterCompose_isBalanced hg k), add_mul, mul_assoc,
      fourierEntropy_iterCompose_mul hg k, pow_succ']
    ring

/-- **O'Donnell-Tan iterated composition ratio identity** [ODonnellWrightZhou2011]
[ODonnellTan2013]: for any balanced Boolean function `g` with `I(g) > 1`, the `(k + 1)`-fold
disjoint iterate satisfies `feiRatio (g^{(k+1)}) = feiAsympRatio g * (1 - (I(g) ^ (k + 1))⁻¹)`. -/
theorem feiRatio_iterCompose {g : (ι → Bool) → Bool} (hg : IsBalanced g)
    (hI : 1 < totalInfluence (fun y => signVal (g y))) (k : ℕ) :
    feiRatio (iterCompose g k) =
      feiAsympRatio g * (1 - (totalInfluence (fun y => signVal (g y)) ^ (k + 1))⁻¹) := by
  have hIpow : totalInfluence (fun y => signVal (g y)) ^ (k + 1) ≠ 0 := by
    have : 0 < totalInfluence (fun y => signVal (g y)) := by linarith
    exact (pow_pos this _).ne'
  have hIsub : totalInfluence (fun y => signVal (g y)) - 1 ≠ 0 := by linarith
  have hH := fourierEntropy_iterCompose_mul hg k
  rw [feiRatio, feiAsympRatio, totalInfluence_iterCompose hg k]
  field_simp [hIpow, hIsub]
  linarith

/-- Explicit `Fin (|ι| ^ (k + 1)) → Bool` repackaging of `iterCompose g k` preserving balance,
monotonicity, and the exact raw FEI ratio. -/
theorem exists_fin_iterCompose {g : (ι → Bool) → Bool} (hg : IsBalanced g) (hm : Monotone g)
    (hI : 1 < totalInfluence (fun y => signVal (g y))) (k : ℕ) :
    ∃ h : (Fin (Fintype.card ι ^ (k + 1)) → Bool) → Bool,
      IsBalanced h ∧ Monotone h ∧
        feiRatio h =
          feiAsympRatio g * (1 - (totalInfluence (fun y => signVal (g y)) ^ (k + 1))⁻¹) := by
  let e : Fin (Fintype.card ι ^ (k + 1)) ≃ IterCoord ι k :=
    (Fintype.equivFinOfCardEq (card_iterCoord (ι := ι) k)).symm
  refine ⟨fun y => iterCompose g k fun j => y (e.symm j),
    isBalanced_comp_arrowCongr e (iterCompose_isBalanced hg k),
    monotone_comp_arrowCongr e (iterCompose_monotone hm k), ?_⟩
  rw [feiRatio_comp_arrowCongr, feiRatio_iterCompose hg hI k]

end ComposeAll

end Cslib.BitString
