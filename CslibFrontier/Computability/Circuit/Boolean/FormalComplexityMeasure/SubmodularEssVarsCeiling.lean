/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularBarrier
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.EssentialVars
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.FlipExpect
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp essential-variable Razborov submodular ceilings

Sharpens Razborov's `4 n` submodular formal-complexity ceiling in
`CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularBarrier`
(`measure_le_four_mul`) by a factor of `4` and restricts the bound to the essential variables
`Cslib.BitString.essVars f`, without assuming literal-flip symmetry:

1. **Symmetric cofactor-contraction ceiling (`submodular_le_sum_essVars`):**
   every negation-invariant, lattice-submodular `μ : BooleanFunction n → ℝ` with
   `μ(0) = μ(1) = 0` (nonnegativity follows automatically) obeys
   `μ(f) ≤ ∑ j ∈ essVars f, μ(x_j)`. In particular, when `μ(x_j) ≤ 1`,
   `μ(f) ≤ (essVars f).card ≤ n` (`RealFormalComplexityMeasure.measure_le_essVars`).
   Sharpness is certified by total influence `BitString.totalInfluence (fun x => signVal (f x))`,
   which is lattice-submodular, subadditive under every binary Boolean operation, equal to `1` on
   literals, and equal to `#S = #(essVars (parityOn S))` on every parity `parityOn S`.
2. **Asymmetric ceiling (`submodular_le_sum_essVars_asym`) and sharpness (`evenToOddCut`):**
   dropping negation-invariance yields `μ(f) ≤ ∑ j ∈ essVars f, (μ(x_j) + μ(¬x_j)) ≤ 2 * ess(f)`.
   For every `n ≥ 2`, the directed even-to-odd hypercube cut `evenToOddCut` attains `μ(x_j) =
   μ(¬x_j) = 1` and `μ(parity n) = 2 * n`.
3. **`p`-th-root submodular ceiling (`submodular_rpow_le_sum_essVars`):**
   if `p ≥ 1` and `μ ^ (1 / p)` is lattice-submodular and negation-invariant with `μ(0) = μ(1) = 0`,
   then `μ(f) ≤ (∑ j ∈ essVars f, μ(x_j) ^ (1 / p)) ^ p`, so `μ(f) ≤ (essVars f).card ^ p` when
   `μ(x_j) ≤ 1`.

## Main definitions

* `Cslib.Circuits.Boolean.evenToOddCut`: the normalized directed even-to-odd hypercube cut
  functional witnessing sharpness of the `2 * ess(f)` asymmetric Razborov ceiling for all `n ≥ 2`.

## Main results

* `Cslib.Circuits.Boolean.submodular_le_sum_essVars`,
  `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.measure_le_essVars`: sharp cofactor-
  contraction Razborov ceiling `μ(f) ≤ ∑ j ∈ essVars f, μ(x_j) ≤ (essVars f).card`.
* `Cslib.Circuits.Boolean.submodular_le_sum_essVars_asym`: asymmetric ceiling
  `μ(f) ≤ ∑ j ∈ essVars f, (μ(x_j) + μ(¬x_j))`.
* `Cslib.Circuits.Boolean.submodular_rpow_le_sum_essVars`,
  `Cslib.Circuits.Boolean.submodular_rpow_le_card_pow`: `p`-th-root submodular ceiling.
* `Cslib.Circuits.Boolean.totalInfluence_signVal_submodular`,
  `Cslib.Circuits.Boolean.totalInfluence_signVal_bin_le`,
  `Cslib.Circuits.Boolean.totalInfluence_signVal_parityOn`: sharpness of the symmetric ceiling via
  total influence.
* `Cslib.Circuits.Boolean.evenToOddCut_submodular`, `Cslib.Circuits.Boolean.evenToOddCut_coord`,
  `Cslib.Circuits.Boolean.evenToOddCut_not_coord`, `Cslib.Circuits.Boolean.evenToOddCut_parity`:
  sharpness of the asymmetric `2 * ess(f)` ceiling for all `n ≥ 2`.

## References

* [A. A. Razborov, *On Submodular Complexity Measures*][Razborov1992Submodular]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, §6.6][Jukna2012]
* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 2][ODonnell2014]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Finset Function
open scoped BigOperators

/-! ### Cofactor contraction helpers -/

private noncomputable def cofactorMeasure {n : ℕ} (μ : BooleanFunction n → ℝ) (k : Fin n)
    (b : Bool) (g : BooleanFunction n) : ℝ :=
  (μ (fun x => g x && (if b then x k else !x k)) +
    μ (fun x => g x || (if b then !x k else x k)) - μ (fun x => x k)) / 2

private theorem cofactorMeasure_nonneg {n : ℕ} {μ : BooleanFunction n → ℝ} {k : Fin n} {b : Bool}
    (h0 : μ (fun _ => false) = 0)
    (hneg : ∀ f, μ (fun x => !f x) = μ f)
    (hsub : ∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g)
    (g : BooleanFunction n) : 0 ≤ cofactorMeasure μ k b g := by
  have h := hsub (fun x => g x && (if b then x k else !x k))
    (fun x => !g x && (if b then x k else !x k))
  have ha : (fun x => (g x && (if b then x k else !x k)) &&
      (!g x && (if b then x k else !x k))) = fun _ => false := by
    funext x; cases g x <;> cases x k <;> cases b <;> rfl
  have ho : (fun x => (g x && (if b then x k else !x k)) ||
      (!g x && (if b then x k else !x k))) = fun x => if b then x k else !x k := by
    funext x; cases g x <;> cases x k <;> cases b <;> rfl
  have hc : (fun x => !g x && (if b then x k else !x k)) =
      fun x => !(g x || (if b then !x k else x k)) := by
    funext x; cases g x <;> cases x k <;> cases b <;> rfl
  have hxk : μ (fun x => if b then x k else !x k) = μ (fun x => x k) := by
    cases b
    · exact hneg (fun x => x k)
    · rfl
  rw [ha, ho, hc, h0, hneg, hxk] at h
  dsimp only [cofactorMeasure]
  linarith

private theorem cofactorMeasure_consts {n : ℕ} {μ : BooleanFunction n → ℝ} {k : Fin n} {b : Bool}
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hneg : ∀ f, μ (fun x => !f x) = μ f) :
    cofactorMeasure μ k b (fun _ => false) = 0 ∧ cofactorMeasure μ k b (fun _ => true) = 0 := by
  have h1' : μ (fun x => if b then x k else !x k) = μ (fun x => x k) := by
    cases b
    · exact hneg (fun x => x k)
    · rfl
  have h2' : μ (fun x => if b then !x k else x k) = μ (fun x => x k) := by
    cases b
    · rfl
    · exact hneg (fun x => x k)
  constructor <;> dsimp only [cofactorMeasure]
  · simp only [Bool.false_and, Bool.false_or, h0, h2']; ring
  · simp only [Bool.true_and, Bool.true_or, h1, h1']; ring

private theorem cofactorMeasure_neg {n : ℕ} {μ : BooleanFunction n → ℝ} {k : Fin n} {b : Bool}
    (hneg : ∀ f, μ (fun x => !f x) = μ f) (g : BooleanFunction n) :
    cofactorMeasure μ k b (fun x => !g x) = cofactorMeasure μ k b g := by
  dsimp only [cofactorMeasure]
  have e1 : (fun x => !g x && (if b then x k else !x k)) =
      fun x => !(g x || (if b then !x k else x k)) := by
    funext x; cases g x <;> cases x k <;> cases b <;> rfl
  have e2 : (fun x => !g x || (if b then !x k else x k)) =
      fun x => !(g x && (if b then x k else !x k)) := by
    funext x; cases g x <;> cases x k <;> cases b <;> rfl
  rw [e1, e2, hneg, hneg]
  ring

private theorem cofactorMeasure_submodular {n : ℕ} {μ : BooleanFunction n → ℝ}
    {k : Fin n} {b : Bool}
    (hsub : ∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g)
    (g h : BooleanFunction n) :
    cofactorMeasure μ k b (fun x => g x && h x) + cofactorMeasure μ k b (fun x => g x || h x) ≤
      cofactorMeasure μ k b g + cofactorMeasure μ k b h := by
  have s1 := hsub (fun x => g x && (if b then x k else !x k))
    (fun x => h x && (if b then x k else !x k))
  have s2 := hsub (fun x => g x || (if b then !x k else x k))
    (fun x => h x || (if b then !x k else x k))
  have e1 : (fun x => (g x && (if b then x k else !x k)) &&
      (h x && (if b then x k else !x k))) = fun x => (g x && h x) && (if b then x k else !x k) := by
    funext x; cases g x <;> cases h x <;> cases x k <;> cases b <;> rfl
  have e2 : (fun x => (g x && (if b then x k else !x k)) ||
      (h x && (if b then x k else !x k))) = fun x => (g x || h x) && (if b then x k else !x k) := by
    funext x; cases g x <;> cases h x <;> cases x k <;> cases b <;> rfl
  have e3 : (fun x => (g x || (if b then !x k else x k)) &&
      (h x || (if b then !x k else x k))) = fun x => (g x && h x) || (if b then !x k else x k) := by
    funext x; cases g x <;> cases h x <;> cases x k <;> cases b <;> rfl
  have e4 : (fun x => (g x || (if b then !x k else x k)) ||
      (h x || (if b then !x k else x k))) = fun x => (g x || h x) || (if b then !x k else x k) := by
    funext x; cases g x <;> cases h x <;> cases x k <;> cases b <;> rfl
  rw [e1, e2] at s1
  rw [e3, e4] at s2
  dsimp only [cofactorMeasure]
  linarith

private theorem measure_le_add_cofactors {n : ℕ} {μ : BooleanFunction n → ℝ} {k : Fin n}
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g)
    (f : BooleanFunction n) :
    μ f ≤ μ (fun x => x k) +
      cofactorMeasure μ k false (fun x => f (update x k false)) +
      cofactorMeasure μ k true (fun x => f (update x k true)) := by
  let f0 : BooleanFunction n := fun x => f (update x k false)
  let f1 : BooleanFunction n := fun x => f (update x k true)
  have s1 := hsub (fun x => f0 x && !x k) (fun x => f1 x && x k)
  have s2 := hsub (fun x => f0 x || x k) (fun x => f1 x || !x k)
  have e1 : (fun x => (f0 x && !x k) && (f1 x && x k)) = fun _ => false := by
    funext x; cases x k <;> simp
  have e2 : (fun x => (f0 x && !x k) || (f1 x && x k)) = f := by
    funext x
    cases hxk : x k <;> simp only [f0, f1, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.or_false, Bool.false_or]
    · congr 1; funext i; by_cases hik : i = k <;> simp [hik, hxk]
    · congr 1; funext i; by_cases hik : i = k <;> simp [hik, hxk]
  have e3 : (fun x => (f0 x || x k) && (f1 x || !x k)) = f := by
    funext x
    cases hxk : x k <;> simp only [f0, f1, Bool.not_false, Bool.not_true, Bool.or_false,
      Bool.or_true, Bool.and_true, Bool.true_and]
    · congr 1; funext i; by_cases hik : i = k <;> simp [hik, hxk]
    · congr 1; funext i; by_cases hik : i = k <;> simp [hik, hxk]
  have e4 : (fun x => (f0 x || x k) || (f1 x || !x k)) = fun _ => true := by
    funext x; cases x k <;> simp
  rw [e1, e2, h0] at s1
  rw [e3, e4, h1] at s2
  simp only [cofactorMeasure, Bool.false_eq_true, ↓reduceIte]
  linarith

private theorem cofactorMeasure_add_le {n : ℕ} {μ : BooleanFunction n → ℝ} {k : Fin n}
    (hneg : ∀ f, μ (fun x => !f x) = μ f)
    (hsub : ∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g)
    (g : BooleanFunction n) :
    cofactorMeasure μ k false g + cofactorMeasure μ k true g ≤ μ g := by
  have s1 := hsub g (fun x => !x k)
  have s2 := hsub g (fun x => x k)
  rw [hneg (fun x => x k)] at s1
  simp only [cofactorMeasure, Bool.false_eq_true, ↓reduceIte]
  linarith

private theorem submodular_le_sum_essVars_aux {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∀ (μ : BooleanFunction n → ℝ),
        μ (fun _ => false) = 0 → μ (fun _ => true) = 0 →
        (∀ f, μ (fun x => !f x) = μ f) →
        (∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g) →
        ∀ f : BooleanFunction n, essVars f ⊆ S →
          μ f ≤ ∑ j ∈ essVars f, μ (fun x => x j) := by
  intro m
  induction m with
  | zero =>
    intro S hS μ h0 h1 _ _ f hfS
    have hfe : essVars f = ∅ := subset_empty.1 ((card_eq_zero.1 hS) ▸ hfS)
    rw [hfe, sum_empty]
    rcases eq_const_of_essVars_eq_empty f hfe with rfl | rfl <;> [rw [h0]; rw [h1]]
  | succ m ih =>
    intro S hS μ h0 h1 hneg hsub f hfS
    by_cases hstrict : essVars f = S
    · obtain ⟨k, hkS⟩ := card_pos.1 (by omega : 0 < S.card)
      let S' := S.erase k
      have hS' : S'.card = m := by rw [card_erase_of_mem hkS, hS]; rfl
      let ν0 := cofactorMeasure μ k false
      let ν1 := cofactorMeasure μ k true
      let f0 : BooleanFunction n := fun x => f (update x k false)
      let f1 : BooleanFunction n := fun x => f (update x k true)
      have hf0 : essVars f0 ⊆ S' := (essVars_cofactor_subset f k false).trans (by rw [hstrict])
      have hf1 : essVars f1 ⊆ S' := (essVars_cofactor_subset f k true).trans (by rw [hstrict])
      have h0c := cofactorMeasure_consts (k := k) (b := false) h0 h1 hneg
      have h1c := cofactorMeasure_consts (k := k) (b := true) h0 h1 hneg
      have ih0 := ih S' hS' ν0 h0c.1 h0c.2 (cofactorMeasure_neg hneg)
        (cofactorMeasure_submodular hsub) f0 hf0
      have ih1 := ih S' hS' ν1 h1c.1 h1c.2 (cofactorMeasure_neg hneg)
        (cofactorMeasure_submodular hsub) f1 hf1
      have hs0 : (∑ j ∈ essVars f0, ν0 (fun x => x j)) ≤ ∑ j ∈ S', ν0 (fun x => x j) :=
        sum_le_sum_of_subset_of_nonneg hf0 fun _ _ _ => cofactorMeasure_nonneg h0 hneg hsub _
      have hs1 : (∑ j ∈ essVars f1, ν1 (fun x => x j)) ≤ ∑ j ∈ S', ν1 (fun x => x j) :=
        sum_le_sum_of_subset_of_nonneg hf1 fun _ _ _ => cofactorMeasure_nonneg h0 hneg hsub _
      have hcomb : (∑ j ∈ S', ν0 (fun x => x j)) + (∑ j ∈ S', ν1 (fun x => x j)) ≤
          ∑ j ∈ S', μ (fun x => x j) := by
        rw [← sum_add_distrib]
        exact sum_le_sum fun j _ => cofactorMeasure_add_le hneg hsub _
      have hμf := measure_le_add_cofactors (k := k) h0 h1 hsub f
      rw [hstrict, ← add_sum_erase S (fun j => μ (fun x => x j)) hkS]
      linarith
    · obtain ⟨k, hkS, hkf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hfS, hstrict⟩)
      exact ih (S.erase k) (by rw [card_erase_of_mem hkS, hS]; rfl) μ h0 h1 hneg hsub f
        (subset_erase.2 ⟨hfS, hkf⟩)

/-! ### Sharp essential-variable Razborov ceilings -/

/-- **Sharp Razborov cofactor-contraction ceiling (without literal-flip symmetry):**
every negation-invariant, lattice-submodular functional `μ : BooleanFunction n → ℝ` vanishing on
constants satisfies `μ(f) ≤ ∑ j ∈ essVars f, μ(x_j)`. -/
theorem submodular_le_sum_essVars {n : ℕ} (μ : BooleanFunction n → ℝ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hneg : ∀ f, μ (fun x => !f x) = μ f)
    (hsub : ∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g)
    (f : BooleanFunction n) :
    μ f ≤ ∑ j ∈ essVars f, μ (fun x => x j) :=
  submodular_le_sum_essVars_aux n univ (card_fin n) μ h0 h1 hneg hsub f (subset_univ _)

/-- Any negation-invariant, constant-vanishing submodular `RealFormalComplexityMeasure` is bounded
by `(essVars f).card` (4× sharper than `RealFormalComplexityMeasure.measure_le_four_mul`). -/
theorem RealFormalComplexityMeasure.measure_le_essVars {n : ℕ}
    (μ : RealFormalComplexityMeasure n) (hsub : μ.IsSubmodular)
    (h0 : μ.measure (fun _ => false) = 0) (h1 : μ.measure (fun _ => true) = 0)
    (hneg : ∀ f, μ.measure (fun x => !f x) = μ.measure f) (f : BooleanFunction n) :
    μ.measure f ≤ ((essVars f).card : ℝ) := by
  calc μ.measure f
      ≤ ∑ j ∈ essVars f, μ.measure (fun x => x j) :=
        submodular_le_sum_essVars μ.measure h0 h1 hneg hsub f
    _ ≤ ∑ _j ∈ essVars f, (1 : ℝ) := sum_le_sum fun j _ => μ.input_le j
    _ = ((essVars f).card : ℝ) := by simp [sum_const, nsmul_eq_mul]

/-- **Asymmetric Razborov essential-variable ceiling:** dropping negation-invariance gives
`μ(f) ≤ ∑ j ∈ essVars f, (μ(x_j) + μ(¬x_j))` (hence `≤ 2 * (essVars f).card` when literals are
bounded by `1`). -/
theorem submodular_le_sum_essVars_asym {n : ℕ} (μ : BooleanFunction n → ℝ)
    (hnn : ∀ f, 0 ≤ μ f) (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ f g, μ (fun x => f x && g x) + μ (fun x => f x || g x) ≤ μ f + μ g)
    (f : BooleanFunction n) :
    μ f ≤ ∑ j ∈ essVars f, (μ (fun x => x j) + μ (fun x => !x j)) := by
  let μs (g : BooleanFunction n) : ℝ := μ g + μ (fun x => !g x)
  have hbound := submodular_le_sum_essVars μs
    (by dsimp only [μs]; simp [h0, h1])
    (by dsimp only [μs]; simp [h0, h1])
    (fun g => by dsimp only [μs]; simp only [Bool.not_not]; ring)
    (fun g h => by
      have s1 := hsub g h
      have s2 := hsub (fun x => !g x) (fun x => !h x)
      have e1 : (fun x => !(g x && h x)) = fun x => !g x || !h x := by
        funext x; cases g x <;> cases h x <;> rfl
      have e2 : (fun x => !(g x || h x)) = fun x => !g x && !h x := by
        funext x; cases g x <;> cases h x <;> rfl
      dsimp only [μs]; rw [e1, e2]; linarith)
    f
  exact (by dsimp only [μs]; linarith [hnn (fun x => !f x)] : μ f ≤ μs f).trans hbound

/-- **`p`-th-root submodular ceiling (`p ≥ 1`):** if `μ ^ (1 / p)` is lattice-submodular and
negation-invariant with `μ(0) = μ(1) = 0`, then
`μ(f) ≤ (∑ j ∈ essVars f, μ(x_j) ^ (1 / p)) ^ p`. -/
theorem submodular_rpow_le_sum_essVars {n : ℕ} (μ : BooleanFunction n → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hnn : ∀ f, 0 ≤ μ f)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hneg : ∀ f, μ (fun x => !f x) = μ f)
    (hsub : ∀ f g,
      (μ (fun x => f x && g x)) ^ (1 / p) + (μ (fun x => f x || g x)) ^ (1 / p) ≤
        (μ f) ^ (1 / p) + (μ g) ^ (1 / p))
    (f : BooleanFunction n) :
    μ f ≤ (∑ j ∈ essVars f, (μ (fun x => x j)) ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hinv_ne : (1 / p : ℝ) ≠ 0 := div_ne_zero one_ne_zero hp0.ne'
  have hbase := submodular_le_sum_essVars (fun g => (μ g) ^ (1 / p))
    (by rw [h0, Real.zero_rpow hinv_ne])
    (by rw [h1, Real.zero_rpow hinv_ne])
    (fun g => by rw [hneg g])
    hsub f
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hnn f) _) hbase hp0.le
  rw [← Real.rpow_mul (hnn f), one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  exact hpow

/-- Normalized `p`-th-root ceiling: when additionally `μ(x_j) ≤ 1` for all `j`,
`μ(f) ≤ ((essVars f).card : ℝ) ^ p`. -/
theorem submodular_rpow_le_card_pow {n : ℕ} (μ : BooleanFunction n → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hnn : ∀ f, 0 ≤ μ f)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hneg : ∀ f, μ (fun x => !f x) = μ f)
    (hlit : ∀ j : Fin n, μ (fun x => x j) ≤ 1)
    (hsub : ∀ f g,
      (μ (fun x => f x && g x)) ^ (1 / p) + (μ (fun x => f x || g x)) ^ (1 / p) ≤
        (μ f) ^ (1 / p) + (μ g) ^ (1 / p))
    (f : BooleanFunction n) :
    μ f ≤ ((essVars f).card : ℝ) ^ p := by
  have hp0 : 0 < p := by linarith
  have hsum : (∑ j ∈ essVars f, (μ (fun x => x j)) ^ (1 / p)) ≤ ((essVars f).card : ℝ) := by
    calc ∑ j ∈ essVars f, (μ (fun x => x j)) ^ (1 / p)
        ≤ ∑ _j ∈ essVars f, (1 : ℝ) :=
          sum_le_sum fun j _ =>
            (Real.rpow_le_rpow (hnn _) (hlit j) (by positivity)).trans_eq (Real.one_rpow _)
      _ = ((essVars f).card : ℝ) := by simp [sum_const, nsmul_eq_mul]
  exact (submodular_rpow_le_sum_essVars μ hp hnn h0 h1 hneg hsub f).trans
    (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (hnn _) _) hsum hp0.le)

/-! ### Directed-cut submodularity and sharpness witnesses -/

private theorem directedCut_submodular (a₁ a₂ b₁ b₂ : Bool) :
    (if !(a₁ && b₁) && (a₂ && b₂) then (1 : ℝ) else 0) +
      (if !(a₁ || b₁) && (a₂ || b₂) then (1 : ℝ) else 0) ≤
      (if !a₁ && a₂ then (1 : ℝ) else 0) + (if !b₁ && b₂ then (1 : ℝ) else 0) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num

/-- Total influence of a Boolean function is lattice-submodular. -/
theorem totalInfluence_signVal_submodular {n : ℕ} (f g : BooleanFunction n) :
    totalInfluence (fun x => signVal (f x && g x)) +
      totalInfluence (fun x => signVal (f x || g x)) ≤
      totalInfluence (fun x => signVal (f x)) + totalInfluence (fun x => signVal (g x)) := by
  have hrepr (h : BooleanFunction n) :
      totalInfluence (fun x => signVal (h x)) =
        𝔼 x : BitString n, ∑ j : Fin n,
          ((if !h x && h (update x j (!x j)) then (1 : ℝ) else 0) +
            (if !h (update x j (!x j)) && h x then (1 : ℝ) else 0)) := by
    rw [totalInfluence_signVal]
    refine expect_congr rfl fun x _ => ?_
    rw [natCast_card_filter]
    refine sum_congr rfl fun j _ => ?_
    cases h x <;> cases h (update x j (!x j)) <;> norm_num
  rw [hrepr, hrepr, hrepr, hrepr, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith [directedCut_submodular (f x) (f (update x j (!x j))) (g x) (g (update x j (!x j))),
    directedCut_submodular (f (update x j (!x j))) (f x) (g (update x j (!x j))) (g x)]

/-- Total influence of a Boolean function is subadditive under every binary Boolean operation `φ`
(hence a formal `B₂`-complexity measure). -/
theorem totalInfluence_signVal_bin_le {n : ℕ} (φ : (Fin 2 → Bool) → Bool)
    (f g : BooleanFunction n) :
    totalInfluence (fun x => signVal (φ ![f x, g x])) ≤
      totalInfluence (fun x => signVal (f x)) + totalInfluence (fun x => signVal (g x)) := by
  rw [totalInfluence_signVal, totalInfluence_signVal, totalInfluence_signVal, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  simp only [natCast_card_filter, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hfg : φ ![f (update x j (!x j)), g (update x j (!x j))] = φ ![f x, g x]
  · simp only [hfg, ne_eq, not_true_eq_false, ↓reduceIte]
    positivity
  · have hor : f (update x j (!x j)) ≠ f x ∨ g (update x j (!x j)) ≠ g x := by
      by_contra h
      push Not at h
      exact hfg (by rw [h.1, h.2])
    rcases hor with hf | hg <;> simp only [hfg, ne_eq, not_false_eq_true, ↓reduceIte]
    · simp only [hf, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hg, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num

/-- Total influence vanishes on constants, is negation-invariant, equals `1` on coordinates, and
attains `|S| = #(essVars (parityOn S))` on every parity `parityOn S`. -/
theorem totalInfluence_signVal_parityOn {n : ℕ} (S : Finset (Fin n)) :
    totalInfluence (fun x => signVal (parityOn S x)) = (#S : ℝ) := by
  have heq : (fun x : BitString n => signVal (parityOn S x)) = chi ℝ S :=
    funext fun x => (chi_eq_signVal_parityOn S x).symm
  rw [heq, totalInfluence_chi]

/-- Total influence equals `1` on every coordinate projection `x j`. -/
theorem totalInfluence_signVal_coord {n : ℕ} (j : Fin n) :
    totalInfluence (fun x : BitString n => signVal (x j)) = 1 := by
  simpa only [parityOn_singleton, card_singleton, Nat.cast_one] using
    totalInfluence_signVal_parityOn ({j} : Finset (Fin n))

/-- Total influence is negation-invariant on Boolean functions. -/
theorem totalInfluence_signVal_not {n : ℕ} (f : BooleanFunction n) :
    totalInfluence (fun x => signVal (!f x)) = totalInfluence (fun x => signVal (f x)) := by
  rw [totalInfluence_signVal, totalInfluence_signVal]
  refine expect_congr rfl fun x _ => ?_
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and, ne_eq, Bool.not_inj_iff]

/-- The directed even-to-odd hypercube cut functional `μ_eo`:
`4 * 𝔼_u [1[parity(u) = false] * ∑_j 1[f(u) = false ∧ f(u ⊕ e_j) = true]]`. -/
noncomputable def evenToOddCut {n : ℕ} (f : BooleanFunction n) : ℝ :=
  4 * 𝔼 u : BitString n,
    if parity n u = false then
      ∑ j : Fin n, if !f u && f (update u j (!u j)) then (1 : ℝ) else 0
    else 0

/-- `evenToOddCut` is nonnegative. -/
theorem evenToOddCut_nonneg {n : ℕ} (f : BooleanFunction n) : 0 ≤ evenToOddCut f := by
  refine mul_nonneg (by norm_num) (expect_nonneg fun u _ => ?_)
  split_ifs
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num
  · exact le_rfl

/-- `evenToOddCut` vanishes on `false`. -/
theorem evenToOddCut_const_false {n : ℕ} : evenToOddCut (fun _ : BitString n => false) = 0 := by
  simp [evenToOddCut]

/-- `evenToOddCut` vanishes on `true`. -/
theorem evenToOddCut_const_true {n : ℕ} : evenToOddCut (fun _ : BitString n => true) = 0 := by
  simp [evenToOddCut]

/-- `evenToOddCut` is lattice-submodular. -/
theorem evenToOddCut_submodular {n : ℕ} (f g : BooleanFunction n) :
    evenToOddCut (fun x => f x && g x) + evenToOddCut (fun x => f x || g x) ≤
      evenToOddCut f + evenToOddCut g := by
  simp only [evenToOddCut, ← mul_add, ← expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun u _ => ?_) (by norm_num)
  split_ifs
  · rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ =>
      directedCut_submodular (f u) (f (update u j (!u j))) (g u) (g (update u j (!u j)))
  · simp

private theorem four_mul_expect_parity_false_and_bit {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (b : Bool) :
    4 * 𝔼 u : BitString n, (if parity n u = false ∧ u j = b then (1 : ℝ) else 0) = 1 := by
  let k : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hkj : k ≠ j := by
    dsimp only [k]
    split_ifs with h0 <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have hflip_k :
      (𝔼 u : BitString n, if parity n u = false ∧ u j = b then (1 : ℝ) else 0) =
        𝔼 u : BitString n, if parity n u = true ∧ u j = b then (1 : ℝ) else 0 := by
    rw [← BitString.expect_update_not (i := k)]
    refine expect_congr rfl fun u _ => ?_
    rw [parity_update_not, update_of_ne hkj.symm]
    cases parity n u <;> simp
  have hsum_par :
      2 * (𝔼 u : BitString n, if parity n u = false ∧ u j = b then (1 : ℝ) else 0) =
        𝔼 u : BitString n, if u j = b then (1 : ℝ) else 0 := by
    calc 2 * (𝔼 u : BitString n, if parity n u = false ∧ u j = b then (1 : ℝ) else 0)
        = (𝔼 u : BitString n, if parity n u = false ∧ u j = b then (1 : ℝ) else 0) +
            (𝔼 u : BitString n, if parity n u = true ∧ u j = b then (1 : ℝ) else 0) := by
          rw [← hflip_k]; ring
      _ = 𝔼 u : BitString n,
            ((if parity n u = false ∧ u j = b then (1 : ℝ) else 0) +
              (if parity n u = true ∧ u j = b then (1 : ℝ) else 0)) :=
          (expect_add_distrib _ _ _).symm
      _ = 𝔼 u : BitString n, if u j = b then (1 : ℝ) else 0 :=
          expect_congr rfl fun u _ => by cases parity n u <;> cases u j <;> cases b <;> norm_num
  have hflip_j :
      (𝔼 u : BitString n, if u j = b then (1 : ℝ) else 0) =
        𝔼 u : BitString n, if u j = !b then (1 : ℝ) else 0 := by
    rw [← BitString.expect_update_not (i := j)]
    refine expect_congr rfl fun u _ => ?_
    rw [update_self]
    cases u j <;> cases b <;> simp
  have hsum_bit : 2 * (𝔼 u : BitString n, if u j = b then (1 : ℝ) else 0) = 1 := by
    calc 2 * (𝔼 u : BitString n, if u j = b then (1 : ℝ) else 0)
        = (𝔼 u : BitString n, if u j = b then (1 : ℝ) else 0) +
            (𝔼 u : BitString n, if u j = !b then (1 : ℝ) else 0) := by rw [← hflip_j]; ring
      _ = 𝔼 u : BitString n,
            ((if u j = b then (1 : ℝ) else 0) + (if u j = !b then (1 : ℝ) else 0)) :=
          (expect_add_distrib _ _ _).symm
      _ = 𝔼 _u : BitString n, (1 : ℝ) :=
          expect_congr rfl fun u _ => by cases u j <;> cases b <;> norm_num
      _ = 1 := expect_const univ_nonempty 1
  linarith

private theorem evenToOddCut_literal {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (neg : Bool) :
    evenToOddCut (fun x : BitString n => if neg then !x j else x j) = 1 := by
  have heq : evenToOddCut (fun x : BitString n => if neg then !x j else x j) =
      4 * 𝔼 u : BitString n, if parity n u = false ∧ u j = neg then (1 : ℝ) else 0 := by
    dsimp only [evenToOddCut]
    congr 1
    refine expect_congr rfl fun u _ => ?_
    by_cases hp : parity n u = false
    · simp only [hp, ↓reduceIte, true_and]
      rw [sum_eq_single j]
      · simp only [update_self]; cases neg <;> cases u j <;> simp
      · intro i _ hij; simp only [update_of_ne hij.symm]; cases neg <;> cases u j <;> simp
      · intro hj; exact absurd (mem_univ j) hj
    · simp [hp]
  rw [heq]
  exact four_mul_expect_parity_false_and_bit hn j neg

/-- For every `n ≥ 2` and `j : Fin n`, `evenToOddCut (x_j) = 1`. -/
theorem evenToOddCut_coord {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    evenToOddCut (fun x : BitString n => x j) = 1 :=
  evenToOddCut_literal hn j false

/-- For every `n ≥ 2` and `j : Fin n`, `evenToOddCut (¬x_j) = 1`. -/
theorem evenToOddCut_not_coord {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    evenToOddCut (fun x : BitString n => !x j) = 1 :=
  evenToOddCut_literal hn j true

/-- For every `n ≥ 1`, `evenToOddCut (parity n) = 2 * n`, certifying sharpness of the asymmetric
`2 * ess(f)` Razborov ceiling for all `n ≥ 2`. -/
theorem evenToOddCut_parity {n : ℕ} (hn : 1 ≤ n) :
    evenToOddCut (parity n) = 2 * (n : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hinner (u : BitString n) :
      (if parity n u = false then
          ∑ j : Fin n, if !parity n u && parity n (update u j (!u j)) then (1 : ℝ) else 0
        else 0) = if parity n u = false then (n : ℝ) else 0 := by
    split_ifs with hp
    · have h1 (j : Fin n) :
          (if !parity n u && parity n (update u j (!u j)) then (1 : ℝ) else 0) = 1 := by
        rw [parity_update_not, hp]; simp
      simp only [sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    · rfl
  have hflip :
      (𝔼 u : BitString n, if parity n u = false then (n : ℝ) else 0) =
        𝔼 u : BitString n, if parity n u = true then (n : ℝ) else 0 := by
    rw [← BitString.expect_update_not (i := i₀)]
    refine expect_congr rfl fun u _ => ?_
    rw [parity_update_not]
    cases parity n u <;> simp
  have hsum : 2 * (𝔼 u : BitString n, if parity n u = false then (n : ℝ) else 0) = (n : ℝ) := by
    calc 2 * (𝔼 u : BitString n, if parity n u = false then (n : ℝ) else 0)
        = (𝔼 u : BitString n, if parity n u = false then (n : ℝ) else 0) +
            (𝔼 u : BitString n, if parity n u = true then (n : ℝ) else 0) := by
          rw [← hflip]; ring
      _ = 𝔼 u : BitString n,
            ((if parity n u = false then (n : ℝ) else 0) +
              (if parity n u = true then (n : ℝ) else 0)) := (expect_add_distrib _ _ _).symm
      _ = 𝔼 _u : BitString n, (n : ℝ) :=
          expect_congr rfl fun u _ => by cases parity n u <;> simp
      _ = (n : ℝ) := expect_const univ_nonempty (n : ℝ)
  dsimp only [evenToOddCut]
  rw [expect_congr rfl fun u _ => hinner u]
  linarith

end Cslib.Circuits.Boolean
