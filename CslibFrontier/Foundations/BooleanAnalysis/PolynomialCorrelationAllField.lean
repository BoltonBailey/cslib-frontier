/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Interpolation
import Mathlib.Algebra.CharP.Basic

/-!
# Exponential correlation bounds for polynomials over arbitrary fields

This module proves the all-field exponential correlation bound of Chattopadhyay, Hatami, Lee,
Lovett, Tal, and Viola ([CHLLTV2026], ECCC `TR26-208` Rev. 1; clean-room formalization after the
public ECCC abstract, locator not verified at source): for every field `F` (of any characteristic,
including `char F = 0` and all odd primes `p`, extending the characteristic-`2` bound in
`CslibFrontier/Foundations/BooleanAnalysis/PolynomialCorrelation.lean`), every odd block length
`ℓ = 2 m + 1`, and every function `P ∈ lowDegree F (Fin (k * ℓ)) d`, the XOR of `k` block
majorities `xorMajority k ℓ` agrees with `P` on at most
`2 ^ (k * ℓ - 1) + (1 / 2) * (4 * d / √ℓ) ^ k * 2 ^ (k * ℓ)` inputs (without even requiring `P` to
be `{0, 1}`-valued), and every Boolean-valued degree-`≤ d` polynomial over `F` has `±1` correlation
at most `(4 * d / √ℓ) ^ k` with `xorMajority k ℓ`.

The proof combines both characteristic regimes:

1. **Characteristic `2` (`(2 : F) = 0`):**
   Delegates directly to the characteristic-`2` theorem
   `Cslib.BitString.two_mul_card_agree_xorMajority_le`, which holds over every field `F` with
   `CharP F 2` and preserves the sharper middle band `m < #A + d` (and `(2 d / √ℓ) ^ k`
   correlation bound in `Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le`).
2. **Characteristic `≠ 2` (`(2 : F) ≠ 0`):**
   Switching to `±1` signs `sMaj y = 1 - 2 · bitVal F (majority (2 * m + 1) y) ∈ {-1, 1} ⊆ F`
   turns `xorMajority` into the multiplicative product `H x = ∏ i, sMaj (block x i)`. On the
   agreement set `E = {x | P x = bitVal F (xorMajority k (2 * m + 1) x)}`, the degree-`≤ d`
   function `Q = 1 - 2 · P` equals `H`, so every `h`-basis generator `genMul (A, b)` agrees on `E`
   with `Q * genMul (A, !b)`. Assigning the shifted natural-number block weight
   `blockWt m d A_j = 2 * #A_j + if #A_j + 2 * d ≤ m then 2 * d + 1 else 0`, multiplying
   `genMul (A, !b)` by any monomial `x_T` (`#T ≤ d`) either preserves the set of low blocks
   `Low(A) = {j | #A_j + 2 * d ≤ m}` and their flags, or strictly decreases the total weight
   `∑ j, blockWt m d (A j)`. Strong induction on weight shows the restricted `h`-basis (with the
   first low block's flag unset) spans all functions on `E`, yielding
   `2 * #E ≤ 2 ^ (k * ℓ) + (2 * #{A | #A ≤ m ∧ m < #A + 2 * d}) ^ k` and correlation at most
   `(4 * d / √ℓ) ^ k`.

## Main results

* `Cslib.BitString.two_mul_card_agree_xorMajority_le_allField`: combinatorial half-plus-band
  agreement bound for arbitrary `P ∈ lowDegree F (Fin (k * (2 * m + 1))) d` over any field `F`.
* `Cslib.BitString.real_agree_xorMajority_le_allField`: analytic agreement ceiling
  `1 / 2 + (1 / 2) * (4 * d / √ℓ) ^ k` for odd `ℓ` over any field `F` (without assuming `P` is
  Boolean-valued).
* `Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le_allField`: `(4 * d / √ℓ) ^ k`
  correlation bound for odd `ℓ` and Boolean functions of degree `≤ d` over any field `F`.
* `Cslib.BitString.abs_expect_signVal_xorMajority_mul_mvPolynomial_le`: `MvPolynomial` formulation,
  also for odd `ℓ`.
* `Cslib.BitString.card_filter_xorMajority_eq`: exact balancedness of `xorMajority k (2 * m + 1)`
  for `k ≥ 1`.

## References

* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### 1. Characteristic `≠ 2` (`(2 : F) ≠ 0`): multiplicative `h`-basis and shifted weight -/

section CharNeTwoField

variable {F : Type*} [Field F] {k m d : ℕ}

/-- Sign-valued majority `sMaj y = 1 - 2 · bitVal F (majority (2 * m + 1) y) ∈ {-1, 1} ⊆ F`. -/
private def sMaj (y : BitString (2 * m + 1)) : F :=
  if majority (2 * m + 1) y then -1 else 1

/-- `h`-basis single-block atom `sMaj^{c.2} · x^{c.1}` over `F`. -/
private def atomMul (c : Finset (Fin (2 * m + 1)) × Bool) : BitString (2 * m + 1) → F :=
  (if c.2 then sMaj else 1) * monomial F c.1

/-- `h`-basis product generator `∏ i, atomMul (a i) (block x i)`. -/
private def genMul (a : Fin k → Finset (Fin (2 * m + 1)) × Bool)
    (x : BitString (k * (2 * m + 1))) : F :=
  ∏ i, atomMul (a i) (block x i)

/-- Low-degree block predicate `#A + 2 * d ≤ m`. -/
private def isLowBlock (m d : ℕ) (A : Finset (Fin (2 * m + 1))) : Prop :=
  #A + 2 * d ≤ m

private instance (m d : ℕ) : DecidablePred (isLowBlock m d) :=
  fun A => inferInstanceAs (Decidable (#A + 2 * d ≤ m))

/-- Shifted non-negative weight of a block (equivalent to `2 #A - (2 d + 1) · 1_{High(A)}`). -/
private def blockWt (m d : ℕ) (A : Finset (Fin (2 * m + 1))) : ℕ :=
  2 * #A + if isLowBlock m d A then 2 * d + 1 else 0

/-- Total shifted weight of a multi-block generator `a`. -/
private def totalWt (m d : ℕ) (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) : ℕ :=
  ∑ i : Fin k, blockWt m d (a i).1

/-- Products of block functions in a family of per-block `atomMul` spans lie in the span of
`genMul` products. -/
private theorem prod_mem_span_genMul
    (P : Fin k → Set (Finset (Fin (2 * m + 1)) × Bool))
    {f : Fin k → BitString (2 * m + 1) → F}
    (hf : ∀ i, f i ∈ Submodule.span F (atomMul '' P i)) :
    (fun x : BitString (k * (2 * m + 1)) => ∏ i : Fin k, f i (block x i)) ∈
      Submodule.span F (genMul '' {a | ∀ i, a i ∈ P i}) := by
  classical
  choose c hc hfc using fun i => (Finsupp.mem_span_image_iff_linearCombination (R := F)).1 (hf i)
  have heq : (fun x : BitString (k * (2 * m + 1)) => ∏ i : Fin k, f i (block x i)) =
      ∑ a ∈ Fintype.piFinset (fun i => (c i).support), (∏ i, c i (a i)) • genMul a :=
    funext fun x => by
      simp only [← hfc, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.prod_univ_sum, prod_mul_distrib, genMul]
  rw [heq]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨a, fun i => hc i (Fintype.mem_piFinset.1 ha i), rfl⟩

/-- Sign-valued majority decomposition: when `(2 : F) ≠ 0`, every function on `2 * m + 1` bits lies
in the `F`-span of `{ atomMul c | #c.1 ≤ m }`. -/
private theorem mem_span_atomMul (h2 : (2 : F) ≠ 0) (f : BitString (2 * m + 1) → F) :
    f ∈ Submodule.span F (atomMul '' {c : Finset (Fin (2 * m + 1)) × Bool | #c.1 ≤ m}) := by
  obtain ⟨q, hq, r, hr, hf⟩ := exists_eq_add_majority_mul (R := F) f
  have hf' : f = 1 * (q + (2 : F)⁻¹ • r) + (-(2 : F)⁻¹) • (sMaj * r) := funext fun y => by
    simp only [hf y, sMaj, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul]
    cases majority (2 * m + 1) y <;>
      simp only [bitVal_false, bitVal_true, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp <;>
      ring
  have hspan (b : Bool) : lowDegree F (Fin (2 * m + 1)) m ≤
      (Submodule.span F (atomMul '' {c : Finset (Fin (2 * m + 1)) × Bool | #c.1 ≤ m})).comap
        (LinearMap.mulLeft F (if b then sMaj else 1)) :=
    Submodule.span_le.2 fun ⦃_⦄ ⟨A, hA, hAx⟩ => hAx ▸ Submodule.subset_span ⟨(A, b), hA, rfl⟩
  exact hf' ▸ add_mem (hspan false (add_mem hq (Submodule.smul_mem _ _ hr)))
    (Submodule.smul_mem _ _ (hspan true hr))

/-- **Single-block multiplication dichotomy**: multiplying `atomMul c` (`#c.1 ≤ m`) by a monomial
`monomial F T` (`#T ≤ d`) lands in the span of `atomMul c'` (`#c'.1 ≤ m`) where every term either
preserves `isLowBlock m d` (and preserves the flag on low blocks) with `blockWt` rising by at most
`2 * #T`, OR satisfies `blockWt c'.1 + (2 * d + 1) ≤ blockWt c.1 + 2 * #T`. -/
private theorem monomial_mul_atomMul_mem (h2 : (2 : F) ≠ 0)
    (c : Finset (Fin (2 * m + 1)) × Bool)
    {T : Finset (Fin (2 * m + 1))} (hT : #T ≤ d) :
    monomial F T * atomMul c ∈
      Submodule.span F (atomMul '' {c' : Finset (Fin (2 * m + 1)) × Bool |
        #c'.1 ≤ m ∧
        (((isLowBlock m d c'.1 ↔ isLowBlock m d c.1) ∧
            (isLowBlock m d c.1 → c'.2 = c.2) ∧
            blockWt m d c'.1 ≤ blockWt m d c.1 + 2 * #T) ∨
          blockWt m d c'.1 + (2 * d + 1) ≤ blockWt m d c.1 + 2 * #T)}) := by
  by_cases hov : #c.1 + #T ≤ m
  · have hle := card_union_le c.1 T
    have hge : #c.1 ≤ #(c.1 ∪ T) := card_le_card subset_union_left
    rw [show monomial F T * atomMul c = atomMul (c.1 ∪ T, c.2) by
      rw [atomMul, atomMul, mul_left_comm, monomial_mul, union_comm]]
    refine Submodule.subset_span ⟨(c.1 ∪ T, c.2), ⟨hle.trans hov, ?_⟩, rfl⟩
    by_cases h1 : isLowBlock m d c.1 <;> by_cases h2 : isLowBlock m d (c.1 ∪ T) <;>
      simp only [blockWt, h1, h2, ↓reduceIte, add_zero, iff_self, true_implies, false_implies,
        true_and]
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · simp only [isLowBlock] at h1 h2
      omega
    · exact Or.inl (by omega)
  · have hhigh : ¬isLowBlock m d c.1 := show ¬(#c.1 + 2 * d ≤ m) by omega
    refine Submodule.span_mono (Set.image_mono ?_) (mem_span_atomMul h2 _)
    intro c' (hc' : #c'.1 ≤ m)
    refine ⟨hc', ?_⟩
    by_cases hlow' : isLowBlock m d c'.1 <;>
      simp only [blockWt, hhigh, hlow', ↓reduceIte, add_zero, iff_self, false_implies, true_and]
    · right
      have : #c'.1 + 2 * d ≤ m := hlow'
      omega
    · exact Or.inl (by omega)

/-- **Multi-block multiplication dichotomy**: for any `Q ∈ lowDegree F (Fin (k * (2 * m + 1))) d`
and any generator `a` with `∀ i, #(a i).1 ≤ m` satisfying `FirstFlagUnset (isLowBlock m d)`,
`Q * genMul a` lies in the span of generators `b` that EITHER satisfy
`FirstFlagUnset (isLowBlock m d)` OR have strictly smaller total weight
`totalWt m d b < totalWt m d a`. -/
private theorem mul_genMul_mem_allowed_or_lt (h2 : (2 : F) ≠ 0)
    {Q : BitString (k * (2 * m + 1)) → F}
    (hQ : Q ∈ lowDegree F (Fin (k * (2 * m + 1))) d)
    {a : Fin k → Finset (Fin (2 * m + 1)) × Bool}
    (hall : FirstFlagUnset (isLowBlock m d) a) :
    Q * genMul a ∈
      Submodule.span F (genMul '' {b : Fin k → Finset (Fin (2 * m + 1)) × Bool |
        (∀ i, #(b i).1 ≤ m) ∧
        (FirstFlagUnset (isLowBlock m d) b ∨ totalWt m d b < totalWt m d a)}) := by
  refine (Submodule.span_le.2 ?_ : lowDegree F (Fin (k * (2 * m + 1))) d ≤
    (Submodule.span F _).comap (LinearMap.mulRight F (genMul a))) hQ
  rintro _ ⟨S, hS, rfl⟩
  let T i : Finset (Fin (2 * m + 1)) := {j | finProdFinEquiv (i, j) ∈ S}
  have hT_sum : ∑ i, #(T i) = #S := by
    simp only [T, card_filter]
    rw [← Fintype.sum_prod_type (f := fun p => if finProdFinEquiv p ∈ S then 1 else 0),
      Equiv.sum_comp finProdFinEquiv (fun v => if v ∈ S then 1 else 0), ← card_filter]
    simp
  have hmon : monomial F S * genMul (F := F) a =
      fun x => ∏ i, (monomial F (T i) * atomMul (F := F) (a i)) (block x i) := funext fun x => by
    simp only [Pi.mul_apply, genMul, prod_mul_distrib, monomial, T, prod_filter, block_apply]
    rw [← Fintype.prod_prod_type
        (f := fun p => if finProdFinEquiv p ∈ S then bitVal F (x (finProdFinEquiv p)) else 1),
      Equiv.prod_comp finProdFinEquiv (fun v => if v ∈ S then bitVal F (x v) else 1),
      ← prod_filter, filter_mem_eq_inter, univ_inter]
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, hmon]
  refine Submodule.span_mono (Set.image_mono ?_)
    (prod_mem_span_genMul _ fun i => monomial_mul_atomMul_mem h2 (a i)
      ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hT_sum.le.trans hS)))
  intro b hb
  refine ⟨fun i => (hb i).1, ?_⟩
  by_cases hdrop : ∃ i₀ : Fin k,
      blockWt m d (b i₀).1 + (2 * d + 1) ≤ blockWt m d (a i₀).1 + 2 * #(T i₀)
  · right
    obtain ⟨i₀, hi₀⟩ := hdrop
    have h1 := Nat.add_le_add hi₀ (sum_le_sum fun i (_ : i ∈ univ.erase i₀) =>
      ((hb i).2.elim (fun h => h.2.2) (fun h => by omega) :
        blockWt m d (b i).1 ≤ blockWt m d (a i).1 + 2 * #(T i)))
    rw [add_right_comm _ (2 * d + 1), add_sum_erase _ (fun i => blockWt m d (b i).1) (mem_univ i₀),
      add_sum_erase _ (fun i => blockWt m d (a i).1 + 2 * #(T i)) (mem_univ i₀),
      sum_add_distrib, ← mul_sum, hT_sum] at h1
    change totalWt m d b + (2 * d + 1) ≤ totalWt m d a + 2 * #S at h1
    have : #S ≤ d := hS
    omega
  · left
    have hkeep (i : Fin k) := (hb i).2.resolve_right (not_exists.1 hdrop i)
    exact fun i hi hmi => (hkeep i).2.1 ((hkeep i).1.1 hi) ▸
      hall i ((hkeep i).1.1 hi) fun j hj => (hkeep j).1.not.1 (hmi j hj)

/-- Sign-product identity for `xorMajority`: `1 - 2 * bitVal F (xorMajority k (2 * m + 1) x)`
equals `∏ i, sMaj (block x i)`. -/
private theorem one_sub_two_bitVal_xorMajority (x : BitString (k * (2 * m + 1))) :
    (1 - 2 * bitVal F (xorMajority k (2 * m + 1) x)) = ∏ i : Fin k, sMaj (block x i) := by
  suffices ∀ s : Finset (Fin k),
      (1 - 2 * bitVal F (parityOn s fun i => majority (2 * m + 1) (block x i))) =
        ∏ i ∈ s, sMaj (block x i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bitVal]
  | insert i s hi ih =>
    rw [parityOn_insert hi, prod_insert hi, ← ih, sMaj]
    cases majority (2 * m + 1) (block x i) <;> cases parityOn s _ <;> simp [bitVal] <;> ring

/-- Every `genMul a` agrees on the agreement set `E` with a linear combination of allowed
generators satisfying `FirstFlagUnset (isLowBlock m d)`. -/
private theorem genMul_mem_agreeSubmodule [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {P : BitString (k * (2 * m + 1)) → F} (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    let E : Finset (BitString (k * (2 * m + 1))) :=
      {x | P x = bitVal F (xorMajority k (2 * m + 1) x)}
    let V := Submodule.span F ((genMul (F := F)) '' {a : Fin k → Finset (Fin (2 * m + 1)) × Bool |
      (∀ i, #(a i).1 ≤ m) ∧ FirstFlagUnset (isLowBlock m d) a})
    ∀ a : Fin k → Finset (Fin (2 * m + 1)) × Bool,
      (∀ i, #(a i).1 ≤ m) → genMul a ∈ agreeSubmodule E V := by
  intro E V a ha
  let Q : BitString (k * (2 * m + 1)) → F := 1 - (2 : F) • P
  have hQ : Q ∈ lowDegree F (Fin (k * (2 * m + 1))) d :=
    sub_mem (one_mem_lowDegree d) (Submodule.smul_mem _ _ hP)
  induction hw : totalWt m d a using Nat.strong_induction_on generalizing a with
  | ind w ih =>
    by_cases hall : FirstFlagUnset (isLowBlock m d) a
    · exact ⟨genMul a, Submodule.subset_span ⟨a, ⟨ha, hall⟩, rfl⟩, fun _ _ => rfl⟩
    simp only [FirstFlagUnset, not_forall, Bool.not_eq_false] at hall
    obtain ⟨i, hi, hmi, hb⟩ := hall
    let a' : Fin k → Finset (Fin (2 * m + 1)) × Bool := fun j => ((a j).1, !(a j).2)
    have hall' : FirstFlagUnset (isLowBlock m d) a' :=
      (firstFlagUnset_iff (g := isLowBlock m d) (a := a') (i := i) hi hmi).2 (by simp [a', hb])
    obtain ⟨g, hg, hgx⟩ := (Submodule.span_le.2 (by
      rintro _ ⟨b, ⟨hb_le, hok | hlt⟩, rfl⟩
      · exact ⟨genMul b, Submodule.subset_span ⟨b, ⟨hb_le, hok⟩, rfl⟩, fun _ _ => rfl⟩
      · exact ih _ (hw ▸ hlt) b hb_le rfl) : _ ≤ agreeSubmodule E V)
      (mul_genMul_mem_allowed_or_lt h2 hQ hall')
    refine ⟨g, hg, fun x hx => (hgx x hx).trans ?_⟩
    have hxQ : Q x = ∏ j : Fin k, sMaj (block x j) := by
      simpa only [Q, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, (mem_filter.1 hx).2]
        using one_sub_two_bitVal_xorMajority (F := F) x
    simp only [Pi.mul_apply, hxQ, genMul, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    cases h : (a j).2 <;> cases hm : majority (2 * m + 1) (block x j) <;>
      simp [a', atomMul, sMaj, h, hm]

/-- **All-field agreement bound in characteristic `≠ 2` (`(2 : F) ≠ 0`)**:
`2 * #E ≤ 2 ^ (k * (2 * m + 1)) + (2 * #{A | #A ≤ m ∧ m < #A + 2 * d}) ^ k`. -/
private theorem two_mul_card_agree_xorMajority_le_of_two_ne_zero [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {d : ℕ} {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    2 * #{x | P x = bitVal F (xorMajority k (2 * m + 1) x)} ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d}) ^ k := by
  set S : Finset (Finset (Fin (2 * m + 1))) := {A | #A ≤ m}
  set T := {a ∈ Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool) |
    FirstFlagUnset (isLowBlock m d) a}
  set E := ({x | P x = bitVal F (xorMajority k (2 * m + 1) x)} : Finset _)
  set V := Submodule.span F ((genMul (F := F)) '' {a : Fin k → Finset (Fin (2 * m + 1)) × Bool |
    (∀ i, #(a i).1 ≤ m) ∧ FirstFlagUnset (isLowBlock m d) a})
  have hE : #E ≤ #T :=
      LinearAlgebra.card_le_of_forall_exists_mem_span_eq E T (genMul (F := F)) fun f => by
    have hfun : f = ∑ z, f z • fun x : BitString (k * (2 * m + 1)) =>
        ∏ i : Fin k, (fun y => if y = block z i then (1 : F) else 0) (block x i) :=
      funext fun x => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prod_boole, mem_univ,
          forall_const, ← funext_iff]
        simp [← blocksEquiv_apply]
    obtain ⟨g, hg, hgx⟩ := (hfun ▸ Submodule.sum_mem _ fun z _ =>
      Submodule.smul_mem _ _ <| (Submodule.span_le.2 fun _ ⟨a, ha, h⟩ =>
        h ▸ genMul_mem_agreeSubmodule h2 hP a ha :
        Submodule.span F (genMul '' {a : Fin k → Finset (Fin (2 * m + 1)) × Bool |
          ∀ i, #(a i).1 ≤ m}) ≤ agreeSubmodule E V) <|
        prod_mem_span_genMul (fun _ : Fin k => {c | #c.1 ≤ m})
          (f := fun i y => if y = block z i then (1 : F) else 0) fun _ => mem_span_atomMul h2 _ :
      f ∈ agreeSubmodule E V)
    refine ⟨g, ?_, hgx⟩
    convert hg using 3
    ext a
    simp [T, S, Fintype.mem_piFinset]
  simpa only [isLowBlock, not_le] using (Nat.mul_le_mul_left 2 hE).trans
    (two_mul_card_filter_firstFlagUnset_small_le k m (isLowBlock m d))

end CharNeTwoField

/-! ### 2. Unified all-field agreement, correlation, and balancedness theorems -/

/-- **All-field combinatorial agreement bound (`[CHLLTV2026]`):**
over **any** field `F` (of any characteristic), every `P ∈ lowDegree F (Fin (k * (2 * m + 1))) d`
(not necessarily `{0, 1}`-valued) agrees with `bitVal F (xorMajority k (2 * m + 1) ·)` on at most
`(2 ^ (k * (2 * m + 1)) + (2 * N) ^ k) / 2` inputs, where `N = #{A | #A ≤ m ∧ m < #A + 2 * d}`.
In characteristic `2` this delegates directly to `two_mul_card_agree_xorMajority_le` (which retains
the sharper band `m < #A + d`). -/
theorem two_mul_card_agree_xorMajority_le_allField {F : Type*} [Field F] [DecidableEq F]
    {k m d : ℕ} {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    2 * #{x | P x = bitVal F (xorMajority k (2 * m + 1) x)} ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d}) ^ k := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
    refine (two_mul_card_agree_xorMajority_le hP).trans ?_
    gcongr
    omega
  · exact two_mul_card_agree_xorMajority_le_of_two_ne_zero h2 hP

/-- **All-field analytic agreement bound (`[CHLLTV2026]`):**
over **any** field `F`, for odd `ℓ` and any (not necessarily `{0, 1}`-valued) function
`P ∈ lowDegree F (Fin (k * ℓ)) d`, the fraction of inputs on which `P` equals
`bitVal F (xorMajority k ℓ ·)` is at most `1 / 2 + (1 / 2) * (4 * d / √ℓ) ^ k`. -/
theorem real_agree_xorMajority_le_allField {F : Type*} [Field F] [DecidableEq F]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) {P : BitString (k * ℓ) → F}
    (hP : P ∈ lowDegree F (Fin (k * ℓ)) d) :
    (#{x : BitString (k * ℓ) | P x = bitVal F (xorMajority k ℓ x)} : ℝ) / (2 : ℝ) ^ (k * ℓ) ≤
      1 / 2 + (1 / 2 : ℝ) * (4 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
  obtain ⟨m, rfl⟩ := hℓ
  have hnat : 2 * (#{x : BitString (k * (2 * m + 1)) |
        P x = bitVal F (xorMajority k (2 * m + 1) x)} : ℝ) ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ)) ^ k := by
    exact_mod_cast two_mul_card_agree_xorMajority_le_allField hP
  have hN : (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ) ≤
      2 * d * (2 * m + 1).choose m := by
    exact_mod_cast card_filter_card_le_le_choose m (2 * d)
  have hC := choose_mul_sqrt_le m
  have hband : 2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ) /
      2 ^ (2 * m + 1) ≤ 4 * d / Real.sqrt (2 * m + 1 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (by positivity))]
    calc _ ≤ 2 * (2 * d * (2 * m + 1).choose m) * Real.sqrt (2 * m + 1 : ℕ) := by gcongr
      _ = 4 * d * ((2 * m + 1).choose m * Real.sqrt (2 * m + 1 : ℕ)) := by ring
      _ ≤ 4 * d * 2 ^ (2 * m + 1) := by gcongr
  have hpow : (2 * (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + 2 * d} : ℝ)) ^ k ≤
      (4 * d / Real.sqrt (2 * m + 1 : ℕ)) ^ k * 2 ^ (k * (2 * m + 1)) := by
    rw [← div_le_iff₀ (by positivity), mul_comm k, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hband k
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Exponential correlation bound for polynomials over arbitrary fields (`[CHLLTV2026]`):**
for every field `F`, odd `ℓ`, and Boolean function `p : BooleanFunction (k * ℓ)` whose
`{0, 1}`-embedding into `F` has degree at most `d`,
`|𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤ (4 * d / √ℓ) ^ k`. -/
theorem abs_expect_signVal_xorMajority_mul_signVal_le_allField {F : Type*} [Field F]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) {p : BooleanFunction (k * ℓ)}
    (hp : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * ℓ)) d) :
    |𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤
      (4 * (d : ℝ) / Real.sqrt ℓ) ^ k := by
  classical
  have hinj (a b : Bool) : bitVal F a = bitVal F b ↔ a = b := by cases a <;> cases b <;> simp
  have hbound {q : BooleanFunction (k * ℓ)}
      (hq : (fun x => bitVal F (q x)) ∈ lowDegree F (Fin (k * ℓ)) d) :
      2 * (#{x : BitString (k * ℓ) | q x = xorMajority k ℓ x} : ℝ) ≤
        2 ^ (k * ℓ) + (4 * d / Real.sqrt ℓ) ^ k * 2 ^ (k * ℓ) := by
    have h := real_agree_xorMajority_le_allField hℓ hq
    simp only [hinj, div_le_iff₀ (show (0 : ℝ) < 2 ^ (k * ℓ) by positivity)] at h
    linarith
  have hnot : (fun x => bitVal F (!p x)) = 1 - fun x => bitVal F (p x) :=
    funext fun x => by simp [bitVal_not]
  simpa [mul_div_cancel_right₀ _ (show ((2 : ℝ) ^ (k * ℓ)) ≠ 0 by positivity)] using
    abs_expect_signVal_mul_le_of_two_mul_card_le (hbound hp)
      (hbound (hnot ▸ one_sub_mem_lowDegree hp))

/-- **`MvPolynomial` all-field correlation bound (`[CHLLTV2026]`):**
for odd `ℓ`, every multivariate polynomial `P : MvPolynomial (Fin (k * ℓ)) F` of total degree at
most `d` computing a Boolean function `p` on `{0, 1}^{k * ℓ}` over any field `F` has `±1`
correlation at most `(4 * d / √ℓ) ^ k` with `xorMajority k ℓ`. The bound can fail for even `ℓ`,
where ties unbalance `majority`: at `k = 1`, `ℓ = 2`, `d = 0` it is `0`, but a constant has
correlation `1 / 2` in absolute value. -/
theorem abs_expect_signVal_xorMajority_mul_mvPolynomial_le {F : Type*} [Field F]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) (P : MvPolynomial (Fin (k * ℓ)) F)
    (hdeg : P.totalDegree ≤ d) {p : BooleanFunction (k * ℓ)}
    (hp : ∀ x : BitString (k * ℓ), MvPolynomial.eval (fun i => bitVal F (x i)) P = bitVal F (p x)) :
    |𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤
      (4 * (d : ℝ) / Real.sqrt ℓ) ^ k :=
  abs_expect_signVal_xorMajority_mul_signVal_le_allField (F := F) hℓ <| by
    rw [lowDegree_eq_map_restrictTotalDegree]
    exact ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hdeg,
      funext fun x => (evalCubeHom_apply P x).trans (hp x)⟩

/-- **Balancedness of `xorMajority`**: for `k ≥ 1` and odd `ℓ = 2 * m + 1`, `xorMajority k ℓ`
takes each Boolean value on exactly half of `{0, 1} ^ (k * ℓ)`. -/
theorem card_filter_xorMajority_eq {k m : ℕ} (hk : 1 ≤ k) (b : Bool) :
    2 * #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x = b} =
      2 ^ (k * (2 * m + 1)) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let c : BitString (k * (2 * m + 1)) := fun v => decide ((finProdFinEquiv.symm v).1 = i₀)
  have hblk (x : BitString (k * (2 * m + 1))) (i : Fin k) :
      block (x + c) i = if i = i₀ then fun j => !(block x i j) else block x i := funext fun j => by
    simp only [block_apply, Pi.add_apply, c, Equiv.symm_apply_apply]
    split_ifs with h <;> simp only [h, decide_true, decide_false, block_apply] <;>
      cases x (finProdFinEquiv (i, j)) <;> rfl
  have hflip (x : BitString (k * (2 * m + 1))) :
      xorMajority k (2 * m + 1) (x + c) = !xorMajority k (2 * m + 1) x := by
    simp only [xorMajority, parity]
    rw [parityOn_eq_xor_erase (mem_univ i₀), parityOn_eq_xor_erase (mem_univ i₀),
      hblk, ite_eq_left rfl, majority_not,
      parityOn_congr fun i hi => by rw [hblk, ite_eq_right (ne_of_mem_erase hi)]]
    exact Bool.not_xor _ _
  have hne (u v : Bool) : u ≠ v ↔ u = !v := by cases u <;> cases v <;> decide
  have hcard : #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x ≠ b} =
      #{x : BitString (k * (2 * m + 1)) | xorMajority k (2 * m + 1) x = b} :=
    card_nbij' (· + c) (· + c)
      (fun x hx => by simpa [hflip, hne] using hx) (fun x hx => by simpa [hflip, hne] using hx)
      (fun x _ => BitString.add_cancel_right x c) (fun x _ => BitString.add_cancel_right x c)
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString (k * (2 * m + 1)))))
    (fun x => xorMajority k (2 * m + 1) x = b)
  rw [hcard, card_univ, BitString.card] at hsum
  omega

end Cslib.BitString
