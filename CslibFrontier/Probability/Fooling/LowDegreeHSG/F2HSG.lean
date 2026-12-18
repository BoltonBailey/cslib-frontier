/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic `𝔽₂`-Polynomial Hitting Set Generator with Almost Optimal Density

This module extends `Cslib.BitString.lowDegree`
(`CslibFrontier/Foundations/BooleanAnalysis/LowDegree.lean`),
`Cslib.BitString.IsSmallBias` (`CslibFrontier/Probability/SmallBias.lean`), and
`Cslib.BitString.powering` (`CslibFrontier/Probability/SmallBias/Powering.lean`), improving
exponentially in `d` over the `2 ^ d`-seed PRG baseline of
`CslibFrontier/Probability/SmallBias/ViolaLowDegree.lean` for hitting-set density on `𝔽₂`.

This module gives a self-contained clean-room formalization inspired by [Yankovitz2026] of a
hitting set generator for `n`-variate degree-`≤ d` polynomials over `ZMod 2`
(`Cslib.BitString.lowDegree (ZMod 2) (Fin n) d`) achieving almost optimal density
`(1 - 2 ^ (-t)) * 2 ^ (-d)` with seed length `O((d + t) * log n)` (in particular `O(d * log n)`
even at `t = d`). Only the public ECCC TR26-267 abstract was consulted; no primary-source theorem
or section locators are claimed, and all definitions, proofs, and constants below are
self-contained constructions on `Cslib.BitString`.

## Source → Lean mapping and scope

Clean-room formalization inspired by [Yankovitz2026] (public abstract only; no primary-source
theorem or section locators are claimed):

* **Reed–Muller `2 ^ (-d)` distance and optimality barrier** →
  `Cslib.BitString.card_filter_lowDegree_ne_zero_ge` (every nonzero
  `P ∈ lowDegree (ZMod 2) (Fin n) d` is nonzero on at least `2 ^ (n - d)` points) and
  `Cslib.BitString.exists_lowDegree_density_le` (every `PMF (BitString n)` has density
  `≤ (1 / 2) ^ d` on some nonzero degree-`≤ d` polynomial when `d ≤ n`).
* **Reusable adaptive degree-reduction supermartingale** → `Cslib.BitString.iterState`,
  `Cslib.BitString.prob_pos_iterState_le`.
* **Linear-subspace `𝔽₂`-HSG from any small-bias generator** → `Cslib.BitString.linearCombGen`,
  `Cslib.BitString.linearCombGen_density_ge` (algebraic formula achieving density
  `(1 - (1 - ((1 - ε) / 2) * (1 - 1 / C)) ^ k * C ^ d) * (1 / 2) ^ d`).
* **Powering-instantiated `𝔽₂`-HSG with `O((d + t) * log n)` seed** →
  `Cslib.BitString.f2HSGNumDirs`, `Cslib.BitString.f2HSGSmallBiasExp`,
  `Cslib.BitString.f2HSGSeedLen`, `Cslib.BitString.f2LowDegreeHSG`,
  `Cslib.BitString.f2LowDegreeHSG_density_ge`,
  `Cslib.BitString.exists_f2_lowDegree_hitting_point`.
* **Modeling choices and scope limits:** `linearCombGen` and `f2LowDegreeHSG` are concrete
  computable maps: `f2LowDegreeHSG` unpacks `BitString (f2HSGSeedLen n d t)` directly into `k`
  seed blocks of length `2 * f2HSGSmallBiasExp n + 1` and evaluates each `(1 / 4)`-biased
  direction in the canonical binary field `Cslib.BinaryField (f2HSGSmallBiasExp n)` via
  `Cslib.BinaryField.fieldTable` and `Cslib.BinaryField.powerWordBinary` (computable definition,
  no noncomputable `Fintype.equivOfCardEq`). Uniform multi-tape Turing-machine polynomial-time
  evaluation of `f2LowDegreeHSG` on unary `(n, d, t)` and arbitrary seed words is certified in
  `CslibFrontier/Computability/PolyTime/BitString/LowDegreeHSG.lean`
  (`Cslib.BitString.f2LowDegreeHSGWord`, `Cslib.BitString.f2LowDegreeHSGWord_eq_ofFn`,
  `Cslib.BitString.f2LowDegreeHSGWord_polyTime`); polynomial-time evaluation of `LargeFieldHSG`
  remains separate.
  For `t = 0`, the bound `(1 - 1) * (1 / 2) ^ d = 0` is trivial; nontrivial strictly positive
  density holds for all `t ≥ 1` (`exists_f2_lowDegree_hitting_point`).

## Mathematical overview

1. **Möbius representation and Reed–Muller `2 ^ (-d)` distance** (reusing
   `Cslib.BitString.subsetMobius` from `Mobius.lean` and `Cslib.BitString.totalDegree` from
   `Degree.lean`, proving `card_filter_lowDegree_ne_zero_ge` and `exists_lowDegree_density_le`):
   every `P : BitString n → ZMod 2` expands uniquely in the squarefree monomial basis via
   `eq_sum_subsetMobius_smul_monomial`. Any nonzero `P ∈ lowDegree (ZMod 2) (Fin n) d` is nonzero
   on at least `2 ^ (n - d)` points (density `≥ 2 ^ (-d)`), and conversely no distribution on
   `BitString n` (`d ≤ n`) can achieve density strictly above `2 ^ (-d)` on all nonzero
   degree-`≤ d` polynomials.
2. **Directional-derivative degree drop under small-bias distributions**
   (`smallBias_prob_diffDir_deg_drop`): if `P` has exact degree `r ≥ 1`, picking a top-degree
   monomial `S₀` and deleting one coordinate `i₀ ∈ S₀` yields a degree-`(r - 1)` monomial `T₀`
   whose coefficient in `x ↦ P (x + a) - P x` is a nonempty parity of `a`. Hence an `ε`-biased
   shift `a ~ D` preserves degree `r - 1` (producing a nonzero degree-`(r - 1)` derivative) with
   probability at least `(1 - ε) / 2`.
3. **Adaptive supermartingale for iterative degree reduction** (`iterState`,
   `prob_pos_iterState_le`): a reusable abstract potential-function bound for iterative degree
   reduction. If each independent step drops a positive degree `r` with conditional
   probability at least `p`, then for any `C ≥ 1` and `β = 1 - p * (1 - 1 / C)`, the probability of
   failing to reach degree `0` in `k` steps is at most `β ^ k * C ^ d`.
4. **Linear-subspace `𝔽₂`-HSG** (`linearCombGen`, `f2HSGSeedLen`, `f2LowDegreeHSG`,
   `f2LowDegreeHSG_density_ge`, `exists_f2_lowDegree_hitting_point`): taking
   `k = 4 * d + 3 * t` independent `(1 / 4)`-biased vectors `a₁, …, aₖ` from the canonical binary
   field powering construction (`2 * max 1 (Nat.clog 2 (4 * n))` bits each) and outputting
   `∑ j : Fin k, if y j then a j else 0` for uniform `y : BitString k` uses
   `f2HSGSeedLen n d t = (4 * d + 3 * t) * (2 * max 1 (Nat.clog 2 (4 * n)) + 1)` seed bits and
   hits every nonzero `P ∈ lowDegree (ZMod 2) (Fin n) d` with density at least
   `(1 - 2 ^ (-t)) * 2 ^ (-d)`.

## Main definitions

* `Cslib.BitString.linearCombGen`: linear-combination generator
  `(a, y) ↦ ∑ j, if y j then a j else 0`.
* `Cslib.BitString.f2HSGNumDirs`, `Cslib.BitString.f2HSGSmallBiasExp`,
  `Cslib.BitString.f2HSGSeedLen`: direction count, powering exponent, and total seed length of
  `f2LowDegreeHSG`.
* `Cslib.BitString.f2LowDegreeHSG`: concrete computable powering-backed `𝔽₂`-polynomial hitting
  set generator.

## Main results

* `Cslib.BitString.card_filter_lowDegree_ne_zero_ge`: Reed–Muller minimum distance `2 ^ (-d)` over
  `ZMod 2`.
* `Cslib.BitString.exists_lowDegree_density_le`: optimality barrier showing every distribution on
  `BitString n` (`d ≤ n`) has some nonzero degree-`≤ d` polynomial with density at most `2 ^ (-d)`.
* `Cslib.BitString.prob_pos_iterState_le`: general adaptive supermartingale for iterative degree
  reduction.
* `Cslib.BitString.linearCombGen_density_ge`: density `(1 - β ^ k * C ^ d) * 2 ^ (-d)` for any
  `ε`-biased base generator.
* `Cslib.BitString.f2LowDegreeHSG_density_ge`: `Powering`-backed `𝔽₂`-polynomial HSG density bound
  `(1 - 2 ^ (-t)) * 2 ^ (-d)` for the concrete computable generator `f2LowDegreeHSG` with seed
  length `f2HSGSeedLen n d t = O((d + t) * log n)`.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [E. Viola, *The sum of `d` small-bias generators fools polynomials of degree `d`*][Viola2009]
* [T. Yankovitz, *Hitting Set Generators for low-degree `𝔽₂`-polynomials with almost optimal
  density*, ECCC TR26-267 (2026)][Yankovitz2026]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

/-! ### Section 1: Reed–Muller Minimum Distance and Optimality Barrier over `ZMod 2` -/

/-- On any coordinate slice fixing the variables outside a maximum-degree monomial `S₀`, the
alternating subcube sum of `P` over `S₀.powerset` recovers the Möbius coefficient of `S₀`. -/
private theorem sum_powerset_subcube_eq_subsetMobius {n : ℕ} (P : BitString n → ZMod 2)
    {S₀ : Finset (Fin n)}
    (hmax : ∀ S : Finset (Fin n),
      subsetMobius (fun T => P fun i => decide (i ∈ T)) S ≠ 0 → #S ≤ #S₀)
    (z : BitString n) :
    (∑ T ∈ S₀.powerset, (-1 : ℤ) ^ (#S₀ - #T) •
      P (fun i => if i ∈ S₀ then decide (i ∈ T) else z i)) =
      subsetMobius (fun T => P fun i => decide (i ∈ T)) S₀ := by
  classical
  let μ : Finset (Fin n) → ZMod 2 := subsetMobius fun T => P fun i => decide (i ∈ T)
  conv_lhs => rw [eq_sum_subsetMobius_smul_monomial P]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sum]
  rw [sum_comm]
  have hterm : ∀ S : Finset (Fin n),
      (∑ T ∈ S₀.powerset, (-1 : ℤ) ^ (#S₀ - #T) • (μ S *
        monomial (ZMod 2) S (fun i => if i ∈ S₀ then decide (i ∈ T) else z i))) =
      if S = S₀ then μ S₀ else 0 := by
    intro S
    simp_rw [← mul_smul_comm, ← mul_sum]
    by_cases hcoeff0 : μ S = 0
    · by_cases hSS₀ : S = S₀
      · subst hSS₀
        simp only [hcoeff0, zero_mul, ↓reduceIte]
      · simp only [hcoeff0, zero_mul, hSS₀, ↓reduceIte]
    · have hS_le : #S ≤ #S₀ := hmax S hcoeff0
      by_cases hSS₀ : S = S₀
      · rw [hSS₀]
        simp only [↓reduceIte]
        have hmon : ∀ T ∈ S₀.powerset,
            (-1 : ℤ) ^ (#S₀ - #T) •
              monomial (ZMod 2) S₀ (fun i => if i ∈ S₀ then decide (i ∈ T) else z i) =
              if T = S₀ then 1 else 0 := by
          intro T hT
          rw [monomial_apply]
          have hiff : (∀ i ∈ S₀, (if i ∈ S₀ then decide (i ∈ T) else z i) = true) ↔ T = S₀ :=
            ⟨fun hall => Subset.antisymm (mem_powerset.1 hT) fun i hi => by
                simpa only [hi, ↓reduceIte, decide_eq_true_eq] using hall i hi,
              fun hEq i hi => by subst hEq; simp only [hi, ↓reduceIte, decide_true]⟩
          by_cases hTS : T = S₀
          · subst hTS
            rw [ite_eq_left (hiff.2 rfl), ite_eq_left rfl, Nat.sub_self, pow_zero, one_zsmul]
          · have hnot : ¬ ∀ i ∈ S₀, (if i ∈ S₀ then decide (i ∈ T) else z i) = true :=
              fun h => hTS (hiff.1 h)
            simp only [hTS, hnot, ↓reduceIte, smul_zero]
        rw [sum_congr rfl hmon, sum_ite_eq']
        simp only [mem_powerset.2 Subset.rfl, ↓reduceIte, mul_one]
      · simp only [hSS₀, ↓reduceIte]
        have hnot_sub : ¬ S₀ ⊆ S := fun hsub => hSS₀ (eq_of_subset_of_card_le hsub hS_le).symm
        have hsum0 : (∑ T ∈ S₀.powerset, (-1 : ℤ) ^ (#S₀ - #T) •
            monomial (ZMod 2) S (fun i => if i ∈ S₀ then decide (i ∈ T) else z i)) = 0 := by
          by_cases hz_ok : ∀ i ∈ S \ S₀, z i = true
          · have hmon : ∀ T ∈ S₀.powerset,
                (-1 : ℤ) ^ (#S₀ - #T) •
                  monomial (ZMod 2) S (fun i => if i ∈ S₀ then decide (i ∈ T) else z i) =
                (-1 : ℤ) ^ (#S₀ - #T) •
                  monomial (ZMod 2) (S ∩ S₀) (fun i => decide (i ∈ T)) := by
              intro T _
              congr 1
              simp only [monomial_apply, mem_inter]
              congr 1
              refine propext ⟨fun h i hi => by simpa only [hi.2, ↓reduceIte] using h i hi.1,
                fun h i hi => ?_⟩
              by_cases hiS₀ : i ∈ S₀
              · simp only [hiS₀, ↓reduceIte]
                exact h i ⟨hi, hiS₀⟩
              · simp only [hiS₀, ↓reduceIte]
                exact hz_ok i (mem_sdiff.2 ⟨hi, hiS₀⟩)
            rw [sum_congr rfl hmon]
            change subsetMobius (fun T => monomial (ZMod 2) (S ∩ S₀) fun i => decide (i ∈ T)) S₀ = 0
            rw [subsetMobius_monomial]
            have hne_inter : S ∩ S₀ ≠ S₀ := fun h => hnot_sub (h ▸ inter_subset_left)
            simp only [hne_inter, ↓reduceIte]
          · refine sum_eq_zero fun T _ => ?_
            rw [monomial_apply]
            have hnot : ¬ ∀ i ∈ S, (if i ∈ S₀ then decide (i ∈ T) else z i) = true := fun h =>
              hz_ok fun i hi => by
                have hiS : i ∈ S := (mem_sdiff.1 hi).1
                have hiNS₀ : i ∉ S₀ := (mem_sdiff.1 hi).2
                simpa only [hiNS₀, ↓reduceIte] using h i hiS
            simp only [hnot, ↓reduceIte, smul_zero]
        rw [hsum0, mul_zero]
  rw [sum_congr rfl fun S _ => hterm S, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  rfl

/-- **Reed–Muller minimum distance over `ZMod 2`**: every nonzero polynomial
`P ∈ lowDegree (ZMod 2) (Fin n) d` evaluates to `1` on at least `2 ^ (n - d)` points of
`BitString n`, stated division-free as `2 ^ n ≤ 2 ^ d * #{x | P x ≠ 0}`. -/
theorem card_filter_lowDegree_ne_zero_ge {n d : ℕ} {P : BitString n → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) (Fin n) d) (hP0 : P ≠ 0) :
    2 ^ n ≤ 2 ^ d * #{x : BitString n | P x ≠ 0} := by
  classical
  let μ : Finset (Fin n) → ZMod 2 := subsetMobius fun T => P fun i => decide (i ∈ T)
  set supp : Finset (Finset (Fin n)) := univ.filter fun S => μ S ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hP0 (eq_zero_of_subsetMobius_eq_zero fun S => ?_)
    by_contra hne
    have hmem : S ∈ supp := mem_filter.2 ⟨mem_univ S, hne⟩
    rw [hemp] at hmem
    exact notMem_empty S hmem
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image supp Finset.card hsupp_ne
  have hS₀_ne : μ S₀ ≠ 0 := (mem_filter.1 hS₀_mem).2
  have hS₀_le : #S₀ ≤ d := by
    by_contra hgt
    exact hS₀_ne (subsetMobius_eq_zero_of_mem_lowDegree hP (by omega))
  let baseCube : Finset (BitString n) := univ.filter fun z => ∀ i ∈ S₀, z i = false
  have hfiber_hit : ∀ z ∈ baseCube, ∃ T ∈ S₀.powerset,
      P (fun i => if i ∈ S₀ then decide (i ∈ T) else z i) ≠ 0 := fun z _ => by
    have hsum_eq := sum_powerset_subcube_eq_subsetMobius P
      (fun S hS => hS₀_max S (mem_filter.2 ⟨mem_univ S, hS⟩)) z
    by_contra hall
    push Not at hall
    have h0 : (∑ T ∈ S₀.powerset, (-1 : ℤ) ^ (#S₀ - #T) •
        P (fun i => if i ∈ S₀ then decide (i ∈ T) else z i)) = 0 :=
      sum_eq_zero fun T hT => by rw [hall T hT, smul_zero]
    exact hS₀_ne (hsum_eq.symm.trans h0)
  choose witness hw_mem hw_ne using hfiber_hit
  have hinj : baseCube.card ≤ #{x : BitString n | P x ≠ 0} := by
    refine Finset.card_le_card_of_injOn
      (fun z => if hz : z ∈ baseCube then
        (fun i => if i ∈ S₀ then decide (i ∈ witness z hz) else z i) else z) ?_ ?_
    · intro z hz
      have hz' : z ∈ baseCube := hz
      simp only [mem_coe, mem_filter, mem_univ, true_and, hz', ↓reduceDIte]
      exact hw_ne z hz'
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' : z₁ ∈ baseCube := hz₁
      have hz₂' : z₂ ∈ baseCube := hz₂
      simp only [hz₁', hz₂', ↓reduceDIte] at heq
      funext i
      by_cases hi : i ∈ S₀
      · rw [(mem_filter.1 hz₁').2 i hi, (mem_filter.1 hz₂').2 i hi]
      · simpa only [hi, ↓reduceIte] using congrFun heq i
  have hbase_card : baseCube.card * 2 ^ #S₀ = 2 ^ n := by
    have hbij : Fintype.card {z : BitString n // z ∈ baseCube} = Fintype.card (↥S₀ᶜ → Bool) := by
      refine Fintype.card_congr
        { toFun := fun z i => z.val i.val
          invFun := fun f => ⟨fun i => if hi : i ∈ S₀ then false else f ⟨i, mem_compl.2 hi⟩,
            mem_filter.2 ⟨mem_univ _, fun i hi => by simp only [hi, ↓reduceDIte]⟩⟩
          left_inv := fun z => by
            ext i
            by_cases hi : i ∈ S₀
            · simp only [hi, ↓reduceDIte, (mem_filter.1 z.property).2 i hi]
            · simp only [hi, ↓reduceDIte]
          right_inv := fun f => by
            ext ⟨i, hi⟩
            have hni : i ∉ S₀ := mem_compl.1 hi
            simp only [hni, ↓reduceDIte] }
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hbij
    rw [hbij, ← pow_add, card_compl_add_card, Fintype.card_fin]
  calc 2 ^ n = 2 ^ #S₀ * baseCube.card := by rw [mul_comm, hbase_card]
    _ ≤ 2 ^ d * #{x : BitString n | P x ≠ 0} :=
        Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hS₀_le) hinj

/-- **Reed–Muller density optimality barrier**: for every `d ≤ n` and every probability
distribution `D : PMF (BitString n)`, there exists a nonzero `P ∈ lowDegree (ZMod 2) (Fin n) d`
whose acceptance probability under `D` is at most `2 ^ (-d)`. Thus `(1 - 2 ^ (-t)) * 2 ^ (-d)` is
asymptotically optimal as `t → ∞`. -/
theorem exists_lowDegree_density_le {n d : ℕ} (hd : d ≤ n) (D : PMF (BitString n)) :
    ∃ P : BitString n → ZMod 2, P ∈ lowDegree (ZMod 2) (Fin n) d ∧ P ≠ 0 ∧
      ∑ x : BitString n, (D x).toReal * (if P x = 1 then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ d := by
  classical
  -- Consider the `2 ^ d` indicator cubes `I_a(x) = ∏_{j : Fin d} (x j + 1 + a j)`.
  let cube (a : BitString d) (x : BitString n) : ZMod 2 :=
    ∏ j : Fin d, if a j then bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
      else 1 - bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
  have hcube_deg : ∀ a : BitString d, cube a ∈ lowDegree (ZMod 2) (Fin n) d := by
    intro a
    have hprod := prod_mem_lowDegree (R := ZMod 2) (ι := Fin n) (univ : Finset (Fin d)) (a := 1)
      (f := fun j x => if a j then bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
        else 1 - bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩))
      fun j _ => by
        cases a j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact one_sub_mem_lowDegree (bitVal_mem_lowDegree _)
        · simp only [↓reduceIte]
          exact bitVal_mem_lowDegree _
    simp only [card_univ, Fintype.card_fin, mul_one] at hprod
    have hcube_eq : cube a = ∏ j : Fin d, fun x : BitString n =>
        if a j then bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
        else 1 - bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) := by
      funext x; simp only [cube, Finset.prod_apply]
    rwa [hcube_eq]
  have hcube_apply : ∀ (a : BitString d) (x : BitString n),
      cube a x = if ∀ j : Fin d, x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ = a j then 1 else 0 := by
    intro a x
    simp only [cube]
    have hfac : ∀ j : Fin d,
        (if a j then bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
          else 1 - bitVal (ZMod 2) (x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)) =
        if x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ = a j then (1 : ZMod 2) else 0 := by
      intro j
      cases h1 : a j <;> cases h2 : x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ <;> decide
    simp_rw [hfac, prod_boole]
    simp only [mem_univ, forall_const]
  have hcube_ne : ∀ a : BitString d, cube a ≠ 0 := by
    intro a h0
    let x₀ : BitString n := fun i => if h : i.val < d then a ⟨i.val, h⟩ else false
    have h1 := congrFun h0 x₀
    rw [hcube_apply, Pi.zero_apply] at h1
    have hall : ∀ j : Fin d, x₀ ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ = a j := by
      intro j; simp only [x₀, j.isLt, ↓reduceDIte]
    rw [ite_eq_left hall] at h1
    exact one_ne_zero h1
  have hsum_ind : ∀ x : BitString n,
      (∑ a : BitString d, if cube a x = 1 then (1 : ℝ) else 0) = 1 := by
    intro x
    let a₀ : BitString d := fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩
    have hterm : ∀ a : BitString d,
        (if cube a x = 1 then (1 : ℝ) else 0) = if a = a₀ then (1 : ℝ) else 0 := by
      intro a
      rw [hcube_apply]
      by_cases ha : a = a₀
      · subst ha
        rw [ite_eq_left (fun _ => rfl), ite_eq_left rfl, ite_eq_left rfl]
      · have hnot : ¬ ∀ j : Fin d, x ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ = a j :=
          fun hall => ha (funext fun j => (hall j).symm)
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        simp only [ha, hnot, h01, ↓reduceIte]
    simp_rw [hterm]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  have htotal : (∑ a : BitString d,
      ∑ x : BitString n, (D x).toReal * (if cube a x = 1 then (1 : ℝ) else 0)) = 1 := by
    rw [sum_comm]
    calc ∑ x : BitString n, ∑ a : BitString d,
            (D x).toReal * (if cube a x = 1 then (1 : ℝ) else 0)
        = ∑ x : BitString n, (D x).toReal * 1 :=
          sum_congr rfl fun x _ => by rw [← mul_sum, hsum_ind x]
      _ = 1 := by simp only [mul_one, Probability.PMF.sum_toReal]
  -- By averaging over all `2 ^ d` cubes, some `a` has probability `≤ 1 / 2 ^ d`.
  by_contra hall
  push Not at hall
  have hgt : (∑ a : BitString d,
      ∑ x : BitString n, (D x).toReal * (if cube a x = 1 then (1 : ℝ) else 0)) >
      ∑ _a : BitString d, (1 / 2 : ℝ) ^ d := by
    refine sum_lt_sum_of_nonempty (univ_nonempty (α := BitString d)) fun a _ => ?_
    exact hall (cube a) (hcube_deg a) (hcube_ne a)
  rw [htotal, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, one_div, inv_pow] at hgt
  have h1 : ((2 ^ d : ℕ) : ℝ) * ((2 : ℝ) ^ d)⁻¹ = 1 := by
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  linarith

/-! ### Section 2: Directional Derivative Degree Drop under Small-Bias Distributions -/

private theorem subsetMobius_diffDir_top {n r : ℕ} (hr : 1 ≤ r) {P : BitString n → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) (Fin n) r) (a : BitString n) {T : Finset (Fin n)}
    (hT : #T = r - 1) :
    subsetMobius (fun W => P ((fun i => decide (i ∈ W)) + a) - P fun i => decide (i ∈ W)) T =
      ∑ i ∈ Tᶜ, subsetMobius (fun W => P fun j => decide (j ∈ W)) (insert i T) *
        bitVal (ZMod 2) (a i) := by
  classical
  -- Expand `P` in the monomial basis and compute the `T`-th Möbius coefficient of each term.
  have hmon : ∀ S : Finset (Fin n), #S ≤ r →
      subsetMobius
        (fun W => monomial (ZMod 2) S ((fun i => decide (i ∈ W)) + a) -
          monomial (ZMod 2) S fun i => decide (i ∈ W)) T =
        ∑ i ∈ Tᶜ, (if S = insert i T then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (a i) := by
    intro S hS
    have hexp : ∀ x : BitString n,
        monomial (ZMod 2) S (x + a) - monomial (ZMod 2) S x =
          ∑ U ∈ S.powerset.erase S,
            monomial (ZMod 2) (S \ U) a * monomial (ZMod 2) U x := by
      intro x
      rw [monomial_add]
      have hsplit := Finset.add_sum_erase S.powerset
        (fun U => monomial (ZMod 2) U x * monomial (ZMod 2) (S \ U) a)
        (mem_powerset.2 Subset.rfl)
      rw [sdiff_self, bot_eq_empty, monomial_empty, Pi.one_apply, mul_one] at hsplit
      rw [← hsplit, add_sub_cancel_left]
      exact sum_congr rfl fun U _ => mul_comm _ _
    simp_rw [hexp]
    rw [subsetMobius_sum]
    simp_rw [subsetMobius_const_mul, subsetMobius_monomial]
    by_cases hTS : T ∈ S.powerset.erase S
    · rw [sum_eq_single T _ (fun h => absurd hTS h)]
      · simp only [↓reduceIte, mul_one]
        have hsub : T ⊆ S := mem_powerset.1 (mem_erase.1 hTS).2
        have hne : T ≠ S := (mem_erase.1 hTS).1
        have hcard_lt : #T < #S := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        have hcard_S : #S = r := by omega
        have hcard_sdiff : #(S \ T) = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, hcard_S, hT]; omega
        obtain ⟨i₀, hi₀⟩ := card_eq_one.1 hcard_sdiff
        have hi₀_mem : i₀ ∈ S \ T := hi₀ ▸ mem_singleton_self i₀
        have hi₀_compl : i₀ ∈ Tᶜ := mem_compl.2 (mem_sdiff.1 hi₀_mem).2
        have hS_eq : S = insert i₀ T := by
          rw [← sdiff_union_of_subset hsub, hi₀, singleton_union]
        rw [hi₀, monomial_singleton]
        rw [sum_eq_single i₀ _ (fun h => absurd hi₀_compl h)]
        · simp only [hS_eq, ↓reduceIte, one_mul]
        · intro i hi hne'
          have hS_ne : S ≠ insert i T := by
            intro h
            have hiS : i ∈ S \ T := mem_sdiff.2 ⟨h ▸ mem_insert_self i T, mem_compl.1 hi⟩
            rw [hi₀, mem_singleton] at hiS
            exact hne' hiS
          simp only [hS_ne, ↓reduceIte, zero_mul]
      · intro U _ hUT
        simp only [hUT, ↓reduceIte, mul_zero]
    · have hlhs : (∑ U ∈ S.powerset.erase S,
          monomial (ZMod 2) (S \ U) a * if U = T then (1 : ZMod 2) else 0) = 0 :=
        sum_eq_zero fun U hU => by
          have hne : U ≠ T := fun h => hTS (h ▸ hU)
          simp only [hne, ↓reduceIte, mul_zero]
      rw [hlhs]
      symm
      refine sum_eq_zero fun i hi => ?_
      have hne : S ≠ insert i T := by
        intro h
        apply hTS
        rw [mem_erase, mem_powerset]
        refine ⟨fun hEq => ?_, h ▸ subset_insert i T⟩
        have : i ∈ T := hEq ▸ (h ▸ mem_insert_self i T)
        exact mem_compl.1 hi this
      simp only [hne, ↓reduceIte, zero_mul]
  -- Apply linearity over `P = ∑ S, subsetMobius ... S • monomial S`.
  let μ : Finset (Fin n) → ZMod 2 := subsetMobius fun W => P fun j => decide (j ∈ W)
  have hdiff_exp : ∀ x : BitString n, P (x + a) - P x =
      ∑ S : Finset (Fin n), μ S * (monomial (ZMod 2) S (x + a) - monomial (ZMod 2) S x) := by
    intro x
    conv_lhs => rw [eq_sum_subsetMobius_smul_monomial P]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, ← mul_sub, μ]
  simp_rw [hdiff_exp]
  rw [subsetMobius_sum]
  simp_rw [subsetMobius_const_mul]
  have hterm : ∀ S : Finset (Fin n),
      μ S * subsetMobius
          (fun W => monomial (ZMod 2) S ((fun i => decide (i ∈ W)) + a) -
            monomial (ZMod 2) S fun i => decide (i ∈ W)) T =
        ∑ i ∈ Tᶜ, μ S *
          ((if S = insert i T then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (a i)) := by
    intro S
    by_cases hS : #S ≤ r
    · rw [hmon S hS, mul_sum]
    · have h0 : μ S = 0 := subsetMobius_eq_zero_of_mem_lowDegree hP (by omega)
      simp only [h0, zero_mul, sum_const_zero]
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (insert i T) _ (fun h => absurd (mem_univ _) h)]
  · simp only [↓reduceIte, one_mul, μ]
  · intro S _ hne
    simp only [hne, ↓reduceIte, zero_mul, mul_zero]

private theorem exists_top_monomial_of_totalDegree_pos {n : ℕ} {P : BitString n → ZMod 2}
    (hpos : 0 < totalDegree P) :
    ∃ S : Finset (Fin n), #S = totalDegree P ∧
      subsetMobius (fun W => P fun i => decide (i ∈ W)) S ≠ 0 := by
  have hnot : P ∉ lowDegree (ZMod 2) (Fin n) (totalDegree P - 1) := by
    intro hmem
    have hle := totalDegree_le_of_mem_lowDegree hmem
    omega
  rw [mem_lowDegree_iff_subsetMobius_eq_zero] at hnot
  push Not at hnot
  obtain ⟨S, hS_gt, hS_ne⟩ := hnot
  have hS_le : #S ≤ totalDegree P := by
    by_contra hgt
    exact hS_ne (subsetMobius_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree P) (by omega))
  exact ⟨S, by omega, hS_ne⟩

/-- **Small-bias derivative degree drop**: for any `P : BitString n → ZMod 2` with
`totalDegree P ≥ 1` and any `ε`-biased distribution `D : PMF (BitString n)`, a shift `a ~ D`
yields a nonzero derivative `x ↦ P (x + a) - P x` of exact degree `totalDegree P - 1` with
probability at least `(1 - ε) / 2`. -/
private theorem smallBias_prob_diffDir_deg_drop {n : ℕ} {ε : ℝ} {D : PMF (BitString n)}
    (hD : IsSmallBias ε D) {P : BitString n → ZMod 2} (hpos : 0 < totalDegree P) :
    (1 - ε) / 2 ≤
      ∑ a : BitString n, (D a).toReal *
        if (fun x => P (x + a) - P x) ≠ 0 ∧
            totalDegree (fun x => P (x + a) - P x) = totalDegree P - 1
          then (1 : ℝ) else 0 := by
  classical
  set r := totalDegree P
  let μ : Finset (Fin n) → ZMod 2 := subsetMobius fun W => P fun i => decide (i ∈ W)
  obtain ⟨S₀, hS₀_card, hS₀_ne⟩ := exists_top_monomial_of_totalDegree_pos hpos
  have hS₀_nonempty : S₀.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i₀, hi₀⟩ := hS₀_nonempty
  set T₀ : Finset (Fin n) := S₀.erase i₀
  have hT₀_card : #T₀ = r - 1 := by rw [card_erase_of_mem hi₀, hS₀_card]
  let U : Finset (Fin n) := T₀ᶜ.filter fun i => μ (insert i T₀) = 1
  have hi₀_U : i₀ ∈ U := by
    refine mem_filter.2 ⟨mem_compl.2 (notMem_erase i₀ S₀), ?_⟩
    rw [insert_erase hi₀]
    have hlt := ZMod.val_lt (μ S₀)
    have hne0 : (μ S₀).val ≠ 0 := fun hv => hS₀_ne ((ZMod.val_eq_zero _).1 hv)
    have hv1 : (μ S₀).val = 1 := by omega
    rw [← ZMod.natCast_zmod_val (μ S₀), hv1]; rfl
  have hU_nonempty : U.Nonempty := ⟨i₀, hi₀_U⟩
  -- For any `a` with `parityOn U a = true`, `subsetMobius (diffDir P a) T₀ = 1` forces `r - 1`.
  have hgood : ∀ a : BitString n, parityOn U a = true →
      (fun x => P (x + a) - P x) ≠ 0 ∧ totalDegree (fun x => P (x + a) - P x) = r - 1 := by
    intro a ha
    have hcoeff :
        subsetMobius (fun W => P ((fun i => decide (i ∈ W)) + a) - P fun i => decide (i ∈ W)) T₀ =
          1 := by
      rw [subsetMobius_diffDir_top hpos (mem_lowDegree_totalDegree P) a hT₀_card]
      have hsplit : (∑ i ∈ T₀ᶜ, μ (insert i T₀) * bitVal (ZMod 2) (a i)) =
          ∑ i ∈ U, bitVal (ZMod 2) (a i) := by
        simp only [U, ← smul_eq_mul, ForMathlib.sum_zmodTwo_smul_eq_sum_filter,
          ForMathlib.ZMod.ne_zero_iff_eq_one]
      rw [hsplit]
      simp only [← bitEquiv_symm_apply, ← map_sum, ← parityOn_eq_sum, ha, bitEquiv_symm_true]
    have hne0 : (fun x => P (x + a) - P x) ≠ 0 := by
      intro h0
      have hsub0 : ∀ W : Finset (Fin n),
          P ((fun i => decide (i ∈ W)) + a) - P (fun i => decide (i ∈ W)) = 0 :=
        fun W => congrFun h0 (fun i => decide (i ∈ W))
      simp only [hsub0, subsetMobius, smul_zero, sum_const_zero] at hcoeff
      exact zero_ne_one hcoeff
    have hdiff_eq : (fun x => P (x + a) - P x) = fun x => P x + P (x + a) :=
      funext fun x => by rw [CharTwo.sub_eq_add, add_comm]
    have hdeg_le : totalDegree (fun x => P (x + a) - P x) ≤ r - 1 :=
      totalDegree_le_of_mem_lowDegree
        (hdiff_eq ▸ add_comp_add_mem_lowDegree a (mem_lowDegree_totalDegree P))
    have hdeg_ge : r - 1 ≤ totalDegree (fun x => P (x + a) - P x) := by
      by_contra hlt
      have h0 := subsetMobius_eq_zero_of_mem_lowDegree
        (mem_lowDegree_totalDegree (fun x => P (x + a) - P x)) (S := T₀) (by omega)
      exact one_ne_zero (hcoeff.symm.trans h0)
    exact ⟨hne0, le_antisymm hdeg_le hdeg_ge⟩
  -- Bound the probability of `parityOn U a = true` from `IsSmallBias ε D`.
  have hbias := hD U hU_nonempty
  have hprob_par : (1 - ε) / 2 ≤
      ∑ a : BitString n, (D a).toReal * if parityOn U a = true then (1 : ℝ) else 0 := by
    have hrel : bias D U =
        1 - 2 * ∑ a : BitString n, (D a).toReal * if parityOn U a = true then (1 : ℝ) else 0 := by
      rw [bias]
      have hchi : ∀ a : BitString n,
          chi ℝ U a = 1 - 2 * if parityOn U a = true then (1 : ℝ) else 0 := by
        intro a
        rw [chi_eq_signVal_parityOn]
        cases parityOn U a <;> norm_num [signVal]
      simp_rw [hchi, mul_sub, sum_sub_distrib, mul_one, Probability.PMF.sum_toReal]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have hle := (abs_le.1 hbias).2
    rw [hrel] at hle
    linarith
  refine hprob_par.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hgood a h1) h2
  · exact zero_le_one
  · exact le_rfl

/-! ### Section 3: Reusable Adaptive Supermartingale for Degree Reduction -/

/-- Iterative state evolution along a sequence of `k` independent steps `ω : Fin k → Ω`. -/
@[expose] def iterState {S Ω : Type*} (step : S → Ω → S) : ∀ {k : ℕ}, S → (Fin k → Ω) → S
  | 0, s, _ => s
  | _ + 1, s, ω => iterState step (step s (ω 0)) (Fin.tail ω)

/-- One-step supermartingale decay for the potential `Φ(s) = if 0 < deg s then C ^ deg s else 0`:
under a monotone transition that strictly drops positive `deg` with probability at least `p`, the
average next potential is at most `(1 - p * (1 - 1 / C)) * Φ(s₀)`. -/
private theorem one_step_potential_le {S Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (deg : S → ℕ) (step : S → Ω → S) {p C : ℝ} (hC : 1 ≤ C)
    (hmono : ∀ s ω, deg (step s ω) ≤ deg s)
    (hdrop : ∀ s, 0 < deg s →
      p ≤ (#{ω : Ω | deg (step s ω) < deg s} : ℝ) / Fintype.card Ω)
    (s₀ : S) :
    (∑ a : Ω, if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0) / (Fintype.card Ω : ℝ) ≤
      (1 - p * (1 - 1 / C)) * (if 0 < deg s₀ then C ^ deg s₀ else 0) := by
  classical
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have h1C0 : 0 ≤ 1 - 1 / C := sub_nonneg.2 ((div_le_one hC_pos).2 hC)
  by_cases hpos : 0 < deg s₀
  · rw [ite_eq_left hpos]
    have hpt : ∀ a : Ω, (if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0) ≤
        if deg (step s₀ a) < deg s₀ then C ^ (deg s₀ - 1) else C ^ deg s₀ := fun a => by
      split_ifs
      · exact pow_le_pow_right₀ hC (by omega)
      · exact pow_le_pow_right₀ hC (hmono s₀ a)
      · positivity
      · positivity
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset Ω))
      (p := fun a => deg (step s₀ a) < deg s₀)
    rw [card_univ] at hadd
    have hsub_card : (#{a : Ω | ¬ deg (step s₀ a) < deg s₀} : ℝ) =
        (Fintype.card Ω : ℝ) - (#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ) := by
      cast_linarith [hadd]
    have hsum_le : (∑ a : Ω, if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0) ≤
        (#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ) * ((1 / C) * C ^ deg s₀) +
          ((Fintype.card Ω : ℝ) - (#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ)) * C ^ deg s₀ := by
      have hC_rel : C ^ (deg s₀ - 1) = (1 / C) * C ^ deg s₀ := by
        have hpow : C ^ deg s₀ = C * C ^ (deg s₀ - 1) := by
          conv_lhs => rw [show deg s₀ = (deg s₀ - 1) + 1 by omega, pow_succ']
        rw [hpow]
        field_simp [hC_pos.ne']
      calc (∑ a : Ω, if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0)
          ≤ ∑ a : Ω, if deg (step s₀ a) < deg s₀ then C ^ (deg s₀ - 1) else C ^ deg s₀ :=
            sum_le_sum fun a _ => hpt a
        _ = (#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ) * C ^ (deg s₀ - 1) +
              (#{a : Ω | ¬ deg (step s₀ a) < deg s₀} : ℝ) * C ^ deg s₀ := by
            rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ = _ := by rw [hsub_card, hC_rel]
    set q : ℝ := (#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ) / (Fintype.card Ω : ℝ)
    have hq_ge : p ≤ q := hdrop s₀ hpos
    have hrewrite : ((#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ) * ((1 / C) * C ^ deg s₀) +
        ((Fintype.card Ω : ℝ) - (#{a : Ω | deg (step s₀ a) < deg s₀} : ℝ)) * C ^ deg s₀) /
          (Fintype.card Ω : ℝ) = (1 - q * (1 - 1 / C)) * C ^ deg s₀ := by
      simp only [q]
      field_simp [hΩ_pos.ne']
      ring
    calc (∑ a : Ω, if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0) / (Fintype.card Ω : ℝ)
        ≤ (1 - q * (1 - 1 / C)) * C ^ deg s₀ := by
          rw [← hrewrite]
          exact div_le_div_of_nonneg_right hsum_le hΩ_pos.le
      _ ≤ (1 - p * (1 - 1 / C)) * C ^ deg s₀ :=
          mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hC_pos.le _)
  · have hs0 : deg s₀ = 0 := Nat.eq_zero_of_not_pos hpos
    simp only [hpos, ↓reduceIte, mul_zero]
    have hsum0 : (∑ a : Ω, if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0) = 0 :=
      sum_eq_zero fun a _ => by
        have ha0 : deg (step s₀ a) = 0 := Nat.le_zero.1 ((hmono s₀ a).trans hs0.le)
        simp only [ha0, lt_irrefl, ↓reduceIte]
    rw [hsum0, zero_div]

/-- **Abstract adaptive supermartingale for degree reduction**.
Given a state space `S` with rank/degree function `deg : S → ℕ`, a finite sample space `Ω`, and a
transition `step : S → Ω → S` that never increases `deg`, fixes `deg = 0`, and strictly decreases
positive `deg` with probability at least `p` over `ω ~ Unif(Ω)`: for any `C ≥ 1`, letting
`β = 1 - p * (1 - 1 / C)`, the expected potential `1[deg > 0] * C ^ deg` decays by at least a
factor `β` at each step, yielding
`Pr_{ω : Fin k → Ω}[0 < deg (iterState step s₀ ω)] ≤ β ^ k * C ^ (deg s₀)`. -/
theorem prob_pos_iterState_le {S Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (deg : S → ℕ) (step : S → Ω → S) {p C : ℝ} (hp1 : p ≤ 1) (hC : 1 ≤ C)
    (hmono : ∀ s ω, deg (step s ω) ≤ deg s)
    (hdrop : ∀ s, 0 < deg s →
      p ≤ (#{ω : Ω | deg (step s ω) < deg s} : ℝ) / Fintype.card Ω) :
    ∀ (k : ℕ) (s₀ : S),
      (#{ω : Fin k → Ω | 0 < deg (iterState step s₀ ω)} : ℝ) / (Fintype.card Ω : ℝ) ^ k ≤
        (1 - p * (1 - 1 / C)) ^ k * C ^ (deg s₀) := by
  classical
  have hC_pos : 0 < C := by linarith
  have h1C0 : 0 ≤ 1 - 1 / C := sub_nonneg.2 ((div_le_one hC_pos).2 hC)
  have h1C1 : 1 - 1 / C ≤ 1 := by linarith [div_nonneg zero_le_one hC_pos.le]
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  set β : ℝ := 1 - p * (1 - 1 / C)
  have hβ0 : 0 ≤ β := by simp only [β]; nlinarith
  have hpot_le : ∀ (k : ℕ) (s₀ : S),
      (∑ ω : Fin k → Ω,
          if 0 < deg (iterState step s₀ ω) then C ^ deg (iterState step s₀ ω) else 0) /
          (Fintype.card Ω : ℝ) ^ k ≤
        β ^ k * (if 0 < deg s₀ then C ^ deg s₀ else 0) := by
    intro k
    induction k with
    | zero =>
      intro s₀
      simp only [pow_zero, div_one, one_mul, iterState]
      rw [Fintype.sum_unique]
      exact le_rfl
    | succ k ih =>
      intro s₀
      let e : (Ω × (Fin k → Ω)) ≃ (Fin (k + 1) → Ω) := Fin.consEquiv (fun _ : Fin (k + 1) => Ω)
      have hreidx : (∑ ω : Fin (k + 1) → Ω,
          if 0 < deg (iterState step s₀ ω) then C ^ deg (iterState step s₀ ω) else 0) =
          ∑ a : Ω, ∑ τ : Fin k → Ω,
            if 0 < deg (iterState step (step s₀ a) τ)
              then C ^ deg (iterState step (step s₀ a) τ) else 0 := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => sum_congr rfl fun τ _ => ?_
        simp only [e, Fin.consEquiv_apply, iterState, Fin.cons_zero, Fin.tail_cons]
      rw [hreidx, pow_succ, ← div_div, sum_div]
      calc (∑ a : Ω,
            (∑ τ : Fin k → Ω,
              if 0 < deg (iterState step (step s₀ a) τ)
                then C ^ deg (iterState step (step s₀ a) τ) else 0) / (Fintype.card Ω : ℝ) ^ k) /
              (Fintype.card Ω : ℝ)
          ≤ β ^ k * ((∑ a : Ω, if 0 < deg (step s₀ a) then C ^ deg (step s₀ a) else 0) /
              (Fintype.card Ω : ℝ)) := by
            rw [← mul_div_assoc, mul_sum]
            exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => ih (step s₀ a)) hΩ_pos.le
        _ ≤ β ^ k * (β * (if 0 < deg s₀ then C ^ deg s₀ else 0)) :=
            mul_le_mul_of_nonneg_left
              (one_step_potential_le deg step hC hmono hdrop s₀) (pow_nonneg hβ0 k)
        _ = β ^ (k + 1) * (if 0 < deg s₀ then C ^ deg s₀ else 0) := by rw [pow_succ]; ring
  intro k s₀
  have h1 : (#{ω : Fin k → Ω | 0 < deg (iterState step s₀ ω)} : ℝ) ≤
      ∑ ω : Fin k → Ω,
        if 0 < deg (iterState step s₀ ω) then C ^ deg (iterState step s₀ ω) else 0 := by
    rw [← sum_boole]
    exact sum_le_sum fun ω _ => by split_ifs <;> [exact one_le_pow₀ hC; exact le_rfl]
  have h3 : (if 0 < deg s₀ then C ^ deg s₀ else 0) ≤ C ^ deg s₀ := by
    split_ifs <;> [exact le_rfl; positivity]
  calc (#{ω : Fin k → Ω | 0 < deg (iterState step s₀ ω)} : ℝ) / (Fintype.card Ω : ℝ) ^ k
      ≤ (∑ ω : Fin k → Ω,
            if 0 < deg (iterState step s₀ ω) then C ^ deg (iterState step s₀ ω) else 0) /
          (Fintype.card Ω : ℝ) ^ k :=
        div_le_div_of_nonneg_right h1 (pow_nonneg hΩ_pos.le k)
    _ ≤ β ^ k * (if 0 < deg s₀ then C ^ deg s₀ else 0) := hpot_le k s₀
    _ ≤ β ^ k * C ^ deg s₀ := mul_le_mul_of_nonneg_left h3 (pow_nonneg hβ0 k)

/-! ### Section 4: Linear-Subspace `𝔽₂`-Polynomial Hitting Set Generator -/

/-- The linear-combination generator combining `k` base outputs `g (s j)` using `y : BitString k`.
-/
@[expose] def linearCombGen {σ : Type*} {n k : ℕ} (g : σ → BitString n) :
    (Fin k → σ) × BitString k → BitString n :=
  fun p => ∑ j : Fin k, if p.2 j then g (p.1 j) else 0

/-- Number of small-bias directions `k = 4 * d + 3 * t` for degree `d` and error parameter `t`. -/
@[expose] def f2HSGNumDirs (d t : ℕ) : ℕ :=
  4 * d + 3 * t

/-- Half-seed exponent `m = max 1 (Nat.clog 2 (4 * n))` for `(1 / 4)`-biased `Powering` vectors. -/
@[expose] def f2HSGSmallBiasExp (n : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (4 * n))

/-- Total seed length `(4 * d + 3 * t) * (2 * max 1 (Nat.clog 2 (4 * n)) + 1)` of the algebraic
powering-backed `𝔽₂`-polynomial hitting set generator `f2LowDegreeHSG`. -/
@[expose] def f2HSGSeedLen (n d t : ℕ) : ℕ :=
  f2HSGNumDirs d t * (2 * f2HSGSmallBiasExp n + 1)

private def f2HSGSeedEquiv (k m : ℕ) :
    BitString (k * (2 * m + 1)) ≃ (Fin k → BitString m × BitString m) × BitString k :=
  blocksEquiv.trans
    ((Equiv.piCongrRight fun _ =>
      ((Fin.snocEquiv fun _ : Fin (2 * m + 1) => Bool).symm.trans (Equiv.prodComm _ _)).trans
        (Equiv.prodCongr
          ((((finCongr (two_mul m)).trans finSumFinEquiv.symm).arrowCongr (Equiv.refl Bool)).trans
            (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Bool))
          (Equiv.refl Bool))).trans
      (Equiv.arrowProdEquivProdArrow _ _ _))

/-- **Computable powering-backed `𝔽₂`-polynomial hitting set generator**: unpacks
`f2HSGSeedLen n d t = f2HSGNumDirs d t * (2 * f2HSGSmallBiasExp n + 1)` seed bits into
`k = 4 * d + 3 * t` blocks of `2 * m + 1` bits—giving coordinate pairs `(x_j, y_j)` in the
canonical binary field `Cslib.BinaryField (f2HSGSmallBiasExp n)` and `k` selector bits—evaluates
each `(1 / 4)`-biased direction via `Cslib.BinaryField.fieldTable` and
`Cslib.BinaryField.powerWordBinary`, and outputs their `𝔽₂`-linear combination `linearCombGen`.

This is a concrete executable Lean function (no noncomputable `Fintype.equivOfCardEq`); its
uniform multi-tape Turing-machine polynomial-time evaluation on unary `(n, d, t)` and arbitrary
seed words is certified in `CslibFrontier/Computability/PolyTime/BitString/LowDegreeHSG.lean`
(`f2LowDegreeHSGWord`, `f2LowDegreeHSGWord_eq_ofFn`, `f2LowDegreeHSGWord_polyTime`). -/
@[expose] def f2LowDegreeHSG (n d t : ℕ) (s : BitString (f2HSGSeedLen n d t)) : BitString n :=
  let m := f2HSGSmallBiasExp n
  let k := f2HSGNumDirs d t
  have hlen : f2HSGSeedLen n d t = k * (2 * m + 1) := rfl
  let tab := BinaryField.fieldTable m
  linearCombGen
    (fun p : BitString m × BitString m =>
      fun i : Fin n =>
        (fun j : Fin m => (BinaryField.powerWordBinary tab (List.ofFn p.1) i).getD j false) ⬝ᵥ p.2)
    (fun j : Fin k =>
      (fun r : Fin m => s ⟨j.val * (2 * m + 1) + r.val, by nlinarith [j.isLt, r.isLt, hlen]⟩,
       fun r : Fin m => s ⟨j.val * (2 * m + 1) + m + r.val, by nlinarith [j.isLt, r.isLt, hlen]⟩),
     fun j : Fin k => s ⟨j.val * (2 * m + 1) + 2 * m, by nlinarith [j.isLt, hlen]⟩)

/-- Adaptive degree-reduction state for `𝔽₂` polynomials: carries the current nonzero iterated
derivative `poly` along a sequence of directions. -/
private noncomputable def f2Step {n : ℕ} (P : BitString n → ZMod 2) (a : BitString n) :
    BitString n → ZMod 2 :=
  open Classical in
  if 0 < totalDegree P ∧ (fun x => P (x + a) - P x) ≠ 0 ∧
      totalDegree (fun x => P (x + a) - P x) = totalDegree P - 1 then
    fun x => P (x + a) - P x
  else P

/-- Invariant: if `P` vanishes on the entire subspace `span {v j}`, then `iterState f2Step P v`
also vanishes on `0`. -/
private theorem iterState_f2Step_eval_zero_of_subspace_zero {n : ℕ} :
    ∀ {k : ℕ} (P : BitString n → ZMod 2) (v : Fin k → BitString n),
      (∀ y : BitString k, P (∑ j : Fin k, if y j then v j else 0) = 0) →
      iterState f2Step P v 0 = 0
  | 0, P, v, hzero => by
    simpa only [iterState, Fin.sum_univ_zero] using hzero (fun j => Fin.elim0 j)
  | k + 1, P, v, hzero => by
    simp only [iterState]
    apply iterState_f2Step_eval_zero_of_subspace_zero (f2Step P (v 0)) (Fin.tail v)
    intro y
    have hy0 : P (∑ j : Fin k, if y j then v j.succ else 0) = 0 := by
      have h := hzero (Fin.cons false y)
      rw [Fin.sum_univ_succ] at h
      simpa only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.cons_succ] using h
    have hy1 : P ((∑ j : Fin k, if y j then v j.succ else 0) + v 0) = 0 := by
      have h := hzero (Fin.cons true y)
      rw [Fin.sum_univ_succ] at h
      simpa only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ, add_comm] using h
    dsimp only [f2Step, Fin.tail]
    split_ifs
    · dsimp only
      rw [hy1, hy0, sub_self]
    · exact hy0

/-- Invariant: `iterState f2Step P v` remains nonzero whenever `P ≠ 0`. -/
private theorem iterState_f2Step_ne_zero {n : ℕ} :
    ∀ {k : ℕ} {P : BitString n → ZMod 2} (_hP : P ≠ 0) (v : Fin k → BitString n),
      iterState f2Step P v ≠ 0
  | 0, _, hP, _ => hP
  | k + 1, P, hP, v => by
    simp only [iterState]
    refine iterState_f2Step_ne_zero ?_ (Fin.tail v)
    dsimp only [f2Step]
    split_ifs with h
    · exact h.2.1
    · exact hP

/-- Good-fiber Reed–Muller density bound: whenever the iterated derivative along `s : Fin k → σ`
reaches degree `0`, the restricted polynomial `y ↦ P (linearCombGen g (s, y))` is nonzero of
degree `≤ d` and therefore evaluates to `1` on at least `2 ^ k * (1 / 2) ^ d` inputs `y`. -/
private theorem linearCombGen_good_fiber_ge {σ : Type*} {n d k : ℕ} (g : σ → BitString n)
    {P : BitString n → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) (Fin n) d) (hP0 : P ≠ 0)
    (s : Fin k → σ) (hs0 : totalDegree (iterState f2Step P (fun j => g (s j))) = 0) :
    (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d ≤
      (#{y : BitString k | P (linearCombGen g (s, y)) = 1} : ℝ) := by
  classical
  let Qy : BitString k → ZMod 2 := fun y => P (linearCombGen g (s, y))
  have hQy_deg : Qy ∈ lowDegree (ZMod 2) (Fin k) d := by
    have heq (y : BitString k) : linearCombGen g (s, y) =
        fun i => xor false (parityOn (univ.filter fun j => g (s j) i = true) y) := by
      funext i
      simp only [Bool.false_xor, linearCombGen, Finset.sum_apply, parityOn_eq_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hy : y j <;> cases hgi : g (s j) i <;> simp [hgi, Bool.zero_eq_false]
    change (fun y : BitString k => P (linearCombGen g (s, y))) ∈ lowDegree (ZMod 2) (Fin k) d
    simp_rw [heq]
    exact Cslib.Probability.CohenPolyPRG.comp_affine_mem_lowDegree
      (fun i => univ.filter fun j => g (s j) i = true) (fun _ => false) hP
  have hQy_ne : Qy ≠ 0 := by
    intro h0
    have hzero : ∀ y : BitString k, P (∑ j : Fin k, if y j then g (s j) else 0) = 0 :=
      fun y => congrFun h0 y
    have heval0 := iterState_f2Step_eval_zero_of_subspace_zero P (fun j => g (s j)) hzero
    have hne0 := iterState_f2Step_ne_zero hP0 (fun j => g (s j))
    have hmem0 : iterState f2Step P (fun j => g (s j)) ∈ lowDegree (ZMod 2) (Fin n) 0 :=
      hs0 ▸ mem_lowDegree_totalDegree _
    have hspan0 : iterState f2Step P (fun j => g (s j)) ∈
        Submodule.span (ZMod 2) {(1 : BitString n → ZMod 2)} := by
      have hset : monomial (ZMod 2) '' {S : Finset (Fin n) | #S ≤ 0} = {1} := by
        ext f
        simp [monomial_empty]
      simpa [lowDegree, hset] using hmem0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hspan0
    have hc' : iterState f2Step P (fun j => g (s j)) = fun _ => c := by
      funext x
      simpa using (congrFun hc x).symm
    have hc0 : c = 0 := by simpa only [hc'] using heval0
    exact hne0 (by rw [hc', hc0]; rfl)
  have hrm := card_filter_lowDegree_ne_zero_ge hQy_deg hQy_ne
  have hrm_eq : #{y : BitString k | Qy y ≠ 0} =
      #{y : BitString k | P (linearCombGen g (s, y)) = 1} := by
    refine congrArg Finset.card (filter_congr fun y _ => ?_)
    have hlt := ZMod.val_lt (Qy y)
    constructor
    · intro hne
      have hv : (Qy y).val ≠ 0 := fun hv => hne ((ZMod.val_eq_zero _).1 hv)
      have hv1 : (Qy y).val = 1 := by omega
      change Qy y = 1
      rw [← ZMod.natCast_zmod_val (Qy y), hv1]
      rfl
    · intro h1
      change Qy y = 1 at h1
      rw [h1]
      exact one_ne_zero
  rw [hrm_eq] at hrm
  rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ d)]
  cast_linarith [hrm]

/-- **Linear-subspace HSG density bound for any `ε`-biased base generator `g`** (clean-room
construction inspired by [Yankovitz2026]): given
`g : σ → BitString n` whose uniform pushforward is `ε`-biased (`0 ≤ ε`), for any `C ≥ 1` and
`k : ℕ`, letting `β = 1 - ((1 - ε) / 2) * (1 - 1 / C)`, every nonzero
`P ∈ lowDegree (ZMod 2) (Fin n) d` is hit by `linearCombGen g` with density at least
`(1 - β ^ k * C ^ d) * (1 / 2) ^ d`. -/
theorem linearCombGen_density_ge {σ : Type*} [Fintype σ] [Nonempty σ] {n d k : ℕ}
    (g : σ → BitString n) {ε C : ℝ} (hε0 : 0 ≤ ε) (hC : 1 ≤ C)
    (hg : IsSmallBias ε ((PMF.uniformOfFintype σ).map g))
    {P : BitString n → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) (Fin n) d) (hP0 : P ≠ 0) :
    (1 - (1 - ((1 - ε) / 2) * (1 - 1 / C)) ^ k * C ^ d) * (1 / 2 : ℝ) ^ d ≤
      (#{p : (Fin k → σ) × BitString k | P (linearCombGen g p) = 1} : ℝ) /
        ((Fintype.card σ : ℝ) ^ k * 2 ^ k) := by
  classical
  have hσ_pos : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have hstep_mono : ∀ Q s, totalDegree (f2Step Q (g s)) ≤ totalDegree Q := fun Q s => by
    dsimp only [f2Step]
    split_ifs with h
    · rw [h.2.2]
      exact Nat.sub_le _ _
    · exact le_rfl
  have hstep_drop : ∀ Q : BitString n → ZMod 2, 0 < totalDegree Q →
      (1 - ε) / 2 ≤
        (#{s : σ | totalDegree (f2Step Q (g s)) < totalDegree Q} : ℝ) / Fintype.card σ := by
    intro Q hQ
    have hsb := smallBias_prob_diffDir_deg_drop hg hQ
    have hmap_sum : (∑ a : BitString n, (((PMF.uniformOfFintype σ).map g) a).toReal *
          if (fun x => Q (x + a) - Q x) ≠ 0 ∧
              totalDegree (fun x => Q (x + a) - Q x) = totalDegree Q - 1
            then (1 : ℝ) else 0) =
        (#{s : σ | (fun x => Q (x + g s) - Q x) ≠ 0 ∧
            totalDegree (fun x => Q (x + g s) - Q x) = totalDegree Q - 1} : ℝ) /
          Fintype.card σ := by
      rw [Probability.PMF.sum_map_mul, PMF.sum_uniformOfFintype_toReal_mul_eq_div, sum_boole]
    rw [hmap_sum] at hsb
    refine hsb.trans (div_le_div_of_nonneg_right ?_ hσ_pos.le)
    exact_mod_cast card_le_card fun s hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      have hcond : 0 < totalDegree Q ∧ (fun x => Q (x + g s) - Q x) ≠ 0 ∧
          totalDegree (fun x => Q (x + g s) - Q x) = totalDegree Q - 1 := ⟨hQ, hs.1, hs.2⟩
      dsimp only [f2Step]
      rw [ite_eq_left hcond, hs.2]
      omega
  have hfail := prob_pos_iterState_le (Ω := σ) totalDegree (fun Q s => f2Step Q (g s))
    (p := (1 - ε) / 2) (C := C) (by linarith) hC hstep_mono hstep_drop k P
  have hβ0 : 0 ≤ 1 - ((1 - ε) / 2) * (1 - 1 / C) := by
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have h1C0 : 0 ≤ 1 - 1 / C := sub_nonneg.2 ((div_le_one hC_pos).2 hC)
    have h1C1 : 1 - 1 / C ≤ 1 := by linarith [div_nonneg zero_le_one hC_pos.le]
    nlinarith
  have hfail_d : (#{s : Fin k → σ |
        0 < totalDegree (iterState (fun Q s => f2Step Q (g s)) P s)} : ℝ) /
          (Fintype.card σ : ℝ) ^ k ≤
      (1 - ((1 - ε) / 2) * (1 - 1 / C)) ^ k * C ^ d :=
    hfail.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hC (totalDegree_le_of_mem_lowDegree hP)) (pow_nonneg hβ0 k))
  have hiter_eq : ∀ {m : ℕ} (Q : BitString n → ZMod 2) (s : Fin m → σ),
      iterState (fun Q s => f2Step Q (g s)) Q s = iterState f2Step Q (fun j => g (s j)) := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm => intro Q s; exact ihm (f2Step Q (g (s 0))) (Fin.tail s)
  set goodS : Finset (Fin k → σ) :=
    univ.filter fun s => totalDegree (iterState (fun Q s => f2Step Q (g s)) P s) = 0
  have hgood_card : (1 - (1 - ((1 - ε) / 2) * (1 - 1 / C)) ^ k * C ^ d) * (Fintype.card σ : ℝ) ^ k ≤
      (goodS.card : ℝ) := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin k → σ)))
      (p := fun s => 0 < totalDegree (iterState (fun Q s => f2Step Q (g s)) P s))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
    have hgood_eq : goodS = univ.filter
        fun s => ¬ 0 < totalDegree (iterState (fun Q s => f2Step Q (g s)) P s) := by
      ext s
      simp only [goodS, mem_filter, mem_univ, true_and, Nat.not_lt, Nat.le_zero]
    rw [← hgood_eq] at hpart
    have hfail_mul := (div_le_iff₀ (pow_pos hσ_pos k)).1 hfail_d
    cast_linarith [hpart, hfail_mul]
  have htotal_hits : (goodS.card : ℝ) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d) ≤
      (#{p : (Fin k → σ) × BitString k | P (linearCombGen g p) = 1} : ℝ) := by
    have hsum_eq : (#{p : (Fin k → σ) × BitString k | P (linearCombGen g p) = 1} : ℝ) =
        ∑ s : Fin k → σ, (#{y : BitString k | P (linearCombGen g (s, y)) = 1} : ℝ) := by
      rw [← sum_boole, Fintype.sum_prod_type]
      exact sum_congr rfl fun s _ => sum_boole _ _
    rw [hsum_eq]
    calc (goodS.card : ℝ) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d)
        = ∑ _s ∈ goodS, ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ goodS, (#{y : BitString k | P (linearCombGen g (s, y)) = 1} : ℝ) :=
          sum_le_sum fun s hs => linearCombGen_good_fiber_ge g hP hP0 s
            (by simpa only [hiter_eq] using (mem_filter.1 hs).2)
      _ ≤ ∑ s : Fin k → σ, (#{y : BitString k | P (linearCombGen g (s, y)) = 1} : ℝ) :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  rw [le_div_iff₀ (by positivity)]
  calc (1 - (1 - ((1 - ε) / 2) * (1 - 1 / C)) ^ k * C ^ d) * (1 / 2 : ℝ) ^ d *
        ((Fintype.card σ : ℝ) ^ k * 2 ^ k)
      = ((1 - (1 - ((1 - ε) / 2) * (1 - 1 / C)) ^ k * C ^ d) * (Fintype.card σ : ℝ) ^ k) *
          ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d) := by ring
    _ ≤ (goodS.card : ℝ) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hgood_card (by positivity)
    _ ≤ _ := htotal_hits

/-- **`𝔽₂`-Polynomial Hitting Set Generator with Almost Optimal Density** (clean-room construction
inspired by [Yankovitz2026]): for all `n, d, t : ℕ` (nontrivial for `t ≥ 1`), the concrete
computable powering-backed generator `f2LowDegreeHSG n d t : BitString (f2HSGSeedLen n d t) →
BitString n` of seed length
`f2HSGSeedLen n d t = (4 * d + 3 * t) * (2 * max 1 (Nat.clog 2 (4 * n)) + 1) = O((d + t) log n)`
hits every nonzero `P ∈ lowDegree (ZMod 2) (Fin n) d` on at least a
`(1 - (1 / 2) ^ t) * (1 / 2) ^ d` fraction of all seeds. This is a distributional density theorem
for the concrete computable generator `f2LowDegreeHSG`; uniform multi-tape Turing-machine
polynomial-time evaluation on unary `(n, d, t)` and arbitrary seed words is certified in
`CslibFrontier/Computability/PolyTime/BitString/LowDegreeHSG.lean` (`f2LowDegreeHSGWord`,
`f2LowDegreeHSGWord_eq_ofFn`, `f2LowDegreeHSGWord_polyTime`). -/
theorem f2LowDegreeHSG_density_ge (n d t : ℕ) {P : BitString n → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) (Fin n) d) (hP0 : P ≠ 0) :
    (1 - (1 / 2 : ℝ) ^ t) * (1 / 2 : ℝ) ^ d ≤
      (#{s : BitString (f2HSGSeedLen n d t) | P (f2LowDegreeHSG n d t s) = 1} : ℝ) /
        2 ^ f2HSGSeedLen n d t := by
  classical
  set m := f2HSGSmallBiasExp n
  set k := f2HSGNumDirs d t
  set tab := BinaryField.fieldTable m
  have hm_ne : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  let g : BitString m × BitString m → BitString n := fun p i =>
    (fun j : Fin m => (BinaryField.powerWordBinary tab (List.ofFn p.1) i).getD j false) ⬝ᵥ p.2
  let eb := BinaryField.equivBits hm_ne
  let eF := Equiv.prodCongr eb.toEquiv.symm eb.toEquiv.symm
  have hg_eq : ∀ p, g p = powering eb n (eF p) := fun ⟨x, y⟩ => by
    funext i
    simp only [g, eF, powering, Equiv.prodCongr_apply, Prod.map_apply]
    congr 1
    · funext j
      rw [← BinaryField.equivBits_fieldOfBits hm_ne,
        BinaryField.fieldOfBits_powerWordBinary_of_isMulTable
          (BinaryField.isMulTable_fieldTable hm_ne) (BinaryField.fieldOfBits_one hm_ne),
        BinaryField.fieldOfBits_ofFn hm_ne]
      rfl
    · exact (eb.apply_symm_apply y).symm
  have hbias_le : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith [show 4 * n ≤ 2 ^ m from (Nat.le_pow_clog one_lt_two (4 * n)).trans
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _)), Nat.sub_le n 1]
  have hg : IsSmallBias (1 / 4 : ℝ) ((PMF.uniformOfFintype (BitString m × BitString m)).map g) := by
    intro S hS
    have h := isSmallBias_powering eb (n := n) S hS
    rw [bias_uniformOfFintype_map, BinaryField.card hm_ne] at h
    rw [bias_uniformOfFintype_map,
      Fintype.expect_equiv eF _ (fun s => chi ℝ S (powering eb n s)) fun s => by rw [hg_eq]]
    exact (by exact_mod_cast h : _ ≤ ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m).trans hbias_le
  have hdens := linearCombGen_density_ge (C := 3) (k := k) g (by norm_num) (by norm_num) hg hP hP0
  rw [show (1 - ((1 - (1 / 4 : ℝ)) / 2) * (1 - 1 / 3)) = (3 / 4 : ℝ) by norm_num] at hdens
  have herr_le : (3 / 4 : ℝ) ^ k * 3 ^ d ≤ (1 / 2 : ℝ) ^ t := by
    calc (3 / 4 : ℝ) ^ k * 3 ^ d
        = ((3 / 4 : ℝ) ^ 4 * 3) ^ d * ((3 / 4 : ℝ) ^ 3) ^ t := by
          rw [show k = 4 * d + 3 * t from rfl, pow_add, pow_mul, pow_mul, mul_pow]
          ring
      _ ≤ 1 ^ d * (1 / 2 : ℝ) ^ t := by gcongr <;> norm_num
      _ = (1 / 2 : ℝ) ^ t := by rw [one_pow, one_mul]
  have hcard_hits : #{s : BitString (f2HSGSeedLen n d t) | P (f2LowDegreeHSG n d t s) = 1} =
      #{p : (Fin k → BitString m × BitString m) × BitString k | P (linearCombGen g p) = 1} :=
    Finset.card_equiv (f2HSGSeedEquiv k m) fun s => by
      simp only [mem_filter, mem_univ, true_and]
      refine iff_of_eq (congrArg (fun p => P (linearCombGen g p) = 1) ?_)
      ext j r <;>
        · refine congrArg s (Fin.ext ?_)
          simp only [finProdFinEquiv_apply_val, Equiv.symm_trans_apply, Equiv.symm_symm,
            finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
          ring
  have hdenom : ((Fintype.card (BitString m × BitString m) : ℝ) ^ k * 2 ^ k) =
      (2 : ℝ) ^ f2HSGSeedLen n d t := by
    have hcard := congrArg (Nat.cast (R := ℝ)) (Fintype.card_congr (f2HSGSeedEquiv k m))
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, f2HSGSeedLen, m, k] using hcard.symm
  rw [hcard_hits, ← hdenom]
  exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hdens

/-- Non-vacuous hitting corollary: for every `t ≥ 1`, any `P` satisfying the
`(1 - (1 / 2) ^ t) * (1 / 2) ^ d` density bound under `G` is hit at some seed. -/
theorem exists_f2_lowDegree_hitting_point {n d t : ℕ} (ht : 1 ≤ t)
    {G : BitString (f2HSGSeedLen n d t) → BitString n}
    {P : BitString n → ZMod 2}
    (hdens : (1 - (1 / 2 : ℝ) ^ t) * (1 / 2 : ℝ) ^ d ≤
      (#{s : BitString (f2HSGSeedLen n d t) | P (G s) = 1} : ℝ) / 2 ^ f2HSGSeedLen n d t) :
    ∃ s : BitString (f2HSGSeedLen n d t), P (G s) = 1 := by
  have hlt1 : (1 / 2 : ℝ) ^ t < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (1 - (1 / 2 : ℝ) ^ t) * (1 / 2 : ℝ) ^ d :=
    mul_pos (sub_pos.2 hlt1) (by positivity)
  have hcard_pos : (0 : ℝ) < #{s : BitString (f2HSGSeedLen n d t) | P (G s) = 1} := by
    have h1 : (0 : ℝ) < (#{s : BitString (f2HSGSeedLen n d t) | P (G s) = 1} : ℝ) /
        2 ^ f2HSGSeedLen n d t := lt_of_lt_of_le hpos hdens
    exact (div_pos_iff_of_pos_right (by positivity)).1 h1
  have hnat : 0 < #{s : BitString (f2HSGSeedLen n d t) | P (G s) = 1} := by exact_mod_cast hcard_pos
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hnat
  exact ⟨s, (mem_filter.1 hs).2⟩

end Cslib.BitString
