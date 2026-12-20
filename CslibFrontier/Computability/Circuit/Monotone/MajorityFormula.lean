/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant's `O(n^{5.3})` monotone formula for majority and `Majority ∈ mNC¹`

This module formalizes Valiant's probabilistic construction [Valiant1984Majority] showing that the
`n`-bit majority function (`Cslib.majority`) is computed by a fan-in-two monotone formula of leaf
size and gate count `O(n^{5.3})` and depth `O(log n)`, placing `Language.ofSlices majority` in
non-uniform monotone `NC¹` (`Cslib.Circuits.Monotone.MonotoneNC 1`).

## Construction and proof

1. **Four-leaf amplification step (`Cslib.Circuits.Monotone.valiantStep`):** given four formulas
   `F₀, F₁, F₂, F₃`, form `(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)`. If `F₀, …, F₃` are drawn independently from a
   finite uniform distribution with acceptance probability `p` on input `x`, then the combined
   formula accepts `x` with probability
   `valiantPoly p = (1 - (1 - p) ^ 2) ^ 2 = p ^ 2 * (2 - p) ^ 2`.
2. **Base distribution (`n ≥ 2`):** let `t = (n + 1) / 2`, `p_* = (3 - √5) / 2`, and
   `M = ⌈(2 * t - 1) / (2 * p_*)⌉₊ ≥ n`. Sampling uniformly from the `n` input leaves together
   with `M - n` copies of `const false` yields acceptance probability `weight x / M`, separated
   from the unstable fixed point `p_*` by at least `1 / (30 * n)` on every input `x : BitString n`
   (for both even and odd `n`).
3. **Three-stage analysis of `r = r₁ + 14 + r₂` iterations:**
   - *Linear amplification (`r₁` rounds):* using the exact identity
     `valiantPoly p - p_* = (p - p_*) * (1 + p * (1 - p) * (3 - p_* - p))`, every step in
     `[0.379, 0.385]` expands `|p - p_*|` by at least `61 / 40 = 1.525`. Picking the minimal
     `r₁` with `(61 / 40) ^ r₁ > n` moves every input outside `(0.379, 0.385)`. Since
     `(61 / 40) ^ 33 > 4 ^ 10` and `(61 / 40) ^ 2 > 2`, we have `4 ^ r₁ ≤ 4 * n ^ (33 / 10)` and
     `r₁ ≤ 2 * (⌊log₂ n⌋ + 1)`.
   - *Constant-round escape (`14` rounds):* monotonicity of `valiantPoly` along explicit 3-digit
     rational chains drives `p ≤ 0.379` down to `≤ 1 / 16` and `p ≥ 0.385` up to `≥ 15 / 16`.
   - *Quadratic squaring (`r₂ = ⌈log₂ (n + 1)⌉` rounds):* on both tails, `4 * err` squares at
     every step, reaching `err < 2 ^ (-(n + 1))` with `4 ^ r₂ ≤ 4 * (n + 1) ^ 2`.
4. **Union bound:** summing failure probabilities over all `2 ^ n` inputs gives expected error
   count `< 2 ^ n * 2 ^ (-(n + 1)) = 1 / 2 < 1`, so some monotone formula in the finite product
   sample space computes `majority n` on every input, with leaf size
   `≤ 4 ^ 16 * (n + 1) ^ (53 / 10)`, gate size `≤ 2 * 4 ^ 16 * (n + 1) ^ (53 / 10)`, and depth
   `≤ 35 * (⌊log₂ (n + 1)⌋ + 1)`.

Note that Valiant's construction is non-uniform (existential via the probabilistic method);
derandomized/explicit monotone `O(log n)`-depth constructions (e.g., AKS sorting networks) are not
formalized here.

## Main definitions

* `Cslib.Circuits.Monotone.valiantStep`: the 4-leaf monotone amplification gadget
  `(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)`.
* `Cslib.Circuits.Monotone.valiantPoly`: the acceptance-probability polynomial
  `p ^ 2 * (2 - p) ^ 2`.

## Main results

* `Cslib.Circuits.Monotone.exists_monotoneFormula_majority`: `majority n` has a monotone formula
  simultaneously of leaf size `O(n^{53/10})`, gate size `O(n^{53/10})`, and depth `O(log n)`.
* `Cslib.Circuits.Monotone.eformulaDepth_majority_le`: monotone formula depth
  `eformulaDepth (majority n) ≤ C' * (⌊log₂ (n + 1)⌋ + 1)`.
* `Cslib.Circuits.Monotone.majority_mem_MonotoneNC_one`:
  `Language.ofSlices majority ∈ MonotoneNC 1`.

## References

* [L. G. Valiant, *Short Monotone Formulae for the Majority Function*, Journal of Algorithms 5(3),
  363–366, 1984][Valiant1984Majority]
-/

public section

namespace Cslib.Circuits.Monotone

open Finset

/-! ### Valiant's 4-leaf gadget and acceptance polynomial -/

/-- Valiant's 4-leaf monotone amplification gadget `(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)`
[Valiant1984Majority]. -/
@[expose] def valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) : Formula signature n :=
  and (or F₀ F₁) (or F₂ F₃)

/-- Acceptance-probability map `g(p) = p ^ 2 * (2 - p) ^ 2` of `valiantStep` on i.i.d. inputs
with acceptance probability `p`. -/
@[expose] def valiantPoly (p : ℝ) : ℝ :=
  p ^ 2 * (2 - p) ^ 2

/-- Evaluating `valiantStep F₀ F₁ F₂ F₃` computes `(F₀ || F₁) && (F₂ || F₃)`. -/
@[simp] theorem eval_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) (x : BitString n) :
    (valiantStep F₀ F₁ F₂ F₃).eval interpretation x =
      ((F₀.eval interpretation x || F₁.eval interpretation x) &&
        (F₂.eval interpretation x || F₃.eval interpretation x)) :=
  rfl

/-- `valiantStep` sums the leaf sizes of its four subformulas. -/
@[simp] theorem leafSize_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) :
    (valiantStep F₀ F₁ F₂ F₃).leafSize =
      F₀.leafSize + F₁.leafSize + (F₂.leafSize + F₃.leafSize) := by
  simp only [valiantStep, and, or, Formula.leafSize_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- `valiantStep` adds three binary gates above its four subformulas. -/
@[simp] theorem size_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) :
    (valiantStep F₀ F₁ F₂ F₃).size =
      F₀.size + F₁.size + F₂.size + F₃.size + 3 := by
  have h : (valiantStep F₀ F₁ F₂ F₃).size =
      (F₀.size + F₁.size + 1) + (F₂.size + F₃.size + 1) + 1 := by
    simp [valiantStep, and, or, Fin.sum_univ_two]
  omega

/-- `valiantStep` increases depth by two above the deepest of its four subformulas. -/
@[simp] theorem depth_valiantStep {n : ℕ} (F₀ F₁ F₂ F₃ : Formula signature n) :
    (valiantStep F₀ F₁ F₂ F₃).depth =
      max (max F₀.depth F₁.depth) (max F₂.depth F₃.depth) + 2 := by
  have h : (valiantStep F₀ F₁ F₂ F₃).depth =
      max (max F₀.depth F₁.depth + 1) (max F₂.depth F₃.depth + 1) + 1 := by
    simp [valiantStep, and, or, Fin.univ_succ]
  omega

/-- Algebraic form matching `Pr[(F₀ ∨ F₁) ∧ (F₂ ∨ F₃)] = (1 - (1 - p) ^ 2) ^ 2`. -/
theorem valiantPoly_eq_one_sub_sq_sq (p : ℝ) :
    valiantPoly p = (1 - (1 - p) ^ 2) ^ 2 := by
  unfold valiantPoly
  ring

/-! ### Finite uniform formula distributions and the probabilistic union bound -/

/-- There exists a finite nonempty uniform sample space of monotone formulas on `n` inputs, each
with `leafSize ≤ L`, `size ≤ S`, and `depth ≤ d`, whose acceptance fraction on every input `x`
equals `p x`. -/
private def RealizedProb (n L S d : ℕ) (p : BitString n → ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (F : α → Formula signature n),
    (∀ ω, (F ω).leafSize ≤ L ∧ (F ω).size ≤ S ∧ (F ω).depth ≤ d) ∧
    ∀ x : BitString n,
      ((Finset.univ.filter fun ω => (F ω).eval interpretation x = true).card : ℝ) /
        (Fintype.card α : ℝ) = p x

private theorem RealizedProb.valiantStep {n L S d : ℕ} {p : BitString n → ℝ}
    (hp : RealizedProb n L S d p) :
    RealizedProb n (4 * L) (4 * S + 3) (d + 2) (fun x => valiantPoly (p x)) := by
  obtain ⟨α, _, _, F, hbounds, hprob⟩ := hp
  refine ⟨(α × α) × (α × α), inferInstance, inferInstance,
    fun ω => Monotone.valiantStep (F ω.1.1) (F ω.1.2) (F ω.2.1) (F ω.2.2), fun ω => ?_, fun x => ?_⟩
  · rcases hbounds ω.1.1, hbounds ω.1.2, hbounds ω.2.1, hbounds ω.2.2 with ⟨_, _, _, _⟩
    simp only [leafSize_valiantStep, size_valiantStep, depth_valiantStep]
    omega
  · classical
    let A : Finset α := Finset.univ.filter fun ω => (F ω).eval interpretation x = true
    let B : Finset (α × α) := Finset.univ.filter fun u => u.1 ∈ A ∨ u.2 ∈ A
    have hfilter : (Finset.univ.filter fun ω : (α × α) × (α × α) =>
        (Monotone.valiantStep (F ω.1.1) (F ω.1.2) (F ω.2.1) (F ω.2.2)).eval
          interpretation x = true) = B ×ˢ B := by
      ext ⟨⟨a, b⟩, ⟨c, e⟩⟩
      simp [A, B, eval_valiantStep, Bool.and_eq_true, Bool.or_eq_true]
    have hBcard : (B.card : ℝ) =
        (Fintype.card α : ℝ) ^ 2 - ((Fintype.card α : ℝ) - (A.card : ℝ)) ^ 2 := by
      have h1 : (B.card : ℝ) + (Aᶜ.card : ℝ) ^ 2 = (Fintype.card α : ℝ) ^ 2 := by
        have hnat : B.card + (Aᶜ ×ˢ Aᶜ).card = (Fintype.card α) ^ 2 := by
          simpa only [Finset.card_product, Fintype.card_prod, ← sq, show B = (Aᶜ ×ˢ Aᶜ)ᶜ by
            ext ⟨a, b⟩
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
              Finset.mem_product]
            tauto] using Finset.card_compl_add_card (Aᶜ ×ˢ Aᶜ)
        simpa only [Finset.card_product, ← sq, Nat.cast_add, Nat.cast_pow] using
          (by exact_mod_cast hnat :
            ((B.card + (Aᶜ ×ˢ Aᶜ).card : ℕ) : ℝ) = ((Fintype.card α ^ 2 : ℕ) : ℝ))
      have h2 : (A.card : ℝ) + (Aᶜ.card : ℝ) = (Fintype.card α : ℝ) := by
        exact_mod_cast Finset.card_add_card_compl A
      nlinarith
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    dsimp only
    rw [hfilter, Finset.card_product, Nat.cast_mul, hBcard, Fintype.card_prod, Fintype.card_prod,
      Nat.cast_mul, Nat.cast_mul, ← hprob x, valiantPoly_eq_one_sub_sq_sq]
    field_simp [hcard_pos.ne']
    rfl

private theorem RealizedProb.iterValiant {n : ℕ} {p : BitString n → ℝ}
    (hp : RealizedProb n 1 1 1 p) (r : ℕ) :
    RealizedProb n (4 ^ r) (2 * 4 ^ r - 1) (2 * r + 1) (fun x => valiantPoly^[r] (p x)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    have hpos : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by decide)
    have hstep := ih.valiantStep
    rwa [show 4 * 4 ^ r = 4 ^ (r + 1) by ring,
      show 4 * (2 * 4 ^ r - 1) + 3 = 2 * 4 ^ (r + 1) - 1 by rw [pow_succ']; omega,
      show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
      show (fun x => valiantPoly (valiantPoly^[r] (p x))) =
        (fun x => valiantPoly^[r + 1] (p x)) from
        funext fun x => (Function.iterate_succ_apply' valiantPoly r (p x)).symm] at hstep

private theorem RealizedProb.exists_computes {n L S d : ℕ} {p : BitString n → ℝ}
    (hp : RealizedProb n L S d p) {f : BooleanFunction n}
    (hfail : ∑ x : BitString n, (if f x = true then 1 - p x else p x) < 1) :
    ∃ F : Formula signature n,
      F.Computes interpretation f ∧ F.leafSize ≤ L ∧ F.size ≤ S ∧ F.depth ≤ d := by
  classical
  obtain ⟨α, _, _, F, hbounds, hprob⟩ := hp
  let bad (x : BitString n) : Finset α :=
    Finset.univ.filter fun ω => (F ω).eval interpretation x ≠ f x
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hbad_prob (x : BitString n) :
      ((bad x).card : ℝ) / (Fintype.card α : ℝ) = if f x = true then 1 - p x else p x := by
    cases hfx : f x with
    | true =>
      rw [show bad x = (Finset.univ.filter fun ω => (F ω).eval interpretation x = true)ᶜ by
          ext ω
          simp [bad, hfx],
        Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), sub_div,
        div_self hcard_pos.ne', hprob x]
      simp
    | false =>
      rw [show bad x = Finset.univ.filter fun ω => (F ω).eval interpretation x = true by
          ext ω
          simp [bad, hfx]]
      simp [← hprob x]
  have hsum_real : (∑ x : BitString n, ((bad x).card : ℝ)) < (Fintype.card α : ℝ) := by
    rw [← div_lt_one hcard_pos, Finset.sum_div]
    simpa only [hbad_prob] using hfail
  obtain ⟨ω, -, hnotmem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_biUnion_le.trans_lt (by exact_mod_cast hsum_real)).trans_eq Finset.card_univ.symm)
  exact ⟨F ω, fun x => by_contra fun hneq => hnotmem (Finset.mem_biUnion.mpr
    ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hneq⟩⟩), hbounds ω⟩

/-! ### Algebraic dynamics of `valiantPoly` around `p* = (3 - √5) / 2` -/

/-- The unstable fixed point `p* = (3 - √5) / 2` of `valiantPoly`. -/
private noncomputable def pStar : ℝ := (3 - Real.sqrt 5) / 2

private theorem pStar_sq : pStar ^ 2 - 3 * pStar + 1 = 0 := by
  unfold pStar
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4

private theorem pStar_bounds : (38195 / 100000 : ℝ) < pStar ∧ pStar < 382 / 1000 := by
  have hlo : (2236 / 1000 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 5 < 22361 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold pStar
  exact ⟨by linarith, by linarith⟩

private theorem valiantPoly_sub_pStar (p : ℝ) :
    valiantPoly p - pStar = (p - pStar) * (1 + p * (1 - p) * (3 - pStar - p)) := by
  unfold valiantPoly
  linear_combination p * (p - 1) * pStar_sq

private theorem valiantPoly_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    valiantPoly p ≤ valiantPoly q := by
  have hdiff : valiantPoly q - valiantPoly p =
      (q - p) * (2 - p - q) * (p * (2 - p) + q * (2 - q)) := by
    unfold valiantPoly
    ring
  linarith [mul_nonneg (show 0 ≤ (q - p) * (2 - p - q) by nlinarith)
    (show 0 ≤ p * (2 - p) + q * (2 - q) by nlinarith)]

private theorem valiantPoly_mem_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ valiantPoly p ∧ valiantPoly p ≤ 1 :=
  ⟨(by norm_num [valiantPoly] : valiantPoly 0 = 0) ▸ valiantPoly_mono le_rfl hp0 hp1,
    (by norm_num [valiantPoly] : valiantPoly 1 = 1) ▸ valiantPoly_mono hp0 hp1 le_rfl⟩

private theorem valiantPoly_iter_mem_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ valiantPoly^[k] p ∧ valiantPoly^[k] p ≤ 1 := by
  induction k with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact valiantPoly_mem_unit ih.1 ih.2

private theorem valiantPoly_iter_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (k : ℕ) :
    valiantPoly^[k] p ≤ valiantPoly^[k] q := by
  induction k with
  | zero => exact hpq
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact valiantPoly_mono (valiantPoly_iter_mem_unit hp (hpq.trans hq) k).1 ih
      (valiantPoly_iter_mem_unit (hp.trans hpq) hq k).2

private theorem valiantPoly_iter_escape {p δ : ℝ} {k : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hgap : δ ≤ |p - pStar|)
    (hamp : (1 / 250 : ℝ) ≤ (61 / 40 : ℝ) ^ k * δ) :
    (31 / 10000 : ℝ) ≤ |valiantPoly^[k] p - pStar| ∧
      (pStar ≤ p → pStar ≤ valiantPoly^[k] p) ∧
      (p ≤ pStar → valiantPoly^[k] p ≤ pStar) := by
  have hpStar := pStar_bounds
  have hinv : ∀ j, min (31 / 10000 : ℝ) ((61 / 40 : ℝ) ^ j * δ) ≤ |valiantPoly^[j] p - pStar| ∧
      (pStar ≤ p → pStar ≤ valiantPoly^[j] p) ∧ (p ≤ pStar → valiantPoly^[j] p ≤ pStar) := by
    intro j
    induction j with
    | zero => exact ⟨(min_le_right _ _).trans (by simpa using hgap), id, id⟩
    | succ j ih =>
      set q := valiantPoly^[j] p
      have hq := valiantPoly_iter_mem_unit hp0 hp1 j
      have hsub := valiantPoly_sub_pStar q
      have hfac1 : 1 ≤ 1 + q * (1 - q) * (3 - pStar - q) := by
        nlinarith [mul_nonneg (show 0 ≤ q * (1 - q) by nlinarith [hq.1, hq.2])
          (show 0 ≤ 3 - pStar - q by linarith [hq.2])]
      have habs : |valiantPoly q - pStar| = |q - pStar| * (1 + q * (1 - q) * (3 - pStar - q)) := by
        rw [hsub, abs_mul, abs_of_nonneg (show 0 ≤ 1 + q * (1 - q) * (3 - pStar - q) by linarith)]
      rw [Function.iterate_succ_apply']
      refine ⟨?_, fun h => by nlinarith [ih.2.1 h], fun h => by nlinarith [ih.2.2 h]⟩
      rcases le_or_gt (31 / 10000 : ℝ) |q - pStar| with hbig | hsmall
      · exact (min_le_left _ _).trans (hbig.trans (by nlinarith [abs_nonneg (q - pStar)]))
      · have hmul := mul_le_mul
          (show (3788 / 10000 : ℝ) * (6212 / 10000) ≤ q * (1 - q) by
            nlinarith [(abs_le.mp hsmall.le).1, (abs_le.mp hsmall.le).2])
          (show (22329 / 10000 : ℝ) ≤ 3 - pStar - q by linarith [(abs_le.mp hsmall.le).2])
          (by norm_num) (by nlinarith [hq.1, hq.2])
        have hprev := (min_le_iff.mp ih.1).resolve_left (not_le_of_gt hsmall)
        refine (min_le_right _ _).trans ?_
        rw [pow_succ', habs]
        nlinarith [abs_nonneg (q - pStar)]
  obtain ⟨h1, h2, h3⟩ := hinv k
  exact ⟨(le_min le_rfl (by linarith)).trans h1, h2, h3⟩

/-! ### Constant-round escape (14 steps) and quadratic tail squaring -/

private theorem valiantPoly_iter_le_list :
    ∀ (a : ℝ) (xs : List ℝ), 0 ≤ a → a ≤ 1 →
      xs.foldr (fun b f u => valiantPoly u ≤ b ∧ b ≤ 1 ∧ f b) (fun _ => True) a →
      valiantPoly^[xs.length] a ≤ xs.getLastD a
  | _, [], _, _, _ => le_rfl
  | a, b :: bs, ha0, ha1, ⟨hab, hb1, hrest⟩ => by
    have hv := valiantPoly_mem_unit ha0 ha1
    rw [List.length_cons, Function.iterate_succ_apply, List.getLastD_cons]
    exact (valiantPoly_iter_mono hv.1 hab hb1 bs.length).trans
      (valiantPoly_iter_le_list b bs (hv.1.trans hab) hb1 hrest)

private theorem valiantPoly_iter_ge_list :
    ∀ (a : ℝ) (xs : List ℝ), 0 ≤ a → a ≤ 1 →
      xs.foldr (fun b f u => b ≤ valiantPoly u ∧ 0 ≤ b ∧ f b) (fun _ => True) a →
      xs.getLastD a ≤ valiantPoly^[xs.length] a
  | _, [], _, _, _ => le_rfl
  | a, b :: bs, ha0, ha1, ⟨hba, hb0, hrest⟩ => by
    have hv := valiantPoly_mem_unit ha0 ha1
    rw [List.length_cons, Function.iterate_succ_apply, List.getLastD_cons]
    exact (valiantPoly_iter_ge_list b bs hb0 (hba.trans hv.2) hrest).trans
      (valiantPoly_iter_mono hb0 hba hv.2 bs.length)

private theorem valiantPoly_14_low {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 379 / 1000) :
    valiantPoly^[14] p ≤ 1 / 16 :=
  (valiantPoly_iter_mono hp0 hp (by norm_num) 14).trans <|
    valiantPoly_iter_le_list (379 / 1000)
      [189 / 500, 47 / 125, 373 / 1000, 369 / 1000, 363 / 1000, 177 / 500, 17 / 50,
       319 / 1000, 36 / 125, 61 / 250, 23 / 125, 14 / 125, 1 / 16, 1 / 16]
      (by norm_num) (by norm_num) (by norm_num [valiantPoly])

private theorem valiantPoly_14_high {p : ℝ} (hp : 385 / 1000 ≤ p) (hp1 : p ≤ 1) :
    (15 / 16 : ℝ) ≤ valiantPoly^[14] p :=
  (valiantPoly_iter_ge_list (385 / 1000)
      [193 / 500, 97 / 250, 391 / 1000, 79 / 200, 401 / 1000, 411 / 1000, 213 / 500,
       449 / 1000, 121 / 250, 269 / 500, 309 / 500, 729 / 1000, 429 / 500, 15 / 16]
      (by norm_num) (by norm_num) (by norm_num [valiantPoly])).trans
    (valiantPoly_iter_mono (by norm_num) hp hp1 14)

private theorem valiantPoly_iter_tail (b : Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : (if b = true then 1 - p else p) ≤ 1 / 16) (k : ℕ) :
    4 * (if b = true then 1 - valiantPoly^[k] p else valiantPoly^[k] p) ≤
      (1 / 4 : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    have hmem := valiantPoly_iter_mem_unit hp0 hp1 k
    set q := valiantPoly^[k] p
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢
    · exact (show 4 * valiantPoly q ≤ (4 * q) ^ 2 by
        unfold valiantPoly
        nlinarith [sq_nonneg q, show (2 - q) ^ 2 ≤ 4 by nlinarith [hmem.1, hmem.2]]).trans
          (pow_le_pow_left₀ (by linarith [hmem.1]) ih 2)
    · exact (show 4 * (1 - valiantPoly q) ≤ (4 * (1 - q)) ^ 2 by
        have : 1 - valiantPoly q = 2 * (1 - q) ^ 2 - (1 - q) ^ 4 := by
          unfold valiantPoly
          ring
        nlinarith [sq_nonneg ((1 - q) ^ 2), sq_nonneg (1 - q)]).trans
          (pow_le_pow_left₀ (by linarith [hmem.2]) ih 2)

/-! ### Base distribution and parameter arithmetic for `n ≥ 2` -/

private theorem realizedProb_base {n M : ℕ} (hM : n ≤ M) (hMpos : 0 < M) :
    RealizedProb n 1 1 1 (fun x => (BitString.weight x : ℝ) / M) := by
  refine ⟨Fin M, inferInstance, ⟨⟨0, hMpos⟩⟩,
    fun ω => if h : ω.val < n then .input ⟨ω.val, h⟩ else const false,
    fun ω => by dsimp only; split_ifs <;> simp [const], fun x => ?_⟩
  rw [Fintype.card_fin]
  congr 1
  norm_cast
  rw [BitString.weight, ← Finset.card_map (Fin.castLEEmb hM)]
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  by_cases hlt : ω.val < n
  · exact ⟨fun h => ⟨⟨ω.val, hlt⟩, by simpa [hlt] using h, rfl⟩,
      fun ⟨i, hi, heq⟩ => by simpa [hlt, ← heq] using hi⟩
  · exact ⟨fun h => by simp [hlt, const] at h, fun ⟨i, _, heq⟩ => absurd (heq ▸ i.isLt) hlt⟩

private theorem majority_base_M_bounds {n : ℕ} (hn : 2 ≤ n) :
    let t : ℕ := (n + 1) / 2
    let M : ℕ := Nat.ceil (((2 * t - 1 : ℕ) : ℝ) / (2 * pStar))
    n ≤ M ∧ M ≤ 3 * n ∧
      (t : ℝ) - 1 / 2 ≤ (M : ℝ) * pStar ∧ (M : ℝ) * pStar < (t : ℝ) - 1 / 2 + pStar := by
  intro t M
  have hpStar := pStar_bounds
  have hpos2 : (0 : ℝ) < 2 * pStar := by linarith
  have hcast_t : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hM_lo : (t : ℝ) - 1 / 2 ≤ (M : ℝ) * pStar := by
    linarith [(div_le_iff₀ hpos2).mp (Nat.le_ceil (((2 * t - 1 : ℕ) : ℝ) / (2 * pStar)))]
  have hM_hi : (M : ℝ) * pStar < (t : ℝ) - 1 / 2 + pStar := by
    have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : (0 : ℝ) ≤ ((2 * t - 1 : ℕ) : ℝ) / (2 * pStar))) hpos2
    rw [add_mul, div_mul_cancel₀ _ hpos2.ne', one_mul] at hmul
    linarith [hcast_t, show (M : ℝ) * (2 * pStar) = 2 * ((M : ℝ) * pStar) by ring]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have htn1 : (n : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (show n ≤ 2 * t by omega)
  have htn2 : 2 * (t : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 * t ≤ n + 1 by omega)
  have hlt : (n - 1 : ℕ) < M := by
    exact_mod_cast show ((n - 1 : ℕ) : ℝ) < (M : ℝ) by
      rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith
  exact ⟨by omega, by
    exact_mod_cast (by cast_nlinarith : (M : ℝ) ≤ ((3 * n : ℕ) : ℝ)), hM_lo, hM_hi⟩

private theorem valiant_stage_rounds_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ r₁ r₂ : ℕ,
      (n : ℝ) < (61 / 40 : ℝ) ^ r₁ ∧
      (4 : ℝ) ^ r₁ ≤ 4 * ((n + 1 : ℝ) ^ ((33 : ℝ) / 10)) ∧
      r₁ ≤ 2 * (Nat.log 2 (n + 1) + 1) ∧
      r₂ ≤ Nat.log 2 n + 1 ∧
      n + 1 ≤ 2 ^ r₂ ∧
      (4 : ℝ) ^ r₂ ≤ 4 * (n + 1 : ℝ) ^ (2 : ℝ) := by
  have hbound_r₁ : (n : ℝ) < (61 / 40 : ℝ) ^ (2 * (Nat.log 2 (n + 1) + 1)) :=
    (show (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) by
      exact_mod_cast Nat.lt_trans (Nat.lt_succ_self n)
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1))).trans_le
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (61 / 40) ^ 2) _).trans_eq
        (pow_mul _ _ _).symm)
  have hex : ∃ k : ℕ, (n : ℝ) < (61 / 40 : ℝ) ^ k := ⟨_, hbound_r₁⟩
  let r₁ : ℕ := Nat.find hex
  let r₂ : ℕ := Nat.clog 2 (n + 1)
  have hr₁_pow : (4 : ℝ) ^ r₁ ≤ 4 * ((n + 1 : ℝ) ^ ((33 : ℝ) / 10)) := by
    cases hr₁_eq : r₁ with
    | zero =>
      simp only [pow_zero]
      linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ n + 1) (by norm_num : (0 : ℝ) ≤ 33 / 10)]
    | succ m =>
      have h10 : ((4 : ℝ) ^ m) ^ 10 ≤ (n : ℝ) ^ 33 :=
        ((by rw [← pow_mul, mul_comm, pow_mul] : ((4 : ℝ) ^ m) ^ 10 = ((4 : ℝ) ^ 10) ^ m) ▸
          pow_le_pow_left₀ (by positivity) (by norm_num : (4 : ℝ) ^ 10 ≤ (61 / 40) ^ 33) m).trans <|
          (by rw [← pow_mul, mul_comm, pow_mul] :
            ((61 / 40 : ℝ) ^ 33) ^ m = ((61 / 40 : ℝ) ^ m) ^ 33) ▸
            pow_le_pow_left₀ (by positivity)
              (le_of_not_gt (Nat.find_min hex (show m < r₁ by omega))) 33
      have hrpow := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast ((4 : ℝ) ^ m) 10, ← Real.rpow_natCast (n : ℝ) 33,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hrpow
      norm_num at hrpow
      rw [pow_succ']
      linarith [Real.rpow_le_rpow (by positivity) (by linarith : (n : ℝ) ≤ n + 1)
        (by norm_num : (0 : ℝ) ≤ 33 / 10)]
  have hr₂_le : r₂ ≤ Nat.log 2 n + 1 := Nat.clog_le_of_le_pow <| by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  have hr₂_pow : (4 : ℝ) ^ r₂ ≤ 4 * (n + 1 : ℝ) ^ (2 : ℝ) := by
    have h2r₂ : 2 ^ r₂ ≤ 2 * n :=
      (Nat.pow_le_pow_right (by decide) hr₂_le).trans <|
        (pow_succ' 2 _).symm ▸ Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    rw [show (4 : ℝ) ^ r₂ = ((2 : ℝ) ^ r₂) ^ 2 by
        rw [← pow_mul, mul_comm r₂ 2, pow_mul]
        norm_num,
      Real.rpow_two]
    nlinarith [pow_le_pow_left₀ (by positivity)
      (by cast_linarith [h2r₂] : (2 : ℝ) ^ r₂ ≤ 2 * (n + 1 : ℝ)) 2]
  exact ⟨r₁, r₂, Nat.find_spec hex, hr₁_pow, Nat.find_min' hex hbound_r₁, hr₂_le,
    Nat.le_pow_clog (by decide : 1 < 2) (n + 1), hr₂_pow⟩

private theorem valiant_pointwise_error_le {n M r₁ r₂ : ℕ} (hn : 2 ≤ n)
    (hM_ge_n : n ≤ M) (hM_le_3n : M ≤ 3 * n)
    (hM_lo : (((n + 1) / 2 : ℕ) : ℝ) - 1 / 2 ≤ (M : ℝ) * pStar)
    (hM_hi : (M : ℝ) * pStar < (((n + 1) / 2 : ℕ) : ℝ) - 1 / 2 + pStar)
    (hr₁_gt : (n : ℝ) < (61 / 40 : ℝ) ^ r₁) (hr₂_ge : n + 1 ≤ 2 ^ r₂) (x : BitString n) :
    let r := r₁ + 14 + r₂
    (if majority n x = true then 1 - valiantPoly^[r] ((BitString.weight x : ℝ) / M)
      else valiantPoly^[r] ((BitString.weight x : ℝ) / M)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  intro r
  have hpStar := pStar_bounds
  have hMreal_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM3n : (M : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hM_le_3n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let p₀ : ℝ := (BitString.weight x : ℝ) / M
  have hp₀_nn : 0 ≤ p₀ := by positivity
  have hp₀_le1 : p₀ ≤ 1 := (div_le_one hMreal_pos).mpr <| by
    exact_mod_cast (BitString.weight_le_length x).trans hM_ge_n
  have hamp : (1 / 250 : ℝ) ≤ (61 / 40 : ℝ) ^ r₁ * (1 / (30 * (n : ℝ))) := by
    have : (1 / 30 : ℝ) = (n : ℝ) * (1 / (30 * (n : ℝ))) := by field_simp [hn_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hr₁_gt.le (by positivity : (0 : ℝ) ≤ 1 / (30 * (n : ℝ)))]
  have hgap_of {d : ℝ} (hd : (1 / 10 : ℝ) ≤ d) : 1 / (30 * (n : ℝ)) ≤ d / M := by
    rw [le_div_iff₀ hMreal_pos, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hmem1 := valiantPoly_iter_mem_unit hp₀_nn hp₀_le1 r₁
  have hmem2 := valiantPoly_iter_mem_unit hmem1.1 hmem1.2 14
  have hst2 : (if majority n x = true then 1 - valiantPoly^[14] (valiantPoly^[r₁] p₀)
      else valiantPoly^[14] (valiantPoly^[r₁] p₀)) ≤ 1 / 16 := by
    cases hmaj : majority n x with
    | true =>
      have hw := majority_eq_true_iff.mp hmaj
      have hgap : 1 / (30 * (n : ℝ)) ≤ p₀ - pStar := by
        simpa only [p₀, sub_div, mul_div_cancel_left₀ _ hMreal_pos.ne'] using
          hgap_of (d := (BitString.weight x : ℝ) - (M : ℝ) * pStar)
            (by cast_linarith [hw, hM_hi, hpStar.2])
      obtain ⟨hesc, hpos, _⟩ :=
        valiantPoly_iter_escape hp₀_nn hp₀_le1 (hgap.trans (le_abs_self _)) hamp
      rw [abs_of_nonneg (sub_nonneg.mpr
        (hpos (by linarith [show (0 : ℝ) < 1 / (30 * (n : ℝ)) by positivity])))] at hesc
      simp only [↓reduceIte]
      linarith [valiantPoly_14_high (by linarith) hmem1.2]
    | false =>
      have hw : BitString.weight x + 1 ≤ (n + 1) / 2 := by
        by_contra hlt
        exact Bool.noConfusion ((majority_eq_true_iff.mpr (by omega)).symm.trans hmaj)
      have hgap : 1 / (30 * (n : ℝ)) ≤ pStar - p₀ := by
        simpa only [p₀, sub_div, mul_div_cancel_left₀ _ hMreal_pos.ne'] using
          hgap_of (d := (M : ℝ) * pStar - (BitString.weight x : ℝ)) (by cast_linarith [hw, hM_lo])
      obtain ⟨hesc, _, hneg⟩ := valiantPoly_iter_escape hp₀_nn hp₀_le1
        (hgap.trans (abs_sub_comm p₀ pStar ▸ le_abs_self _)) hamp
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hneg (by linarith [show (0 : ℝ) < 1 / (30 * (n : ℝ)) by positivity])))] at hesc
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact valiantPoly_14_low hmem1.1 (by linarith)
  rw [show r = r₂ + (14 + r₁) by omega, Function.iterate_add_apply, Function.iterate_add_apply]
  have h1 : (1 / 4 : ℝ) ^ (2 ^ r₂) = (1 / 2 : ℝ) ^ (2 * 2 ^ r₂) := by
    rw [pow_mul]
    norm_num
  linarith [valiantPoly_iter_tail (majority n x) hmem2.1 hmem2.2 hst2 r₂,
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (show n + 1 ≤ 2 * 2 ^ r₂ by omega),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]

private theorem exists_monotoneFormula_majority_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ F : Formula signature n,
      F.Computes interpretation (majority n) ∧
      (F.leafSize : ℝ) ≤ (4 ^ 16 : ℕ) * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      (F.size : ℝ) ≤ 2 * (4 ^ 16 : ℕ) * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      F.depth ≤ 35 * (Nat.log 2 (n + 1) + 1) := by
  classical
  let M : ℕ := Nat.ceil (((2 * ((n + 1) / 2) - 1 : ℕ) : ℝ) / (2 * pStar))
  obtain ⟨hM_ge_n, hM_le_3n, hM_lo, hM_hi⟩ := majority_base_M_bounds hn
  obtain ⟨r₁, r₂, hr₁_gt, hr₁_pow, hr₁_le, hr₂_le, hr₂_ge, hr₂_pow⟩ :=
    valiant_stage_rounds_bounds hn
  let r : ℕ := r₁ + 14 + r₂
  have hfail : ∑ x : BitString n,
      (if majority n x = true then 1 - valiantPoly^[r] ((BitString.weight x : ℝ) / M)
        else valiantPoly^[r] ((BitString.weight x : ℝ) / M)) < 1 :=
    (Finset.sum_le_sum fun x _ =>
      valiant_pointwise_error_le hn hM_ge_n hM_le_3n hM_lo hM_hi hr₁_gt hr₂_ge x).trans_lt <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
  obtain ⟨F, hFcomp, hFleaf, hFsize, hFdepth⟩ :=
    ((realizedProb_base hM_ge_n (by omega)).iterValiant r).exists_computes hfail
  have h4r : (4 : ℝ) ^ r ≤ (4 ^ 16 : ℕ) * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) := by
    rw [show (4 : ℝ) ^ r = (4 : ℝ) ^ 14 * ((4 : ℝ) ^ r₁ * (4 : ℝ) ^ r₂) by
      simp only [r, pow_add]
      ring]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hr₁_pow hr₂_pow (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    rw [show (n + 1 : ℝ) ^ ((53 : ℝ) / 10) =
        (n + 1 : ℝ) ^ ((33 : ℝ) / 10) * (n + 1 : ℝ) ^ (2 : ℝ) by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n + 1)]
      norm_num]
    push_cast
    ring
  have : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  exact ⟨F, hFcomp, (show (F.leafSize : ℝ) ≤ (4 : ℝ) ^ r by exact_mod_cast hFleaf).trans h4r,
    by cast_linarith [hFsize.trans (Nat.sub_le _ _), h4r], by omega⟩

/-! ### Headline theorems -/

/-- **Valiant (1984) `O(n^{5.3})` monotone formula for majority** [Valiant1984Majority]:
there exist universal constants `C, C' : ℕ` such that for every `n : ℕ`, the `n`-bit majority
function is computed by a fan-in-two monotone formula of leaf size at most
`C * (n + 1) ^ (53 / 10)`, gate count at most `2 * C * (n + 1) ^ (53 / 10)`, and depth at most
`C' * (⌊log₂ (n + 1)⌋ + 1)`. -/
theorem exists_monotoneFormula_majority :
    ∃ (C C' : ℕ), ∀ n : ℕ, ∃ F : Formula signature n,
      F.Computes interpretation (majority n) ∧
      (F.leafSize : ℝ) ≤ C * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      (F.size : ℝ) ≤ 2 * C * ((n + 1 : ℝ) ^ ((53 : ℝ) / 10)) ∧
      F.depth ≤ C' * (Nat.log 2 (n + 1) + 1) := by
  refine ⟨4 ^ 16, 35, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · exact ⟨const true, fun x => by simp [majority, threshold], by simp [const],
        by norm_num [const], by simp [const]⟩
    · refine ⟨.input 0, fun x => ?_, ?_,
        by simp only [Formula.size_input, Nat.cast_zero]; positivity, by simp⟩
      · rw [Formula.eval_input, Bool.eq_iff_iff, majority_eq_true_iff, BitString.weight,
          Finset.one_le_card]
        simp [Finset.Nonempty]
      · simp only [Formula.leafSize_input, Nat.cast_one]
        nlinarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 1 + 1)
            (by norm_num : (0 : ℝ) ≤ 53 / 10),
          show (1 : ℝ) ≤ ((4 ^ 16 : ℕ) : ℝ) by norm_num]
  · exact exists_monotoneFormula_majority_of_two_le hge

/-- **Monotone `NC¹` formula depth for majority** [Valiant1984Majority]:
`eformulaDepth (majority n) ≤ C' * (⌊log₂ (n + 1)⌋ + 1)` for a universal constant `C'`. -/
theorem eformulaDepth_majority_le :
    ∃ C' : ℕ, ∀ n : ℕ, eformulaDepth (majority n) ≤ C' * (Nat.log 2 (n + 1) + 1) := by
  obtain ⟨_, C', hmaj⟩ := exists_monotoneFormula_majority
  refine ⟨C', fun n => ?_⟩
  obtain ⟨F, hFcomp, -, -, hFdepth⟩ := hmaj n
  exact (Formula.minDepthWith_le hFcomp).trans <| by
    exact_mod_cast (F.depthWith_le_depth fun op => by cases op <;> simp).trans hFdepth

/-- **Majority lies in non-uniform monotone `NC¹` (`mNC¹`)** [Valiant1984Majority]. -/
theorem majority_mem_MonotoneNC_one : Language.ofSlices majority ∈ MonotoneNC 1 := by
  obtain ⟨C, C', hmaj⟩ := exists_monotoneFormula_majority
  refine Boolean.PolylogDepth.mem_iff.2
    ⟨2 * C', fun n => 2 * C * (n + 1) ^ 6, by fun_prop, fun n => ?_⟩
  obtain ⟨F, hFcomp, -, hFsize, hFdepth⟩ := hmaj n
  refine ⟨F.toCircuit, Language.slice_ofSlices majority n ▸ hFcomp.toCircuit, ?_, ?_⟩
  · have hlog : Nat.log 2 (n + 1) + 1 ≤ 2 * (Nat.log 2 n + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · decide
      · have h1 := (Nat.log_mono_right (b := 2) (by omega : n + 1 ≤ n * 2)).trans_eq
          (Nat.log_mul_base one_lt_two hpos.ne')
        omega
    rw [pow_one]
    nlinarith [F.depth_toCircuit_le]
  · rw [Formula.size_toCircuit]
    have hle := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n + 1)
      (by norm_num : (53 : ℝ) / 10 ≤ (6 : ℕ))
    rw [Real.rpow_natCast] at hle
    exact_mod_cast (by
      cast_nlinarith [show (0 : ℝ) ≤ 2 * C by positivity] :
        (F.size : ℝ) ≤ ((2 * C * (n + 1) ^ 6 : ℕ) : ℝ))

end Cslib.Circuits.Monotone
