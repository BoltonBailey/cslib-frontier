/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Subbotovskaya's random restriction method

Fixing a variable `i` of a reduced De Morgan formula to a random constant removes the `ℓ_i` leaves
labelled by `i`, and for each such leaf that feeds a binary gate, the constant annihilates the gate
under one of the two values of `i`, eliminating the gate's other argument as well. Subbotovskaya
[Subbotovskaya1961] used this observation to show that a formula of least leaf size `L ≥ 2` shrinks
on average by at least `3 L / (2 s)` leaves when one of its `s` variables is fixed at random
(`Formula.IsLeafMinimal.leafSize_restrictAt_false_add_true_le`,
`Boolean.sum_formulaSize_restrict_update_le`), and therefore that restricting to `k` variables
shrinks the formula size by a factor of `(k / n) ^ (3 / 2)` [Jukna, Lemma 6.12][Jukna2012].

Stated without fractional powers by squaring both sides, every Boolean function on `n` bits and
every `1 ≤ k ≤ n` has a partial assignment with `k` free bits under which
`L(f↾ρ) ^ 2 * n ^ 3 ≤ L(f) ^ 2 * k ^ 3` (`Boolean.exists_withFree_formulaSize_sq_mul_pow_three_le`).
Taking `k = 1` gives Subbotovskaya's `n ^ (3 / 2)` lower bound for parity
(`Boolean.pow_three_le_formulaSize_parity_sq`), the first superlinear formula lower bound.
Averaging over all extensions with `k` free bits bounds the average restricted formula size, ready
to be combined with a union bound in Andreev's theorem
(`Boolean.sum_extensions_formulaSize_sub_card_sq_le`,
`Boolean.exists_mem_formulaSize_sub_sq_le`).

## Main definitions

* `Cslib.Circuits.Formula.restrictAt`: restrict a De Morgan formula by fixing one input to a
  Boolean constant.
* `Cslib.Circuits.Formula.IsLeafMinimal`: formulas whose leaf size is the least among all formulas
  computing the same function.

## Main results

* `Cslib.Circuits.Formula.IsLeafMinimal.leafSize_restrictAt_false_add_true_le`: fixing input `i` to
  `false` and `true` in a leaf-minimal formula that is not a single `i`-leaf gives
  `L(F↾(i = 0)) + L(F↾(i = 1)) + 3 ℓ_i(F) ≤ 2 L(F)`.
* `Cslib.Circuits.Boolean.sum_formulaSize_restrict_update_le`: summing over `s` free inputs bounds
  restricted formula sizes by `(2 s - 3) L(f↾ρ)` when `L(f↾ρ) ≠ 1` (and `2 s - 2` when `L = 1`).
* `Cslib.Circuits.Boolean.exists_extensions_formulaSize_sq_mul_pow_three_le`,
  `Cslib.Circuits.Boolean.exists_withFree_formulaSize_sq_mul_pow_three_le`: Subbotovskaya's
  shrinkage lemma for `k` surviving free inputs.
* `Cslib.Circuits.Boolean.pow_three_le_formulaSize_parity_sq`,
  `Cslib.Circuits.Boolean.pow_three_le_leafSize_sq_of_computes_parity`: Subbotovskaya's
  `n ^ (3 / 2)` formula leaf-size lower bound for parity.
* `Cslib.Circuits.Boolean.sum_extensions_formulaSize_sub_card_sq_le`,
  `Cslib.Circuits.Boolean.exists_mem_formulaSize_sub_sq_le`: average shrinkage over all extensions
  leaving `k` inputs free, and existence of a small restriction inside any dense subset.

## References

* [B. A. Subbotovskaya, *Realizations of Linear Functions by Formulas Using `∨`, `&`, `-`*
  ][Subbotovskaya1961]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits

open Boolean BitString Finset Function

variable {n : ℕ}

namespace Formula

/-! ### Restricting a single input -/

/-- Restrict a De Morgan formula by fixing input `i` to `b` and leaving all other inputs free. -/
def restrictAt (i : Fin n) (b : Bool) (F : Formula signature n) : Formula signature n :=
  F.restrict (update PartialAssignment.empty i (some b))

/-- Evaluating `F.restrictAt i b` at `x` equals evaluating `F` at `update x i b`. -/
@[simp] theorem eval_restrictAt (i : Fin n) (b : Bool) (F : Formula signature n)
    (x : BitString n) :
    (F.restrictAt i b).eval interpretation x = F.eval interpretation (update x i b) := by
  simp [restrictAt]

theorem leafSize_restrictAt_add_leafSizeIn_le (F : Formula signature n) (i : Fin n)
    (b : Bool) :
    (F.restrictAt i b).leafSize + F.leafSizeIn {i} ≤ F.leafSize :=
  leafSize_restrict_update_le F i b

/-- Restricting a constant formula `const c` at input `i` leaves it unchanged. -/
@[simp] theorem restrictAt_const (i : Fin n) (b c : Bool) :
    (const c : Formula signature n).restrictAt i b = const c :=
  rfl

/-- Restricting a negation at input `i` applies `mkNot` to the restricted argument. -/
@[simp] theorem restrictAt_not (i : Fin n) (b : Bool) (F : Formula signature n) :
    F.not.restrictAt i b = mkNot (F.restrictAt i b) :=
  rfl

/-- Restricting a conjunction at input `i` applies `mkAnd` to the restricted arguments. -/
@[simp] theorem restrictAt_and (i : Fin n) (b : Bool) (F G : Formula signature n) :
    (F.and G).restrictAt i b = mkAnd (F.restrictAt i b) (G.restrictAt i b) :=
  rfl

/-- Restricting a disjunction at input `i` applies `mkOr` to the restricted arguments. -/
@[simp] theorem restrictAt_or (i : Fin n) (b : Bool) (F G : Formula signature n) :
    (F.or G).restrictAt i b = mkOr (F.restrictAt i b) (G.restrictAt i b) :=
  rfl

/-- Restricting `input i` at input `i` to `b` yields `const b`. -/
theorem restrictAt_input_self (i : Fin n) (b : Bool) :
    (input i : Formula signature n).restrictAt i b = const b := by
  simp [restrictAt]

theorem restrictAt_input_of_ne {i j : Fin n} (h : j ≠ i) (b : Bool) :
    (input j : Formula signature n).restrictAt i b = input j := by
  simp [restrictAt, h]

/-! ### Leaf-minimal formulas -/

/-- A De Morgan formula is *leaf-minimal* when no formula with fewer leaves computes the same
Boolean function. -/
def IsLeafMinimal (F : Formula signature n) : Prop :=
  ∀ G : Formula signature n, G.Computes interpretation (F.eval interpretation) →
    F.leafSize ≤ G.leafSize

/-- A formula is leaf-minimal exactly when its leaf size equals the formula size of the function it
computes. -/
theorem isLeafMinimal_iff_leafSize_eq_formulaSize {F : Formula signature n} :
    F.IsLeafMinimal ↔ F.leafSize = formulaSize (F.eval interpretation) :=
  ⟨fun h => le_antisymm (le_formulaSize_iff.2 h) (formulaSize_le fun _ => rfl),
    fun h _ hG => h ▸ formulaSize_le hG⟩

/-- Every argument of a leaf-minimal gate is leaf-minimal. -/
theorem IsLeafMinimal.arg {op : Op} {args : Fin (signature.Arity op) → Formula signature n}
    (hF : (gate op args).IsLeafMinimal) (j : Fin (signature.Arity op)) :
    (args j).IsLeafMinimal := by
  intro G hG
  have hle := hF (gate op (update args j G)) fun x => by
    simp only [eval_gate]
    congr 1 with k
    by_cases hk : k = j <;> simp [hk, hG x]
  simp only [leafSize_gate] at hle
  rw [← add_sum_erase univ (fun k => (args k).leafSize) (mem_univ j),
    ← add_sum_erase univ (fun k => (update args j G k).leafSize) (mem_univ j), update_self,
    sum_congr rfl fun k hk => congrArg leafSize
      (update_of_ne (β := fun _ => Formula signature n) (ne_of_mem_erase hk) G args)] at hle
  omega

theorem IsLeafMinimal.of_not {F : Formula signature n} (h : F.not.IsLeafMinimal) :
    F.IsLeafMinimal :=
  h.arg 0

theorem IsLeafMinimal.left_of_and {F G : Formula signature n}
    (h : (F.and G).IsLeafMinimal) :
    F.IsLeafMinimal :=
  h.arg 0

theorem IsLeafMinimal.right_of_and {F G : Formula signature n}
    (h : (F.and G).IsLeafMinimal) :
    G.IsLeafMinimal :=
  h.arg 1

theorem IsLeafMinimal.left_of_or {F G : Formula signature n} (h : (F.or G).IsLeafMinimal) :
    F.IsLeafMinimal :=
  h.arg 0

theorem IsLeafMinimal.right_of_or {F G : Formula signature n} (h : (F.or G).IsLeafMinimal) :
    G.IsLeafMinimal :=
  h.arg 1

/-! ### Single-step shrinkage -/

/-- A leaf-minimal formula with one leaf, at input `i`, restricts to `const a` at one value of `i`
and to `const (!a)` at the other. -/
private theorem exists_restrictAt_eq_const_of_leafSize_eq_one {G : Formula signature n}
    (hG : G.IsLeafMinimal) {i : Fin n} (hGL : G.leafSize = 1) (hGi : G.leafSizeIn {i} = 1)
    (a : Bool) :
    ∃ b₀ : Bool, G.restrictAt i b₀ = const a ∧ G.restrictAt i (!b₀) = const (!a) ∧
      ∀ x, G.eval interpretation x = if x i = b₀ then a else !a := by
  have hconst (b : Bool) : ∃ c, G.restrictAt i b = const c :=
    exists_restrict_eq_const (F := G) (update PartialAssignment.empty i (some b)) <|
      Nat.eq_zero_of_le_zero <| Nat.le_of_add_le_add_right (b := 1) <|
        (hGi ▸ leafSize_restrictAt_add_leafSizeIn_le G i b).trans_eq hGL
  obtain ⟨c₀, hc₀⟩ := hconst false
  obtain ⟨c₁, hc₁⟩ := hconst true
  have heval (x : BitString n) : G.eval interpretation x = if x i then c₁ else c₀ := by
    conv_lhs => rw [← update_eq_self i x, ← eval_restrictAt]
    cases x i <;> simp [hc₀, hc₁]
  have hne : c₀ ≠ c₁ := fun h =>
    absurd (hG (const c₀) fun x => by simp [heval, h]) (by simp [hGL])
  cases c₀ <;> cases c₁ <;> cases a <;> try contradiction
  all_goals
    first | exact ⟨false, hc₀, hc₁, fun x => by cases hx : x i <;> simp [heval, hx]⟩
          | exact ⟨true, hc₁, hc₀, fun x => by cases hx : x i <;> simp [heval, hx]⟩

private def binOp (isOr : Bool) (G H : Formula signature n) : Formula signature n :=
  if isOr then G.or H else G.and H

@[simp] private theorem leafSize_binOp (isOr : Bool) (G H : Formula signature n) :
    (binOp isOr G H).leafSize = G.leafSize + H.leafSize := by
  cases isOr <;> simp [binOp]

@[simp] private theorem leafSizeIn_binOp (isOr : Bool) (G H : Formula signature n)
    (Y : Finset (Fin n)) :
    (binOp isOr G H).leafSizeIn Y = G.leafSizeIn Y + H.leafSizeIn Y := by
  cases isOr <;> simp [binOp]

/-- Shrinkage at a binary gate `binOp isOr G H` when its left argument `G` has a single leaf at `i`:
the value of `i` making `G` annihilate the gate eliminates `H`, while the neutral value forces `H`
to have no leaf at `i` by leaf-minimality. -/
private theorem leafSize_restrictAt_binOp_of_unit (isOr : Bool) {G H : Formula signature n}
    {i : Fin n} (hF : (binOp isOr G H).IsLeafMinimal)
    (hGL : G.leafSize = 1) (hGi : G.leafSizeIn {i} = 1)
    (hnu : ¬ ((binOp isOr G H).leafSize = 1 ∧ (binOp isOr G H).leafSizeIn {i} = 1)) :
    ((binOp isOr G H).restrictAt i false).leafSize +
        ((binOp isOr G H).restrictAt i true).leafSize + 3 * (binOp isOr G H).leafSizeIn {i} ≤
      2 * (binOp isOr G H).leafSize := by
  obtain ⟨b₀, hb₀, hb₁, hevalG⟩ := exists_restrictAt_eq_const_of_leafSize_eq_one
    (by cases isOr <;> exact hF.arg 0) hGL hGi isOr
  have hle := hF (binOp isOr G (H.restrictAt i (!b₀))) fun x => by
    have hupd := update_eq_self i x
    cases hxi : x i <;> rw [hxi] at hupd <;> cases b₀ <;> cases isOr <;>
      simp [binOp, hevalG x, hxi, hupd]
  have hH := leafSize_restrictAt_add_leafSizeIn_le H i (!b₀)
  have hF₀ : ((binOp isOr G H).restrictAt i b₀).leafSize = 0 := by
    cases isOr <;> simp [binOp, hb₀]
  have hF₁ : ((binOp isOr G H).restrictAt i (!b₀)).leafSize = (H.restrictAt i (!b₀)).leafSize := by
    cases isOr <;> simp [binOp, hb₁]
  simp only [leafSize_binOp, leafSizeIn_binOp] at hle hnu ⊢
  cases b₀ <;> simp only [Bool.not_false, Bool.not_true] at hF₀ hF₁ hH hle <;> omega

/-- Single-variable shrinkage at a binary De Morgan gate (`binOp false = and`,
`binOp true = or`). -/
private theorem leafSize_restrictAt_binOp (isOr : Bool) {G H : Formula signature n} {i : Fin n}
    (hF : (binOp isOr G H).IsLeafMinimal)
    (hnu : ¬ ((binOp isOr G H).leafSize = 1 ∧ (binOp isOr G H).leafSizeIn {i} = 1))
    (ihG : ¬ (G.leafSize = 1 ∧ G.leafSizeIn {i} = 1) →
      (G.restrictAt i false).leafSize + (G.restrictAt i true).leafSize + 3 * G.leafSizeIn {i} ≤
        2 * G.leafSize)
    (ihH : ¬ (H.leafSize = 1 ∧ H.leafSizeIn {i} = 1) →
      (H.restrictAt i false).leafSize + (H.restrictAt i true).leafSize + 3 * H.leafSizeIn {i} ≤
        2 * H.leafSize) :
    ((binOp isOr G H).restrictAt i false).leafSize +
        ((binOp isOr G H).restrictAt i true).leafSize + 3 * (binOp isOr G H).leafSizeIn {i} ≤
      2 * (binOp isOr G H).leafSize := by
  by_cases hGu : G.leafSize = 1 ∧ G.leafSizeIn {i} = 1
  · exact leafSize_restrictAt_binOp_of_unit isOr hF hGu.1 hGu.2 hnu
  · by_cases hHu : H.leafSize = 1 ∧ H.leafSizeIn {i} = 1
    · have hF' : (binOp isOr H G).IsLeafMinimal := fun K hK => by
        simpa [Nat.add_comm] using hF K fun x =>
          (hK x).trans (by cases isOr <;> simp [binOp, Bool.and_comm, Bool.or_comm])
      have hcomm (b : Bool) :
          (binOp isOr G H).restrictAt i b = (binOp isOr H G).restrictAt i b := by
        obtain ⟨c, hc : H.restrictAt i b = const c⟩ :=
          exists_restrict_eq_const (F := H) (update PartialAssignment.empty i (some b)) <|
            Nat.eq_zero_of_le_zero <| Nat.le_of_add_le_add_right (b := 1) <|
              (hHu.2 ▸ leafSize_restrictAt_add_leafSizeIn_le H i b).trans_eq hHu.1
        cases isOr <;> cases c <;> simp [binOp, hc]
      simpa only [hcomm, leafSize_binOp, leafSizeIn_binOp, Nat.add_comm] using
        leafSize_restrictAt_binOp_of_unit isOr hF' hHu.1 hHu.2
          (by simpa only [leafSize_binOp, leafSizeIn_binOp, Nat.add_comm] using hnu)
    · have := ihG hGu
      have := ihH hHu
      have hm (b : Bool) : ((binOp isOr G H).restrictAt i b).leafSize ≤
          (G.restrictAt i b).leafSize + (H.restrictAt i b).leafSize := by
        cases isOr <;> first | exact leafSize_mkAnd_le _ _ | exact leafSize_mkOr_le _ _
      have := hm false
      have := hm true
      simp only [leafSize_binOp, leafSizeIn_binOp]; omega

/-- **Subbotovskaya's single-variable shrinkage** on a leaf-minimal formula: for every input `i`,
unless `F` has a single leaf and that leaf is at `i`, the restrictions of `F` fixing `i` to `false`
and `true` satisfy `L(F↾(i = 0)) + L(F↾(i = 1)) + 3 ℓ_i(F) ≤ 2 L(F)`. -/
theorem IsLeafMinimal.leafSize_restrictAt_false_add_true_le {F : Formula signature n}
    (hF : F.IsLeafMinimal) (i : Fin n) (hnu : ¬ (F.leafSize = 1 ∧ F.leafSizeIn {i} = 1)) :
    (F.restrictAt i false).leafSize + (F.restrictAt i true).leafSize + 3 * F.leafSizeIn {i} ≤
      2 * F.leafSize := by
  induction F with
  | input j =>
    rcases eq_or_ne j i with rfl | hj
    · exact absurd ⟨rfl, by simp⟩ hnu
    · simp [restrictAt_input_of_ne hj, hj]
  | gate op args ih =>
    cases op with
    | const c => simp [restrictAt, restrict]
    | not =>
      rw [gate_not_eq] at hF hnu ⊢
      simpa only [restrictAt_not, leafSize_mkNot, leafSize_not, leafSizeIn_not] using
        ih 0 hF.of_not (by simpa only [leafSize_not, leafSizeIn_not] using hnu)
    | and =>
      rw [gate_and_eq] at hF hnu ⊢
      exact leafSize_restrictAt_binOp false hF hnu (ih 0 hF.left_of_and) (ih 1 hF.right_of_and)
    | or =>
      rw [gate_or_eq] at hF hnu ⊢
      exact leafSize_restrictAt_binOp true hF hnu (ih 0 hF.left_of_or) (ih 1 hF.right_of_or)

end Formula

namespace Boolean

open Formula

variable {f : BooleanFunction n}

/-- Summed over the free inputs of `ρ`, the formula sizes after fixing one free input of `ρ`
satisfy Subbotovskaya's single-step shrinkage inequality:
- when `L(f↾ρ) ≠ 1`, the sum plus `3 L(f↾ρ)` is at most `2 |ρ.free| L(f↾ρ)`;
- when `L(f↾ρ) = 1`, some free input has the single leaf and fixing it reduces the formula size to
  `0`, while the other `|ρ.free| - 1` free inputs contribute at most `2` each. -/
theorem sum_formulaSize_restrict_update_le (f : BooleanFunction n)
    (ρ : PartialAssignment (Fin n)) :
    ∑ i ∈ ρ.free,
        (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) +
          formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true)))) +
        (if formulaSize (f ∘ ρ.fill) = 1 then 2 else 3 * formulaSize (f ∘ ρ.fill)) ≤
      2 * #ρ.free * formulaSize (f ∘ ρ.fill) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq (f ∘ ρ.fill)
  have hmin : F.IsLeafMinimal := isLeafMinimal_iff_leafSize_eq_formulaSize.2 ((funext hF).symm ▸ hL)
  have hS : F.leafSizeIn ρ.free = F.leafSize :=
    leafSizeIn_eq_leafSize_of_dependsOn (PartialAssignment.dependsOn_comp_fill_free f ρ) hF hL
  have hle_i {i : Fin n} (hi : i ∈ ρ.free) (b : Bool) :
      formulaSize (f ∘ PartialAssignment.fill (update ρ i (some b))) ≤
        (F.restrictAt i b).leafSize := by
    rw [← PartialAssignment.comp_fill_update_empty_of_mem_free hi]
    exact formulaSize_le fun x => by simp [hF (update x i b)]
  have hper (i : Fin n) (hi : i ∈ ρ.free) :
      formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) +
        formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true))) +
        (if F.leafSize = 1 then 2 else 3) * F.leafSizeIn {i} ≤ 2 * F.leafSize := by
    have := hle_i hi false
    have := hle_i hi true
    split_ifs with h1
    · have := leafSize_restrictAt_add_leafSizeIn_le F i false
      have := leafSize_restrictAt_add_leafSizeIn_le F i true
      omega
    · have := hmin.leafSize_restrictAt_false_add_true_le i fun h => h1 h.1
      omega
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, sum_leafSizeIn_singleton, hS, sum_const, smul_eq_mul, hL] at hsum
  split_ifs at hsum ⊢ with h1
  · simpa only [h1, mul_one, one_mul, mul_comm] using hsum
  · simpa only [mul_left_comm, mul_assoc] using hsum

/-- Uniform single-step shrinkage inequality valid for every formula size, including `1`:
the sum over all `2 |ρ.free|` single-variable extensions of `ρ` is at most
`(2 |ρ.free| - 3) L(f↾ρ) + 1`. -/
theorem sum_formulaSize_restrict_update_le_add_one (f : BooleanFunction n)
    (ρ : PartialAssignment (Fin n)) :
    ∑ i ∈ ρ.free,
        (formulaSize (f ∘ PartialAssignment.fill (update ρ i (some false))) +
          formulaSize (f ∘ PartialAssignment.fill (update ρ i (some true)))) ≤
      (2 * #ρ.free - 3) * formulaSize (f ∘ ρ.fill) + 1 := by
  have h := sum_formulaSize_restrict_update_le f ρ
  rw [Nat.sub_mul]
  split_ifs at h with h1 <;> omega

/-! ### Deterministic shrinkage and Subbotovskaya's parity lower bound -/

/-- Elementary cubic bound behind Subbotovskaya's `3 / 2` shrinkage exponent: for `s ≥ 2`,
`s (2 s - 3)² ≤ 4 (s - 1)³` (their difference is `3 s - 4 ≥ 2`). -/
private theorem mul_two_mul_sub_three_sq_le {s : ℕ} (hs : 2 ≤ s) :
    s * (2 * s - 3) ^ 2 ≤ 4 * (s - 1) ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  have h : (m + 2) * (2 * m + 1) ^ 2 + (3 * m + 2) = 4 * (m + 1) ^ 3 := by ring
  exact Nat.le_of_add_right_le h.le

/-- When `|ρ.free| ≥ 2`, fixing some free coordinate of `ρ` to a constant shrinks the formula size
so that `L' ^ 2 * s ^ 3 ≤ L ^ 2 * (s - 1) ^ 3` for `s = |ρ.free|`. -/
theorem exists_mem_free_formulaSize_sq_mul_pow_three_le (f : BooleanFunction n)
    {ρ : PartialAssignment (Fin n)} (hs : 2 ≤ #ρ.free) :
    ∃ i ∈ ρ.free, ∃ b : Bool,
      formulaSize (f ∘ PartialAssignment.fill (update ρ i (some b))) ^ 2 * (#ρ.free) ^ 3 ≤
        formulaSize (f ∘ ρ.fill) ^ 2 * (#ρ.free - 1) ^ 3 := by
  have hsum := sum_formulaSize_restrict_update_le f ρ
  let step (i : Fin n) (b : Bool) := formulaSize (f ∘ PartialAssignment.fill (update ρ i (some b)))
  change ∑ i ∈ ρ.free, (step i false + step i true) + _ ≤ _ at hsum
  set s := #ρ.free
  set L := formulaSize (f ∘ ρ.fill)
  by_cases hL1 : L = 1
  · simp only [hL1, ↓reduceIte, mul_one] at hsum
    obtain ⟨i, hi, hlt⟩ := exists_lt_of_sum_lt
      (show ∑ i ∈ ρ.free, (step i false + step i true) < ∑ _ ∈ ρ.free, 2 by
        simp only [sum_const, smul_eq_mul]; omega)
    by_cases h0 : step i false = 0
    · exact ⟨i, hi, false, by simp [show formulaSize _ = 0 from h0]⟩
    · exact ⟨i, hi, true, by simp [show formulaSize _ = 0 from (by omega : step i true = 0)]⟩
  · have hsum' : ∑ i ∈ ρ.free, (step i false + step i true) ≤ (2 * s - 3) * L := by
      simp only [hL1, ↓reduceIte] at hsum
      rw [Nat.sub_mul]
      omega
    obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le (card_pos.1 (by omega))
      (show ∑ i ∈ ρ.free, s * (step i false + step i true) ≤ ∑ _ ∈ ρ.free, (2 * s - 3) * L by
        simpa only [← mul_sum, sum_const, smul_eq_mul, s, mul_left_comm] using
          Nat.mul_le_mul_left s hsum')
    obtain ⟨b, hb⟩ : ∃ b, 2 * step i b ≤ step i false + step i true :=
      (le_total (step i false) (step i true)).elim
        (fun _ => ⟨false, by omega⟩) (fun _ => ⟨true, by omega⟩)
    have hb' : s * (2 * step i b) ≤ (2 * s - 3) * L := (Nat.mul_le_mul_left s hb).trans hle
    refine ⟨i, hi, b, Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)⟩
    calc 4 * (step i b ^ 2 * s ^ 3) = s * (s * (2 * step i b)) ^ 2 := by ring
      _ ≤ s * ((2 * s - 3) * L) ^ 2 := by gcongr
      _ = s * (2 * s - 3) ^ 2 * L ^ 2 := by ring
      _ ≤ 4 * (s - 1) ^ 3 * L ^ 2 := Nat.mul_le_mul_right _ (mul_two_mul_sub_three_sq_le hs)
      _ = 4 * (L ^ 2 * (s - 1) ^ 3) := by ring

/-- **Subbotovskaya's shrinkage lemma** for extensions of a partial assignment `ρ₀`: for every
`1 ≤ k ≤ |ρ₀.free|`, some extension `ρ` of `ρ₀` with `k` free inputs satisfies
`L(f↾ρ) ^ 2 * |ρ₀.free| ^ 3 ≤ L(f↾ρ₀) ^ 2 * k ^ 3`. -/
theorem exists_extensions_formulaSize_sq_mul_pow_three_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free) :
    ∃ ρ ∈ ρ₀.extensions k,
      formulaSize (f ∘ ρ.fill) ^ 2 * (#ρ₀.free) ^ 3 ≤
        formulaSize (f ∘ ρ₀.fill) ^ 2 * k ^ 3 := by
  obtain ⟨d, hd⟩ : ∃ d, #ρ₀.free = k + d := ⟨#ρ₀.free - k, by omega⟩
  induction d generalizing ρ₀ with
  | zero =>
    exact ⟨ρ₀, PartialAssignment.mem_extensions.2 ⟨.refl ρ₀, by omega⟩, by rw [hd, Nat.add_zero]⟩
  | succ d ih =>
    obtain ⟨i, hi, b, hstep⟩ :=
      exists_mem_free_formulaSize_sq_mul_pow_three_le f (ρ := ρ₀) (by omega)
    let ρ₁ : PartialAssignment (Fin n) := update ρ₀ i (some b)
    have hfree₁ : #ρ₁.free = k + d := by
      simp only [ρ₁, PartialAssignment.free_update, card_erase_of_mem hi]; omega
    obtain ⟨ρ, hρ, hih⟩ := ih ρ₁ (by omega) hfree₁
    obtain ⟨hext₁, hfree⟩ := PartialAssignment.mem_extensions.1 hρ
    refine ⟨ρ, PartialAssignment.mem_extensions.2
      ⟨hext₁.trans ((PartialAssignment.Extends.refl ρ₀).update_some hi b), hfree⟩, ?_⟩
    have h1 : #ρ₀.free - 1 = #ρ₁.free := by omega
    exact Nat.le_of_mul_le_mul_right
      ((mul_right_comm _ _ _).trans_le <| (Nat.mul_le_mul_right _ hih).trans <|
        (mul_right_comm _ _ _).trans_le <| (Nat.mul_le_mul_right _ (h1 ▸ hstep)).trans_eq <|
          mul_right_comm _ _ _) (Nat.pow_pos (by omega))

/-- **Subbotovskaya's shrinkage lemma**: for every Boolean function `f` on `n` bits and every
`1 ≤ k ≤ n`, some partial assignment `ρ` leaving `k` inputs free satisfies
`L(f↾ρ) ^ 2 * n ^ 3 ≤ L(f) ^ 2 * k ^ 3`. -/
theorem exists_withFree_formulaSize_sq_mul_pow_three_le (f : BooleanFunction n) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ∃ ρ ∈ PartialAssignment.withFree (Fin n) k,
      formulaSize (f ∘ ρ.fill) ^ 2 * n ^ 3 ≤ formulaSize f ^ 2 * k ^ 3 := by
  obtain ⟨ρ, hρ, hle⟩ :=
    exists_extensions_formulaSize_sq_mul_pow_three_le f .empty hk1 (by simpa using hk)
  exact ⟨ρ, hρ, by rwa [PartialAssignment.free_empty, card_univ, Fintype.card_fin] at hle⟩

/-- **Subbotovskaya's parity lower bound**: the formula size of `parity n` is at least
`n ^ (3 / 2)`, stated as `n ^ 3 ≤ L(parity n) ^ 2` [Subbotovskaya1961],
[Jukna, Section 6.3][Jukna2012]. -/
theorem pow_three_le_formulaSize_parity_sq (n : ℕ) :
    n ^ 3 ≤ formulaSize (parity n) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨ρ, hρ, hle⟩ := exists_withFree_formulaSize_sq_mul_pow_three_le (parity n) le_rfl hn
    obtain ⟨i, hi⟩ := card_pos.1 (PartialAssignment.mem_withFree.1 hρ ▸ Nat.one_pos)
    have hpos : 1 ≤ formulaSize (parity n ∘ ρ.fill) := Nat.pos_of_ne_zero fun h0 => by
      obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (parity n ∘ ρ.fill)
      have hconst := eval_eq_of_leafSize_eq_zero (hFL.trans h0) interpretation
        (fun _ => false) (update (fun _ => false) i true)
      have hflip := parity_update_not (ρ.fill fun _ => false) i
      rw [hF, hF] at hconst
      simp only [comp_apply, PartialAssignment.fill_update_of_eq_none
        (PartialAssignment.mem_free.1 hi), PartialAssignment.fill_of_eq_none
        (PartialAssignment.mem_free.1 hi), Bool.not_false] at hconst hflip
      exact Bool.self_ne_not _ (hconst.trans hflip)
    simpa only [one_pow, mul_one, one_mul] using
      (Nat.mul_le_mul_right (n ^ 3) (Nat.one_le_pow 2 _ hpos)).trans hle

/-- **Subbotovskaya's parity lower bound** for De Morgan formulas: every formula computing
`parity n` has leaf size `L` satisfying `n ^ 3 ≤ L ^ 2`. -/
theorem pow_three_le_leafSize_sq_of_computes_parity {F : Formula signature n}
    (hF : F.Computes interpretation (parity n)) :
    n ^ 3 ≤ F.leafSize ^ 2 :=
  (pow_three_le_formulaSize_parity_sq n).trans (Nat.pow_le_pow_left (formulaSize_le hF) 2)

/-! ### Average shrinkage over random restrictions -/

/-- **Subbotovskaya's average shrinkage** over all extensions of `ρ₀` with `k` free inputs:
for `1 ≤ k ≤ |ρ₀.free|`, the sum `S_k = ∑ ρ ∈ ρ₀.extensions k, L(f↾ρ)` and the count
`N_k = |ρ₀.extensions k|` satisfy
`(S_k - N_k) ^ 2 * |ρ₀.free| ^ 3 ≤ L(f↾ρ₀) ^ 2 * k ^ 3 * N_k ^ 2`. -/
theorem sum_extensions_formulaSize_sub_card_sq_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free) :
    (∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) - #(ρ₀.extensions k)) ^ 2 *
        (#ρ₀.free) ^ 3 ≤
      formulaSize (f ∘ ρ₀.fill) ^ 2 * k ^ 3 * #(ρ₀.extensions k) ^ 2 := by
  set s := #ρ₀.free
  set L₀ := formulaSize (f ∘ ρ₀.fill)
  obtain ⟨d, hd⟩ : ∃ d, k + d = s := ⟨s - k, by omega⟩
  induction d generalizing k with
  | zero =>
    obtain rfl : k = s := by omega
    have hexts : ρ₀.extensions s = {ρ₀} := (eq_of_subset_of_card_le
      (singleton_subset_iff.2 (PartialAssignment.mem_extensions.2 ⟨.refl ρ₀, rfl⟩))
      (by simp [PartialAssignment.card_extensions])).symm
    rw [hexts, sum_singleton, card_singleton, one_pow, mul_one]
    exact Nat.mul_le_mul_right (s ^ 3) (Nat.pow_le_pow_left (Nat.sub_le L₀ 1) 2)
  | succ d ih =>
    set t := k + 1
    have hih := ih (k := t) (by omega) (by omega) (by omega)
    set S_t := ∑ ρ ∈ ρ₀.extensions t, formulaSize (f ∘ ρ.fill)
    set N_t := #(ρ₀.extensions t)
    set S_k := ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill)
    set N_k := #(ρ₀.extensions k)
    have hstep_rec : (s - k) * S_k ≤ (2 * t - 3) * S_t + N_t := by
      dsimp only [S_k]
      rw [← Nat.add_sub_cancel k 1, ← PartialAssignment.sum_extensions_update ρ₀
        (by omega : 1 ≤ t) (fun ρ => formulaSize (f ∘ ρ.fill))]
      refine (sum_le_sum fun ρ hρ => (sum_formulaSize_restrict_update_le_add_one f ρ).trans_eq <|
        by rw [(PartialAssignment.mem_extensions.1 hρ).2]).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
    have hcard_rec : (s - k) * N_k = 2 * t * N_t := by
      simpa [t] using PartialAssignment.mul_card_extensions_sub_one ρ₀ (by omega : 1 ≤ t)
    have hsub_rec : (s - k) * (S_k - N_k) ≤ (2 * t - 3) * (S_t - N_t) := by
      have : (2 * t - 3 + 1) * N_t ≤ 2 * t * N_t := Nat.mul_le_mul_right N_t (by omega)
      simp only [Nat.mul_sub, hcard_rec, Nat.add_mul, one_mul] at this ⊢; omega
    have hpoly : t * (2 * t - 3) ^ 2 ≤ 4 * k ^ 3 :=
      mul_two_mul_sub_three_sq_le (by omega : 2 ≤ t)
    have hsk : 0 < s - k := by omega
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 * t ^ 3 * (s - k) ^ 2)
    calc (S_k - N_k) ^ 2 * s ^ 3 * (4 * t ^ 3 * (s - k) ^ 2)
        = 4 * t ^ 3 * s ^ 3 * ((s - k) * (S_k - N_k)) ^ 2 := by ring
      _ ≤ 4 * t ^ 3 * s ^ 3 * ((2 * t - 3) * (S_t - N_t)) ^ 2 := by gcongr
      _ = 4 * t ^ 3 * (2 * t - 3) ^ 2 * ((S_t - N_t) ^ 2 * s ^ 3) := by ring
      _ ≤ 4 * t ^ 3 * (2 * t - 3) ^ 2 * (L₀ ^ 2 * t ^ 3 * N_t ^ 2) := by gcongr
      _ = t * (2 * t - 3) ^ 2 * (L₀ ^ 2 * t ^ 3 * (2 * t * N_t) ^ 2) := by ring
      _ ≤ 4 * k ^ 3 * (L₀ ^ 2 * t ^ 3 * (2 * t * N_t) ^ 2) := by gcongr
      _ = 4 * k ^ 3 * (L₀ ^ 2 * t ^ 3 * ((s - k) * N_k) ^ 2) := by rw [← hcard_rec]
      _ = L₀ ^ 2 * k ^ 3 * N_k ^ 2 * (4 * t ^ 3 * (s - k) ^ 2) := by ring

/-- If a subset `A ⊆ ρ₀.extensions k` has at least half the extensions
(`|ρ₀.extensions k| ≤ 2 |A|`), then some `ρ ∈ A` has formula size bounded by Subbotovskaya's
shrinkage: `(L(f↾ρ) - 2 k) ^ 2 * |ρ₀.free| ^ 3 ≤ 4 * L(f↾ρ₀) ^ 2 * k ^ 3`. -/
theorem exists_mem_formulaSize_sub_sq_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free)
    {A : Finset (PartialAssignment (Fin n))} (hAsub : A ⊆ ρ₀.extensions k)
    (hAcard : #(ρ₀.extensions k) ≤ 2 * #A) :
    ∃ ρ ∈ A,
      (formulaSize (f ∘ ρ.fill) - 2 * k) ^ 2 * (#ρ₀.free) ^ 3 ≤
        4 * formulaSize (f ∘ ρ₀.fill) ^ 2 * k ^ 3 := by
  set N_k := #(ρ₀.extensions k)
  have hNk_pos : 0 < N_k := Nat.lt_of_lt_of_eq
    (Nat.mul_pos (Nat.choose_pos hk) (by positivity)) (PartialAssignment.card_extensions ρ₀ k).symm
  obtain ⟨ρ, hρA, hmin⟩ := exists_min_image A (fun ρ => formulaSize (f ∘ ρ.fill))
    (card_pos.1 (by omega))
  refine ⟨ρ, hρA, Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < N_k ^ 2)⟩
  set L' := formulaSize (f ∘ ρ.fill)
  set S_k := ∑ ρ' ∈ ρ₀.extensions k, formulaSize (f ∘ ρ'.fill)
  have h2 : (L' - 2 * k) * N_k ≤ 2 * (S_k - N_k) := by
    have hLN : N_k * L' ≤ 2 * S_k := (Nat.mul_le_mul_right L' hAcard).trans <|
      (mul_assoc 2 #A L').trans_le <| Nat.mul_le_mul_left 2 <|
        (by simpa using sum_le_sum hmin : #A * L' ≤ _).trans (sum_le_sum_of_subset hAsub)
    have h2k : 2 * N_k ≤ 2 * k * N_k := Nat.mul_le_mul_right N_k (by omega)
    simp only [Nat.sub_mul, Nat.mul_sub, mul_comm L' N_k]; omega
  calc (L' - 2 * k) ^ 2 * (#ρ₀.free) ^ 3 * N_k ^ 2
      = ((L' - 2 * k) * N_k) ^ 2 * (#ρ₀.free) ^ 3 := by ring
    _ ≤ (2 * (S_k - N_k)) ^ 2 * (#ρ₀.free) ^ 3 := by gcongr
    _ = 4 * ((S_k - N_k) ^ 2 * (#ρ₀.free) ^ 3) := by ring
    _ ≤ 4 * (formulaSize (f ∘ ρ₀.fill) ^ 2 * k ^ 3 * N_k ^ 2) :=
        Nat.mul_le_mul_left 4 (sum_extensions_formulaSize_sub_card_sq_le f ρ₀ hk1 hk)
    _ = 4 * formulaSize (f ∘ ρ₀.fill) ^ 2 * k ^ 3 * N_k ^ 2 := by ring

end Boolean

end Cslib.Circuits
