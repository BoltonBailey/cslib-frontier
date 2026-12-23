/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.Positivity

/-!
# Redundancy of codes for the natural numbers and Markov's prefix codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, p. 590] consider an injective
mapping `κ : ℕ₀ → X*` with `|κ(i)| ≤ |κ(i + 1)|` (an *injective, length-monotonic mapping*),
write `K_κ = κ(ℕ₀)`, and call `ϱ_κ(i) = |κ(i)| - ⌊log_r i⌋ - 1` the *redundancy* of `κ`, where
`|X| = r > 1`: it measures how many more letters `κ` uses for `i` than the base-`r` positional
representation of `i`. Theorem 11.5 (pp. 590–591) states asymptotic bounds on `ϱ_κ` for prefix
codes, overlap-free prefix codes and solid codes `K_κ`, citing Levenshtein and Markov; the
chapter proves none of them. On p. 591 it describes Markov's construction used for
Theorem 11.5(2): over `X = {0, 1}`, for `n ∈ ℕ`,
`K(0, n) = {0}`, `K(i, n) = ⋃_{j₁ + ⋯ + jₙ = i - 1} 1 K(j₁, n) ⋯ K(jₙ, n)` for `i > 0`, and
`K(n) = ⋃ᵢ K(i, n)`; it states that `K(n)` is a prefix code and that every word of `K(i, n)` has
length `n i + 1` and contains `i` occurrences of `1`.

This module defines the redundancy (`Cslib.Language.redundancy`) and proves:

* the chapter's codomain claim "`ϱ_κ` maps `ℕ` into `ℕ`" for prefix codes: if `κ` is injective
  and length-monotonic and `K_κ` is prefix-free, then `0 ≤ ϱ_κ(i)`
  (`Cslib.Language.redundancy_nonneg`, by Kraft's inequality);
* the stated properties of Markov's languages: the word lengths and letter counts
  (`Cslib.Language.MarkovLayer.length_eq`, `Cslib.Language.MarkovLayer.count_true`),
  that `K(n)` is a prefix code (`Cslib.Language.isPrefixFree_markovCode`), and that `K(n)` is
  overlap-free (`Cslib.Language.isOverlapFree_markovCode`), as Theorem 11.5(2) requires of
  `K_κ = K(2)`.

The proofs use the weight that counts `n - 1` for each `1` and `-1` for each `0`: a word of
`K(n)` has weight `-1`, and each of its proper prefixes has nonnegative weight.

The source's `ϱ_κ` maps `ℕ` into `ℕ`; in general it can be negative (`κ(0) = λ`, `κ(1) = 0`,
`κ(2) = 1` gives `ϱ_κ(2) = -1`), so the Lean redundancy is integer-valued. The source leaves
`ϱ_κ(0)` undefined; Lean's `Nat.log r 0 = 0` gives `ϱ_κ(0) = |κ(0)| - 1`. The alphabet
`{0, 1}` of Markov's construction is `Bool`, with `false` for `0` and `true` for `1`.

## Main definitions

* `Cslib.Language.redundancy`: the redundancy `ϱ_κ`.
* `Cslib.Language.MarkovLayer`, `Cslib.Language.markovCode`: the languages `K(i, n)` and `K(n)`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

section Redundancy

variable {α : Type*} [Fintype α]

/-- [JurgensenKonstantinidis1997, p. 590]: the *redundancy* `ϱ_κ(i) = |κ(i)| - ⌊log_r i⌋ - 1` of
a mapping `κ : ℕ → X*`, where `r = |X|`. The source defines it for `i ≥ 1` and with values in
`ℕ`; here it is integer-valued and `ϱ_κ(0) = |κ(0)| - 1`. -/
def redundancy (κ : ℕ → List α) (i : ℕ) : ℤ :=
  (κ i).length - Nat.log (Fintype.card α) i - 1

/-- [JurgensenKonstantinidis1997, p. 590]: the redundancy of an injective, length-monotonic
mapping `κ` whose image `K_κ` is a prefix code is nonnegative. Without the prefix condition this
fails (`κ(0) = λ`, `κ(1) = 0`, `κ(2) = 1`). -/
theorem redundancy_nonneg {κ : ℕ → List α} (hinj : Function.Injective κ)
    (hmono : Monotone fun i => (κ i).length) (hκ : IsPrefixFree (Set.range κ)) (i : ℕ) :
    0 ≤ redundancy κ i := by
  classical
  have hne : κ i ≠ [] := fun h =>
    absurd (hinj (hκ _ ⟨i, rfl⟩ _ ⟨i + 1, rfl⟩ (h ▸ List.nil_prefix))) (by omega)
  have : Nonempty α := by
    obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨a⟩
  have hlt : i < Fintype.card α ^ (κ i).length := by
    let S := (Finset.range (i + 1)).image κ
    have hS : IsPrefixFree (S : Set (List α)) := hκ.anti (by simp [S])
    have hcard : S.card = i + 1 := Finset.card_image_of_injective _ hinj |>.trans (by simp)
    have hr : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
    have hle : ∑ _w ∈ S, (1 / (Fintype.card α : ℝ)) ^ (κ i).length ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun w hw => ?_) hS.finsetSum_one_div_card_pow_length_le_one
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      exact pow_le_pow_of_le_one (by positivity) (by simpa using inv_le_one_of_one_le₀ hr)
        (hmono (by simpa [Nat.lt_succ_iff] using hj))
    rw [Finset.sum_const, hcard, nsmul_eq_mul, one_div, inv_pow,
      mul_inv_le_iff₀ (by positivity), one_mul] at hle
    exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast hle)
  have hlog : Nat.log (Fintype.card α) i < (κ i).length := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using List.length_pos_of_ne_nil hne
    · exact Nat.log_lt_of_lt_pow hi.ne' hlt
  simp only [redundancy]
  omega

end Redundancy

section Markov

/-- [JurgensenKonstantinidis1997, p. 591], after Markov: `MarkovLayer n i w` says that `w`
belongs to the language `K(i, n)` over `{0, 1}` (`false` for `0`, `true` for `1`), given by
`K(0, n) = {0}` and `K(i, n) = ⋃_{j₁ + ⋯ + jₙ = i - 1} 1 K(j₁, n) ⋯ K(jₙ, n)` for `i > 0`. -/
inductive MarkovLayer (n : ℕ) : ℕ → List Bool → Prop
  /-- `K(0, n) = {0}`. -/
  | zero : MarkovLayer n 0 [false]
  /-- `1 w₁ ⋯ wₙ ∈ K(j₁ + ⋯ + jₙ + 1, n)` whenever `wₖ ∈ K(jₖ, n)` for every `k`. -/
  | cons (j : Fin n → ℕ) (w : Fin n → List Bool) (hw : ∀ k, MarkovLayer n (j k) (w k)) :
      MarkovLayer n (∑ k, j k + 1) (true :: (List.ofFn w).flatten)

/-- [JurgensenKonstantinidis1997, p. 591]: Markov's language `K(n) = ⋃ᵢ K(i, n)`. -/
def markovCode (n : ℕ) : Set (List Bool) :=
  {w | ∃ i, MarkovLayer n i w}

/-- The weight of a word: `n - 1` for each `1`, and `-1` for each `0`. -/
private def weight (n : ℕ) (w : List Bool) : ℤ :=
  (w.map fun b => if b then (n : ℤ) - 1 else -1).sum

private theorem weight_append (n : ℕ) (u v : List Bool) :
    weight n (u ++ v) = weight n u + weight n v := by
  simp [weight]

/-- A word of weight `-1` all of whose proper prefixes have nonnegative weight. -/
private def IsBalanced (n : ℕ) (w : List Bool) : Prop :=
  weight n w = -1 ∧ ∀ p t, t ≠ [] → p ++ t = w → 0 ≤ weight n p

/-- A concatenation of `m` balanced words has weight `-m`, and its proper prefixes have weight at
least `1 - m`. -/
private theorem isBalanced_flatten {n : ℕ} :
    ∀ ws : List (List Bool), (∀ w ∈ ws, IsBalanced n w) →
      weight n ws.flatten = -ws.length ∧
        ∀ p t, t ≠ [] → p ++ t = ws.flatten → 1 - (ws.length : ℤ) ≤ weight n p
  | [], _ => ⟨by simp [weight], fun p t ht h => absurd (List.append_eq_nil_iff.1 h).2 ht⟩
  | w :: ws, h => by
    obtain ⟨hw, hwp⟩ := h w (by simp)
    obtain ⟨ih, ihp⟩ := isBalanced_flatten ws fun v hv => h v (by simp [hv])
    refine ⟨by simp [weight_append, hw, ih], fun p t ht hpt => ?_⟩
    rw [List.flatten_cons, List.append_eq_append_iff] at hpt
    rcases hpt with ⟨a, rfl, rfl⟩ | ⟨c, rfl, hc⟩
    · by_cases ha : a = []
      · subst ha
        have : ws ≠ [] := by rintro rfl; simp at ht
        have := List.length_pos_of_ne_nil this
        simp only [List.append_nil] at hw
        simp only [List.length_cons, hw]
        omega
      · have := hwp p a ha rfl
        simp only [List.length_cons]
        omega
    · have := ihp c t ht hc.symm
      simp only [weight_append, hw, List.length_cons]
      omega

private theorem isBalanced_of_mem {n i : ℕ} {w : List Bool} (h : MarkovLayer n i w) :
    IsBalanced n w := by
  induction h with
  | zero =>
    refine ⟨by simp [weight], fun p t ht hpt => ?_⟩
    obtain rfl : p = [] := by
      rcases p with _ | ⟨b, p⟩
      · rfl
      · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hpt
        exact absurd hpt.2.2 ht
    simp [weight]
  | cons j w hw ih =>
    obtain ⟨hf, hfp⟩ := isBalanced_flatten (n := n) (List.ofFn w) (by simpa using ih)
    simp only [List.length_ofFn] at hf hfp
    have h1 : weight n [true] = n - 1 := by simp [weight]
    refine ⟨by rw [← List.singleton_append, weight_append, h1, hf]; ring, fun p t ht hpt => ?_⟩
    rcases p with _ | ⟨b, p⟩
    · simp [weight]
    · simp only [List.cons_append, List.cons.injEq] at hpt
      obtain ⟨rfl, hpt⟩ := hpt
      have := hfp p t ht hpt
      rw [← List.singleton_append, weight_append, h1]
      omega

/-- [JurgensenKonstantinidis1997, p. 591]: every word of `K(i, n)` has length `n i + 1`. -/
theorem MarkovLayer.length_eq {n i : ℕ} {w : List Bool} (h : MarkovLayer n i w) :
    w.length = n * i + 1 := by
  induction h with
  | zero => simp
  | cons j w hw ih =>
    simp only [List.length_cons, List.length_flatten, List.map_ofFn, Function.comp_def, ih,
      List.sum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring

/-- [JurgensenKonstantinidis1997, p. 591]: every word of `K(i, n)` contains `i` occurrences of
`1`. -/
theorem MarkovLayer.count_true {n i : ℕ} {w : List Bool} (h : MarkovLayer n i w) :
    w.count true = i := by
  induction h with
  | zero => simp
  | cons j w hw ih =>
    simp [List.count_flatten, List.map_ofFn, Function.comp_def, ih, List.sum_ofFn]

private theorem isBalanced_of_mem_markovCode {n : ℕ} {w : List Bool}
    (h : w ∈ markovCode n) : IsBalanced n w := by
  obtain ⟨i, hi⟩ := h
  exact isBalanced_of_mem hi

/-- [JurgensenKonstantinidis1997, p. 591]: Markov's language `K(n)` is a prefix code. -/
theorem isPrefixFree_markovCode (n : ℕ) : IsPrefixFree (markovCode n) := by
  intro x hx y hy ⟨t, hxy⟩
  by_cases ht : t = []
  · simpa [ht] using hxy
  · have := (isBalanced_of_mem_markovCode hy).2 x t ht hxy
    have := (isBalanced_of_mem_markovCode hx).1
    omega

/-- Markov's language `K(n)` is overlap-free; with `isPrefixFree_markovCode` this gives
`K(2) ∈ L_p ∩ L_ol-free`, as used for Theorem 11.5(2) of [JurgensenKonstantinidis1997, p. 591]. -/
theorem isOverlapFree_markovCode (n : ℕ) : IsOverlapFree (markovCode n) := by
  intro u₁ u₂ u₃ _ h₂ h₃ hu hv
  obtain ⟨hw, hwp⟩ := isBalanced_of_mem_markovCode hu
  have h₁ := hwp u₁ u₂ h₂ rfl
  have h₂' := (isBalanced_of_mem_markovCode hv).2 u₂ u₃ h₃ rfl
  rw [weight_append] at hw
  omega

/-- The unary code `i ↦ 1ⁱ0` enumerates `K(1)`. -/
private theorem markovLayer_one_unary (i : ℕ) :
    MarkovLayer 1 i (List.replicate i true ++ [false]) := by
  induction i with
  | zero => exact .zero
  | succ i ih =>
    simpa [List.replicate_succ] using MarkovLayer.cons (n := 1) (fun _ => i) _ fun _ => ih

/- Non-vacuity of `redundancy_nonneg`: the unary code `i ↦ 1ⁱ0` is injective, length-monotonic,
and a prefix code. -/
private example :
    Function.Injective (fun i => List.replicate i true ++ [false]) ∧
      Monotone (fun i => (List.replicate i true ++ [false]).length) ∧
      IsPrefixFree (Set.range fun i => List.replicate i true ++ [false]) := by
  refine ⟨fun a b h => by simpa using congrArg List.length h, fun a b h => by simpa using h,
    (isPrefixFree_markovCode 1).anti ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i, markovLayer_one_unary i⟩

/- Without the prefix condition the redundancy can be negative: `κ(0) = λ`, `κ(1) = 0`,
`κ(i) = 1^(i-1)` for `i ≥ 2` is injective and length-monotonic, and `ϱ_κ(2) = -1`. -/
private example :
    let κ : ℕ → List Bool := fun i =>
      if i = 0 then [] else if i = 1 then [false] else List.replicate (i - 1) true
    Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧ redundancy κ 2 = -1 := by
  refine ⟨Function.LeftInverse.injective (g := fun w =>
    if w = [] then 0 else if w = [false] then 1 else w.length + 1) fun a => ?_,
    fun a b h => ?_, by decide⟩
  · rcases a with _ | _ | a <;> simp [List.replicate_succ]
  · dsimp only
    split_ifs <;> simp <;> omega

/- Markov's layers are nontrivial: `100 ∈ K(1, 2)` and `11000 ∈ K(2, 2)`. -/
private example : MarkovLayer 2 1 [true, false, false] := by
  simpa using MarkovLayer.cons (n := 2) (fun _ => 0) _ fun _ => .zero

private example : MarkovLayer 2 2 [true, true, false, false, false] := by
  have h := MarkovLayer.cons (n := 2) (fun _ => 0) _ fun _ => .zero
  simp only [Finset.sum_const_zero, zero_add, List.ofFn_const, List.replicate,
    List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append] at h
  simpa using MarkovLayer.cons (n := 2) ![1, 0] ![_, _] (Fin.cases h (Fin.cases .zero nofun))

end Markov

end Cslib.Language
