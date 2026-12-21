/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Tactic.LinarithCast

/-!
# Binary linear codes at rate `1 - H(δ)`

**Varshamov's bound** for binary linear codes: if fewer than `2 ^ c` nonzero words of `𝔽₂^ι` are
to be avoided, some matrix with `c` rows maps all of them to nonzero vectors
(`Cslib.Code.exists_mulVec_ne_zero_of_card_lt`), since a fixed nonzero word lies in the kernel of
exactly half of the rows.

Specializing the finite-field Gilbert–Varshamov bound to the binary alphabet gives a linear
code `𝔽₂ⁿ → 𝔽₂ᵐ` of relative distance `δ` whenever `n ≤ m (1 - H(δ))` and `0 ≤ δ ≤ 1 / 2`
(`Cslib.Code.exists_linearMap_injective_and_le_hammingDist`). Here `H(δ)` is the binary entropy
in bits, `Real.binEntropy δ / Real.log 2`.

Rounding the length gives three statements of Arora and Barak [AroraBarak09], each for every `n`
rather than for large `n`, and each with a linear code:

* Lemma 17.9, at length `⌊2n / (1 - H(δ))⌋` (`Cslib.Code.exists_linearMap_two_mul`);
* Exercise 17.6, the Gilbert–Varshamov bound at length `⌈n / (1 - H(δ))⌉`
  (`Cslib.Code.exists_linearMap_ceil_div`);
* Exercise 17.10(b), linear codes at length `⌈1.1 n / (1 - H(δ))⌉`
  (`Cslib.Code.exists_linearMap_ceil_mul_div`).

## Main results

* `Cslib.Code.exists_mulVec_ne_zero_of_card_lt`: Varshamov's union bound.
* `Cslib.Code.exists_linearMap_injective_and_le_hammingDist`: linear codes of relative distance
  `δ` at rate `1 - H(δ)`.
* `Cslib.Code.exists_linearMap_two_mul`, `Cslib.Code.exists_linearMap_ceil_div`,
  `Cslib.Code.exists_linearMap_ceil_mul_div`: Arora–Barak Lemma 17.9 and Exercises 17.6 and
  17.10(b).

## References

* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], draft of
  2007-01-08, Lemma 17.9 and Chapter 17, Exercises 6 and 10(b)
-/

public section

namespace Cslib.Code

open Finset Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Varshamov's union bound** [Varshamov1957]. If a set `B` of nonzero words of `𝔽₂^ι` has fewer
than `2 ^ c` elements, some matrix with `c` rows maps every element of `B` to a nonzero vector:
a fixed nonzero word lies in the kernel of a `2 ^ (-c)` fraction of the matrices. -/
theorem exists_mulVec_ne_zero_of_card_lt {B : Finset (ι → ZMod 2)} (h0 : 0 ∉ B) {c : ℕ}
    (hB : #B < 2 ^ c) : ∃ H : Matrix (Fin c) ι (ZMod 2), ∀ x ∈ B, H *ᵥ x ≠ 0 := by
  classical
  by_contra! hbad
  have hle : #(univ : Finset (Matrix (Fin c) ι (ZMod 2))) ≤
      ∑ x ∈ B, #{H : Matrix (Fin c) ι (ZMod 2) | ∀ y ∈ ({x} : Finset _), H *ᵥ y = 0} :=
    card_le_sum_card fun H _ => (hbad H).imp fun _ ⟨hx, hHx⟩ => ⟨hx, by simpa using hHx⟩
  have hcard : Fintype.card (Matrix (Fin c) ι (ZMod 2)) = 2 ^ (Fintype.card ι * c) := by
    change Fintype.card (Fin c → ι → ZMod 2) = _
    simp [ZMod.card, ← pow_mul, mul_comm]
  rw [sum_congr rfl fun x _ => card_filter_forall_mulVec_eq_zero {x} c, card_univ, hcard] at hle
  have hsum : (∑ x ∈ B, #{r : ι → ZMod 2 | ∀ y ∈ ({x} : Finset _), r ⬝ᵥ y = 0} ^ c) * 2 ^ c =
      #B * 2 ^ (Fintype.card ι * c) := by
    rw [sum_mul, sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul]
    have h : #{r : ι → ZMod 2 | r ⬝ᵥ x = 0} * 2 = 2 ^ Fintype.card ι := by
      simpa only [ZMod.card] using
        Finset.card_filter_dotProduct_eq_mul_card (fun hx0 => h0 (hx0 ▸ hx)) 0
    simp only [mem_singleton, forall_eq]
    rw [← mul_pow, h, pow_mul]
  have := Nat.mul_le_mul_right (2 ^ c) hle
  rw [hsum, mul_comm #B] at this
  have := Nat.le_of_mul_le_mul_left this (by positivity)
  omega

/-- **Linear codes at rate `1 - H(δ)`.** For `0 ≤ δ ≤ 1 / 2` and `n ≤ m (1 - H(δ))`, where
`H(δ) = Real.binEntropy δ / Real.log 2` is the binary entropy in bits, there is an injective linear
map `E : 𝔽₂ⁿ → 𝔽₂ᵐ` whose distinct codewords differ in at least `δ m` positions. -/
theorem exists_linearMap_injective_and_le_hammingDist {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    {n m : ℕ} (h : (n : ℝ) ≤ m * (1 - binEntropy δ / log 2)) :
    ∃ E : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2), Function.Injective E ∧
      ∀ x y, x ≠ y → δ * m ≤ hammingDist (E x) (E y) := by
  have hδ' : δ ∈ Set.Icc 0 (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) := by
    refine ⟨hδ₀, ?_⟩
    norm_num [ZMod.card]
    linarith
  obtain ⟨C, hC, hd⟩ := exists_linearCode_of_le_entropyRate (ZMod 2) (n := m) (k := n) hδ'
    (by simpa [ZMod.card] using h.trans_lt (lt_add_one _))
  let e := LinearEquiv.ofFinrankEq (Fin n → ZMod 2) C
    ((Module.finrank_fin_fun (ZMod 2)).trans hC.symm)
  have hinj := Subtype.val_injective.comp e.injective
  refine ⟨C.subtype ∘ₗ e.toLinearMap, hinj, fun x y hxy => ?_⟩
  exact (Nat.lt_of_floor_lt
    (natCast_lt_minDist_iff.mp hd _ (e x).property _ (e y).property (hinj.ne hxy))).le

/-- `1 - H(δ)` is positive for `0 ≤ δ < 1 / 2`. -/
private theorem sub_binEntropy_div_log_two_pos {δ : ℝ} (hδ : δ < 1 / 2) :
    0 < 1 - binEntropy δ / log 2 := by
  rw [sub_pos, div_lt_one (log_pos one_lt_two), binEntropy_lt_log_two]
  norm_num at hδ ⊢
  linarith

/-- **Constant-rate codes exist** [Arora and Barak, Lemma 17.9][AroraBarak09]. For `0 ≤ δ < 1 / 2`
and every `n`, there is an injective map `E : {0,1}ⁿ → {0,1}ᵐ`, here linear, with
`m = ⌊2n / (1 - H(δ))⌋` and relative distance `δ`: distinct codewords differ in at least `δ m`
positions. `H(δ) = Real.binEntropy δ / Real.log 2` is the binary entropy in bits. The draft states
this for large `n` and leaves the length unrounded. -/
theorem exists_linearMap_two_mul {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / 2) (n : ℕ) :
    ∃ E : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ⌊2 * n / (1 - binEntropy δ / log 2)⌋₊ → ZMod 2),
      Function.Injective E ∧ ∀ x y, x ≠ y →
        δ * ⌊2 * n / (1 - binEntropy δ / log 2)⌋₊ ≤ hammingDist (E x) (E y) := by
  have ha := sub_binEntropy_div_log_two_pos hδ
  refine exists_linearMap_injective_and_le_hammingDist hδ₀ hδ.le ?_
  set a := 1 - binEntropy δ / log 2
  have ha1 : a ≤ 1 := sub_le_self _ (div_nonneg (binEntropy_nonneg hδ₀ (by linarith))
    (log_pos one_lt_two).le)
  have hfl := Nat.lt_floor_add_one (2 * n / a)
  rw [div_lt_iff₀ ha] at hfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero]; positivity
  · cast_nlinarith

/-- **The Gilbert–Varshamov bound** [Arora and Barak, Exercise 17.6][AroraBarak09]. For
`0 ≤ δ < 1 / 2` and every `n`, there is an injective map `E : {0,1}ⁿ → {0,1}ᵐ`, here linear, with
`m = ⌈n / (1 - H(δ))⌉` and relative distance `δ`. `H(δ) = Real.binEntropy δ / Real.log 2` is the
binary entropy in bits. The draft states this for large `n` and leaves the length unrounded. -/
theorem exists_linearMap_ceil_div {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / 2) (n : ℕ) :
    ∃ E : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ⌈n / (1 - binEntropy δ / log 2)⌉₊ → ZMod 2),
      Function.Injective E ∧ ∀ x y, x ≠ y →
        δ * ⌈n / (1 - binEntropy δ / log 2)⌉₊ ≤ hammingDist (E x) (E y) :=
  exists_linearMap_injective_and_le_hammingDist hδ₀ hδ.le
    ((div_le_iff₀ (sub_binEntropy_div_log_two_pos hδ)).1 (Nat.le_ceil _))

/-- **Linear codes** [Arora and Barak, Exercise 17.10(b)][AroraBarak09], corrected. For
`0 ≤ δ < 1 / 2` and every `n`, there is an injective linear map `E : {0,1}ⁿ → {0,1}ᵐ` with
`m = ⌈1.1 n / (1 - H(δ))⌉` and relative distance `δ`. `H(δ) = Real.binEntropy δ / Real.log 2` is
the binary entropy in bits. The draft says "for every `δ > 0`", which fails for `δ ≥ 1 / 2`:
the length is undefined at `δ = 1 / 2`, and Plotkin's bound (Exercise 17.7) rules out `2 ^ n`
codewords of relative distance above `1 / 2` for large `n`. -/
theorem exists_linearMap_ceil_mul_div {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / 2) (n : ℕ) :
    ∃ E : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ⌈1.1 * n / (1 - binEntropy δ / log 2)⌉₊ → ZMod 2),
      Function.Injective E ∧ ∀ x y, x ≠ y →
        δ * ⌈1.1 * n / (1 - binEntropy δ / log 2)⌉₊ ≤ hammingDist (E x) (E y) := by
  have ha := sub_binEntropy_div_log_two_pos hδ
  refine exists_linearMap_injective_and_le_hammingDist hδ₀ hδ.le ?_
  have := (div_le_iff₀ ha).1 (Nat.le_ceil (1.1 * n / (1 - binEntropy δ / log 2)))
  cast_linarith

end Cslib.Code
