/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BallVolume
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Field.ZMod

/-!
# The distance of random linear codes

A `k`-by-`n` generating matrix `G` over a finite division ring (in particular, any finite field) `F`
encodes `x ∈ Fᵏ` as the combination `x ᵥ* G` of its rows. For a fixed nonzero `x`, this combination
is uniformly distributed when `G` is uniform: every word `y ∈ Fⁿ` is hit by a `|F|⁻ⁿ` fraction of
the matrices (`Cslib.Code.card_filter_vecMul_eq_mul_card_pow`). The map `G ↦ x ᵥ* G` is additive
and onto. Choose `i` with `x i ≠ 0` and take `G` with row `i` equal to `(x i)⁻¹ • y` and
all other rows zero. Its image is `y`. The fibers have equal size by
`AddMonoidHom.card_filter_eq_mul_card_of_surjective`. Over `𝔽₂`, a union bound
over the `2ᵏ - 1` nonzero messages and the entropy bound on the volume of a Hamming ball then
give Goldreich's Proposition E.1 (`Cslib.Code.one_sub_inv_two_pow_lt_card_filter_le_hammingDist`):
if `2 d ≤ n` and `k + t ≤ n (1 - H₂(d / n))`, a uniformly random generating matrix yields a code
of distance at least `d` with probability greater than `1 - 2⁻ᵗ`.

## Main results

* `Cslib.Code.card_filter_vecMul_eq_mul_card_pow`: over any finite division ring (in particular,
  any finite field), a fixed nonzero combination of the rows of a uniform matrix is uniform.
* `Cslib.Code.card_biUnion_vecMul_le`: an original generalization of the union bound to arbitrary
  sets of nonzero messages and target words.
* `Cslib.Code.one_sub_inv_two_pow_lt_card_filter_le_hammingDist`: Goldreich, Proposition E.1.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008],
  Appendix E, Proposition E.1 and equation (E.1).
* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Lemma 3.1.14 on uniform images of nonzero messages.
-/

public section

namespace Cslib.Code

open Finset Matrix Real

/-- **A nonzero combination of the rows of a uniform matrix is uniform**: over any finite division
ring (in particular, any finite field) `F`, for a nonzero `x ∈ Fᵏ` and any `y ∈ Fⁿ`, exactly a
`|F|⁻ⁿ` fraction of the `k`-by-`n` matrices `G` satisfy `x ᵥ* G = y`. -/
theorem card_filter_vecMul_eq_mul_card_pow {F : Type*} [DivisionRing F] [Fintype F]
    [DecidableEq F] {k n : ℕ} {x : Fin k → F} (hx : x ≠ 0) (y : Fin n → F) :
    #{G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y} * Fintype.card F ^ n =
      Fintype.card F ^ (k * n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let f : Matrix (Fin k) (Fin n) F →+ (Fin n → F) :=
    { toFun := fun G => x ᵥ* G
      map_zero' := vecMul_zero x
      map_add' := fun G H => vecMul_add G H x }
  -- The matrix whose row `i` is `(x i)⁻¹ • z` contributes `z` to the combination.
  have hrow (z : Fin n → F) :
      x ᵥ* (of fun r j => if r = i then (x i)⁻¹ * z j else 0) = z := by
    funext j
    simp [vecMul, dotProduct, mul_inv_cancel_left₀ hi]
  have hmul := AddMonoidHom.card_filter_eq_mul_card_of_surjective f (fun z => ⟨_, hrow z⟩) y
  change #{G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y} *
      Fintype.card (Fin n → F) = Fintype.card (Fin k → Fin n → F) at hmul
  simpa [Fintype.card_fun, ← pow_mul, mul_comm] using hmul

/-- Non-binary witness over `𝔽₃`: for `x = ![1, 2]` and `y = ![2, 0]`, exactly `9` of the `81`
`2`-by-`2` matrices over `𝔽₃` satisfy `x ᵥ* G = y`. -/
private example :
    #{G : Matrix (Fin 2) (Fin 2) (ZMod 3) | ![1, 2] ᵥ* G = ![2, 0]} = 9 := by
  have hx : (![1, 2] : Fin 2 → ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := card_filter_vecMul_eq_mul_card_pow hx ![2, 0]
  simp only [ZMod.card] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3 ^ 2) h

/-- Count matrices that send some message in `X` into `B`. Each pair of a nonzero
message and a target word accounts for the same number of matrices. The bound
allows different pairs to account for the same matrix. -/
theorem card_biUnion_vecMul_le {F : Type*} [DivisionRing F] [Fintype F] [DecidableEq F]
    {k n : ℕ} {X : Finset (Fin k → F)} (hx : ∀ x ∈ X, x ≠ 0) (B : Finset (Fin n → F)) :
    (X.biUnion fun x => B.biUnion fun y =>
      {G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y}).card * Fintype.card F ^ n ≤
      #X * #B * Fintype.card F ^ (k * n) := by
  rw [← product_biUnion X B (fun p =>
    {G : Matrix (Fin k) (Fin n) F | p.1 ᵥ* G = p.2})]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul, sum_congr rfl fun p hp =>
    card_filter_vecMul_eq_mul_card_pow (hx p.1 (mem_product.mp hp).1) p.2]
  rw [sum_const, smul_eq_mul, card_product]

-- Including the zero message would count both binary matrices for the single target zero.
private example :
    ¬ (#{G : Matrix (Fin 1) (Fin 1) (ZMod 2) | (0 : Fin 1 → ZMod 2) ᵥ* G = 0} * 2 ≤ 2) := by
  simpa using (Fintype.one_lt_card (α := Matrix (Fin 1) (Fin 1) (ZMod 2)))

/-- **The distance of random linear codes** [Goldreich, Proposition E.1][Goldreich2008]. If
`2 d ≤ n` and `k + t ≤ n (1 - H₂(d / n))`, where `H₂(δ) = Real.binEntropy δ / Real.log 2` is the
binary entropy in bits, then a uniformly random `k`-by-`n` generating matrix `G` over `𝔽₂`
yields a code of distance at least `d` (every two messages are encoded `d` positions apart)
with probability greater than `1 - 2⁻ᵗ`.

The source states the hypothesis for large `k` as `n ≥ max(2d, (k + t) / (1 - H₂(d / n)))`;
this theorem holds at every `k` where the hypothesis does, so it implies the eventual statement.
The quotient is multiplied out because `1 - H₂(1 / 2) = 0`, where the source's bound is infinite
(and Lean's quotient would be `0`). -/
theorem one_sub_inv_two_pow_lt_card_filter_le_hammingDist {k n d t : ℕ} (hd : 2 * d ≤ n)
    (h : (k + t : ℝ) ≤ n * (1 - binEntropy (d / n) / log 2)) :
    1 - (1 / 2 : ℝ) ^ t <
      #{G : Matrix (Fin k) (Fin n) (ZMod 2) | ∀ x y, x ≠ y → d ≤ hammingDist (x ᵥ* G) (y ᵥ* G)} /
        Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) := by
  classical
  set good : Finset (Matrix (Fin k) (Fin n) (ZMod 2)) :=
    {G | ∀ x y, x ≠ y → d ≤ hammingDist (x ᵥ* G) (y ᵥ* G)}
  set B : Finset (Fin n → ZMod 2) := {y | hammingNorm y < d}
  set X : Finset (Fin k → ZMod 2) := univ.erase 0
  have hcard : Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (k * n) := by
    change Fintype.card (Fin k → Fin n → ZMod 2) = _
    simp [ZMod.card, ← pow_mul, mul_comm]
  -- A bad matrix sends some nonzero message to a light word.
  have hbad : goodᶜ ⊆ X.biUnion fun x => B.biUnion fun y =>
      {G : Matrix (Fin k) (Fin n) (ZMod 2) | x ᵥ* G = y} := by
    intro G hG
    simp only [good, compl_filter, mem_filter, mem_univ, true_and, not_forall, not_le] at hG
    obtain ⟨x, y, hxy, hlt⟩ := hG
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← sub_vecMul] at hlt
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, true_and, and_true, X, B]
    exact ⟨y - x, sub_ne_zero.2 hxy.symm, _, hlt, rfl⟩
  have hbadcard : #goodᶜ * 2 ^ n ≤ #X * #B * 2 ^ (k * n) := by
    apply (Nat.mul_le_mul_right _ (card_le_card hbad)).trans
    simpa only [ZMod.card] using card_biUnion_vecMul_le (X := X) (fun _ h => (mem_erase.mp h).1) B
  have hX : (#X : ℝ) + 1 = 2 ^ k := by
    have h := card_erase_add_one (mem_univ (0 : Fin k → ZMod 2))
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    exact_mod_cast h
  -- The ratio of bad matrices, as a real number.
  have hsplit : (#good : ℝ) = 2 ^ (k * n) - #goodᶜ := by
    have := card_compl_add_card good
    rw [hcard] at this
    cast_linarith [this]
  have hpos : (0 : ℝ) < 2 ^ (k * n) := by positivity
  -- The light words: none if `d = 0`, and at most `2 ^ (n H₂(d / n))` otherwise.
  have hlight : (#X : ℝ) * #B < 2 ^ n * (1 / 2) ^ t := by
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · simp [show B = ∅ by simp [B]]
    have hn : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hα₀ : (0 : ℝ) ≤ d / n := by positivity
    have hα : (d / n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hnR]
      cast_linarith [hd]
    have hsub : B ⊆ ({y | hammingDist 0 y ≤ d - 1} : Finset (Fin n → ZMod 2)) := fun y hy => by
      simp only [B, mem_filter, mem_univ, true_and, hammingDist_zero_left] at hy ⊢
      omega
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hvol := card_filter_hammingDist_le_le_exp_mul_qaryEntropy (β := fun _ : Fin n => ZMod 2)
      (q := 2) (fun _ => ZMod.card 2) 0 (r := d - 1) (α := d / n) (by norm_num; linarith)
      (by
        rw [Fintype.card_fin, div_mul_cancel₀ _ hnR.ne']
        exact_mod_cast Nat.sub_le d 1)
    rw [Fintype.card_fin, qaryEntropy_two] at hvol
    have hB : (#B : ℝ) ≤ exp (n * binEntropy (d / n)) :=
      (by exact_mod_cast card_le_card hsub : (#B : ℝ) ≤ _).trans hvol
    have hB₁ : (1 : ℝ) ≤ #B := by exact_mod_cast card_pos.2 ⟨0, by simp [B, hd₀]⟩
    have hexp : (2 : ℝ) ^ k * exp (n * binEntropy (d / n)) ≤ 2 ^ n * (1 / 2) ^ t := by
      real_log [h]
    calc (#X : ℝ) * #B < (#X + 1) * #B := by nlinarith
      _ = 2 ^ k * #B := by rw [hX]
      _ ≤ 2 ^ k * exp (n * binEntropy (d / n)) := by gcongr
      _ ≤ 2 ^ n * (1 / 2) ^ t := hexp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, lt_div_iff₀ hpos, hsplit]
  have : (#goodᶜ : ℝ) < 2 ^ (k * n) * (1 / 2) ^ t := by
    refine lt_of_mul_lt_mul_right (a := 2 ^ n) ?_ (by positivity)
    calc (#goodᶜ : ℝ) * 2 ^ n ≤ #X * #B * 2 ^ (k * n) := by exact_mod_cast hbadcard
      _ < 2 ^ n * (1 / 2) ^ t * 2 ^ (k * n) := by gcongr
      _ = 2 ^ (k * n) * (1 / 2) ^ t * 2 ^ n := by ring
  nlinarith

end Cslib.Code
