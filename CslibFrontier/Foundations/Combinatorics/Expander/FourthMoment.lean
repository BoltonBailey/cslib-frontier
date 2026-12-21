/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Variance

/-!
# Fourth moments of the random walk

The spectral expansion `λ(G)` controls second moments: a walk of length `t` multiplies
`𝔼 f²` by at most `λ(G) ^ (2 t)` when `𝔼 f = 0`
(`expect_walk_pow_sq_le_spectralExpansion_pow_mul`). This file derives the same kind of decay for
fourth moments, with elementary arguments only.

The walk averages over neighbors, so Jensen's inequality holds pointwise:
`(G.walk f v) ^ 2 ≤ G.walk (f ^ 2) v` (`sq_walk_le`), and therefore the walk does not increase
fourth moments (`expect_walk_pow_pow_four_le`). For the decay, write `g = W ^ s f`, where `W` is
the walk operator. Then `(W ^ t g) ^ 4 ≤ (W ^ t (g ^ 2)) ^ 2` pointwise. The function `g ^ 2` is
its mean `m = 𝔼 g²` plus a part of expectation zero. The walk multiplies the second moment of
that part by `λ ^ (2 t)`. Hence

`𝔼 (W ^ (s + t) f) ^ 4 ≤ m ^ 2 + λ ^ (2 t) 𝔼 g ^ 4 ≤ (λ ^ (4 s) + λ ^ (2 t)) 𝔼 f ^ 4`,

using `m ≤ λ ^ (2 s) 𝔼 f²` and `(𝔼 f²)² ≤ 𝔼 f⁴` (`expect_walk_pow_add_pow_four_le`). With
`s = t` the fourth moment decays like `2 λ ^ (2 t)` over `2 t` steps
(`expect_walk_pow_two_mul_pow_four_le`). Up to constants, this is the `p = 4` case of the
`Lᵖ` contraction of a Markov operator with a spectral gap. That contraction usually comes from
the Riesz–Thorin interpolation theorem; here no interpolation is needed. The centred form
(`expect_walk_pow_two_mul_sub_expect_pow_four_le`) applies to every function.

The use of `Lᵖ` contraction of the walk (idea 8 in issue #474) comes from the OpenAI preprint
on derandomizing logarithmic space [OpenAI2026LogSpace], where the `Lˢ` decay
`‖K ^ d - Π‖_{s → s} ≤ 2 ^ (1 - 2 / s) (1 - γ) ^ (2 d / s)` appears in the proof of Lemma 6.2 and
comes from the Riesz–Thorin theorem; the Jensen argument here is a different proof.

## Main results

* `Cslib.RotationMap.sq_walk_pow_le`: Jensen's inequality for walks of every length, from the
  one-step `Cslib.RotationMap.sq_walk_le`.
* `Cslib.RotationMap.expect_walk_pow_pow_four_le`: walks do not increase fourth moments.
* `Cslib.RotationMap.expect_walk_pow_add_pow_four_le`: the fourth-moment decay
  `𝔼 (W ^ (s + t) f) ^ 4 ≤ (λ ^ (4 s) + λ ^ (2 t)) 𝔼 f ^ 4` for `𝔼 f = 0`.
* `Cslib.RotationMap.expect_walk_pow_two_mul_pow_four_le`,
  `Cslib.RotationMap.expect_walk_pow_two_mul_sub_expect_pow_four_le`: over `2 t` steps the
  fourth moment of the deviation from the mean shrinks by `2 λ ^ (2 t)`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  proof of Lemma 6.2 (preprint, not peer reviewed)
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} (G : RotationMap V D)

section Pointwise

variable [Fintype D]

/-- The walk operator is monotone. -/
theorem walk_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) (v : V) : G.walk f v ≤ G.walk g v :=
  expect_le_expect fun _ _ ↦ h _

/-- **Jensen's inequality for walks of every length.** -/
theorem sq_walk_pow_le (t : ℕ) (f : V → ℝ) (v : V) :
    (G.walk ^ t) f v ^ 2 ≤ (G.walk ^ t) (fun w ↦ f w ^ 2) v := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    simpa only [pow_succ', mul_apply_eq_comp] using (G.sq_walk_le _ v).trans (G.walk_mono ih v)

/-- **Jensen's inequality for fourth powers.** -/
theorem pow_four_walk_pow_le (t : ℕ) (f : V → ℝ) (v : V) :
    (G.walk ^ t) f v ^ 4 ≤ (G.walk ^ t) (fun w ↦ f w ^ 4) v := by
  simpa only [← pow_mul, Nat.reduceMul] using
    (pow_le_pow_left₀ (sq_nonneg _) (G.sq_walk_pow_le t f v) 2).trans
      (G.sq_walk_pow_le t (fun w ↦ f w ^ 2) v)

end Pointwise

section Moments

variable [Fintype V] [Fintype D] [Nonempty D]

/-- **Walks do not increase fourth moments.** -/
theorem expect_walk_pow_pow_four_le (t : ℕ) (f : V → ℝ) :
    𝔼 v, (G.walk ^ t) f v ^ 4 ≤ 𝔼 v, f v ^ 4 :=
  (expect_le_expect fun v _ ↦ G.pow_four_walk_pow_le t f v).trans_eq
    (G.expect_walk_pow t fun w ↦ f w ^ 4)

/-- **Fourth-moment decay of the random walk**: for `𝔼 f = 0`, a walk of length `s + t`
multiplies the fourth moment by at most `λ(G) ^ (4 s) + λ(G) ^ (2 t)`. -/
theorem expect_walk_pow_add_pow_four_le {f : V → ℝ} (hf : 𝔼 v, f v = 0) (s t : ℕ) :
    𝔼 v, (G.walk ^ (s + t)) f v ^ 4 ≤
      (G.spectralExpansion ^ (4 * s) + G.spectralExpansion ^ (2 * t)) * 𝔼 v, f v ^ 4 := by
  let q : V → ℝ := fun w ↦ (G.walk ^ s) f w ^ 2
  have h1 : 𝔼 v, (G.walk ^ (s + t)) f v ^ 4 ≤ 𝔼 v, (G.walk ^ t) q v ^ 2 := by
    rw [add_comm, pow_add, mul_apply_eq_comp]
    exact expect_le_expect fun v _ ↦ (by ring : _ ^ 4 = (_ ^ 2) ^ 2).trans_le
      (pow_le_pow_left₀ (sq_nonneg _) (G.sq_walk_pow_le t ((G.walk ^ s) f) v) 2)
  have hvar := G.expect_walk_pow t q ▸ Fintype.expect_sub_expect_sq ((G.walk ^ t) q)
  have hdecay : 𝔼 v, ((G.walk ^ t) q v - 𝔼 w, q w) ^ 2 ≤
      G.spectralExpansion ^ (2 * t) * 𝔼 v, f v ^ 4 :=
    (G.expect_walk_pow_sub_expect_sq_le t q).trans <| mul_le_mul_of_nonneg_left (by
      linarith [Fintype.expect_sub_expect_sq q, sq_nonneg (𝔼 v, q v),
        G.expect_walk_pow_pow_four_le s f,
        show 𝔼 v, q v ^ 2 = 𝔼 v, (G.walk ^ s) f v ^ 4 by simp only [q, ← pow_mul, Nat.reduceMul]])
      (by positivity)
  have h4 : (𝔼 v, f v ^ 2) ^ 2 ≤ 𝔼 v, f v ^ 4 := by
    linarith [Fintype.expect_sub_expect_sq (fun v ↦ f v ^ 2),
      expect_nonneg (s := univ) fun v _ ↦ sq_nonneg (f v ^ 2 - 𝔼 w, f w ^ 2),
      show 𝔼 v, (f v ^ 2) ^ 2 = 𝔼 v, f v ^ 4 by simp only [← pow_mul, Nat.reduceMul]]
  have hmean : (𝔼 v, q v) ^ 2 ≤ G.spectralExpansion ^ (4 * s) * 𝔼 v, f v ^ 4 :=
    (pow_le_pow_left₀ (expect_nonneg fun _ _ ↦ sq_nonneg _)
      (G.expect_walk_pow_sq_le_spectralExpansion_pow_mul hf s) 2).trans <| by
      rw [mul_pow, ← pow_mul, show 2 * s * 2 = 4 * s by omega]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

/-- **Fourth-moment decay over `2 t` steps**: for `𝔼 f = 0`, a walk of length `2 t` multiplies
the fourth moment by at most `2 λ(G) ^ (2 t)`. -/
theorem expect_walk_pow_two_mul_pow_four_le {f : V → ℝ} (hf : 𝔼 v, f v = 0) (t : ℕ) :
    𝔼 v, (G.walk ^ (2 * t)) f v ^ 4 ≤ 2 * G.spectralExpansion ^ (2 * t) * 𝔼 v, f v ^ 4 := by
  have h := (two_mul t).symm ▸ G.expect_walk_pow_add_pow_four_le hf t t
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one G.spectralExpansion_nonneg
    G.spectralExpansion_le_one (show 2 * t ≤ 4 * t by omega))
    (expect_nonneg fun _ _ ↦ by positivity : 0 ≤ 𝔼 v, f v ^ 4)]

/-- **Fourth-moment decay for every function**: over `2 t` steps, the fourth moment of the
deviation from the mean shrinks by at least the factor `2 λ(G) ^ (2 t)`. -/
theorem expect_walk_pow_two_mul_sub_expect_pow_four_le (f : V → ℝ) (t : ℕ) :
    𝔼 v, ((G.walk ^ (2 * t)) f v - 𝔼 w, f w) ^ 4 ≤
      2 * G.spectralExpansion ^ (2 * t) * 𝔼 v, (f v - 𝔼 w, f w) ^ 4 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  have h := G.expect_walk_pow_two_mul_pow_four_le (f := f - fun _ ↦ 𝔼 u, f u)
    (by simp only [Pi.sub_apply, expect_sub_distrib, Fintype.expect_const, sub_self]) t
  simpa only [map_sub, Pi.sub_apply, walk_pow_const] using h

end Moments

end Cslib.RotationMap
