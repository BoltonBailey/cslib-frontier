/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The expander mixing lemma

On a regular graph of small spectral expansion `λ(G)`, edges are spread out as in a random graph:
the number of edges between two sets of vertices is close to what a random graph of the same
density would have.

For real functions on the vertices, with expectations taken over uniform vertices, the correlation
of `f` at the start of a walk of length `t` with `g` at its end is the product of the expectations
up to `λ(G) ^ t` times the two standard deviations (`sq_expect_mul_walk_pow_sub_le`). Applied to the
indicator functions of two sets `S` and `T` of vertices, this is the **expander mixing lemma**
[Arora and Barak, Section 21.2][AroraBarak09]
[Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006], in the sharper form

`|e(S, T) - d |S| |T| / n| ≤ λ(G) d √(|S| |Sᶜ| |T| |Tᶜ|) / n`

(`abs_card_interedges_sub_le`), for a `d`-regular graph on `n` vertices, where `e(S, T)` counts
the edges from `S` to `T` with those inside `S ∩ T` counted twice.

For `T = Sᶜ` a one-sided bound suffices: at least `(1 - μ) d |S| |Sᶜ| / n` edges leave `S` as soon
as `𝔼 f · G.walk f ≤ μ 𝔼 f²` for all `f` of expectation zero
(`le_card_interedges_compl_of_expect_mul_walk_le`). This is the easy half of the discrete Cheeger
inequality [Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]; with `μ = λ(G)` it
says that spectral expanders are edge expanders [Arora and Barak, Section 21.2][AroraBarak09]
(`le_card_interedges_compl`, `le_card_interedges_compl_of_two_mul_card_le`).

## Main results

* `Cslib.RotationMap.expect_mul_walk_pow_eq`: the correlation along a walk is the product of the
  expectations plus the correlation of the centered functions.
* `Cslib.RotationMap.sq_expect_mul_walk_pow_sub_le`: the mixing lemma for functions and walks of
  any length.
* `Cslib.RotationMap.expect_walk_pow_sub_expect_sq_le`: walks of length `t` contract the
  variance by `λ(G) ^ (2 t)`.
* `Cslib.RotationMap.abs_card_interedges_sub_le`,
  `Cslib.RotationMap.abs_card_interedges_sub_le_mul_sqrt`: the expander mixing lemma.
* `Cslib.RotationMap.le_card_interedges_compl_of_expect_mul_walk_le`,
  `Cslib.RotationMap.le_card_interedges_compl`: edge expansion from a spectral bound.
* `Cslib.RotationMap.le_card_interedges_compl_of_two_mul_card_le`: a set of at most half of the
  vertices has at least `(1 - λ(G)) d |S| / 2` edges leaving it.
* `Cslib.RotationMap.mul_card_filter_ne_le_card_filter_ne_neighbor`: an expander has many edges
  between differently labelled vertices.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} [Fintype V] [Fintype D] (G : RotationMap V D)

section Mixing

variable [Nonempty D]

private theorem walk_pow_sub_expect (t : ℕ) (f : V → ℝ) :
    (G.walk ^ t) (fun w ↦ f w - 𝔼 u, f u) = fun v ↦ (G.walk ^ t) f v - 𝔼 u, f u := by
  simpa only [walk_pow_const, Pi.sub_def] using map_sub (G.walk ^ t) f fun _ ↦ 𝔼 u, f u

/-- The correlation of `f` with `g` along walks of length `t` is the product of the expectations
plus the correlation of the centered functions. -/
theorem expect_mul_walk_pow_eq (t : ℕ) (f g : V → ℝ) :
    𝔼 v, f v * (G.walk ^ t) g v =
      (𝔼 v, f v) * 𝔼 v, g v +
        𝔼 v, (f v - 𝔼 w, f w) * (G.walk ^ t) (fun w ↦ g w - 𝔼 u, g u) v := by
  rw [walk_pow_sub_expect, ← G.expect_walk_pow t g, Fintype.expect_sub_expect_mul_sub_expect]
  ring

/-- **Variance decay along walks**: a walk of length `t` multiplies the variance of a function,
its second moment about the mean, by at most `λ(G) ^ (2 t)`; the mean is preserved by
`expect_walk_pow`. -/
theorem expect_walk_pow_sub_expect_sq_le (t : ℕ) (f : V → ℝ) :
    𝔼 v, ((G.walk ^ t) f v - 𝔼 w, f w) ^ 2 ≤
      G.spectralExpansion ^ (2 * t) * 𝔼 v, (f v - 𝔼 w, f w) ^ 2 := by
  simpa only [walk_pow_sub_expect, Fintype.balance, Pi.sub_def, Function.const_apply] using
    G.expect_walk_pow_sq_le_spectralExpansion_pow_mul (Fintype.expect_balance f) t

/-- **The mixing lemma for functions**: the correlation `𝔼 v, f v * (G.walk ^ t) g v` of `f` with
`g` along walks of length `t` differs from the product of their expectations by at most
`λ(G) ^ t` times their standard deviations. Squared: the square of the difference is at most
`λ(G) ^ (2 t)` times the product of the variances `𝔼 f² - (𝔼 f)²` and `𝔼 g² - (𝔼 g)²`. -/
theorem sq_expect_mul_walk_pow_sub_le (t : ℕ) (f g : V → ℝ) :
    (𝔼 v, f v * (G.walk ^ t) g v - (𝔼 v, f v) * 𝔼 v, g v) ^ 2 ≤
      G.spectralExpansion ^ (2 * t) * (𝔼 v, f v ^ 2 - (𝔼 v, f v) ^ 2) *
        (𝔼 v, g v ^ 2 - (𝔼 v, g v) ^ 2) := by
  rw [G.expect_mul_walk_pow_eq, add_sub_cancel_left, ← Fintype.expect_sub_expect_sq,
    ← Fintype.expect_sub_expect_sq, mul_comm (G.spectralExpansion ^ (2 * t)), mul_assoc]
  exact (expect_mul_sq_le_sq_mul_sq _ _ _).trans <| mul_le_mul_of_nonneg_left
    (G.expect_walk_pow_sq_le_spectralExpansion_pow_mul (Fintype.expect_balance g) t)
    (expect_nonneg fun _ _ ↦ sq_nonneg _)

end Mixing

section Sets

variable [DecidableEq V]

/-- The correlation of the indicator function of `S` with the walk operator applied to that of `T`
is the proportion of the darts from `S` to `T`. -/
private theorem expect_boole_mem_mul_walk (S T : Finset V) :
    𝔼 v, (if v ∈ S then (1 : ℝ) else 0) * G.walk (fun w ↦ if w ∈ T then 1 else 0) v =
      #(G.interedges S T) / (Fintype.card V * Fintype.card D) := by
  simp only [walk_apply, mul_expect]
  rw [← expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
    Nat.cast_mul]
  simp only [ite_zero_mul_ite_zero, mul_one, sum_boole]
  exact congrArg (fun s : Finset _ ↦ (#s : ℝ) / _) (Finset.ext fun _ ↦ by simp [mem_interedges])

/-- The number of vertices outside `S`. -/
private theorem card_compl_eq (S : Finset V) : (#Sᶜ : ℝ) = Fintype.card V - #S := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, card_compl_add_card]

/-- **The expander mixing lemma** [Arora and Barak, Section 21.2][AroraBarak09]
[Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006], sharper form: in a `d`-regular
graph on `n` vertices, the number of edges from `S` to `T` differs from `d |S| |T| / n` by at most
`λ(G) d √(|S| |Sᶜ| |T| |Tᶜ|) / n`. -/
theorem abs_card_interedges_sub_le [Nonempty V] (S T : Finset V) :
    |(#(G.interedges S T) : ℝ) - Fintype.card D * #S * #T / Fintype.card V| ≤
      G.spectralExpansion * Fintype.card D * √((#S : ℝ) * #Sᶜ * #T * #Tᶜ) /
        Fintype.card V := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [interedges]
  have h := G.sq_expect_mul_walk_pow_sub_le 1 (fun v ↦ if v ∈ S then 1 else 0)
    (fun v ↦ if v ∈ T then 1 else 0)
  simp only [pow_one, mul_one, expect_boole_mem_mul_walk, Fintype.expect_boole_mem,
    Fintype.expect_boole_mem_sq, nnratCast_dens] at h
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), card_compl_eq, card_compl_eq]
  field_simp at h ⊢
  convert h using 1

/-- **The expander mixing lemma** in its usual form [Arora and Barak, Section 21.2][AroraBarak09]
[Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006]: in a `d`-regular graph on `n`
vertices, the number of edges from `S` to `T` differs from `d |S| |T| / n` by at most
`λ(G) d √(|S| |T|)`. -/
theorem abs_card_interedges_sub_le_mul_sqrt [Nonempty V] (S T : Finset V) :
    |(#(G.interedges S T) : ℝ) - Fintype.card D * #S * #T / Fintype.card V| ≤
      G.spectralExpansion * Fintype.card D * √((#S : ℝ) * #T) := by
  refine (G.abs_card_interedges_sub_le S T).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), mul_assoc _ (√_),
    ← Real.sqrt_sq (Nat.cast_nonneg (Fintype.card V)), ← Real.sqrt_mul (by positivity)]
  gcongr _ * √?_
  rw [mul_right_comm _ (#Sᶜ : ℝ), mul_assoc ((#S : ℝ) * #T), sq]
  gcongr <;> exact Nat.cast_le.2 (card_le_univ _)

/-- **Edge expansion from a one-sided spectral bound**: if `𝔼 v, f v * G.walk f v ≤ μ 𝔼 f²` for
every function `f` of expectation zero, then in a `d`-regular graph on `n` vertices at least
`(1 - μ) d |S| |Sᶜ| / n` edges leave `S`. The best such `μ` is the second largest eigenvalue of the
walk operator, so this is the easy half of the discrete Cheeger inequality
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]. -/
theorem le_card_interedges_compl_of_expect_mul_walk_le [Nonempty V] {μ : ℝ}
    (hμ : ∀ f : V → ℝ, 𝔼 v, f v = 0 → 𝔼 v, f v * G.walk f v ≤ μ * 𝔼 v, f v ^ 2)
    (S : Finset V) :
    (1 - μ) * Fintype.card D * #S * #Sᶜ / Fintype.card V ≤ #(G.interedges S Sᶜ) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  let ind : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have h := hμ (fun v ↦ ind v - 𝔼 w, ind w) (Fintype.expect_balance ind)
  rw [Fintype.expect_sub_expect_sq, ← pow_one G.walk,
    eq_sub_of_add_eq' (G.expect_mul_walk_pow_eq 1 ind ind).symm] at h
  simp only [ind, pow_one, expect_boole_mem_mul_walk, Fintype.expect_boole_mem,
    Fintype.expect_boole_mem_sq, nnratCast_dens] at h
  rw [card_compl_eq]
  field_simp at h ⊢
  cast_nlinarith [h, hn, G.card_interedges_add_card_interedges_compl S S]

/-- **Spectral expanders are edge expanders** [Arora and Barak, Section 21.2][AroraBarak09]: in a
`d`-regular graph on `n` vertices, at least `(1 - λ(G)) d |S| |Sᶜ| / n` edges leave `S`. -/
theorem le_card_interedges_compl [Nonempty V] (S : Finset V) :
    (1 - G.spectralExpansion) * Fintype.card D * #S * #Sᶜ / Fintype.card V ≤
      #(G.interedges S Sᶜ) :=
  G.le_card_interedges_compl_of_expect_mul_walk_le
    (fun _ hf ↦ (le_abs_self _).trans (G.abs_expect_mul_walk_le hf)) S

/-- **Spectral expanders are edge expanders** [Arora and Barak, Section 21.2][AroraBarak09]: in a
`d`-regular graph, at least `(1 - λ(G)) d |S| / 2` edges leave a set `S` of at most half of the
vertices. -/
theorem le_card_interedges_compl_of_two_mul_card_le {S : Finset V}
    (hS : 2 * #S ≤ Fintype.card V) :
    (1 - G.spectralExpansion) * Fintype.card D * #S / 2 ≤ #(G.interedges S Sᶜ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Subsingleton.elim S ∅]
  refine le_trans ?_ (G.le_card_interedges_compl S)
  rw [div_eq_mul_inv, mul_div_assoc, card_compl_eq]
  have : 0 ≤ 1 - G.spectralExpansion := sub_nonneg.2 G.spectralExpansion_le_one
  gcongr
  exact (le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).2 (by cast_linarith)

end Sets

/-- **Disagreement across an expander, for a most frequent label**: if no label is taken by more
vertices than `c`, at least `(1 - λ(G)) d |{f ≠ c}|` darts join two differently labelled vertices,
whatever the number of labels. The darts leaving the set of the vertices labelled `a` number at
least `(1 - λ(G)) d |{f = a}| |{f ≠ a}| / n`, and `|{f ≠ a}| ≥ |{f ≠ c}|` for every label `a`. -/
theorem mul_card_filter_ne_le_card_filter_ne_neighbor {α : Type*} [DecidableEq α] (f : V → α)
    {c : α} (hc : ∀ a, #{v | f v = a} ≤ #{v | f v = c}) :
    (1 - G.spectralExpansion) * Fintype.card D * #{v | f v ≠ c} ≤
      #{p : V × D | f p.1 ≠ f (G.neighbor p.1 p.2)} := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hs : (Fintype.card V : ℝ) = ∑ a ∈ univ.image f, (#{v | f v = a} : ℝ) := by
    exact_mod_cast card_univ (α := V) ▸
      card_eq_sum_card_fiberwise fun v _ ↦ mem_image_of_mem f (mem_univ v)
  refine le_of_mul_le_mul_right ?_ hn
  rw [hs, mul_sum, sum_congr rfl fun a _ ↦ mul_right_comm _ _ (#{v | f v = a} : ℝ)]
  refine (sum_le_sum fun a _ ↦ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by
    simpa only [← compl_filter, card_compl] using Nat.sub_le_sub_left (hc a) (Fintype.card V)))
    (mul_nonneg (mul_nonneg (sub_nonneg.2 G.spectralExpansion_le_one) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))).trans ((div_le_iff₀ hn).1 (G.le_card_interedges_compl _))).trans_eq ?_
  rw [← sum_mul, ← Nat.cast_sum, card_eq_sum_card_fiberwise (f := fun p : V × D ↦ f p.1)
    fun p _ ↦ mem_image_of_mem f (mem_univ _)]
  congr 2
  refine sum_congr rfl fun a _ ↦ congrArg card <| Finset.ext fun p ↦ by
    grind [mem_interedges, mem_compl]

end Cslib.RotationMap
