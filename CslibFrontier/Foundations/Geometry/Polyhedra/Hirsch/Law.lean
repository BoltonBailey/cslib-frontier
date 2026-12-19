/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Palette

/-!
# Finite probability laws and the probabilistic hitting lemma

Defines discrete probability distributions (`Cslib.Polyhedra.Hirsch.Layer.Law`) on finite types,
event probabilities (`Law.prob`), finite products (`Law.product`), and i.i.d. sample laws
(`Law.copies`). Develops basic probability inequalities (nonnegativity, monotonicity, complement,
union bound, and product independence) and derives the probabilistic hitting-set existence lemma
`Cslib.Polyhedra.Hirsch.Layer.Law.hitting`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Law`: discrete probability distribution on a `Fintype Ω` given by a
  nonnegative mass function summing to `1`.
* `Cslib.Polyhedra.Hirsch.Layer.Law.prob`: probability of a predicate `e : Ω → Prop`.
* `Cslib.Polyhedra.Hirsch.Layer.Law.product`, `Cslib.Polyhedra.Hirsch.Layer.Law.copies`:
  independent product of a finite family of laws and `n`-fold i.i.d. product law on `Fin n → Ω`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Law.positive`, `Cslib.Polyhedra.Hirsch.Layer.Law.mono`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.certain`, `Cslib.Polyhedra.Hirsch.Layer.Law.neg`: elementary
  properties of `Law.prob`.
* `Cslib.Polyhedra.Hirsch.Layer.Law.union`, `Cslib.Polyhedra.Hirsch.Layer.Law.independent`: finite
  union bound and factorization of product probabilities on cylinder events.
* `Cslib.Polyhedra.Hirsch.Layer.Law.hitting`: if every event `e i` has probability at least `bound`
  and `|I| * exp (-n * bound) < 1`, then some `n`-tuple hits every `e i`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Law` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- A finite probability distribution on `Ω` given by a nonnegative mass function summing to `1`. -/
structure Law (Ω : Type*) [Fintype Ω] where
  /-- Probability mass assigned to each outcome. -/
  mass : Ω → ℝ
  /-- Every outcome has nonnegative probability mass. -/
  nonneg : ∀ x, 0 ≤ mass x
  /-- Total probability mass over all outcomes equals `1`. -/
  total : ∑ x, mass x = 1

namespace Law

variable {Ω I : Type*} [Fintype Ω] (p : Law Ω)

open Classical in
/-- Probability of the event `e` under `p`. -/
def prob (e : Ω → Prop) := ∑ x, if e x then p.mass x else 0

open Classical in
/-- Every event has nonnegative probability under `p`. -/
theorem positive (e : Ω → Prop) : 0 ≤ p.prob e :=
  Finset.sum_nonneg (fun x _ => by split <;> simp [p.nonneg])

open Classical in
/-- Event probability is monotone under implication. -/
theorem mono {e f : Ω → Prop} (h : ∀ x, e x → f x) : p.prob e ≤ p.prob f := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hh : e x
  · simp [hh, h x hh]
  · simp only [hh, ↓reduceIte]
    split <;> simp [p.nonneg]

open Classical in
/-- A universally true event has probability `1`. -/
theorem certain {e : Ω → Prop} (h : ∀ x, e x) : p.prob e = 1 := by simp [prob, h, p.total]

open Classical in
/-- The complementary event `¬e` has probability `1 - p.prob e`. -/
theorem neg (e : Ω → Prop) : p.prob (fun x => ¬e x) = 1 - p.prob e := by
  rw [eq_sub_iff_add_eq, prob, prob, ← Finset.sum_add_distrib, ← p.total]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : e x <;> simp [hh]

open Classical in
/-- Any event with probability strictly less than `1` fails at some outcome `x`. -/
private theorem witness {e : Ω → Prop} (h : p.prob e < 1) : ∃ x, ¬e x := by
  by_contra! hn
  exact h.ne (p.certain hn)

open Classical in
/-- Union bound for a finite family of events under `p`. -/
theorem union [Fintype I] (e : I → Ω → Prop) :
    p.prob (fun x => ∃ i, e i x) ≤ ∑ i, p.prob (e i) := by
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hn : ∀ i, 0 ≤ if e i x then p.mass x else 0 := fun i => by split <;> simp [p.nonneg]
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    simpa [hi] using Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  · exact Finset.sum_nonneg (fun j _ => hn j)

variable [Fintype I] [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

open Classical in
/-- Independent product law of a finite family of laws `ps`. -/
def product (ps : ∀ i, Law (X i)) : Law (∀ i, X i) where
  mass x := ∏ i, (ps i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (ps i).nonneg (x i))
  total := by rw [← Fintype.prod_sum]; simp [total]

open Classical in
/-- Under `product ps`, the probability of a coordinatewise event factors as the product of its
marginal probabilities. -/
theorem independent (ps : ∀ i, Law (X i)) (e : ∀ i, X i → Prop) :
    (product ps).prob (fun x => ∀ i, e i (x i)) = ∏ i, (ps i).prob (e i) := by
  unfold prob
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : ∀ i, e i (x i)
  · simp [hh, product]
  · obtain ⟨i, hi⟩ := not_forall.mp hh
    simp only [hh, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

open Classical in
/-- Law of `n` independent identically distributed draws from `p`. -/
def copies (p : Law Ω) (n : ℕ) : Law (Fin n → Ω) := product (fun _ => p)

open Classical in
/-- The probability that `n` i.i.d. draws all miss `e` is at most `exp (-n * p.prob e)`. -/
private theorem miss (n : ℕ) (e : Ω → Prop) :
    (p.copies n).prob (fun x => ∀ i, ¬e (x i)) ≤ Real.exp (-(n : ℝ) * p.prob e) := by
  have he := independent (fun _ : Fin n => p) (fun _ x => ¬e x)
  change (p.copies n).prob _ = _ at he
  rw [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_mul, ← mul_neg,
    Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (p.positive _)
  rw [p.neg]
  linarith [Real.add_one_le_exp (-p.prob e)]

open Classical in
omit [DecidableEq I] in
/-- Probabilistic hitting-set lemma: if every event `e i` has probability at least `bound` and
`|I| * exp (-n * bound) < 1`, then some `n`-tuple hits every `e i`. -/
theorem hitting (n : ℕ) (e : I → Ω → Prop) (bound : ℝ)
    (he : ∀ i, bound ≤ p.prob (e i))
    (hn : Fintype.card I * Real.exp (-(n : ℝ) * bound) < 1) :
    ∃ x : Fin n → Ω, ∀ i, ∃ j, e i (x j) := by
  let bad := fun i (x : Fin n → Ω) => ∀ j, ¬e i (x j)
  have hb : ∀ i, (p.copies n).prob (bad i) ≤ Real.exp (-(n : ℝ) * bound) := fun i =>
    (p.miss n (e i)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (he i) (by simp)))
  have hh := ((p.copies n).union bad).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  obtain ⟨x, hx⟩ := (p.copies n).witness (hh.trans_lt hn)
  exact ⟨x, fun i => by by_contra! h; exact hx ⟨i, h⟩⟩

end Law
end Cslib.Polyhedra.Hirsch.Layer
