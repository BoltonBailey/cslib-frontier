/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.StateCuts

/-!
# Contracting state sequences and the discrete maximum principle

Defines the micro-slot indexing `Cslib.Polyhedra.Hirsch.Layer.micro`, the contracting state-sequence
interface `Cslib.Polyhedra.Hirsch.Layer.StateSequence`, and the numerical layer hypothesis
`Cslib.Polyhedra.Hirsch.Layer.NumericalLayers`. Proves coordinatewise power amplification
(`StateSequence.power`) and the discrete maximum principle (`StateSequence.min_middle`) for minimum
linear-functional values `StateSequence.minVal` in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.micro`: micro-step index `s.val * (k + 2) + 1 + j.val` for slot
  `j : Fin k` inside site `s : Fin L`.
* `Cslib.Polyhedra.Hirsch.Layer.StateSequence`: sequence of nonempty nonnegative state sets of size
  at most `K` identifying each site at its micro-slots and satisfying a `q`-contracting midpoint
  merge property.
* `Cslib.Polyhedra.Hirsch.Layer.NumericalLayers`: existence of high-rate `Bundles` codes admitting
  `1 / 4`-contracting `StateSequence`s for every positive slot count `k`.
* `Cslib.Polyhedra.Hirsch.Layer.StateSequence.minVal`: minimum value of `dot c` on `seq.states j`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.micro_bound`, `Cslib.Polyhedra.Hirsch.Layer.micro_lt`: upper bound
  `micro s j < L * (k + 2)` and strict monotonicity across sites.
* `Cslib.Polyhedra.Hirsch.Layer.StateSequence.power`: coordinatewise `n`-th powering improves the
  contraction factor from `q` to `q ^ n`.
* `Cslib.Polyhedra.Hirsch.Layer.StateSequence.min_le`,
  `Cslib.Polyhedra.Hirsch.Layer.StateSequence.min_attained`,
  `Cslib.Polyhedra.Hirsch.Layer.StateSequence.min_nonneg`: lower bound, attainment, and
  nonnegativity of `StateSequence.minVal`.
* `Cslib.Polyhedra.Hirsch.Layer.StateSequence.min_middle`: discrete maximum principle bounding
  `seq.minVal c j` by `2 * q * max (seq.minVal c i) (seq.minVal c m)` for `i < j < m`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.StateSequence` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {L V K k : ℕ} {code : Bundles L V}

/-- Micro-step index `s.val * (k + 2) + 1 + j.val` placing slot `j : Fin k` inside site `s`'s
window of width `k + 2`. -/
def micro (s : Fin L) (j : Fin k) := s.val * (k + 2) + 1 + j.val

/-- Every micro-step index `micro s j` lies strictly below `L * (k + 2)`. -/
theorem micro_bound (s : Fin L) (j : Fin k) : micro s j < L * (k + 2) := by
  have hh := Nat.mul_le_mul_right (k + 2) s.isLt
  unfold micro
  nlinarith [j.isLt]

/-- Strictly smaller sites `s < t` satisfy `micro s i < micro t j` for all slots `i, j : Fin k`.
-/
theorem micro_lt {s t : Fin L} (hs : s < t) (i j : Fin k) : micro s i < micro t j := by
  have hh := Nat.mul_le_mul_right (k + 2) hs
  unfold micro
  nlinarith [i.isLt]

/-- Sequence of nonempty nonnegative finite state sets of cardinality at most `K` identifying
site `s` at every `micro s i` and satisfying a `q`-contracting midpoint merge condition. -/
structure StateSequence (code : Bundles L V) (K k : ℕ) (q : ℝ) where
  /-- Finite set of state vectors in `Values V` at step `j`. -/
  states : ℕ → Finset (Values V)
  /-- Upper bound `K` on the number of states at every step. -/
  count : ∀ j, (states j).card ≤ K
  /-- Every step has a nonempty set of states. -/
  inhabited : ∀ j, (states j).Nonempty
  /-- Every state vector is entrywise nonnegative. -/
  nonneg : ∀ j x, x ∈ states j → 0 ≤ x
  /-- Every state vector at micro-index `micro s i` identifies site `s` under `code`. -/
  identifies : ∀ (s : Fin L) (i : Fin k) x, x ∈ states (micro s i) → code.Identifies s x
  /-- For `j + 2 < L * (k + 2)`, any states `x` at step `j` and `y` at step `j + 2` admit a state
  `z` at step `j + 1` satisfying `z l ≤ q * max (x l) (y l)`. -/
  merge : ∀ j, j + 2 < L * (k + 2) → ∀ x ∈ states j, ∀ y ∈ states (j + 2),
    ∃ z ∈ states (j + 1), ∀ l, z l ≤ q * max (x l) (y l)

/-- Existence, for every `rate`, of `L, V, K` with `2 ≤ L`, `0 < V`, `(2 * V) ^ rate ≤ L`, and a
`Bundles L V` code admitting a `StateSequence code K k (1 / 4)` for every `k > 0`. -/
def NumericalLayers : Prop :=
  ∀ rate : ℕ, ∃ L V K : ℕ, 2 ≤ L ∧ 0 < V ∧ (2 * V) ^ rate ≤ L ∧
    ∃ code : Bundles L V, ∀ k, 0 < k → Nonempty (StateSequence code K k (1 / 4))

namespace StateSequence

variable {q : ℝ} (seq : StateSequence code K k q)

include seq in
/-- Raising every state coordinate to a nonzero power `n` improves a `StateSequence`'s
contraction factor from `q` to `q ^ n`. -/
theorem power (n : ℕ) (hn : n ≠ 0) : Nonempty (StateSequence code K k (q ^ n)) := by
  classical
  let f := fun x : Values V => fun l => (x l) ^ n
  refine ⟨{
    states := fun j => (seq.states j).image f,
    count := fun j => Finset.card_image_le.trans (seq.count j),
    inhabited := fun j => (seq.inhabited j).image _,
    nonneg := ?_, identifies := ?_, merge := ?_ }⟩
  · intro j _ hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    exact fun l => pow_nonneg (seq.nonneg _ _ hx l) _
  · intro s i _ hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    simpa [Bundles.Identifies, f, hn] using seq.identifies s i x hx
  · intro j hj _ hx' _ hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, hh⟩ := seq.merge j hj x hx y hy
    refine ⟨f z, Finset.mem_image_of_mem _ hz, fun l => ?_⟩
    have hb := pow_le_pow_left₀ (seq.nonneg _ _ hz l) (hh l) n
    rw [mul_pow] at hb
    unfold f
    rcases le_total (x l) (y l) with hl | hl
    · simpa [max_eq_right hl, max_eq_right (pow_le_pow_left₀ (seq.nonneg _ _ hx l) hl n)] using hb
    · simpa [max_eq_left hl, max_eq_left (pow_le_pow_left₀ (seq.nonneg _ _ hy l) hl n)] using hb

/-- Minimum value of `dot c` over the nonempty state set `seq.states j`. -/
def minVal (c : Values V) (j : ℕ) := (seq.states j).inf' (seq.inhabited j) (dot c)

/-- Lower bound `seq.minVal c j ≤ dot c x` for every state `x ∈ seq.states j`. -/
theorem min_le (c : Values V) {j x} (hx : x ∈ seq.states j) : seq.minVal c j ≤ dot c x :=
  Finset.inf'_le _ hx

/-- Attainment of `seq.minVal c j` by some state `x ∈ seq.states j`. -/
theorem min_attained (c : Values V) (j : ℕ) : ∃ x ∈ seq.states j, seq.minVal c j = dot c x :=
  Finset.exists_mem_eq_inf' _ _

/-- Nonnegativity of `seq.minVal c j` when `0 ≤ c`. -/
theorem min_nonneg {c : Values V} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ seq.minVal c j := by
  obtain ⟨x, hx, he⟩ := seq.min_attained c j
  rw [he, ← map_zero (dot c)]
  exact dot_mono hc (seq.nonneg _ _ hx)

/-- One-step contraction `seq.minVal c (j + 1) ≤ q * (seq.minVal c j + seq.minVal c (j + 2))` for
`0 ≤ c` and `0 ≤ q`. -/
private theorem min_merge {c : Values V} (hc : 0 ≤ c) (hq : 0 ≤ q) {j : ℕ} (hj : j + 2 < L *
    (k + 2)) :
    seq.minVal c (j + 1) ≤ q * (seq.minVal c j + seq.minVal c (j + 2)) := by
  obtain ⟨x, hx, he⟩ := seq.min_attained c j
  obtain ⟨y, hy, hf⟩ := seq.min_attained c (j + 2)
  obtain ⟨z, hz, hh⟩ := seq.merge j hj x hx y hy
  have hb : z ≤ q • (x + y) := fun l => (hh l).trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (seq.nonneg _ _ hy l))
      (le_add_of_nonneg_left (seq.nonneg _ _ hx l))) hq)
  simpa [he, hf, mul_add] using (seq.min_le c hz).trans (dot_mono hc hb)

/-- Discrete maximum principle: for `0 ≤ c`, `0 ≤ q < 1 / 2`, and `i < j < m < L * (k + 2)`,
`seq.minVal c j ≤ 2 * q * max (seq.minVal c i) (seq.minVal c m)`. -/
theorem min_middle {c : Values V} (hc : 0 ≤ c) (hq : 0 ≤ q) (hhalf : q < 1 / 2)
    {i j m : ℕ} (h₁ : i < j) (h₂ : j < m) (hm : m < L * (k + 2)) :
    seq.minVal c j ≤ 2 * q * max (seq.minVal c i) (seq.minVal c m) := by
  let f := seq.minVal c
  obtain ⟨p, hp, ht⟩ := (Finset.Icc i m).exists_max_image f (by simp; omega)
  have bound : ∀ a, i ≤ a → a ≤ m → f a ≤ f p := fun a ha hb => ht a (Finset.mem_Icc.mpr ⟨ha, hb⟩)
  have interior : ∀ a, i < a → a < m → f a ≤ 2 * q * f p := by
    intro a ha hb
    have hh := seq.min_merge hc hq (j := a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega] at hh
    exact hh.trans (by
      change q * (f (a - 1) + f (a + 1)) ≤ _
      linarith [mul_le_mul_of_nonneg_left (bound (a - 1) (by omega) (by omega)) hq,
        mul_le_mul_of_nonneg_left (bound (a + 1) (by omega) (by omega)) hq])
  apply (interior j h₁ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases he : p = i
  · subst p
    exact le_max_left ..
  by_cases he' : p = m
  · subst p
    exact le_max_right ..
  have hp' := Finset.mem_Icc.mp hp
  have hh := interior p (by omega) (by omega)
  have hn : f p ≤ 0 := by nlinarith
  exact hn.trans ((seq.min_nonneg hc i).trans (le_max_left ..))

end StateSequence
end Cslib.Polyhedra.Hirsch.Layer
