/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Laws of functions of a uniform finite random variable, by counting

A function `f : Ω → α` of a uniformly distributed `ω` in a finite type `Ω` has a law, given here by
the counts `lawCount f a`, the number of `ω` with `f ω = a`. Two such functions, on possibly
different spaces, have the same law (`Cslib.Probability.SameLaw`) when their counts agree after
normalising by the sizes of the spaces. A family `V s` of functions has a **secret-independent
law** (`Cslib.Probability.LawIndep`) when every value is taken equally often for every `s`.
Everything is a statement about natural numbers, so a law of a small view can be checked by
`decide`.

## Main definitions

* `Cslib.Probability.lawCount`, `Cslib.Probability.SameLaw`.
* `Cslib.Probability.LawIndep`: a family of functions `V s` whose law does not depend on `s`.

## Main results

* `Cslib.Probability.SameLaw.map`: functions of variables with equal laws have equal laws (data
  processing), for any value type with decidable equality.
* `Cslib.Probability.lawCount_comp_equiv`: precomposing with a bijection keeps the counts.
* `Cslib.Probability.LawIndep.map`, `Cslib.Probability.LawIndep.prod`: functions and independent
  pairs of families with secret-independent laws.
* `Cslib.Probability.LawIndep.of_pair`: fixing an observed part of the randomness.
-/

@[expose] public section

namespace Cslib.Probability

open Finset

variable {Ω Ω' Ω'' α β γ : Type*}

section Count

variable [Fintype Ω] [Fintype Ω'] [Fintype Ω''] [DecidableEq α]

/-- The number of outcomes `ω` with `f ω = a`: the law of `f` under the uniform distribution on
`Ω`, not normalised. -/
def lawCount (f : Ω → α) (a : α) : ℕ := (univ.filter fun ω => f ω = a).card

theorem lawCount_eq_sum (f : Ω → α) (a : α) :
    lawCount f a = ∑ ω, if f ω = a then 1 else 0 := by
  unfold lawCount
  rw [Finset.card_filter]

theorem lawCount_le_card (f : Ω → α) (a : α) : lawCount f a ≤ Fintype.card Ω :=
  Finset.card_filter_le _ _

/-- Precomposing with a bijection does not change the counts. -/
theorem lawCount_comp_equiv (e : Ω' ≃ Ω) (f : Ω → α) (a : α) :
    lawCount (fun ω' => f (e ω')) a = lawCount f a := by
  rw [lawCount_eq_sum, lawCount_eq_sum]
  exact e.sum_comp (fun ω => if f ω = a then 1 else 0)

/-- The counts of a function of `f`, as a sum over any finite set containing the values of `f`. -/
theorem lawCount_comp_finset [DecidableEq γ] (V : α → γ) (f : Ω → α) (c : γ) (S : Finset α)
    (hS : ∀ ω, f ω ∈ S) :
    lawCount (fun ω => V (f ω)) c = ∑ a ∈ S, if V a = c then lawCount f a else 0 := by
  unfold lawCount
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S) (fun ω _ => hS ω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]
  split_ifs with h
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ω - ⟨h1, rfl⟩
    exact h h1

/-- The counts of a product of two functions on a product space. -/
theorem lawCount_prodMap [DecidableEq β] (f : Ω → α) (g : Ω' → β) (a : α) (b : β) :
    lawCount (fun p : Ω × Ω' => (f p.1, g p.2)) (a, b) = lawCount f a * lawCount g b := by
  simp only [lawCount_eq_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  by_cases h1 : f ω = a <;> by_cases h2 : g ω' = b <;> simp [h1, h2]

/-! ### Same law -/

/-- `f` and `g` (each of a uniform input) have the same law. Normalising by cross-multiplication
makes a function on an empty space have the same law as every function. -/
def SameLaw (f : Ω → α) (g : Ω' → α) : Prop :=
  ∀ a, lawCount f a * Fintype.card Ω' = lawCount g a * Fintype.card Ω

theorem SameLaw.refl (f : Ω → α) : SameLaw f f := fun _ => rfl

theorem SameLaw.symm {f : Ω → α} {g : Ω' → α} (h : SameLaw f g) : SameLaw g f :=
  fun a => (h a).symm

theorem SameLaw.trans [Nonempty Ω'] {f : Ω → α} {g : Ω' → α} {k : Ω'' → α}
    (h₁ : SameLaw f g) (h₂ : SameLaw g k) : SameLaw f k := by
  intro a
  have hpos : 0 < Fintype.card Ω' := Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc lawCount f a * Fintype.card Ω'' * Fintype.card Ω'
      = (lawCount f a * Fintype.card Ω') * Fintype.card Ω'' := by ring
    _ = (lawCount g a * Fintype.card Ω) * Fintype.card Ω'' := by rw [h₁ a]
    _ = (lawCount g a * Fintype.card Ω'') * Fintype.card Ω := by ring
    _ = (lawCount k a * Fintype.card Ω') * Fintype.card Ω := by rw [h₂ a]
    _ = lawCount k a * Fintype.card Ω * Fintype.card Ω' := by ring

/-- On one space, equal laws are equal counts. -/
theorem sameLaw_iff_lawCount_eq {f g : Ω → α} : SameLaw f g ↔ ∀ a, lawCount f a = lawCount g a := by
  refine ⟨fun h a => ?_, fun h a => by rw [h a]⟩
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have hf := lawCount_le_card f a
    have hg := lawCount_le_card g a
    omega
  · exact Nat.eq_of_mul_eq_mul_right hpos (h a)

/-- **Data processing**: functions of variables with equal laws have equal laws. -/
theorem SameLaw.map [DecidableEq γ] {f : Ω → α} {g : Ω' → α} (h : SameLaw f g) (V : α → γ) :
    SameLaw (fun ω => V (f ω)) (fun ω' => V (g ω')) := by
  intro c
  let S := Finset.univ.image f ∪ Finset.univ.image g
  rw [lawCount_comp_finset V f c S (fun ω => by simp [S]),
    lawCount_comp_finset V g c S (fun ω => by simp [S]), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · exact h a
  · simp

end Count

/-! ### Secret-independent laws -/

/-- **A secret-independent law**: under uniform randomness `r`, the view `V s r` has the same law
for every secret `s`, i.e. every value is taken equally often. -/
def LawIndep {σ R α : Type*} [Fintype R] [DecidableEq α] (V : σ → R → α) : Prop :=
  ∀ s s' a, lawCount (V s) a = lawCount (V s') a

/-- A secret-independent law is the same law (`Cslib.Probability.SameLaw`) for every two secrets. -/
theorem lawIndep_iff_sameLaw {σ R α : Type*} [Fintype R] [DecidableEq α] {V : σ → R → α} :
    LawIndep V ↔ ∀ s s', SameLaw (V s) (V s') := by
  simp only [LawIndep, sameLaw_iff_lawCount_eq]

/-- **A function of a view with a secret-independent law has one.** -/
theorem LawIndep.map {σ R α β : Type*} [Fintype R] [DecidableEq α] [DecidableEq β]
    {V : σ → R → α} (h : LawIndep V) (f : α → β) : LawIndep fun s r => f (V s r) :=
  lawIndep_iff_sameLaw.2 fun s s' => (lawIndep_iff_sameLaw.1 h s s').map f

/-- **Independent parts with secret-independent laws** give a pair with a secret-independent law,
the secret being the pair of the parts' secrets and the randomness the pair of their (independent,
uniform) randomness. -/
theorem LawIndep.prod {σ₁ σ₂ R₁ R₂ α β : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq α]
    [DecidableEq β] {V₁ : σ₁ → R₁ → α} {V₂ : σ₂ → R₂ → β} (h₁ : LawIndep V₁)
    (h₂ : LawIndep V₂) :
    LawIndep fun (s : σ₁ × σ₂) (r : R₁ × R₂) => (V₁ s.1 r.1, V₂ s.2 r.2) := by
  rintro s s' ⟨a, b⟩
  rw [lawCount_prodMap, lawCount_prodMap, h₁ s.1 s'.1 a, h₂ s.2 s'.2 b]

/-- **Fixing an observed part of the randomness**: if the view together with the part `p` of the
randomness has a secret-independent law, then the view has one for every fixed value of `p`. -/
theorem LawIndep.of_pair {σ R P α : Type*} [Fintype R] [Fintype P] [DecidableEq α] [DecidableEq P]
    {V : σ → R × P → α} (h : LawIndep fun s (x : R × P) => (V s x, x.2)) (p : P) :
    LawIndep fun s r => V s (r, p) := by
  have e : ∀ s a, lawCount (fun r => V s (r, p)) a =
      lawCount (fun x : R × P => (V s x, x.2)) (a, p) := fun s a => by
    rw [lawCount_eq_sum, lawCount_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
    simp
  intro s s' a
  rw [e, e]
  exact h s s' (a, p)

/-- **A function of two independent parts** with secret-independent laws has a secret-independent
law. -/
theorem LawIndep.of_prod {σ₁ σ₂ R₁ R₂ α β γ : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {V₁ : σ₁ → R₁ → α} {V₂ : σ₂ → R₂ → β}
    {V : σ₁ × σ₂ → R₁ × R₂ → γ} (h₁ : LawIndep V₁) (h₂ : LawIndep V₂) (g : α × β → γ)
    (e : ∀ s r, V s r = g (V₁ s.1 r.1, V₂ s.2 r.2)) : LawIndep V := by
  have hV : V = fun s r => g (V₁ s.1 r.1, V₂ s.2 r.2) := funext fun s => funext fun r => e s r
  rw [hV]
  exact (h₁.prod h₂).map g

/-! Clients. -/

/-- A one-time pad: under a uniform bit `r`, `s ⊕ r` has the same law for both secrets. -/
private example : SameLaw (fun r : Bool => xor false r) (fun r : Bool => xor true r) := by
  intro a
  cases a <;> decide

/-- Two independent pads, and any function of them, have secret-independent laws. -/
private example (V : Bool × Bool → ℕ) :
    LawIndep fun (s : Bool × Bool) (r : Bool × Bool) => V (xor s.1 r.1, xor s.2 r.2) := by
  have h : LawIndep fun (s r : Bool) => xor s r := fun s s' a => by
    revert s s' a
    decide
  exact (h.prod h).map V

end Cslib.Probability
