/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/SetTheory/Cardinal/Finite.lean`, which has `Nat.card`
-- and imports `Equiv.ofFiberEquiv` and `Fintype.card`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Label-preserving bijections and fiber cardinalities

Two labelings `f : α → γ` and `g : β → γ` of finite types are related by a label-preserving
bijection `e : α ≃ β`, `g (e a) = f a`, exactly when every label is used equally often:
the fibers of `f` and `g` have the same cardinality, or equivalently the multisets of labels
`univ.val.map f` and `univ.val.map g` agree. Mathlib builds the bijection from fiberwise ones
(`Equiv.ofFiberEquiv`); this file records the resulting characterization.

Numbering each finite fiber also orders its positions in a chain. The first position has the
label itself as predecessor. Every later position has the preceding position in the same fiber.

## Main results

* `Cslib.ForMathlib.Equiv.exists_apply_eq_iff_card_fiber_eq`: a label-preserving bijection exists
  exactly when all fibers have equal cardinality.
* `Cslib.ForMathlib.Equiv.sigmaFinFiberEquiv`: enumerate each finite fiber, preserving its label.
* `Cslib.fiberPredecessor_injective`: distinct positions have distinct chain predecessors.
* `Cslib.ForMathlib.Equiv.exists_apply_eq_iff_map_univ_eq`: the same condition as an equation of
  label multisets.
* `Cslib.ForMathlib.Multiset.count_map_univ`: the multiplicity of a label is the cardinality of its
  fiber.
* `Cslib.ForMathlib.Multiset.map_univ_eq_iff_card_fiber_eq`: the label multiset of `f` is a given
  multiset `s` exactly when every element of `s` labels as many points as its multiplicity and
  every label of `f` occurs in `s`.
-/

public section

variable {α β γ : Type*}

namespace Cslib.ForMathlib.Equiv

/-- Enumerate the elements of each fiber of `f` by its cardinality. -/
noncomputable def sigmaFinFiberEquiv (f : α → β) [Finite α] :
    (Σ b : β, Fin (Nat.card {a // f a = b})) ≃ α :=
  (Equiv.sigmaCongrRight fun b => (Finite.equivFin {a // f a = b}).symm).trans
    (Equiv.sigmaFiberEquiv f)

/-- The label of an enumerated element is the label of its indexed fiber. -/
theorem apply_sigmaFinFiberEquiv (f : α → β) [Finite α]
    (i : Σ b : β, Fin (Nat.card {a // f a = b})) : f (sigmaFinFiberEquiv f i) = i.1 :=
  ((Finite.equivFin {a // f a = i.1}).symm i.2).property

/-- **Label-preserving bijections.** Labelings `f : α → γ` and `g : β → γ` of finite types are
related by a bijection `e` with `g (e a) = f a` exactly when every label `c` is the label of equally
many points of `α` and of `β`. -/
theorem exists_apply_eq_iff_card_fiber_eq [Finite α] [Finite β] {f : α → γ} {g : β → γ} :
    (∃ e : α ≃ β, ∀ a, g (e a) = f a) ↔
      ∀ c, Nat.card {a // f a = c} = Nat.card {b // g b = c} := by
  refine ⟨fun ⟨e, he⟩ c => Nat.card_congr (e.subtypeEquiv fun a => by rw [he]), fun h => ?_⟩
  exact ⟨Equiv.ofFiberEquiv fun c => (Finite.card_eq.1 (h c)).some, Equiv.ofFiberEquiv_map _⟩

end Cslib.ForMathlib.Equiv

namespace Cslib

/-- The first position of each fiber reads the label. Each later position reads its predecessor. -/
@[expose] def fiberPredecessor (f : α → β) :
    (Σ b : β, Fin (Nat.card {a // f a = b})) → β ⊕ (Σ b : β, Fin (Nat.card {a // f a = b}))
  | ⟨b, ⟨0, _⟩⟩ => .inl b
  | ⟨b, ⟨i + 1, hi⟩⟩ => .inr ⟨b, ⟨i, Nat.lt_of_succ_lt hi⟩⟩

/-- Distinct fiber positions have distinct predecessors. -/
theorem fiberPredecessor_injective (f : α → β) : Function.Injective (fiberPredecessor f) := by
  rintro ⟨a, ⟨i, hi⟩⟩ ⟨b, ⟨j, hj⟩⟩ h
  cases i with
  | zero =>
    cases j with
    | zero =>
      obtain rfl : a = b := Sum.inl.inj h
      rfl
    | succ j => cases h
  | succ i =>
    cases j with
    | zero => cases h
    | succ j =>
      have hindex := Sum.inr.inj h
      obtain rfl : a = b := congrArg Sigma.fst hindex
      have he : i = j := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hindex).2)
      subst j
      rfl

/-- If positions copy from their predecessors, each position carries its fiber's label value. -/
theorem eq_fiberValue_of_eq_predecessor (f : α → β) (base : β → γ)
    (values : (Σ b : β, Fin (Nat.card {a // f a = b})) → γ)
    (h : ∀ i, values i = (fiberPredecessor f i).elim base values)
    (i : Σ b : β, Fin (Nat.card {a // f a = b})) : values i = base i.1 := by
  obtain ⟨b, ⟨k, hk⟩⟩ := i
  induction k with
  | zero => exact h ⟨b, ⟨0, hk⟩⟩
  | succ k ih =>
    exact (h ⟨b, ⟨k + 1, hk⟩⟩).trans (ih (Nat.lt_of_succ_lt hk))

end Cslib

namespace Cslib.ForMathlib.Multiset

/-- In the multiset of labels of `f : α → γ` on a finite type, the multiplicity of a label is the
number of points carrying it. -/
theorem count_map_univ [Fintype α] [DecidableEq γ] (f : α → γ) (c : γ) :
    (Finset.univ.val.map f).count c = Nat.card {a // f a = c} := by
  rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq_comm (a := c)]
  rfl

/-- The multiset of labels of `f : α → γ` on a finite type is `s` exactly when every element `c`
of `s` labels as many points as its multiplicity in `s`, and every label of `f` lies in `s`. -/
theorem map_univ_eq_iff_card_fiber_eq [Fintype α] [DecidableEq γ] {f : α → γ}
    {s : Multiset γ} :
    Finset.univ.val.map f = s ↔
      (∀ c ∈ s, Nat.card {a // f a = c} = s.count c) ∧ ∀ a, f a ∈ s := by
  constructor
  · rintro rfl
    exact ⟨fun c _ => (count_map_univ f c).symm,
      fun a => Multiset.mem_map_of_mem f (Finset.mem_univ_val a)⟩
  · rintro ⟨hs, hf⟩
    refine Multiset.ext.2 fun c => ?_
    rw [count_map_univ]
    by_cases hc : c ∈ s
    · exact hs c hc
    · rw [Multiset.count_eq_zero.2 hc, Nat.card_eq_zero]
      exact Or.inl ⟨fun ⟨a, ha⟩ => hc (ha ▸ hf a)⟩

end Cslib.ForMathlib.Multiset

namespace Cslib.ForMathlib.Equiv

/-- **Label-preserving bijections, multiset form.** Labelings `f : α → γ` and `g : β → γ` of finite
types are related by a bijection `e` with `g (e a) = f a` exactly when they have the same multiset
of labels. -/
theorem exists_apply_eq_iff_map_univ_eq [Fintype α] [Fintype β] {f : α → γ} {g : β → γ} :
    (∃ e : α ≃ β, ∀ a, g (e a) = f a) ↔
      Finset.univ.val.map f = Finset.univ.val.map g := by
  classical
  rw [exists_apply_eq_iff_card_fiber_eq, Multiset.ext]
  simp only [Cslib.ForMathlib.Multiset.count_map_univ]

end Cslib.ForMathlib.Equiv
