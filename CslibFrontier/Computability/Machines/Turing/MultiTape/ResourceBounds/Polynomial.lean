/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (independent polynomial-growth algebra)
-- Moved unchanged from CslibFrontier/PolyTime; retain this home when resynchronizing vendored
-- rules.

public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Polynomial growth bounds relative to an input-size function

`Turing.MultiTapeTM.PolyBounded size u` states that an input-dependent quantity `u : α → ℕ` is
bounded by a polynomially bounded function (`Cslib.PolynomiallyBounded`) of an arbitrary size
measure `size : α → ℕ`, without referencing any machine semantics.

## Main definitions

* `Turing.MultiTapeTM.PolyBounded`: polynomial growth of `u` relative to a size function `size`.

## Main results

* `Turing.MultiTapeTM.PolyBounded.exists_le`, `Turing.MultiTapeTM.PolyBounded.of_forall_le`:
  equivalence with explicit bounds of the form `c * (size a + 1) ^ d` valid at every input,
  including size zero.
* `Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded`,
  `Turing.MultiTapeTM.PolyBounded.polynomiallyBounded`: conversion between `PolyBounded` and
  `Cslib.PolynomiallyBounded`.
* `Turing.MultiTapeTM.PolyBounded.mono`, `Turing.MultiTapeTM.PolyBounded.const`,
  `Turing.MultiTapeTM.PolyBounded.self`, `Turing.MultiTapeTM.PolyBounded.add`,
  `Turing.MultiTapeTM.PolyBounded.mul`, `Turing.MultiTapeTM.PolyBounded.pow`,
  `Turing.MultiTapeTM.PolyBounded.sum`, `Turing.MultiTapeTM.PolyBounded.comp`: monotonicity,
  algebraic closure under constants, sums, products, powers and finite sums, and substitution.
-/

namespace Turing.MultiTapeTM

/-! ### Polynomial bounds -/

-- vendored: express size-dependent bounds through cslib's `PolynomiallyBounded` and reuse
-- its closure rules; `exists_le` and `of_forall_le` preserve the original explicit-bound contract.
/-- `u` is bounded by a polynomially bounded function of `size`. This adapts
`Cslib.PolynomiallyBounded` to arbitrary inputs; it does not assert computability. -/
@[expose] public def PolyBounded {α : Type*} (size u : α → ℕ) : Prop :=
  ∃ bound : ℕ → ℕ, Cslib.PolynomiallyBounded bound ∧ ∀ a, u a ≤ bound (size a)

namespace PolyBounded

variable {α β : Type*} {size : α → ℕ} {u v : α → ℕ}

/-- Recover an explicit polynomial bound valid at every input, including size zero. -/
public theorem exists_le (h : PolyBounded size u) :
    ∃ c d, ∀ a, u a ≤ c * (size a + 1) ^ d := by
  obtain ⟨bound, hbound, h⟩ := h
  obtain ⟨c, d, hp⟩ := Cslib.polynomiallyBounded_iff_le.mp hbound
  exact ⟨c, d, fun a => (h a).trans (hp (size a))⟩

/-- Supply an explicit polynomial bound in the input size. -/
public theorem of_forall_le (c d : ℕ) (h : ∀ a, u a ≤ c * (size a + 1) ^ d) :
    PolyBounded size u :=
  ⟨_, Cslib.PolynomiallyBounded.of_forall_le c d (fun _ => le_rfl), h⟩

/-- Apply a polynomial bound to any input-size function. -/
public theorem of_polynomiallyBounded (size : α → ℕ) {bound : ℕ → ℕ}
    (hbound : Cslib.PolynomiallyBounded bound) : PolyBounded size (fun a => bound (size a)) :=
  ⟨bound, hbound, fun _ => le_rfl⟩

/-- With the identity size, the adapter gives CSLib's polynomial-growth predicate. -/
public theorem polynomiallyBounded {f : ℕ → ℕ} (h : PolyBounded id f) :
    Cslib.PolynomiallyBounded f :=
  let ⟨_, hbound, h⟩ := h
  hbound.mono_of_le h

/-- Pointwise monotonicity: any function bounded above by a polynomially bounded function is
polynomially bounded. -/
public theorem mono (h : PolyBounded size v) (huv : ∀ a, u a ≤ v a) : PolyBounded size u :=
  let ⟨bound, hbound, hv⟩ := h
  ⟨bound, hbound, fun a => (huv a).trans (hv a)⟩

/-- Any constant function is polynomially bounded in any input-size measure. -/
public theorem const (k : ℕ) : PolyBounded size fun _ => k :=
  of_polynomiallyBounded size (.const k)

/-- The input-size measure itself is polynomially bounded. -/
public theorem self : PolyBounded size size :=
  of_polynomiallyBounded size .id

/-- Pointwise sums of polynomially bounded functions are polynomially bounded. -/
public theorem add (hu : PolyBounded size u) (hv : PolyBounded size v) :
    PolyBounded size fun a => u a + v a :=
  let ⟨_, hp, hu⟩ := hu
  let ⟨_, hq, hv⟩ := hv
  ⟨_, hp.add hq, fun a => Nat.add_le_add (hu a) (hv a)⟩

/-- Pointwise products of polynomially bounded functions are polynomially bounded. -/
public theorem mul (hu : PolyBounded size u) (hv : PolyBounded size v) :
    PolyBounded size fun a => u a * v a :=
  let ⟨_, hp, hu⟩ := hu
  let ⟨_, hq, hv⟩ := hv
  ⟨_, hp.mul hq, fun a => Nat.mul_le_mul (hu a) (hv a)⟩

/-- Any fixed natural power of a polynomially bounded function is polynomially bounded. -/
public theorem pow (hu : PolyBounded size u) (d : ℕ) :
    PolyBounded size fun a => u a ^ d :=
  let ⟨_, hp, hu⟩ := hu
  ⟨_, hp.pow d, fun a => Nat.pow_le_pow_left (hu a) d⟩

/-- A fixed finite sum of polynomial bounds is polynomial in the same input size. -/
public theorem sum {ι : Type*} (s : Finset ι) {u : ι → α → ℕ}
    (hu : ∀ i ∈ s, PolyBounded size (u i)) :
    PolyBounded size (fun a => ∑ i ∈ s, u i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (size := size) 0)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hu i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- Substitution: if `v` is bounded by a polynomial in `size'` and `size' ∘ g` by a polynomial in
`size`, then `v ∘ g` is bounded by a polynomial in `size`. -/
public theorem comp {size' : β → ℕ} {v : β → ℕ} {g : α → β} (hv : PolyBounded size' v)
    (hg : PolyBounded size fun a => size' (g a)) : PolyBounded size fun a => v (g a) := by
  obtain ⟨c, d, hv⟩ := hv.exists_le
  obtain ⟨bound, hbound, hg⟩ := hg
  refine ⟨fun n => c * (bound n + 1) ^ d, by fun_prop, fun a => ?_⟩
  exact (hv (g a)).trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (Nat.add_le_add_right (hg a) 1) d))

end PolyBounded

end Turing.MultiTapeTM
