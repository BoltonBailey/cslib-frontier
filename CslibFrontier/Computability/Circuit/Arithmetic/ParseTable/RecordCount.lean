/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.Preorder

/-!
# Counting checked preorder streams

Each processor queries one input monomial, and all processors contribute to the same
parameter exponent. Every contributing parse has exactly `2 * n - 1` preorder records.
The leaf and branch tags make each tree self-delimiting. Even if a split degree is capped,
the stream determines the parse, so a fixed-length word preserves its multiplicity.

## Main results

* `length_preorder` counts records at any degree.
* `preorder_injective` recovers the ordered parse even when degree splits are capped.
* `coeff_contraction_eq_card_records` counts assignments and record arrays by checking
  the pending stack, the leaf exponents and the parameter totals.

This is a step toward the coefficient verifier of #8623.
-/

public section

open Finset MvPolynomial

namespace Cslib.Circuits.Arithmetic.ParseTable

variable {m s n : ℕ}

/-- A degree-`d` derivation has exactly `2d - 1` records, one for each node. -/
theorem length_preorder (d : ℕ) (g : Fin (s + 1)) :
    ∀ t : (derivations m s n d g).Choice,
      ((derivations m s n d g).preorder t).length = 2 * d - 1 := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations]; intro t; exact t.elim
    | 1 => rw [derivations]; intro t; rfl
    | d + 2 =>
      rw [derivations]
      rintro ⟨e, a, b, l, r⟩
      have he := e.isLt
      change (_ :: (_ ++ _)).length = _
      rw [List.length_cons, List.length_append, ih (e + 1) (by omega), ih (d + 1 - e) (by omega)]
      omega

/-- The leaf and branch tags determine where the first complete tree ends. -/
private theorem preorder_suffix (d : ℕ) (g : Fin (s + 1)) :
    ∀ (t : (derivations m s n d g).Choice) (d' : ℕ) (g' : Fin (s + 1))
      (u : (derivations m s n d' g').Choice) (x y : List (Param m s n)),
      (derivations m s n d g).preorder t ++ x =
        (derivations m s n d' g').preorder u ++ y → x = y := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    intro t d' g'
    revert t
    match d, d' with
    | 0, _ => rw [derivations]; intro t; exact t.elim
    | _, 0 =>
      have hempty : (derivations m s n 0 g').Choice → False := by
        rw [derivations]
        exact Empty.elim
      exact fun _ u => (hempty u).elim
    | 1, 1 =>
      rw [derivations, derivations]
      exact fun _ _ _ _ h => (List.cons.inj h).2
    | 1, _ + 2 | _ + 2, 1 =>
      rw [derivations, derivations]
      simp [Derivations.leaves, Derivations.branches]
    | d + 2, d' + 2 =>
      rw [derivations, derivations]
      rintro ⟨e, a, b, l, r⟩ ⟨e', a', b', l', r'⟩ x y h
      have he := e.isLt
      simp only [Derivations.branches, List.cons_append, List.append_assoc] at h
      exact ih (d + 1 - e) (by omega) b r _ b' r' _ _
        (ih (e + 1) (by omega) a l _ a' l' _ _ (List.cons.inj h).2)

/-- The stream determines the parse. The left tree's length recovers its degree, even
when the degree stored in the root record is capped. -/
theorem preorder_injective (d : ℕ) (g : Fin (s + 1)) :
    Function.Injective (derivations m s n d g).preorder := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations]; exact fun x => Empty.elim x
    | 1 =>
      rw [derivations]
      intro x y h
      exact congrArg Prod.snd (Sum.inl.inj (List.singleton_inj.mp h))
    | d + 2 =>
      rw [derivations]
      rintro ⟨e, a, b, l, r⟩ ⟨e', a', b', l', r'⟩ h
      change _ :: _ ++ _ = _ :: _ ++ _ at h
      obtain ⟨ht, hs⟩ := List.cons.inj h
      have he := e.isLt
      have he' := e'.isLt
      change Sum.inr _ = Sum.inr _ at ht
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at ht
      obtain ⟨-, rfl, rfl⟩ := ht
      have hr := preorder_suffix (m := m) (n := n) (e + 1) a l (e' + 1) a l' _ _ hs
      have hl := List.append_cancel_right (hr ▸ hs)
      have hh := congrArg List.length hl
      rw [length_preorder, length_preorder] at hh
      have hsame : e = e' := Fin.ext (by omega)
      subst e'
      obtain rfl := ih (e + 1) (by omega) a hl
      obtain rfl := ih (d + 1 - e) (by omega) b hr
      rfl

open Classical in
/-- Check the root and leaf records of each processor, with the parameter count aggregated
over all processors. The assignment type and the input queries are arbitrary. -/
@[expose] noncomputable def checkedRecords {A P : Type*} [Fintype A] [Fintype P]
    (query : A → P → Fin m →₀ ℕ) (ν : Param m s n →₀ ℕ) :
    Finset (A × (P → Fin (2 * n - 1) → Param m s n)) :=
  univ.filter fun w =>
    (∀ p, scan [⟨n, Fin.last s⟩] (List.ofFn (w.2 p)) = some [] ∧
      inputHistogram (List.ofFn (w.2 p)) = query w.1 p) ∧
    ∑ p, Multiset.toFinsupp (List.ofFn (w.2 p) : Multiset (Param m s n)) = ν

/-- A successful check accounts for exactly one parameter per record. -/
theorem checkedRecords_weight {A P : Type*} [Fintype A] [Fintype P]
    {query : A → P → Fin m →₀ ℕ} {ν : Param m s n →₀ ℕ}
    (w : ↥(checkedRecords query ν)) :
    ∑ j, ν j = Fintype.card P * (2 * n - 1) := by
  classical
  rw [← (mem_filter.mp w.property).2.2]
  simp only [sum_apply]
  rw [sum_comm]
  calc
    _ = ∑ _ : P, (2 * n - 1) := by
      refine sum_congr rfl fun p _ => ?_
      simpa [Finsupp.sum_fintype] using
        (List.ofFn (w.val.2 p) : Multiset (Param m s n)).toFinsupp_sum_eq
    _ = _ := by simp

/-- A coefficient of the contraction counts its checked fixed-length processor records. -/
theorem coeff_contraction_eq_card_records {A P : Type*} [Fintype A] [Fintype P]
    (query : A → P → Fin m →₀ ℕ) (ν : Param m s n →₀ ℕ) :
    (∑ a, ∏ p, coord m s n (query a p)).coeff ν = (checkedRecords query ν).card := by
  classical
  unfold checkedRecords
  let D := derivations m s n n (Fin.last s)
  let words (t : D.Choice) (j : Fin (2 * n - 1)) : Param m s n :=
    (D.preorder t).get (j.cast (length_preorder _ _ t).symm)
  have hw (t : D.Choice) : List.ofFn (words t) = D.preorder t := by
    exact (List.ofFn_congr (length_preorder _ _ t) (D.preorder t).get).symm.trans
      (List.ofFn_get (D.preorder t))
  rw [coeff_contraction_eq_card]
  apply congrArg Nat.cast
  apply card_bij (fun x _ => (x.1, fun p => words (x.2 p)))
  · rintro ⟨a, t⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    simp only [hw]
    exact ⟨fun p => ⟨(scan_eq_some_nil_iff n le_rfl _ _).mpr ⟨t p, rfl⟩, h.1 p⟩, h.2⟩
  · rintro ⟨a, t⟩ _ ⟨b, u⟩ _ h
    obtain ⟨rfl, htu⟩ := Prod.mk.inj h
    congr 1
    funext p
    apply preorder_injective n (Fin.last s)
    simpa only [hw] using congrArg List.ofFn (congrFun htu p)
  · rintro ⟨a, xs⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    choose t ht using fun p => (scan_eq_some_nil_iff n le_rfl _ _).mp (h.1 p).1
    refine ⟨(a, t), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun p => by simpa only [Derivations.inputs, ht] using (h.1 p).2,
        by simpa only [Derivations.params, ht] using h.2⟩
    · congr 1
      funext p
      exact List.ofFn_injective ((hw _).trans (ht p))

end Cslib.Circuits.Arithmetic.ParseTable
