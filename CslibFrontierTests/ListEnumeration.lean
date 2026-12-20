/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Data.List.Equiv
import CslibFrontier.Foundations.Data.List.LengthCounting
import Mathlib.Data.Finset.Prod

/-!
Boundary checks for ordered list enumerations (repeated values, empty factors/summands) and
bounded-multiplicity list length counting (noninjective families and zero boundaries).
-/

open Cslib.ForMathlib.Finset (card_sub_mul_pow_mul_le_sum_length card_sub_pow_mul_le_sum_length)

namespace CslibFrontierTests.ListEnumeration

private def reversedBits : List.Enumeration [true, false] (id : Bool → Bool) :=
  .ofNodup _ (by decide) (by intro b; cases b <;> simp)

private def repeated : List.Enumeration [0, 0, 1, 1]
    (fun p : Fin 2 × Bool => p.1.val) :=
  ((List.Enumeration.range 2).prod reversedBits).map Prod.fst

example : List.ofFn (fun i : Fin 4 => repeated.equiv i) =
    [(0, true), (0, false), (1, true), (1, false)] := by decide

example : repeated.equiv 0 ≠ repeated.equiv 1 := by decide

example : List.ofFn (fun i : Fin 4 =>
    (repeated.reindex (Equiv.prodComm _ _)).equiv i) =
      [(true, 0), (false, 0), (true, 1), (false, 1)] := by decide

private def appended : List.Enumeration [7, 7] (Sum.elim (fun _ : Unit => 7) (fun _ : Unit => 7)) :=
  (List.Enumeration.singleton 7).append (List.Enumeration.singleton 7)

example : appended.equiv 0 = Sum.inl () ∧ appended.equiv 1 = Sum.inr () := by decide

-- Empty factors and summands work without nonemptiness assumptions.
example : ((List.Enumeration.range 0).append (List.Enumeration.singleton 9)).equiv ⟨0, by decide⟩ =
    Sum.inr () ∧
    ((List.Enumeration.singleton 9).append (List.Enumeration.range 0)).equiv ⟨0, by decide⟩ =
    Sum.inl () := by decide

/-! ### Bounded-multiplicity list length counting -/

private def family : Finset (List Unit × Bool) :=
  ({[], [()], [(), ()]} : Finset (List Unit)) ×ˢ Finset.univ

-- The length lower bound applies although `Prod.fst` is not injective on `family`.
example : ¬ Set.InjOn (Prod.fst : List Unit × Bool → List Unit) (family : Set _) ∧
    2 ≤ ∑ p ∈ family, p.1.length := by
  refine ⟨fun h => ?_, ?_⟩
  · have heq := h (x₁ := ([], false)) (by simp [family])
      (x₂ := ([], true)) (by simp [family]) rfl
    exact Bool.false_ne_true (congrArg Prod.snd heq)
  · have hf (l : List Unit) : (family.filter fun p => p.1 = l).card ≤ 2 := by
      calc _ ≤ (Finset.univ : Finset Bool).card :=
            Finset.card_le_card_of_injOn (fun p => p.2) (fun _ _ => Finset.mem_univ _)
              (fun p hp q hq heq => Prod.ext
                ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq)
        _ = 2 := by decide
    simpa [family] using card_sub_mul_pow_mul_le_sum_length hf 1

-- Zero multiplicity bound on the empty family and zero threshold on a nonempty family.
example : (0 - 0 * (Fintype.card Unit + 1) ^ 3) * 3 ≤
    ∑ p ∈ (∅ : Finset (List Unit)), p.length ∧
    (({[()]} : Finset (List Unit)).card - (Fintype.card Unit + 1) ^ 0) * 0 ≤
    ∑ l ∈ ({[()]} : Finset (List Unit)), l.length :=
  ⟨card_sub_mul_pow_mul_le_sum_length (s := ∅) (f := id) (M := 0) (by intro l; simp) 3,
    card_sub_pow_mul_le_sum_length (f := id) (fun _ _ _ _ h => h) 0⟩

end CslibFrontierTests.ListEnumeration
