/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Minimum and maximum of computed binary naturals

Polynomial-time closure rules for the pointwise minimum and maximum of two binary-encoded natural
numbers (`encNat`), derived from `ComputableInPolyTime.binary_le'` and `ite_decide`. They fix
both intermediate number encodings and extract the local binary-order certificates used by
`Classes.IP.PSPACE` so other clients can reuse the same arithmetic while keeping automation
registration local.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binary_max'`: pointwise maximum of two
  polynomial-time computable binary natural numbers is polynomial-time computable.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_min'`: pointwise minimum of two
  polynomial-time computable binary natural numbers is polynomial-time computable.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_foldl_max`: the maximum `l.foldl max init` of a
  polynomial-time computable list of binary natural numbers is polynomial-time computable.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_min?_getD`: the minimum `l.min?.getD d` of a
  polynomial-time computable list of binary natural numbers is polynomial-time computable.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_succ_binary`: convert unary `κ` to binary
  `κ + 1`.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt_unary_succ`: compare binary `t` against
  `κ + 1` for unary `κ`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}

/-- Maximum of two computed binary naturals. -/
theorem binary_max' (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun x => max (left x) (right x)) input encNat := by
  simp only [max_def]
  exact ite_decide (binary_le' hl hr) hr hl

/-- Minimum of two computed binary naturals. -/
theorem binary_min' (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun x => min (left x) (right x)) input encNat := by
  simp only [min_def]
  exact ite_decide (binary_le' hl hr) hl hr

/-- The maximum `(l x).foldl max init` of a computed list of binary naturals. -/
theorem binary_foldl_max {l : α → List ℕ} (init : ℕ)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).foldl max init) input encNat :=
  foldl_inv (encA := encNat) hl (const init) (binary_max' (fst encNat encNat) (snd encNat encNat))
    (fun x acc => acc = init ∨ acc ∈ l x) (fun _ => .inl rfl)
    (fun _ acc a ha hinv => (max_choice acc a).elim (·.symm ▸ hinv) (·.symm ▸ .inr ha))
    (size := fun x => (encList encNat (l x)).length + (encNat init).length)
    (by growth_poly)
    fun _ _ h => h.elim (by rintro rfl; omega)
      fun hm => (length_le_encList_of_mem encNat hm).trans (Nat.le_add_right _ _)

/-- The minimum `(l x).min?.getD d` of a computed list of binary naturals, defaulting to `d`
when the list is empty. -/
theorem binary_min?_getD {l : α → List ℕ} (d : ℕ)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).min?.getD d) input encNat := by
  have hinner : ComputableInPolyTime (fun xs : List ℕ => xs.tail.foldl min (xs.headD d))
      (encList encNat) encNat :=
    foldl_inv (encA := encNat) (by fun_prop) (by fun_prop)
      (binary_min' (fst encNat encNat) (snd encNat encNat))
      (fun xs acc => acc = xs.headD d ∨ acc ∈ xs.tail) (fun _ => .inl rfl)
      (fun _ acc a ha hinv => (min_choice acc a).elim (·.symm ▸ hinv) (·.symm ▸ .inr ha))
      (size := fun xs => (encList encNat xs).length + (encNat d).length)
      (by growth_poly)
      fun xs _ h => h.elim
        (fun h0 => by
          cases xs with
          | nil => simp [h0]
          | cons x xs =>
            rw [h0, List.headD_cons]
            exact (length_le_encList_of_mem encNat (List.mem_cons_self (a := x) (l := xs))).trans
              (Nat.le_add_right _ _))
        (fun hm => (length_le_encList_of_mem encNat (List.mem_of_mem_tail hm)).trans
          (Nat.le_add_right _ _))
  have hmin : ComputableInPolyTime (fun xs : List ℕ => xs.min?.getD d)
      (encList encNat) encNat := by
    refine hinner.of_enc_eq fun xs => ?_
    cases xs with
    | nil => rfl
    | cons x xs => rw [List.min?_cons', Option.getD_some, List.headD_cons, List.tail_cons]
  exact hmin.comp hl

/-- Convert a unary natural `κ` to binary `κ + 1` (`encNat`). -/
theorem unary_succ_binary {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ input encUnary) :
    ComputableInPolyTime (fun a => κ a + 1) input encNat :=
  binary_add' (unary_to_binary.comp hκ) (const 1)

/-- Compare a binary `encNat` value against `κ + 1` with `κ` encoded in unary. -/
theorem binary_lt_unary_succ {t κ : α → ℕ}
    (ht : ComputableInPolyTime t input encNat)
    (hκ : ComputableInPolyTime κ input encUnary) :
    ComputableInPolyTime (fun a => decide (t a < κ a + 1)) input encBool :=
  binary_lt' ht (unary_succ_binary hκ)

end Turing.MultiTapeTM.ComputableInPolyTime
