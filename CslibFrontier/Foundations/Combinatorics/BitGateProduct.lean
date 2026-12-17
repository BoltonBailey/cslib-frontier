/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BitGate
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-!
# Products of single-target bit gates

A *gate product* for a list of target bits is a composite of single-target gates (`IsBitGate`)
on those bits, the first target acting first. Products with targets `t₁ … t_r … t₁` (a *V shape*)
are the shape of the Beneš looping decomposition of a permutation of words
([Benes1964]; [DeVosVanRentergem2008]).

## Main definitions

* `Cslib.IsGateProduct`: a function is a product of gates on a list of target bits.
* `Cslib.vShape`: the V-shaped target list `t₁ … t_{r-1} t_r t_{r-1} … t₁` of `t₁ … t_r`.
* `Cslib.downSchedule`: `n` turns of the descending cycle of bits `n-1, …, 1, 0`.

## Main results

* `Cslib.IsGateProduct.append`: products compose along concatenated target lists.
* `Cslib.isBitGate_id`: the identity is a gate on every bit.
* `Cslib.isBitGate_of_forall_ne`: a permutation of words that keeps every bit but `i` is a gate on
  bit `i`.
* `Cslib.isGateProduct_vShape`: a permutation that keeps every bit outside a list `ts` is a gate
  product on `vShape ts`.
* `Cslib.IsGateProduct.of_sublist`: a gate product on `ts` is a gate product on every list that has
  `ts` as a sublist, with identity gates in the gaps.
* `Cslib.length_vShape`: `vShape ts` has `2 * ts.length - 1` entries.
* `Cslib.isGateProduct_vShape_finRange`: every permutation of `n`-bit words is a product of gates
  on `vShape (List.finRange n).reverse`, that is on the bits `n-1, …, 1, 0, 1, …, n-1`. The V shape
  has `2n - 1` slots for `n ≥ 1`, and zero slots at `n = 0`.
* `Cslib.vShape_sublist_flatten_replicate`: `vShape ts` is a sublist of `ts.length` consecutive
  copies of `ts`, so a V shape fits in as many turns of `ts` as `ts` has entries.
* `Cslib.length_downSchedule`: `downSchedule n` has `n ^ 2` entries.
* `Cslib.isGateProduct_downSchedule`: every permutation of `n`-bit words is a gate product on
  `downSchedule n`.

## References

* [V. E. Beneš, *Optimal rearrangeable multistage connecting networks*][Benes1964]
* [A. De Vos and Y. Van Rentergem, *Young subgroups for reversible computers*]
  [DeVosVanRentergem2008]
-/

@[expose] public section

namespace Cslib

variable {n : ℕ}

/-- `G` is a product of single-target bit gates on the bits `ts`, the first bit of `ts` acting
first. -/
inductive IsGateProduct :
    List (Fin n) → ((Fin n → ZMod 2) → Fin n → ZMod 2) → Prop
  /-- The empty product is the identity. -/
  | nil : IsGateProduct [] id
  /-- A gate on `t`, followed by a product on `ts`. -/
  | cons {t : Fin n} {ts : List (Fin n)} {G F : (Fin n → ZMod 2) → Fin n → ZMod 2} :
      IsBitGate t G → IsGateProduct ts F → IsGateProduct (t :: ts) (F ∘ G)

/-- The identity is a gate on every bit: its control is `0`. -/
theorem isBitGate_id (i : Fin n) : IsBitGate i (id : (Fin n → ZMod 2) → Fin n → ZMod 2) :=
  ⟨fun _ => 0, fun _ => rfl, funext fun w => by simp [bitGate]⟩

/-- A single gate is a product on its one target. -/
theorem IsGateProduct.single {t : Fin n} {G : (Fin n → ZMod 2) → Fin n → ZMod 2}
    (hG : IsBitGate t G) : IsGateProduct [t] G := by
  have h := IsGateProduct.cons hG IsGateProduct.nil
  exact h

private theorem flipBit_ne_self (i : Fin n) (w : Fin n → ZMod 2) : flipBit i w ≠ w := fun h =>
  by simpa using congrFun h i

/-- A permutation of words that keeps every bit other than `i` is a gate on bit `i`. Flipping bit
`i` of a word flips bit `i` of its image, because the two images agree off `i` and differ. -/
theorem isBitGate_of_forall_ne (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (hπ : ∀ j, j ≠ i → ∀ w, π w j = w j) :
    IsBitGate i (π : (Fin n → ZMod 2) → Fin n → ZMod 2) := by
  refine ⟨fun w => w i + π w i, fun w => ?_, funext fun w => ?_⟩
  · have hne : π (flipBit i w) i ≠ π w i := fun h => by
      refine flipBit_ne_self i w (π.injective (funext fun j => ?_))
      by_cases hj : j = i
      · subst hj
        exact h
      · rw [hπ j hj (flipBit i w), hπ j hj w, flipBit_apply_of_ne hj]
    have h1 : π (flipBit i w) i = π w i + 1 :=
      sub_eq_iff_eq_add'.mp
        (Cslib.ForMathlib.ZMod.ne_zero_iff_eq_one.mp (sub_ne_zero.mpr hne))
    change flipBit i w i + π (flipBit i w) i = w i + π w i
    rw [flipBit_apply_self, h1]
    linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  · funext j
    by_cases hj : j = i
    · subst hj
      exact (bitGate_apply_self_add j (fun v => π v j) w).symm
    · rw [bitGate_apply_of_ne hj, hπ j hj]

/-- Gate products compose along concatenated target lists: `G` after `F`. -/
theorem IsGateProduct.append {ts us : List (Fin n)}
    {F G : (Fin n → ZMod 2) → Fin n → ZMod 2} (hF : IsGateProduct ts F)
    (hG : IsGateProduct us G) : IsGateProduct (ts ++ us) (G ∘ F) := by
  induction hF with
  | nil => simpa using hG
  | cons hH _ ih =>
    have h := IsGateProduct.cons hH ih
    exact h

/-- The V-shaped target list of `t₁ … t_r`: `t₁ … t_{r-1} t_r t_{r-1} … t₁`, with `2r - 1`
entries for `r ≥ 1`. -/
def vShape {α : Type*} : List α → List α
  | [] => []
  | [t] => [t]
  | t :: s :: ts => t :: (vShape (s :: ts) ++ [t])

/-- **The V-shaped decomposition** ([Benes1964]; [DeVosVanRentergem2008]). A permutation of words
that keeps every bit outside the list `ts` is a product of single-target gates on the V-shaped
list `vShape ts`. The proof peels off the outer gates with `exists_bitGate_split`, applies the
induction hypothesis to the middle bijection, and ends with the permutation that moves only the
innermost bit, which is one gate (`isBitGate_of_forall_ne`). -/
theorem isGateProduct_vShape {ts : List (Fin n)}
    (π : Equiv.Perm (Fin n → ZMod 2)) (hπ : ∀ j, j ∉ ts → ∀ w, π w j = w j) :
    IsGateProduct (vShape ts) (π : (Fin n → ZMod 2) → Fin n → ZMod 2) := by
  induction ts generalizing π with
  | nil =>
    have : (π : (Fin n → ZMod 2) → Fin n → ZMod 2) = id :=
      funext fun w => funext fun j => hπ j (List.not_mem_nil) w
    rw [this]
    exact .nil
  | cons t rest ih =>
    rcases rest with _ | ⟨s, rest⟩
    · exact .single (isBitGate_of_forall_ne π t fun j hj => hπ j (by simp [hj]))
    · obtain ⟨A, B, C, hA, hC, hB, hBi, hBj, hABC⟩ := exists_bitGate_split π t
      let B' : Equiv.Perm (Fin n → ZMod 2) := Equiv.ofBijective B hB
      have hmid : IsGateProduct (vShape (s :: rest)) (B' : (Fin n → ZMod 2) → Fin n → ZMod 2) := by
        refine ih B' fun j hj w => ?_
        by_cases hjt : j = t
        · subst hjt
          exact hBi w
        · exact hBj j (hπ j (by simp [hjt, hj])) w
      have hπeq : (π : (Fin n → ZMod 2) → Fin n → ZMod 2) = (A ∘ B') ∘ C :=
        funext fun w => hABC w
      rw [hπeq, vShape]
      have h := IsGateProduct.cons hC ((hmid.append (IsGateProduct.single hA)))
      exact h

/-- The V shape of `r ≥ 1` targets has `2r - 1` entries. -/
theorem length_vShape {α : Type*} (ts : List α) : (vShape ts).length = 2 * ts.length - 1 := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases rest with _ | ⟨s, rest⟩
    · rfl
    · rw [vShape]
      simp only [List.length_cons, List.length_append, List.length_nil] at ih ⊢
      omega

/-- A gate product on `ts` is also one on any list `us` that contains `ts` as a sublist: the
extra targets get identity gates. -/
theorem IsGateProduct.of_sublist {ts us : List (Fin n)} (h : ts.Sublist us)
    {G : (Fin n → ZMod 2) → Fin n → ZMod 2} (hG : IsGateProduct ts G) : IsGateProduct us G := by
  induction h generalizing G with
  | slnil => exact hG
  | cons a _ ih =>
    have h := IsGateProduct.cons (isBitGate_id a) (ih hG)
    exact h
  | cons_cons a _ ih =>
    cases hG with
    | cons hH hF => exact .cons hH (ih hF)

/-- **Every permutation of `n`-bit words is a gate product on `2n - 1` gates for `n ≥ 1` and on
zero gates at `n = 0`**, on the bits `n-1, …, 1, 0, 1, …, n-1` in that order
([Benes1964]; [DeVosVanRentergem2008]). This is `isGateProduct_vShape` for the list of all bits.
-/
theorem isGateProduct_vShape_finRange (π : Equiv.Perm (Fin n → ZMod 2)) :
    IsGateProduct (vShape (List.finRange n).reverse)
      (π : (Fin n → ZMod 2) → Fin n → ZMod 2) :=
  isGateProduct_vShape π fun j hj _ => absurd (by simp) hj

private theorem flatten_replicate_sublist {α : Type*} {a b : List α} (h : a.Sublist b)
    (k : ℕ) : (List.replicate k a).flatten.Sublist (List.replicate k b).flatten := by
  induction k with
  | zero => exact List.Sublist.slnil
  | succ k ih => simpa [List.replicate_succ] using h.append ih

/-- **A V shape fits in `r` turns.** `vShape ts` is a sublist of `ts.length` consecutive copies
of `ts`: the first copy supplies the descent, and each later copy supplies one entry of the
ascent. -/
theorem vShape_sublist_flatten_replicate {α : Type*} (ts : List α) :
    (vShape ts).Sublist (List.replicate ts.length ts).flatten := by
  induction ts with
  | nil => exact List.nil_sublist _
  | cons t rest ih =>
    rcases rest with _ | ⟨s, rest⟩
    · simp [vShape]
    · rw [vShape]
      set r : List α := s :: rest with hr
      obtain ⟨m, hm⟩ : ∃ m, r.length = m + 1 := ⟨rest.length, rfl⟩
      rw [hm] at ih
      have hlen : (t :: r).length = m + 2 := by simp [hm]
      rw [hlen, List.replicate_succ', List.replicate_succ, List.flatten_append, List.flatten_cons,
        List.flatten_singleton, List.cons_append, List.cons_append]
      have h1 : (vShape r).Sublist (r ++ (List.replicate m (t :: r)).flatten) := by
        have h2 := flatten_replicate_sublist (List.sublist_cons_self t r) m
        rw [List.replicate_succ, List.flatten_cons] at ih
        exact ih.trans (List.Sublist.append (List.Sublist.refl r) h2)
      exact List.Sublist.cons_cons t
        (by simpa using h1.append (List.singleton_sublist.mpr List.mem_cons_self))

/-- The descending schedule, intended for the wrapped de Bruijn routing step that #8457 still
tracks: `n` turns of the bits `n-1, …, 1, 0` in descending order. -/
def downSchedule (n : ℕ) : List (Fin n) :=
  (List.replicate n (List.finRange n).reverse).flatten

/-- `downSchedule n` has `n ^ 2` entries. -/
theorem length_downSchedule (n : ℕ) : (downSchedule n).length = n ^ 2 := by
  simp [downSchedule, List.length_flatten, List.map_replicate, sq]

/-- **Every permutation of `n`-bit words is a gate product on `n` turns of the descending
cycle of bits**, the descending schedule intended for the wrapped de Bruijn routing step that
#8457 still tracks. The schedule has `n ^ 2` slots. The V shape of
`isGateProduct_vShape_finRange` fits in the schedule
(`vShape_sublist_flatten_replicate`), and the padding positions are filled with identity gates.
The padding is not always a majority: at widths two and three it is one of four and four of nine
slots. -/
theorem isGateProduct_downSchedule (π : Equiv.Perm (Fin n → ZMod 2)) :
    IsGateProduct (downSchedule n) (π : (Fin n → ZMod 2) → Fin n → ZMod 2) := by
  refine (isGateProduct_vShape_finRange π).of_sublist ?_
  have h := vShape_sublist_flatten_replicate (List.finRange n).reverse
  simpa [downSchedule] using h

end Cslib
