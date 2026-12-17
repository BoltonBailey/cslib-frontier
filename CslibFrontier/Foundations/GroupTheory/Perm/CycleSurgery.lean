/-
Copyright (c) 2026 OpenAI, Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib GroupTheory/Perm/Cycle)

public import CslibFrontier.Foundations.GroupTheory.Perm.InsertAfter
public import CslibFrontier.Foundations.GroupTheory.Perm.Doubled
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Complete orbit counts for permutation surgery

The orbit quotients count singleton cycles. Removing an isolated permutation point drops
one orbit; removing a point from a longer cycle preserves its orbit. The identities retain
the directed successor convention and serve face-cycle accounting for rotation surgery.

This module also provides transposition-invariant predicates (`Equiv.predicate_swap`),
bounded iteration characterization of `Equiv.Perm.SameCycle`, first-return paths and value
extensions across removed optional points, and bounded first-return periodic orbit scans
(`Function.firstReturnWord_eq`).
-/

public section

namespace Equiv

variable {α : Type*}

/-- A transposition preserves any predicate agreeing on its two interchanged points. -/
theorem predicate_swap [DecidableEq α] (p : α → Prop) (a b : α)
    (hab : p a ↔ p b) (x : α) : p (swap a b x) ↔ p x := by
  by_cases hxa : x = a
  · subst x; simpa only [swap_apply_left] using hab.symm
  · by_cases hxb : x = b
    · subst x; simpa only [swap_apply_right] using hab
    · rw [swap_apply_of_ne_of_ne hxa hxb]

end Equiv

namespace Equiv.Perm.CycleSurgery

open Equiv
open Insertion

variable {α : Type*} [DecidableEq α] [Finite α]

omit [DecidableEq α] in
private theorem sameCycle_predicate {f : Perm α} {p : α → Prop}
    (hp : ∀ x, p (f x) ↔ p x) {x y : α} (h : f.SameCycle x y) : p x ↔ p y :=
  Iff.of_eq (Perm.sameCycle_one.mp (h.map_of_semiconj
    (show Function.Semiconj p f (1 : Perm Prop) from fun z => propext (hp z))))

/-- An outgoing swap inside one orbit splits it along any invariant predicate separating
the two swapped points. Every other orbit retains its exact members. -/
theorem sameCycle_mul_swap_iff_of_separating {f : Perm α} {a b : α}
    (hab : f.SameCycle a b) (p : α → Prop) (ha : p a) (hb : ¬ p b)
    (hp : ∀ x, p ((f * swap a b) x) ↔ p x) (x y : α) :
    (f * swap a b).SameCycle x y ↔ f.SameCycle x y ∧ (p x ↔ p y) := by
  let g := f * swap a b
  have hswap (z : α) : f.SameCycle (swap a b z) z := by
    rcases eq_or_ne z a with rfl | hza
    · simpa only [swap_apply_left] using hab.symm
    rcases eq_or_ne z b with rfl | hzb
    · simpa only [swap_apply_right] using hab
    rw [swap_apply_of_ne_of_ne hza hzb]
  have hstep (z : α) : f.SameCycle (g z) z := Perm.sameCycle_apply_left.mpr (hswap z)
  have hsub {u v : α} (h : g.SameCycle u v) : f.SameCycle u v :=
    (sameCycle_predicate (p := f.SameCycle u) (fun z =>
      ⟨fun hz => hz.trans (hstep z), fun hz => hz.trans (hstep z).symm⟩) h).mp .rfl
  have hinvariant (q : α → Prop) (hq : ∀ z, q (g z) ↔ q z) (hqa : q a ↔ q b)
      (z : α) : q (f z) ↔ q z := by
    simpa [g] using (hq (swap a b z)).trans (Equiv.predicate_swap q a b hqa z)
  change g.SameCycle x y ↔ _
  refine ⟨fun h => ⟨hsub h, sameCycle_predicate hp h⟩, ?_⟩
  rintro ⟨hxy, hpxy⟩
  by_cases hxa : f.SameCycle x a
  · let q (z : α) := g.SameCycle a z ∨ g.SameCycle b z
    have hq : ∀ z, q (f z) ↔ q z := hinvariant q
      (fun _ => or_congr Perm.sameCycle_apply_right Perm.sameCycle_apply_right)
      ⟨fun _ => Or.inr .rfl, fun _ => Or.inl .rfl⟩
    have choose_orbit (z : α) (hz : f.SameCycle a z) :
        (p z → g.SameCycle a z) ∧ (¬ p z → g.SameCycle b z) := by
      have hcover := (sameCycle_predicate hq hz).mp (Or.inl .rfl)
      rcases hcover with hza | hzb
      · exact ⟨fun _ => hza, fun hn => (hn ((sameCycle_predicate hp hza).mp ha)).elim⟩
      · exact ⟨fun hz => (hb ((sameCycle_predicate hp hzb).mpr hz)).elim, fun _ => hzb⟩
    have hx := choose_orbit x hxa.symm
    have hy := choose_orbit y (hxa.symm.trans hxy)
    by_cases hpx : p x
    · exact (hx.1 hpx).symm.trans (hy.1 (hpxy.mp hpx))
    · exact (hx.2 hpx).symm.trans (hy.2 (hpx ∘ hpxy.mpr))
  · have hxb : ¬ f.SameCycle x b := fun h => hxa (h.trans hab.symm)
    have hq := hinvariant (g.SameCycle x) (fun _ => Perm.sameCycle_apply_right)
      ⟨fun h => (hxa (hsub h)).elim, fun h => (hxb (hsub h)).elim⟩
    exact (sameCycle_predicate hq hxy).mp .rfl

omit [DecidableEq α] in
private theorem sameCycle_optionCongr (f : Perm α) (a b : α) :
    Perm.SameCycle f.optionCongr (some a) (some b) ↔ f.SameCycle a b := by
  have hm : Function.Semiconj some f f.optionCongr := fun _ => rfl
  refine ⟨fun h => ?_, fun h => h.map_of_semiconj hm⟩
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact ⟨n, Option.some.inj (by
    rwa [zpow_natCast, ← Perm.iterate_eq_pow, hm.iterate_right n, Perm.iterate_eq_pow])⟩

/-- Adding a fixed permutation point adds one actual orbit, including when all old points
are absent. The old nontrivial and singleton cycles are both retained. -/
noncomputable def optionOrbitEquiv (f : Perm α) :
    Quotient (Perm.SameCycle.setoid f.optionCongr) ≃
      Option (Quotient (Perm.SameCycle.setoid f)) where
  toFun := Quotient.lift (Option.map (Quotient.mk _)) (by
    intro x y h
    cases x with
    | none =>
      have he := h.eq_of_left rfl
      cases he
      rfl
    | some a =>
      cases y with
      | none =>
        have he : some a = none := h.eq_of_right rfl
        cases he
      | some b =>
        exact congrArg some (Quotient.sound ((sameCycle_optionCongr f a b).mp h)))
  invFun q := match q with
    | none => Quotient.mk _ none
    | some q => Quotient.map some (fun a b h => (sameCycle_optionCongr f a b).mpr h) q
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    cases x <;> rfl
  right_inv := by
    intro q
    cases q with
    | none => rfl
    | some q => exact Quotient.inductionOn q fun _ => rfl

omit [DecidableEq α] in
/-- The additional singleton orbit is counted exactly once. -/
theorem card_orbits_optionCongr (f : Perm α) :
    Nat.card (Quotient (Perm.SameCycle.setoid f.optionCongr)) =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) + 1 := by
  classical
  rw [Nat.card_congr (optionOrbitEquiv f), Finite.card_option]

omit [DecidableEq α] in
/-- Removing a fixed point removes its one singleton orbit; it does not discard any other
fixed points or faces. -/
theorem card_orbits_removeNone_fixed (f : Perm (Option α)) (hn : f none = none) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) =
      Nat.card (Quotient (Perm.SameCycle.setoid (removeNone f))) + 1 := by
  classical
  have he : (removeNone f).optionCongr = f := by
    rw [map_equiv_removeNone, hn, swap_self, ← Equiv.Perm.one_def, one_mul]
  exact he ▸ card_orbits_optionCongr (removeNone f)

omit [DecidableEq α] in
/-- Deleting a permutation point preserves the orbit relation on every retained pair,
whether the deleted point was a singleton or belonged to a longer cycle. -/
theorem sameCycle_removeNone (f : Perm (Option α)) (a b : α) :
    Perm.SameCycle (removeNone f) a b ↔ f.SameCycle (some a) (some b) := by
  classical
  by_cases hn : f none = none
  · have he : (removeNone f).optionCongr = f := by
      rw [map_equiv_removeNone, hn, swap_self, ← Equiv.Perm.one_def, one_mul]
    exact he ▸ (sameCycle_optionCongr _ _ _).symm
  · exact sameCycle_removeNone_iff f hn a b

omit [Finite α] in
/-- Deletion commutes with swapping the outgoing successors of two retained points.
The removed point is fixed by the swap, but may lie anywhere in the original permutation. -/
theorem removeNone_mul_swap (f : Perm (Option α)) (a b : α) :
    removeNone (f * swap (some a) (some b)) = removeNone f * swap a b := by
  apply Equiv.optionCongr_injective
  calc
    _ = swap none ((f * swap (some a) (some b)) none) *
        (f * swap (some a) (some b)) := map_equiv_removeNone _
    _ = (swap none (f none) * f) * (swap a b).optionCongr := by
      simp [mul_assoc, swap_apply_of_ne_of_ne]
    _ = (removeNone f).optionCongr * (swap a b).optionCongr := by
      rw [map_equiv_removeNone]
    _ = _ := by
      ext (_ | _) <;> rfl

omit [DecidableEq α] [Finite α] in
/-- Deleting the extra point commutes with postcomposition by a permutation of the
retained points. The extra point need not be fixed by the first permutation. -/
theorem removeNone_mul_optionCongr (f : Perm (Option α)) (g : Perm α) :
    removeNone (f * g.optionCongr) = removeNone f * g := by
  classical
  apply Equiv.optionCongr_injective
  have hm : (removeNone f * g).optionCongr = (removeNone f).optionCongr * g.optionCongr := by
    ext (_ | _) <;> rfl
  have hnone : (f * g.optionCongr) none = f none := rfl
  rw [hm, map_equiv_removeNone, map_equiv_removeNone, hnone, mul_assoc]

omit [DecidableEq α] in
/-- Transporting a permutation retains its complete orbit count. -/
theorem card_orbits_permCongr {β : Type*} [Finite β] (e : α ≃ β) (f : Perm α) :
    Nat.card (Quotient (Perm.SameCycle.setoid (e.permCongr f))) =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
  refine (Nat.card_congr (Quotient.congr e fun x y => ?_)).symm
  exact (Perm.sameCycle_equiv_iff e f (e.permCongr f)
    (fun z => by simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]) x y).symm

omit [DecidableEq α] in
/-- Deleting a point drops exactly its singleton orbit when it is fixed. -/
theorem card_orbits_removeNone_add (f : Perm (Option α)) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) =
      Nat.card (Quotient (Perm.SameCycle.setoid (removeNone f))) +
        if f none = none then 1 else 0 := by
  classical
  by_cases hn : f none = none
  · simpa only [hn, ite_true] using card_orbits_removeNone_fixed f hn
  · simpa only [hn, ite_false, Nat.add_zero] using (card_orbits_removeNone f hn).symm

omit [DecidableEq α] in
/-- A permutation of retained points does not affect the number of singleton orbits lost
by deleting the extra point. All counts use the full orbit quotient. -/
theorem card_orbits_removeNone_balance (f : Perm (Option α)) (g : Perm α) :
    Nat.card (Quotient (Perm.SameCycle.setoid (f * g.optionCongr))) +
        Nat.card (Quotient (Perm.SameCycle.setoid (removeNone f))) =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) +
        Nat.card (Quotient (Perm.SameCycle.setoid (removeNone (f * g.optionCongr)))) := by
  classical
  have h₁ := card_orbits_removeNone_add (f * g.optionCongr)
  have h₂ := card_orbits_removeNone_add f
  have hnone : (f * g.optionCongr) none = f none := rfl
  rw [hnone] at h₁
  omega

private theorem card_orbits_twoPoints (f : Perm α) (a b : α) (hab : a ≠ b)
    (cover : ∀ x, x = a ∨ x = b) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = if f a = a then 2 else 1 := by
  classical
  let e := Equiv.optionSubtypeNe a
  let f' := e.symm.permCongr f
  let : Subsingleton {x : α // x ≠ a} := ⟨fun x y => Subtype.ext <|
    ((cover x).resolve_left x.property).trans ((cover y).resolve_left y.property).symm⟩
  let : Nonempty (Quotient (Perm.SameCycle.setoid (removeNone f'))) := ⟨Quotient.mk _ ⟨b, hab.symm⟩⟩
  have hc := card_orbits_removeNone_add f'
  have hfix : f' none = none ↔ f a = a := by
    change e.symm (f (e none)) = none ↔ f a = a
    rw [← e.symm_apply_apply none, e.symm.injective.eq_iff]
    simp [e]
  rw [Nat.card_unique (α := Quotient (Perm.SameCycle.setoid (removeNone f'))),
    card_orbits_permCongr, if_congr hfix rfl rfl] at hc
  split_ifs at hc ⊢ <;> omega

/-- Swapping two distinct outgoing successors splits their common orbit into two,
or merges their two different orbits. Singleton cycles are included. -/
theorem card_orbits_mul_swap (f : Perm α) (a b : α) (hab : a ≠ b) :
    (f.SameCycle a b →
      Nat.card (Quotient (Perm.SameCycle.setoid (f * swap a b))) =
        Nat.card (Quotient (Perm.SameCycle.setoid f)) + 1) ∧
    (¬ f.SameCycle a b →
      Nat.card (Quotient (Perm.SameCycle.setoid (f * swap a b))) + 1 =
        Nat.card (Quotient (Perm.SameCycle.setoid f))) := by
  rename_i decEq _
  induction α using Finite.induction_subsingleton_or_nontrivial generalizing decEq with
  | hbase α => exact (hab (Subsingleton.elim a b)).elim
  | hstep α ih =>
    classical
    by_cases hex : ∃ c : α, c ≠ a ∧ c ≠ b
    · obtain ⟨c, hca, hcb⟩ := hex
      let e := Equiv.optionSubtypeNe c
      let f' := e.symm.permCongr f
      let a' : {x : α // x ≠ c} := ⟨a, hca.symm⟩
      let b' : {x : α // x ≠ c} := ⟨b, hcb.symm⟩
      have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
      have hlt : Nat.card {x : α // x ≠ c} < Nat.card α :=
        Finite.card_subtype_lt (not_not.mpr rfl)
      have hi := ih _ hlt (removeNone f') a' b' hab'
      have hsame : Perm.SameCycle (removeNone f') a' b' ↔ f.SameCycle a b := by
        rw [sameCycle_removeNone]
        exact (Perm.sameCycle_equiv_iff e f' f
          (fun z => by simp only [f', Equiv.permCongr_apply, Equiv.apply_symm_apply,
            Equiv.symm_symm]) (some a') (some b')).symm
      have ha' : e.symm a = some a' := e.symm_apply_eq.mpr (by simp [e, a'])
      have hb' : e.symm b = some b' := e.symm_apply_eq.mpr (by simp [e, b'])
      have hconj : e.symm.permCongr (f * swap a b) = f' * swap (some a') (some b') := by
        rw [Equiv.permCongr_mul, Equiv.permCongr_def e.symm (swap a b),
          Equiv.symm_trans_swap_trans, ha', hb']
      have hcf := card_orbits_removeNone_add f'
      have hcg := card_orbits_removeNone_add (f' * swap (some a') (some b'))
      have hfixed : (f' * swap (some a') (some b')) none = f' none := by
        simp [swap_apply_def]
      rw [removeNone_mul_swap, hfixed, ← hconj, card_orbits_permCongr] at hcg
      rw [card_orbits_permCongr] at hcf
      exact ⟨fun h => by have := hi.1 (hsame.mpr h); omega,
        fun h => by have := hi.2 (h ∘ hsame.mp); omega⟩
    · have cover (x : α) : x = a ∨ x = b := by_contra fun hx => hex ⟨x, not_or.mp hx⟩
      have hcf := card_orbits_twoPoints f a b hab cover
      have hcg := card_orbits_twoPoints (f * swap a b) a b hab cover
      by_cases hfa : f a = a
      · have hfb : f b = b := (cover (f b)).resolve_left fun h =>
          hab (f.injective (hfa.trans h.symm))
        have hga : (f * swap a b) a = b := by simp [hfb]
        simp only [hfa, ite_true, hga, hab.symm, ite_false] at hcf hcg
        exact ⟨fun h => (hab (h.eq_of_left hfa)).elim, fun _ => by omega⟩
      · have hfb : f b = a := (cover (f b)).resolve_right fun h =>
          hab (f.injective (((cover (f a)).resolve_left hfa).trans h.symm))
        have hga : (f * swap a b) a = a := by simp [hfb]
        simp only [hfa, ite_false, hga, ite_true] at hcf hcg
        exact ⟨fun _ => by omega, fun h => (h (hfb ▸ Perm.sameCycle_apply_left.mpr .rfl)).elim⟩

omit [DecidableEq α] [Finite α] in
/-- Reversing the directed traversal of every orbit retains the full orbit quotient. -/
theorem card_orbits_inv (f : Perm α) :
    Nat.card (Quotient (Perm.SameCycle.setoid f⁻¹)) =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) :=
  Nat.card_congr (Quotient.congr (Equiv.refl α) (fun _ _ => Perm.sameCycle_inv))

/-- Swapping incoming successors has the same exact split/merge count as swapping outgoing
successors. The orbit condition is evaluated in the original permutation. -/
theorem card_orbits_swap_mul (f : Perm α) (a b : α) (hab : a ≠ b) :
    (f.SameCycle a b →
      Nat.card (Quotient (Perm.SameCycle.setoid (swap a b * f))) =
        Nat.card (Quotient (Perm.SameCycle.setoid f)) + 1) ∧
    (¬ f.SameCycle a b →
      Nat.card (Quotient (Perm.SameCycle.setoid (swap a b * f))) + 1 =
        Nat.card (Quotient (Perm.SameCycle.setoid f))) := by
  have h := card_orbits_mul_swap f⁻¹ a b hab
  have he : f⁻¹ * swap a b = (swap a b * f)⁻¹ := by simp
  rw [he, card_orbits_inv, card_orbits_inv] at h
  simpa only [Perm.sameCycle_inv] using h


variable {α : Type*} [DecidableEq α]

/-- The literal face successor after inserting the two edge ends. `some none` is the first
new end and `none` the second; the remaining points are old indexed darts. -/
@[expose] def splice (f : Perm α) (h k : α) : Perm (Option (Option α)) :=
  swap (some (some k)) none * swap (some (some h)) (some none) *
    f.optionCongr.optionCongr * swap (some none) none

/-- Deleting the second new end leaves the first inserted before `k`, in the permutation
whose incoming successors at `h` and `k` have been interchanged. This holds also for `h=k`. -/
theorem removeNone_splice (f : Perm α) (h k : α) :
    removeNone (splice f h k) =
      swap (some k) none * (swap h k * f).optionCongr := by
  apply Equiv.optionCongr_injective
  rw [map_equiv_removeNone]
  ext (_ | _ | a)
  · simp [splice, swap_apply_def]
  · by_cases hk : h = k <;> simp [splice, swap_apply_def, hk, Ne.symm]
  · rcases eq_or_ne h k with rfl | hk
    · by_cases hah : f a = h <;> simp [splice, swap_apply_def, hah]
    · by_cases hah : f a = h
      · simp [splice, swap_apply_def, hah, hk]
      · by_cases hak : f a = k <;> simp [splice, swap_apply_def, hah, hak, hk, hk.symm]

/-- The first inserted end is never a singleton face after deleting the second end. -/
theorem removeNone_splice_none (f : Perm α) (h k : α) :
    removeNone (splice f h k) none = some k := by
  simp [removeNone_splice]

/-- The second inserted end is a singleton face exactly for coincident corners. -/
theorem splice_none_fixed_iff (f : Perm α) (h k : α) :
    splice f h k none = none ↔ h = k := by
  by_cases hk : h = k <;> simp [splice, swap_apply_def, hk]

/-- Removing both inserted ends leaves precisely the incoming-successor swap. -/
theorem removeNone_removeNone_splice (f : Perm α) (h k : α) :
    removeNone (removeNone (splice f h k)) = swap h k * f := by
  apply Equiv.optionCongr_injective
  rw [map_equiv_removeNone, removeNone_splice_none, removeNone_splice,
    ← mul_assoc, swap_comm none (some k), swap_mul_self, one_mul]

/-- Exact face count before distinguishing the equal-corner and two-corner cases. -/
theorem card_orbits_splice [Finite α] (f : Perm α) (h k : α) :
    Nat.card (Quotient (Perm.SameCycle.setoid (splice f h k))) =
      Nat.card (Quotient (Perm.SameCycle.setoid (swap h k * f))) +
        if h = k then 1 else 0 := by
  have h₂ := card_orbits_removeNone (removeNone (splice f h k))
    (by simp [removeNone_splice_none])
  simp only [card_orbits_removeNone_add, ← h₂, removeNone_removeNone_splice, splice_none_fixed_iff]

/-- Cofacial corners, including coincident corners, gain exactly one face. -/
theorem card_orbits_splice_sameCycle [Finite α] (f : Perm α) (h k : α)
    (hc : f.SameCycle h k) :
    Nat.card (Quotient (Perm.SameCycle.setoid (splice f h k))) =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) + 1 := by
  rw [card_orbits_splice]
  by_cases hk : h = k
  · simp [hk, ← Equiv.Perm.one_def]
  · simp [hk, (card_orbits_swap_mul f h k hk).1 hc]

/-- Different face cycles merge, so the total face count decreases by one. -/
theorem card_orbits_splice_of_not_sameCycle [Finite α] (f : Perm α) (h k : α)
    (hc : ¬ f.SameCycle h k) :
    Nat.card (Quotient (Perm.SameCycle.setoid (splice f h k))) + 1 =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
  have hk : h ≠ k := fun he => hc (he ▸ Perm.SameCycle.rfl)
  simp only [card_orbits_splice, hk, ite_false, Nat.add_zero]
  exact (card_orbits_swap_mul f h k hk).2 hc

end Equiv.Perm.CycleSurgery

namespace Equiv.Perm

/-- Two elements of a finite type lie in the same cycle of a permutation iff one is reached
from the other in strictly fewer than `Fintype.card α` iterates. -/
theorem sameCycle_iff_bounded {α : Type*} [Fintype α]
    (f : Equiv.Perm α) (d e : α) :
    f.SameCycle d e ↔ ∃ k < Fintype.card α, f^[k] d = e := by
  classical
  refine ⟨fun h => ?_, fun ⟨k, _, he⟩ =>
    ⟨(k : ℤ), by simpa only [zpow_natCast, Equiv.Perm.iterate_eq_pow] using he⟩⟩
  by_cases hd : d ∈ f.supportFinset
  · obtain ⟨k, hk, he⟩ := h.exists_pow_eq_of_mem_supportFinset hd
    exact ⟨k, hk.trans_le (Finset.card_le_univ _), by
      simpa only [Equiv.Perm.iterate_eq_pow] using he⟩
  · exact ⟨0, Fintype.card_pos_iff.mpr ⟨d⟩,
      h.eq_of_left (Equiv.Perm.notMem_supportFinset_iff.mp hd)⟩

/-- The five possible first-return paths through two removed points. In each case the
retained endpoint is exactly the twice-`removeNone` successor; the two three-step cases
preserve the order of visits to the removed points. -/
theorem removeNone_removeNone_paths {α : Type*} (f : Perm (Option (Option α))) (a : α) :
    let b := Equiv.removeNone (Equiv.removeNone f) a
    f (some (some a)) = some (some b) ∨
      (f (some (some a)) = none ∧ f none = some (some b)) ∨
      (f (some (some a)) = some none ∧ f (some none) = some (some b)) ∨
      (f (some (some a)) = none ∧ f none = some none ∧
        f (some none) = some (some b)) ∨
      (f (some (some a)) = some none ∧ f (some none) = none ∧
        f none = some (some b)) := by
  rcases ha : f (some (some a)) with _ | (_ | c)
  · rcases hb : f none with _ | (_ | c)
    · cases f.injective (ha.trans hb.symm)
    · rcases hc : f (some none) with _ | (_ | c)
      · cases f.injective (ha.trans hc.symm)
      · cases f.injective (hb.trans hc.symm)
      · simp [Equiv.removeNone, Equiv.removeNoneAux, ha, hb, hc]
    · simp [Equiv.removeNone, Equiv.removeNoneAux, ha, hb]
  · rcases hb : f (some none) with _ | (_ | c)
    · rcases hc : f none with _ | (_ | c)
      · cases f.injective (hb.trans hc.symm)
      · cases f.injective (ha.trans hc.symm)
      · simp [Equiv.removeNone, Equiv.removeNoneAux, ha, hb, hc]
    · cases f.injective (ha.trans hb.symm)
    · simp [Equiv.removeNone, Equiv.removeNoneAux, ha, hb]
  · simp [Equiv.removeNone, Equiv.removeNoneAux, ha]

section ExtendRemoveNone

variable {α β : Type*}

/-- Extend values from retained points; a removed fixed point receives `base`. -/
@[expose] def extendRemoveNone (f : Perm (Option α)) (p : α → β) (base : β) : Option α → β
  | none => (f none).elim base p
  | some a => p a

/-- Every retained value is literally unchanged. -/
theorem extendRemoveNone_some (f : Perm (Option α)) (p : α → β) (base : β) (a : α) :
    extendRemoveNone f p base (some a) = p a := rfl

/-- The deleted step has constant extended value, including a deleted fixed point. -/
theorem extendRemoveNone_none (f : Perm (Option α)) (p : α → β) (base : β) :
    extendRemoveNone f p base none = extendRemoveNone f p base (f none) := by
  cases hf : f none <;> simp [extendRemoveNone, hf]

/-- The old successor's extended value is exactly the retained permutation successor's
value. This includes a step that previously led into the deleted point. -/
theorem extendRemoveNone_apply_some (f : Perm (Option α)) (p : α → β) (base : β) (a : α) :
    extendRemoveNone f p base (f (some a)) = p (Equiv.removeNone f a) := by
  cases hf : f (some a) with
  | none =>
    have he := Equiv.removeNone_none f hf
    rw [extendRemoveNone, ← he]
    rfl
  | some b =>
    have he := Equiv.removeNone_some f ⟨b, hf⟩
    rw [hf] at he
    rw [extendRemoveNone, Option.some.inj he]

/-- Extending twice over two nested removed points leaves the inner deleted step constant. -/
theorem extendRemoveNone_extendRemoveNone_apply_some_none (g : Perm (Option (Option α)))
    (p : α → β) (base₁ base₂ : β) :
    extendRemoveNone g (extendRemoveNone (Equiv.removeNone g) p base₁) base₂ (g (some none)) =
      extendRemoveNone g (extendRemoveNone (Equiv.removeNone g) p base₁) base₂ (some none) := by
  rw [extendRemoveNone_apply_some, ← extendRemoveNone_none, extendRemoveNone_some]

/-- Extending twice over two nested removed points maps each doubly retained successor to the
doubly reduced permutation's successor value. -/
theorem extendRemoveNone_extendRemoveNone_apply_some_some (g : Perm (Option (Option α)))
    (p : α → β) (base₁ base₂ : β) (a : α) :
    extendRemoveNone g (extendRemoveNone (Equiv.removeNone g) p base₁) base₂ (g (some (some a))) =
      p (Equiv.removeNone (Equiv.removeNone g) a) := by
  rw [extendRemoveNone_apply_some, extendRemoveNone_apply_some]

end ExtendRemoveNone

end Equiv.Perm

namespace Function

variable {α : Type*} [DecidableEq α]

/-- A bounded first-return scan is exactly one directed orbit period, including period one.
No assumption is made about the behavior of the function outside the selected orbit. -/
theorem firstReturnWord_eq (f : α → α) (a : α) (bound : ℕ)
    (hpos : 0 < minimalPeriod f a) (hbound : minimalPeriod f a ≤ bound) :
    let following := (List.range bound).map fun k => f^[k + 1] a
    a :: following.take (following.idxOf a) =
      (List.range (minimalPeriod f a)).map fun k => f^[k] a := by
  let p := minimalPeriod f a
  let following := (List.range bound).map fun k => f^[k + 1] a
  have hi : p - 1 < following.length := by
    simp only [following, List.length_map, List.length_range]
    omega
  have hidx : following.idxOf a = p - 1 := by
    refine (List.findIdx_eq hi).mpr ⟨?_, fun j hj => ?_⟩
    · simp only [following, List.getElem_map, List.getElem_range, beq_iff_eq]
      rw [Nat.sub_add_cancel hpos]
      exact iterate_minimalPeriod
    · simp only [following, List.getElem_map, List.getElem_range, beq_eq_false_iff_ne]
      exact fun he => absurd (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j) he) (by omega)
  change a :: following.take (following.idxOf a) = _
  rw [hidx]
  refine List.ext_getElem ?_ fun i _ _ => ?_
  · simp only [List.length_cons, List.length_take, following, List.length_map, List.length_range]
    omega
  · cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_take, following, List.getElem_map,
        List.getElem_range]

end Function
