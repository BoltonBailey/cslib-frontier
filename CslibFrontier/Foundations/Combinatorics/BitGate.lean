/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Single-target bit gates and the looping step

A single-target gate on bit `i` of a binary word flips bit `i` exactly when a control function of
the word says so ([DeVosVanRentergem2008]). When the control ignores bit `i`, the gate is an
involution. Such gates are the switches of rearrangeable permutation networks: a `2 × 2` switch
either keeps or exchanges the two words that differ only in bit `i`.

The looping step of Beneš's rearrangeable networks ([Benes1964]; the looping algorithm of
[Waksman1968]) splits any permutation `π` of words as a gate on bit `i`, then a bijection that
keeps bit `i`, then a gate on bit `i` ([DeVosVanRentergem2008], via Birkhoff's theorem). Its
combinatorial core is a two-coloring of the words that differs on every input pair
`{w, flipBit i w}` and on every output pair pulled back along `π`. Here that coloring comes from a
perfect matching between input pairs and output pairs, given by Hall's marriage theorem
([Hall1935]; Mathlib's `Fintype.all_card_le_filter_rel_iff_exists_injective`).

This is the first step toward routing every permutation on the wrapped de Bruijn graph, which the
reduction from circuit satisfiability to de Bruijn coloring uses ([BenSassonSudan2008], §5.2,
Theorem 5.8; [PolishchukSpielman1994]). Iterating the split over all bits, scheduling the gates on
the wrapped de Bruijn graph, and routing every permutation remain open under #8457.

## Main definitions

* `Cslib.flipBit`: flip one bit of a word.
* `Cslib.bitGate`: the single-target gate on bit `i` with a given control.
* `Cslib.IsBitGate`: a map is a single-target gate on bit `i` whose control ignores bit `i`.

## Main results

* `Cslib.bitGate_bitGate`: a gate whose control ignores its target bit is an involution.
* `Cslib.exists_looping_coloring`: the looping two-coloring, from Hall's theorem.
* `Cslib.bitGate_split_of_looping_coloring`: the split obtained from a specified coloring.
* `Cslib.exists_bitGate_split`: every permutation of words is a gate on bit `i`, then a bijection
  that keeps bit `i` and every bit the permutation keeps, then a gate on bit `i`.

## References

* [V. E. Beneš, *Optimal rearrangeable multistage connecting networks*][Benes1964]
* [A. Waksman, *A permutation network*][Waksman1968]
* [A. De Vos and Y. Van Rentergem, *Young subgroups for reversible computers*]
  [DeVosVanRentergem2008]
* [P. Hall, *On representatives of subsets*][Hall1935]
* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008]
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994]
-/

@[expose] public section

namespace Cslib

variable {n : ℕ}

/-- Flip bit `i` of a word. -/
def flipBit (i : Fin n) (w : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update w i (w i + 1)

/-- The single-target gate on bit `i` with control `h`: add `h w` to bit `i` of `w`. -/
def bitGate (i : Fin n) (h : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) :
    Fin n → ZMod 2 :=
  Function.update w i (w i + h w)

/-- `G` is the single-target gate on bit `i` of a control that ignores bit `i`. -/
def IsBitGate (i : Fin n) (G : (Fin n → ZMod 2) → Fin n → ZMod 2) : Prop :=
  ∃ h : (Fin n → ZMod 2) → ZMod 2, (∀ w, h (flipBit i w) = h w) ∧ G = bitGate i h

@[simp]
theorem flipBit_apply_self (i : Fin n) (w : Fin n → ZMod 2) : flipBit i w i = w i + 1 :=
  Function.update_self _ _ _

theorem flipBit_apply_of_ne {i j : Fin n} (h : j ≠ i) (w : Fin n → ZMod 2) :
    flipBit i w j = w j :=
  Function.update_of_ne h _ _

@[simp]
theorem bitGate_apply_self (i : Fin n) (h : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) :
    bitGate i h w i = w i + h w :=
  Function.update_self _ _ _

theorem bitGate_apply_of_ne {i j : Fin n} (hj : j ≠ i) (h : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) : bitGate i h w j = w j :=
  Function.update_of_ne hj _ _

/-- A gate whose control ignores its target bit is an involution. -/
theorem bitGate_bitGate {i : Fin n} {h : (Fin n → ZMod 2) → ZMod 2}
    (hh : ∀ w, h (flipBit i w) = h w) (w : Fin n → ZMod 2) :
    bitGate i h (bitGate i h w) = w := by
  have hb : h (bitGate i h w) = h w := by
    rcases ZMod.eq_zero_or_one (h w) with h0 | h1
    · simp [bitGate, h0]
    · simpa only [bitGate, flipBit, h1] using hh w
  rw [bitGate, hb, bitGate, Function.update_idem, Function.update_self, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

/-- The pair names are the words with bit `i` equal to `0`. -/
private abbrev PairBase (i : Fin n) : Type := {w : Fin n → ZMod 2 // w i = 0}

private def toPairBase (i : Fin n) (w : Fin n → ZMod 2) : PairBase i :=
  ⟨Function.update w i 0, Function.update_self _ _ _⟩

private def pairEquiv (i : Fin n) : PairBase i × ZMod 2 ≃ (Fin n → ZMod 2) where
  toFun pa := Function.update pa.1.val i pa.2
  invFun w := (toPairBase i w, w i)
  left_inv pa := Prod.ext (Subtype.ext <| (Function.update_idem ..).trans
    (Function.update_eq_self_iff.2 pa.1.property.symm)) (Function.update_self ..)
  right_inv _ := (Function.update_idem ..).trans (Function.update_eq_self ..)

private theorem toPairBase_update (i : Fin n) (w : Fin n → ZMod 2) (a : ZMod 2) :
    toPairBase i (Function.update w i a) = toPairBase i w :=
  Subtype.ext (Function.update_idem ..)

/-- Words with the same pair name are equal or differ by flipping bit `i`. -/
private theorem eq_or_eq_flipBit_of_toPairBase_eq {i : Fin n} {u v : Fin n → ZMod 2}
    (h : toPairBase i u = toPairBase i v) : u = v ∨ u = flipBit i v :=
  (eq_or_ne (u i) (v i)).imp
    (fun hi => (pairEquiv i).symm.injective (Prod.ext h hi))
    (fun hi => (pairEquiv i).symm.injective (Prod.ext
      (h.trans (toPairBase_update i v (v i + 1)).symm)
      ((ZMod.eq_add_one_of_ne hi).trans (flipBit_apply_self i v).symm)))

/-- **Hall's condition for the looping step.** Each input pair is matched with an output pair,
and a member of the input pair that reaches the output pair. -/
private theorem exists_pair_matching (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ e : PairBase i → ZMod 2, Function.Bijective fun p =>
      toPairBase i (π (Function.update p.val i (e p))) := by
  classical
  let σ := (pairEquiv i).trans (π.trans (pairEquiv i).symm)
  let r (p q : PairBase i) : Prop := ∃ a, (σ (p, a)).1 = q
  have hall (A : Finset (PairBase i)) :
      A.card ≤ (Finset.univ.filter fun q => ∃ p ∈ A, r p q).card := by
    have hsub : (A ×ˢ (Finset.univ : Finset (ZMod 2))).image σ ⊆
        (Finset.univ.filter fun q => ∃ p ∈ A, r p q) ×ˢ Finset.univ :=
      Finset.image_subset_iff.2 fun ⟨p, a⟩ hpa => Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, p, (Finset.mem_product.1 hpa).1, a, rfl⟩,
          Finset.mem_univ _⟩
    have h := (Finset.card_image_of_injective _ σ.injective).symm.trans_le
      (Finset.card_le_card hsub)
    exact Nat.le_of_mul_le_mul_right (by simpa only [Finset.card_product] using h) (by simp)
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  choose a ha using hfr
  exact ⟨a, (funext ha : (fun p => toPairBase i (π (Function.update p.val i (a p)))) = f) ▸
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩⟩

/-- **The looping coloring** ([Benes1964], [Waksman1968]). For every permutation `π` of words
and every bit `i`, some coloring differs on each input pair `{w, flipBit i w}` and on each output
pair `{π w, flipBit i (π w)}`, pulled back along `π`. The coloring comes from a perfect matching
between input pairs and output pairs, given by Hall's marriage theorem ([Hall1935]). -/
theorem exists_looping_coloring (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ c : (Fin n → ZMod 2) → ZMod 2,
      (∀ w, c (flipBit i w) ≠ c w) ∧ (∀ w, c (π.symm (flipBit i (π w))) ≠ c w) := by
  obtain ⟨e, he⟩ := exists_pair_matching π i
  let c : (Fin n → ZMod 2) → ZMod 2 := fun w => w i + e (toPairBase i w)
  have hc0 (w) : c w = 0 ↔ w i = e (toPairBase i w) := CharTwo.add_eq_zero
  refine ⟨c, fun w h => ?_, fun w h => ?_⟩
  · simp only [c, flipBit, toPairBase_update, Function.update_self] at h
    exact add_ne_left.mpr (one_ne_zero (α := ZMod 2)) (add_right_cancel h)
  · set v := π.symm (flipBit i (π w))
    have hπv : π v = flipBit i (π w) := π.apply_symm_apply _
    by_cases hw : c w = 0
    · have hupd (x) : Function.update (toPairBase i x).val i (x i) = x :=
        (pairEquiv i).apply_symm_apply x
      have hxb : toPairBase i v = toPairBase i w := he.1 <| by
        simpa only [← (hc0 v).1 (h.trans hw), ← (hc0 w).1 hw, hupd] using
          hπv ▸ toPairBase_update i (π w) (π w i + 1)
      have hvw : v = w := (pairEquiv i).symm.injective <|
        Prod.ext hxb (((hc0 v).1 (h.trans hw)).trans <| (congrArg e hxb).trans ((hc0 w).1 hw).symm)
      simpa [flipBit_apply_self] using congrFun (hπv.symm.trans (congrArg π hvw)) i
    · obtain ⟨p, hp⟩ := he.2 (toPairBase i (π w))
      have hmc : c (pairEquiv i (p, e p)) = 0 := (hc0 _).2 <| (Function.update_self ..).trans <|
        congrArg e (congrArg Prod.fst ((pairEquiv i).symm_apply_apply (p, e p))).symm
      rcases eq_or_eq_flipBit_of_toPairBase_eq hp with h' | h'
      · exact hw (π.injective h' ▸ hmc)
      · exact hw (h.symm.trans (π.injective (h'.trans hπv.symm) ▸ hmc))

/-- A gate whose control is the target bit plus `k` replaces that bit with `k w`. -/
theorem bitGate_eq_update_self_add (i : Fin n) (k : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) :
    bitGate i (fun v => v i + k v) w = Function.update w i (k w) := by
  simp only [bitGate, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The target bit of the gate with control `v i + k v` is `k w`. -/
theorem bitGate_apply_self_add (i : Fin n) (k : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) : bitGate i (fun v => v i + k v) w i = k w := by
  rw [bitGate_eq_update_self_add, Function.update_self]

/-- The gates obtained from a supplied looping coloring give the single-target split. The
middle bijection keeps the target bit and every bit kept by `π`. -/
theorem bitGate_split_of_looping_coloring (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (c : (Fin n → ZMod 2) → ZMod 2) (hin : ∀ w, c (flipBit i w) ≠ c w)
    (hout : ∀ w, c (π.symm (flipBit i (π w))) ≠ c w) :
    let C := bitGate i (fun w => w i + c w)
    let A := bitGate i (fun y => y i + c (π.symm y))
    let B := fun w => A (π (C w))
    IsBitGate i A ∧ IsBitGate i C ∧
      Function.Bijective B ∧ (∀ w, B w i = w i) ∧
      (∀ j, (∀ w, π w j = w j) → ∀ w, B w j = w j) ∧ ∀ w, π w = A (B (C w)) := by
  have hinv (k : (Fin n → ZMod 2) → ZMod 2) (hk : ∀ w, k (flipBit i w) ≠ k w) (w) :
      flipBit i w i + k (flipBit i w) = w i + k w := by
    rw [flipBit_apply_self, ZMod.eq_add_one_of_ne (hk w), add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]
  have hCinv := hinv c hin
  have hAinv := hinv (fun y => c (π.symm y)) fun y => by simpa using hout (π.symm y)
  have hAA : Function.Involutive (bitGate i fun y => y i + c (π.symm y)) := bitGate_bitGate hAinv
  have hCC : Function.Involutive (bitGate i fun w => w i + c w) := bitGate_bitGate hCinv
  have hBi (w) :
      bitGate i (fun y => y i + c (π.symm y)) (π (bitGate i (fun w => w i + c w) w)) i = w i := by
    rw [bitGate_apply_self_add, π.symm_apply_apply, ← bitGate_apply_self_add i c, hCC w]
  refine ⟨⟨_, hAinv, rfl⟩, ⟨_, hCinv, rfl⟩,
    hAA.bijective.comp (π.bijective.comp hCC.bijective), hBi,
    fun j hj w => if hji : j = i then hji ▸ hBi w else by simp [bitGate_apply_of_ne hji, hj],
    fun w => by simp [hAA _, hCC _]⟩

/-- **The looping split** ([Benes1964]; [DeVosVanRentergem2008]). Every permutation `π` of words
is a gate on bit `i`, then a bijection that keeps bit `i`, then a gate on bit `i`. The middle
bijection also keeps every bit that `π` keeps. -/
theorem exists_bitGate_split (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ A B C : (Fin n → ZMod 2) → Fin n → ZMod 2, IsBitGate i A ∧ IsBitGate i C ∧
      Function.Bijective B ∧ (∀ w, B w i = w i) ∧
      (∀ j, (∀ w, π w j = w j) → ∀ w, B w j = w j) ∧ ∀ w, π w = A (B (C w)) := by
  obtain ⟨c, hin, hout⟩ := exists_looping_coloring π i
  exact ⟨_, _, _, bitGate_split_of_looping_coloring π i c hin hout⟩

end Cslib
