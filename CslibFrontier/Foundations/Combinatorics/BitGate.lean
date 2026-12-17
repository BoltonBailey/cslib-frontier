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
import Mathlib.Tactic.LinearCombination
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
    · simp [bitGate, h0, Function.update_eq_self]
    · have : bitGate i h w = flipBit i w := by simp [bitGate, flipBit, h1]
      rw [this, hh]
  rw [bitGate, hb, bitGate, Function.update_idem, Function.update_self, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

/-- The word `w` with bit `i` cleared: the name of the pair `{w, flipBit i w}`. -/
private def pairBase (i : Fin n) (w : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update w i 0

@[simp]
private theorem pairBase_flipBit (i : Fin n) (w : Fin n → ZMod 2) :
    pairBase i (flipBit i w) = pairBase i w := by
  simp [pairBase, flipBit, Function.update_idem]

@[simp]
private theorem pairBase_apply_self (i : Fin n) (w : Fin n → ZMod 2) : pairBase i w i = 0 :=
  Function.update_self _ _ _

/-- Setting bit `i` of the pair name to `a` gives the member of the pair with bit `i` equal to
`a`. -/
private theorem update_pairBase (i : Fin n) (w : Fin n → ZMod 2) (a : ZMod 2) :
    Function.update (pairBase i w) i a = Function.update w i a :=
  Function.update_idem _ _ _

private theorem pairBase_update (i : Fin n) (w : Fin n → ZMod 2) (a : ZMod 2) :
    pairBase i (Function.update w i a) = pairBase i w :=
  Function.update_idem _ _ _

/-- Words with the same pair name are equal or differ by flipping bit `i`. -/
private theorem eq_or_eq_flipBit_of_pairBase_eq {i : Fin n} {u v : Fin n → ZMod 2}
    (h : pairBase i u = pairBase i v) : u = v ∨ u = flipBit i v := by
  have hu : u = Function.update (pairBase i u) i (u i) := by
    rw [update_pairBase, Function.update_eq_self]
  by_cases hi : u i = v i
  · left
    rw [hu, h, update_pairBase, hi, Function.update_eq_self]
  · right
    rw [hu, h, update_pairBase, ZMod.eq_add_one_of_ne hi]
    rfl

/-- The pair names are the words with bit `i` equal to `0`. -/
private abbrev PairBase (i : Fin n) : Type := {w : Fin n → ZMod 2 // w i = 0}

private def toPairBase (i : Fin n) (w : Fin n → ZMod 2) : PairBase i :=
  ⟨pairBase i w, pairBase_apply_self i w⟩

private theorem update_toPairBase (i : Fin n) (w : Fin n → ZMod 2) :
    Function.update (toPairBase i w).val i (w i) = w := by
  rw [toPairBase, update_pairBase, Function.update_eq_self]

private theorem toPairBase_update (i : Fin n) (p : PairBase i) (a : ZMod 2) :
    toPairBase i (Function.update p.val i a) = p :=
  Subtype.ext <| by
    change pairBase i (Function.update p.val i a) = p.val
    rw [pairBase_update]
    exact Function.update_eq_iff.2 ⟨p.property.symm, fun _ _ => rfl⟩

/-- **Hall's condition for the looping step.** Each input pair is matched with an output pair,
and a member of the input pair that reaches the output pair. -/
private theorem exists_pair_matching (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ e : PairBase i → ZMod 2, Function.Bijective fun p =>
      toPairBase i (π (Function.update p.val i (e p))) := by
  classical
  let r : PairBase i → PairBase i → Prop := fun p q =>
    ∃ a : ZMod 2, toPairBase i (π (Function.update p.val i a)) = q
  have hall :
      ∀ A : Finset (PairBase i),
        A.card ≤ (Finset.univ.filter fun q => ∃ p ∈ A, r p q).card := by
    intro A
    set N := Finset.univ.filter fun q => ∃ p ∈ A, r p q
    have h1 : (A ×ˢ (Finset.univ : Finset (ZMod 2))).card ≤
        ((N ×ˢ (Finset.univ : Finset (ZMod 2))).image
          fun qa => Function.update qa.fst.val i qa.snd).card := by
      refine Finset.card_le_card_of_injOn (fun pa => π (Function.update pa.fst.val i pa.snd))
        ?_ fun pa _ pa' _ h => ?_
      · intro pa hpa
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hpa
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Finset.mem_univ, and_true, Prod.exists]
        refine ⟨toPairBase i (π (Function.update pa.fst.val i pa.snd)),
          π (Function.update pa.fst.val i pa.snd) i, ?_, update_toPairBase _ _⟩
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨pa.fst, hpa.left, pa.snd, rfl⟩
      · have h' := π.injective h
        refine Prod.ext ?_ (by simpa using congrFun h' i)
        simpa [toPairBase_update] using congrArg (toPairBase i) h'
    have h2 := h1.trans Finset.card_image_le
    simp only [Finset.card_product] at h2
    exact Nat.le_of_mul_le_mul_right h2 (by simp)
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  choose a ha using hfr
  refine ⟨a, ?_⟩
  simpa [funext ha] using (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩

/-- **The looping coloring** ([Benes1964], [Waksman1968]). For every permutation `π` of words
and every bit `i`, some coloring differs on each input pair `{w, flipBit i w}` and on each output
pair `{π w, flipBit i (π w)}`, pulled back along `π`. The coloring comes from a perfect matching
between input pairs and output pairs, given by Hall's marriage theorem ([Hall1935]). -/
theorem exists_looping_coloring (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ c : (Fin n → ZMod 2) → ZMod 2,
      (∀ w, c (flipBit i w) ≠ c w) ∧ (∀ w, c (π.symm (flipBit i (π w))) ≠ c w) := by
  obtain ⟨e, he⟩ := exists_pair_matching π i
  -- The member of each input pair that the matching chooses gets color `0`.
  let c : (Fin n → ZMod 2) → ZMod 2 := fun w => w i + e (toPairBase i w)
  have hc0 : ∀ w, c w = 0 ↔ w i = e (toPairBase i w) := fun w => CharTwo.add_eq_zero
  have hchosen : ∀ x, c x = 0 →
      toPairBase i (π (Function.update (toPairBase i x).val i (e (toPairBase i x)))) =
        toPairBase i (π x) := fun x hx => by
    rw [← (hc0 x).mp hx, update_toPairBase]
  have key : ∀ x y, toPairBase i (π x) = toPairBase i (π y) → c x = 0 → c y = 0 → x = y :=
    fun x y hxy hx hy => by
      have hb : toPairBase i x = toPairBase i y :=
        he.1 ((hchosen x hx).trans (hxy.trans (hchosen y hy).symm))
      have hxi : x i = y i := by rw [(hc0 x).mp hx, (hc0 y).mp hy, hb]
      rw [← update_toPairBase i x, ← update_toPairBase i y, hb, hxi]
  refine ⟨c, fun w => ?_, fun w => ?_⟩
  · change (flipBit i w) i + e (toPairBase i (flipBit i w)) ≠ w i + e (toPairBase i w)
    have hb : toPairBase i (flipBit i w) = toPairBase i w := Subtype.ext (pairBase_flipBit i w)
    rw [hb, flipBit_apply_self]
    exact fun h => one_ne_zero (α := ZMod 2) (by linear_combination h)
  · -- The output pair of `π w` has the members `π w` and `π v`, and exactly one is matched.
    set v := π.symm (flipBit i (π w)) with hv
    have hπv : π v = flipBit i (π w) := Equiv.apply_symm_apply _ _
    have hvw : v ≠ w := fun h => by
      have := congrFun (hπv.symm.trans (congrArg π h)) i
      rw [flipBit_apply_self] at this
      exact add_ne_left.mpr one_ne_zero this
    rcases ZMod.eq_zero_or_one (c w) with hw | hw
    · refine fun h => hvw (key v w ?_ (h.trans hw) hw)
      rw [hπv]
      exact Subtype.ext (pairBase_flipBit i (π w))
    · obtain ⟨p, hp⟩ := he.2 (toPairBase i (π w))
      set m := Function.update p.val i (e p) with hm
      have hmc : c m = 0 := (hc0 m).mpr (by simp [hm, toPairBase_update])
      have hmπ : pairBase i (π m) = pairBase i (π w) := congrArg Subtype.val hp
      rcases eq_or_eq_flipBit_of_pairBase_eq hmπ with h | h
      · exact absurd (by rwa [π.injective h, hw] at hmc) one_ne_zero
      · rw [← π.injective (h.trans hπv.symm), hmc, hw]
        exact zero_ne_one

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
  let hC : (Fin n → ZMod 2) → ZMod 2 := fun w => w i + c w
  let hA : (Fin n → ZMod 2) → ZMod 2 := fun y => y i + c (π.symm y)
  have hCinv : ∀ w, hC (flipBit i w) = hC w := fun w => by
    have h := ZMod.eq_add_one_of_ne (hin w)
    simp only [hC, flipBit_apply_self, h]
    linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  have hAinv : ∀ y, hA (flipBit i y) = hA y := fun y => by
    have h := ZMod.eq_add_one_of_ne (Equiv.apply_symm_apply π y ▸ hout (π.symm y))
    simp only [hA, flipBit_apply_self, h]
    linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  let A := bitGate i hA
  let C := bitGate i hC
  let B : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun w => A (π (C w))
  have hAA : ∀ y, A (A y) = y := bitGate_bitGate hAinv
  have hCC : ∀ w, C (C w) = w := bitGate_bitGate hCinv
  have hAi : ∀ y, A y i = c (π.symm y) := bitGate_apply_self_add i (fun y => c (π.symm y))
  have hCi : ∀ w, C w i = c w := bitGate_apply_self_add i c
  have hBi : ∀ w, B w i = w i := fun w => by
    simp only [B, hAi, Equiv.symm_apply_apply]
    conv_rhs => rw [← hCC w]
    rw [hCi]
  change IsBitGate i A ∧ IsBitGate i C ∧
    Function.Bijective B ∧ (∀ w, B w i = w i) ∧
    (∀ j, (∀ w, π w j = w j) → ∀ w, B w j = w j) ∧ ∀ w, π w = A (B (C w))
  refine ⟨⟨hA, hAinv, rfl⟩, ⟨hC, hCinv, rfl⟩, ?_, hBi, ?_, ?_⟩
  · refine ⟨fun w w' h => ?_, fun y => ⟨C (π.symm (A y)), by simp [B, hCC, hAA]⟩⟩
    have := congrArg A h
    simp only [B, hAA] at this
    simpa [hCC] using congrArg C (π.injective this)
  · intro j hj w
    by_cases hji : j = i
    · subst hji
      exact hBi w
    · simp only [B, A, C, bitGate_apply_of_ne hji, hj]
  · intro w
    simp [B, hAA, hCC]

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
