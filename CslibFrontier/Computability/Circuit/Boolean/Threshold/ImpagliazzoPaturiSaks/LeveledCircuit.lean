/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Subcube
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Abel

/-!
# Leveled threshold circuits and collapsing their bottom level

This module sets up the circuit model of the proof of Theorem 1 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997]: a threshold circuit whose gates carry
levels `≥ 1`, where a gate reads the inputs and the gates of strictly lower level
(`LeveledCircuit`), with weights in a linearly ordered abelian group. Gate values are computed
level by level (`LeveledCircuit.eval`, `LeveledCircuit.eval_gate`). The wires relative to a set
`F` of free variables are the input wires from `F` and all gate-to-gate wires
(`LeveledCircuit.wires`).

For fixed gate values a threshold gate is monotone after flipping its inputs of negative weight
(`monotone_gateValue_add`). Once every gate of level one depends on at most one free variable,
the level-one gates are absorbed into the weights and thresholds of the higher gates
(`LeveledCircuit.collapse`): the depth drops by one, the gate values on the subcube are unchanged
(`LeveledCircuit.eval_collapse`) and the wires do not increase (`LeveledCircuit.wires_collapse`).

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.gateValue`: a threshold gate on inputs and gates.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit`: leveled threshold circuits.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.collapse`: absorbing level one.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.monotone_gateValue_add`: orientation of a gate.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.eval_collapse`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.wires_collapse`: absorbing level
  one keeps the values and does not add wires.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 3][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-! ### Threshold gates reading inputs and lower gates -/

/-- A threshold gate reading the inputs `x` with weights `w` and the gate values `y` with weights
`v`: it is true exactly when `b ≤ ∑ [x i] w i + ∑ [y j] v j`. -/
@[expose] def gateValue {N : ℕ} (w : Fin n → R) (v : Fin N → R) (b : R) (x : BitString n)
    (y : Fin N → Bool) : Bool :=
  decide (b ≤ (∑ i, if x i then w i else 0) + ∑ j, if y j then v j else 0)

/-- The orientation of a threshold gate: flip exactly the inputs of negative weight. -/
@[expose] def orientation (w : Fin n → R) : BitString n := fun i => decide (w i < 0)

omit [IsOrderedAddMonoid R] in
private theorem term_le (w : Fin n → R) {x x' : BitString n} (h : x ≤ x') (i : Fin n) :
    (if (x + orientation w) i then w i else 0) ≤ (if (x' + orientation w) i then w i else 0) := by
  have hi := h i
  rcases lt_or_ge (w i) 0 with hw | hw
  · cases hx : x i <;> cases hx' : x' i <;>
      simp_all [orientation, Bool.add_eq_xor, Bool.le_iff_imp, hw.le]
  · cases hx : x i <;> cases hx' : x' i <;>
      simp_all [orientation, Bool.add_eq_xor, Bool.le_iff_imp, not_lt.2 hw]

/-- For fixed gate values, a threshold gate is monotone after flipping the inputs of negative
weight. -/
theorem monotone_gateValue_add {N : ℕ} (w : Fin n → R) (v : Fin N → R) (b : R)
    (y : Fin N → Bool) : Monotone fun x => gateValue w v b (x + orientation w) y := fun _ _ hx =>
  Bool.le_iff_imp.2 fun hb => decide_eq_true <|
    (of_decide_eq_true hb).trans (add_le_add_left (Finset.sum_le_sum fun i _ => term_le w hx i) _)

/-! ### Leveled threshold circuits -/

/-- A threshold circuit with `N` gates arranged in levels `≥ 1`. Gate `j` reads the inputs with
weights `w j`, the gates of strictly lower level with weights `v j`, and has threshold `b j`. -/
structure LeveledCircuit (n : ℕ) (R : Type*) [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] where
  /-- The number of gates. -/
  N : ℕ
  /-- The level of each gate. -/
  level : Fin N → ℕ
  one_le_level : ∀ j, 1 ≤ level j
  /-- The input weights of each gate. -/
  w : Fin N → Fin n → R
  /-- The weights of each gate on the other gates. -/
  v : Fin N → Fin N → R
  /-- The threshold of each gate. -/
  b : Fin N → R
  v_eq_zero : ∀ j i, ¬ level i < level j → v j i = 0

namespace LeveledCircuit

variable (C : LeveledCircuit n R)

/-- The gate values after `t` rounds of synchronous evaluation. -/
@[expose] def evalAt (x : BitString n) : ℕ → Fin C.N → Bool
  | 0 => fun _ => false
  | t + 1 => fun j => gateValue (C.w j) (C.v j) (C.b j) x (evalAt x t)

/-- The value of gate `j` on input `x`. -/
@[expose] def eval (x : BitString n) (j : Fin C.N) : Bool := C.evalAt x (C.level j) j

/-- The input wires of the inputs in `F` plus all gate-to-gate wires. -/
@[expose] def wires (F : Finset (Fin n)) : ℕ :=
  ∑ j, ((F.filter (fun x => C.w j x ≠ 0)).card + (univ.filter (fun i => C.v j i ≠ 0)).card)

private theorem gateValue_congr_gates (x : BitString n) (j : Fin C.N) (y y' : Fin C.N → Bool)
    (h : ∀ i, C.level i < C.level j → y i = y' i) :
    gateValue (C.w j) (C.v j) (C.b j) x y = gateValue (C.w j) (C.v j) (C.b j) x y' := by
  unfold gateValue
  congr 2
  exact congrArg _ <| Finset.sum_congr rfl fun i _ => by
    by_cases hi : C.level i < C.level j
    · rw [h i hi]
    · simp [C.v_eq_zero j i hi]

private theorem evalAt_stable (x : BitString n) :
    ∀ L j, C.level j = L → ∀ t, L ≤ t → C.evalAt x t j = C.eval x j := fun L => by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro j hj t ht
    have hL : 1 ≤ L := hj ▸ C.one_le_level j
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    simp only [eval, hj, hL', evalAt]
    exact C.gateValue_congr_gates x j _ _ fun i hi => by
      rw [ih _ (by omega) i rfl t' (by omega), ih _ (by omega) i rfl L' (by omega)]

/-- The value of a gate from any valuation that is correct on the lower levels. -/
private theorem eval_eq_gateValue (x : BitString n) (j : Fin C.N) (y : Fin C.N → Bool)
    (hy : ∀ i, C.level i < C.level j → y i = C.eval x i) :
    C.eval x j = gateValue (C.w j) (C.v j) (C.b j) x y := by
  obtain ⟨L', hL'⟩ : ∃ L', C.level j = L' + 1 :=
    ⟨C.level j - 1, (Nat.sub_add_cancel (C.one_le_level j)).symm⟩
  simp only [eval, hL', evalAt]
  exact C.gateValue_congr_gates x j _ _ fun i hi => by
    rw [hy i hi, C.evalAt_stable x _ i rfl L' (by omega)]

/-- Every gate is the threshold of its weighted inputs and lower gate values. -/
theorem eval_gate (x : BitString n) (j : Fin C.N) :
    C.eval x j = gateValue (C.w j) (C.v j) (C.b j) x (C.eval x) :=
  eval_eq_gateValue C x j _ (fun _ _ => rfl)

/-- A gate of level one reads only the inputs. -/
theorem eval_of_level_one (x : BitString n) {j : Fin C.N} (hj : C.level j = 1) :
    C.eval x j = gateValue (C.w j) (C.v j) (C.b j) x (fun _ => false) :=
  eval_eq_gateValue C x j _ (fun i hi => absurd (hi.trans_eq hj) (Nat.not_lt.2 (C.one_le_level i)))

end LeveledCircuit


omit [IsOrderedAddMonoid R] in
theorem gateValue_congr_inputs {N : ℕ} (w : Fin n → R) (v : Fin N → R) (b : R) (y : Fin N → Bool)
    {α α' : BitString n} (h : ∀ x, w x ≠ 0 → α x = α' x) :
    gateValue w v b α y = gateValue w v b α' y := by
  unfold gateValue
  congr 3
  exact sum_congr rfl fun x _ => by
    by_cases hx : w x = 0
    · simp [hx]
    · rw [h x hx]

namespace LeveledCircuit

variable (C : LeveledCircuit n R)

/-! ### Absorbing the first level -/

section Kolla

variable (ρ1 : BitString n) (F1 : Finset (Fin n)) (T : Fin C.N → Finset (Fin n))

/-- The free variable a level-one gate still depends on, if any: the least element of `T i`. -/
@[expose] def freeVar (i : Fin C.N) : Option (Fin n) :=
  if h : (T i).Nonempty then some ((T i).min' h) else none

/-- The value of gate `i` when its free variable is set to `a`. -/
@[expose] def litValue (i : Fin C.N) (a : Bool) : Bool :=
  C.eval ((freeVar C T i).elim ρ1 (fun x => Function.update ρ1 x a)) i

/-- The change of the contribution of gate `i` to gate `j` when the free variable of `i` flips
from `false` to `true`. -/
@[expose] def litDelta (j i : Fin C.N) : R :=
  (if litValue C ρ1 T i true then C.v j i else 0) - (if litValue C ρ1 T i false then C.v j i else 0)

/-- The circuit after absorbing the first level into the higher gates. -/
@[expose, reducible] def collapse : LeveledCircuit n R where
  N := C.N
  level j := if C.level j = 1 then 1 else C.level j - 1
  one_le_level j := by
    have := C.one_le_level j
    split_ifs <;> omega
  w j x := C.w j x + ∑ i,
      (if C.level i = 1 ∧ freeVar C T i = some x then litDelta C ρ1 T j i else 0)
  v j i := if C.level i = 1 then 0 else C.v j i
  b j := C.b j - ∑ i,
      (if C.level i = 1 then (if litValue C ρ1 T i false then C.v j i else 0) else 0)
  v_eq_zero j i h := by
    split_ifs with h1
    · rfl
    · by_contra hne
      have hlt : C.level i < C.level j := by
        by_contra h3
        exact hne (C.v_eq_zero j i h3)
      have := C.one_le_level i
      apply h
      split_ifs <;> omega

variable {C ρ1 F1 T}

/-- A level-one gate depending on at most one free variable is determined by that variable. -/
private theorem eval_eq_litValue (hT : ∀ i, C.level i = 1 → (T i).card ≤ 1 ∧
      ∀ α α', AgreesOff F1 ρ1 α → AgreesOff F1 ρ1 α' → (∀ x ∈ T i, α x = α' x) →
        C.eval α i = C.eval α' i)
    {i : Fin C.N} (hi : C.level i = 1) {α : BitString n} (hα : AgreesOff F1 ρ1 α) :
    C.eval α i = litValue C ρ1 T i ((freeVar C T i).elim false α) := by
  obtain ⟨hc, hk⟩ := hT i hi
  by_cases hne : (T i).Nonempty
  · set x0 := (T i).min' hne
    have hvar : freeVar C T i = some x0 := by simp [freeVar, hne, x0]
    simp only [litValue, hvar, Option.elim]
    refine hk _ _ hα (fun x hx => ?_) fun x hx => ?_
    · by_cases hx0 : x = x0
      · simpa [hx0] using hα _ hx
      · simp [Function.update_of_ne hx0]
    · simp [card_le_one.1 hc x hx x0 (min'_mem _ _)]
  · simp only [litValue, show freeVar C T i = none by simp [freeVar, hne], Option.elim]
    exact hk _ _ hα (fun _ _ => rfl) fun x hx => absurd ⟨x, hx⟩ hne

/-- The levels of the collapsed circuit: level one stays, higher levels drop by one. -/
@[simp] theorem level_collapse (j : Fin C.N) :
    (collapse C ρ1 T).level j = if C.level j = 1 then 1 else C.level j - 1 := rfl

/-- On the subcube `(ρ1, F1)`, the collapsed circuit has the same gate values. -/
theorem eval_collapse (hT : ∀ i, C.level i = 1 → (T i).card ≤ 1 ∧
      ∀ α α', AgreesOff F1 ρ1 α → AgreesOff F1 ρ1 α' → (∀ x ∈ T i, α x = α' x) →
        C.eval α i = C.eval α' i)
    {α : BitString n} (hα : AgreesOff F1 ρ1 α) :
    ∀ L, ∀ j, C.level j = L → (collapse C ρ1 T).eval α j = C.eval α j := fun L => by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro j hj
  rw [LeveledCircuit.eval_gate (collapse C ρ1 T) α j, C.eval_gate α j]
  set Sw : R := ∑ x, (if α x then C.w j x else 0)
  set Lt : R := ∑ i, (if C.level i = 1 then (freeVar C T i).elim 0
    (fun x => if α x then litDelta C ρ1 T j i else 0) else 0)
  set c : R := ∑ i, (if C.level i = 1 then (if litValue C ρ1 T i false then C.v j i else 0) else 0)
  set Sv : R := ∑ i, (if C.eval α i then (if C.level i = 1 then 0 else C.v j i) else 0)
  have hA : ∑ x, (if α x then (collapse C ρ1 T).w j x else 0) = Sw + Lt := by
    have e1 : ∀ x, (if α x then (collapse C ρ1 T).w j x else 0) = (if α x then C.w j x else 0) +
        ∑ i, (if α x then (if C.level i = 1 ∧ freeVar C T i = some x
          then litDelta C ρ1 T j i else 0) else 0) := fun x => by
      by_cases hx : α x <;> simp [hx]
    rw [sum_congr rfl fun x _ => e1 x, sum_add_distrib, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : C.level i = 1
    · cases hv : freeVar C T i with
      | none => simp [hi]
      | some x0 =>
        simp only [hi, true_and, ite_true, Option.elim, Option.some.injEq]
        rw [sum_eq_single x0 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp
    · simp [hi]
  have hB : ∑ i, (if C.eval α i then C.v j i else 0) = Sv + c + Lt := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : C.level i = 1
    · rw [eval_eq_litValue hT hi hα]
      cases freeVar C T i with
      | none =>
        simp only [hi, ite_true, Option.elim, ite_self, zero_add, add_zero]
        rfl
      | some x0 =>
        cases hx : α x0 <;> simp only [hi, hx, ite_true, Option.elim, litDelta,
          Bool.false_eq_true, ite_false, add_zero] <;> split_ifs <;> abel
    · simp [hi]
  have hC : ∑ i, (if (collapse C ρ1 T).eval α i then (collapse C ρ1 T).v j i else 0) = Sv := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : C.level i = 1
    · simp [collapse, hi]
    · by_cases hvz : C.v j i = 0
      · simp [collapse, hi, hvz]
      · have hlt : C.level i < C.level j :=
          lt_of_not_ge fun h3 => hvz (C.v_eq_zero j i (not_lt.2 h3))
        rw [ih _ (hj ▸ hlt) i rfl]
  unfold gateValue
  rw [hA, hB, hC]
  simp only [decide_eq_decide]
  change C.b j - c ≤ Sw + Lt + Sv ↔ C.b j ≤ Sw + (Sv + c + Lt)
  rw [sub_le_iff_le_add, show Sw + Lt + Sv + c = Sw + (Sv + c + Lt) by abel]

/-- Collapsing level one does not increase the number of wires. -/
theorem wires_collapse {F : Finset (Fin n)} (hF : F1 ⊆ F) :
    (collapse C ρ1 T).wires F1 ≤ C.wires F := by
  refine sum_le_sum fun j _ => ?_
  let V := univ.filter (fun i => C.v j i ≠ 0)
  let Z := (V.filter (fun i => C.level i = 1)).biUnion (fun i => (freeVar C T i).toFinset)
  have h1 : F1.filter (fun x => (collapse C ρ1 T).w j x ≠ 0) ⊆
      F.filter (fun x => C.w j x ≠ 0) ∪ Z := by
    intro x hx
    obtain ⟨hxF, hw⟩ := mem_filter.1 hx
    by_cases hw0 : C.w j x = 0
    · simp only [hw0, zero_add] at hw
      obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hw
      split_ifs at hi with hc
      · exact mem_union_right _ <| mem_biUnion.2 ⟨i,
          mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun hv0 => hi (by simp [litDelta, hv0])⟩, hc.1⟩,
          by simp [hc.2]⟩
      · exact absurd rfl hi
    · exact mem_union_left _ (mem_filter.2 ⟨hF hxF, hw0⟩)
  have h2 : Z.card ≤ (V.filter (fun i => C.level i = 1)).card :=
    card_biUnion_le.trans <|
      (sum_le_sum fun i _ => show (freeVar C T i).toFinset.card ≤ 1 by
        cases freeVar C T i <;> simp).trans_eq (by simp)
  have h3 : univ.filter (fun i => (collapse C ρ1 T).v j i ≠ 0) =
      V.filter (fun i => ¬ C.level i = 1) := by
    ext i
    by_cases hi : C.level i = 1 <;> simp [V, collapse, hi]
  have h4 := Finset.card_filter_add_card_filter_not (s := V) (fun i => C.level i = 1)
  rw [h3]
  finset_card [h1, h2]

end Kolla

end LeveledCircuit

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
