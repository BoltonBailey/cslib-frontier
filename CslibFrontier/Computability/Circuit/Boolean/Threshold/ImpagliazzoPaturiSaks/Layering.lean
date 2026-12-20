/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LayeredBound
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Making threshold circuits layered

This module removes the hypothesis "layered" from the variant of Corollary 4 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] (`parity_wire_bound_of_isLayered`), at
the cost of a factor `d + 2` on the wires. A leveled circuit of depth `d` becomes
a layered one (`LeveledCircuit.layer`) on the slots `(gate j or variable x) × level ℓ ≤ d`
(`LeveledCircuit.Slot`):

* the slot `(j, level j)` is the gate `j` itself, reading the slots one level below;
* a slot `(j, ℓ)` with `ℓ > level j` copies gate `j`, and a slot `(x, ℓ)` with `ℓ ≥ 1` copies the
  variable `x`; copies have weight and threshold `c > 0` and exist only where some gate above
  level `ℓ` reads `j` or `x` (`LeveledCircuit.NeedsGate`, `LeveledCircuit.NeedsInput`).

Every active slot computes the value of its gate or variable (`LeveledCircuit.eval_layer`), and the
layered circuit has at most `d + 2` times as many wires (`LeveledCircuit.wires_layer_le`). The
original states that the conversion costs a factor `d` in the number of wires and does not carry
it out.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.layer`: the layered circuit.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.isLayered_layer`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.eval_layer`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.wires_layer_le`: the construction
  is layered, keeps the gate values and multiplies the wires by at most `d + 2`.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound_general`: the variant of
  Corollary 4 for leveled circuits that need not be layered, not the cited result.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 6][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [IsOrderedAddMonoid R] in
/-- A copy gate with weight and threshold `c > 0` passes its input through. -/
private theorem decide_copy {c : R} (hc : 0 < c) (y : Bool) :
    decide (c ≤ (if y then c else 0)) = y := by
  cases y <;> simp [not_le.2 hc]

namespace LeveledCircuit

variable (C : LeveledCircuit n R) (d : ℕ) (c : R)

/-- Some gate above level `m` reads gate `j`. -/
@[expose] def NeedsGate (j : Fin C.N) (m : ℕ) : Prop := ∃ i, C.v i j ≠ 0 ∧ m < C.level i
/-- Some gate above level `m` reads the variable `x`. -/
@[expose] def NeedsInput (x : Fin n) (m : ℕ) : Prop := ∃ i, C.w i x ≠ 0 ∧ m < C.level i

/-- Decidability of `NeedsGate` over the finite gate set `Fin C.N`. -/
instance decidableNeedsGate (j : Fin C.N) (m : ℕ) : Decidable (C.NeedsGate j m) :=
  inferInstanceAs (Decidable (∃ i, C.v i j ≠ 0 ∧ m < C.level i))

/-- Decidability of `NeedsInput` over the finite gate set `Fin C.N`. -/
instance decidableNeedsInput (x : Fin n) (m : ℕ) : Decidable (C.NeedsInput x m) :=
  inferInstanceAs (Decidable (∃ i, C.w i x ≠ 0 ∧ m < C.level i))

variable {C} in
private theorem NeedsGate.mono {j : Fin C.N} {m m' : ℕ} (h : C.NeedsGate j m)
    (hm : m' ≤ m) : C.NeedsGate j m' :=
  let ⟨i, h1, h2⟩ := h
  ⟨i, h1, by omega⟩

variable {C} in
private theorem NeedsInput.mono {x : Fin n} {m m' : ℕ} (h : C.NeedsInput x m)
    (hm : m' ≤ m) : C.NeedsInput x m' :=
  let ⟨i, h1, h2⟩ := h
  ⟨i, h1, by omega⟩

/-- The slots of the layered circuit: a gate or a variable together with a level `≤ d`. -/
abbrev Slot := (Fin C.N ⊕ Fin n) × Fin (d + 1)

/-- The level of a slot; slots that are never used get level one. -/
@[expose] def slotLevel : C.Slot d → ℕ
  | (Sum.inl j, ℓ) => if C.level j ≤ ℓ.val then ℓ.val else 1
  | (Sum.inr _, ℓ) => if 1 ≤ ℓ.val then ℓ.val else 1

/-- The input weights of a slot: gates of level one keep theirs, and the copies of a variable on
level one read it with weight `c`. -/
@[expose] def slotW : C.Slot d → Fin n → R
  | (Sum.inl j, ℓ), x => if ℓ.val = C.level j ∧ C.level j = 1 then C.w j x else 0
  | (Sum.inr y, ℓ), x => if ℓ.val = 1 ∧ x = y ∧ C.NeedsInput y 1 then c else 0

/-- The weights between slots: a gate reads the slots of its inputs one level below, and a copy
reads the slot of its gate or variable one level below with weight `c`. -/
@[expose] def slotV : C.Slot d → C.Slot d → R
  | (Sum.inl j, ℓ), (Sum.inl i, ℓ') =>
      if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val then C.v j i
      else if i = j ∧ C.level j < ℓ.val ∧ C.NeedsGate j ℓ.val ∧ ℓ'.val + 1 = ℓ.val then c else 0
  | (Sum.inl j, ℓ),
      (Sum.inr x, ℓ') => if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val then C.w j x else 0
  | (Sum.inr _, _), (Sum.inl _, _) => 0
  | (Sum.inr y, ℓ), (Sum.inr x, ℓ') =>
      if x = y ∧ 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val ∧ ℓ'.val + 1 = ℓ.val then c else 0

/-- The thresholds of the slots: gates keep theirs, copies get threshold `c`. -/
@[expose] def slotB : C.Slot d → R
  | (Sum.inl j, ℓ) => if ℓ.val = C.level j then C.b j else c
  | (Sum.inr _, _) => c

/-- Slots have level at least one. -/
theorem one_le_slotLevel (s : C.Slot d) : 1 ≤ C.slotLevel d s := by
  rcases s with ⟨j | y, ℓ⟩
  · have := C.one_le_level j
    simp only [slotLevel]
    split_ifs <;> omega
  · simp only [slotLevel]
    split_ifs <;> omega

/-- Slots have level at most `d`. -/
private theorem slotLevel_le (hd1 : 1 ≤ d) (s : C.Slot d) : C.slotLevel d s ≤ d := by
  rcases s with ⟨w, ℓ⟩
  have := ℓ.isLt
  rcases w with j | y <;> simp only [slotLevel] <;> split_ifs <;> omega

/-- Only slots of level one read inputs. -/
private theorem slotLevel_of_slotW_ne_zero (s : C.Slot d) (x : Fin n)
    (h : C.slotW d c s x ≠ 0) : C.slotLevel d s = 1 := by
  rcases s with ⟨j | y, ℓ⟩ <;> simp only [slotW] at h <;> split_ifs at h with h1
  all_goals try exact absurd rfl h
  all_goals simp only [slotLevel]
  all_goals split_ifs <;> omega

/-- Wires between slots join neighboring levels. -/
theorem slotLevel_of_slotV_ne_zero (s t : C.Slot d)
    (h : C.slotV d c s t ≠ 0) : C.slotLevel d s = C.slotLevel d t + 1 := by
  rcases s with ⟨j | y, ℓ⟩ <;> rcases t with ⟨i | x, ℓ'⟩ <;> simp only [slotV] at h
  · split_ifs at h with h1 h2
    · have hlt : C.level i < C.level j := by_contra fun h3 => h (C.v_eq_zero j i h3)
      simp only [slotLevel]
      split_ifs <;> omega
    · have := C.one_le_level i
      rcases h2 with ⟨rfl, hlt, -, hsucc⟩
      simp only [slotLevel]
      split_ifs <;> omega
    · exact absurd rfl h
  · split_ifs at h with h1
    · have := C.one_le_level j
      simp only [slotLevel]
      split_ifs <;> omega
    · exact absurd rfl h
  · exact absurd rfl h
  · split_ifs at h with h1
    · simp only [slotLevel]
      split_ifs <;> omega
    · exact absurd rfl h

/-- A slot of index `ℓ` reads only slots of index `ℓ - 1`, and only if `2 ≤ ℓ`. -/
private theorem index_of_slotV_ne_zero {z z' : Fin C.N ⊕ Fin n} {ℓ ℓ' : Fin (d + 1)}
    (h : C.slotV d c (z, ℓ) (z', ℓ') ≠ 0) : 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val := by
  rcases z with j | y <;> rcases z' with i | x <;> simp only [slotV] at h
  · have := C.one_le_level j
    split_ifs at h <;> first | omega | exact absurd rfl h
  · split_ifs at h <;> first | omega | exact absurd rfl h
  · exact absurd rfl h
  · split_ifs at h <;> first | omega | exact absurd rfl h

/-- The numbering of the slots. -/
@[expose] def slotEquiv : C.Slot d ≃ Fin ((C.N + n) * (d + 1)) :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- The layered circuit on the slots. -/
@[expose, reducible] def layer : LeveledCircuit n R where
  N := (C.N + n) * (d + 1)
  level j := C.slotLevel d ((C.slotEquiv d).symm j)
  one_le_level j := C.one_le_slotLevel d _
  w j := C.slotW d c ((C.slotEquiv d).symm j)
  v j i := C.slotV d c ((C.slotEquiv d).symm j) ((C.slotEquiv d).symm i)
  b j := C.slotB d c ((C.slotEquiv d).symm j)
  v_eq_zero j i h := by
    by_contra hne
    apply h
    have := C.slotLevel_of_slotV_ne_zero d c _ _ hne
    omega


/-- The circuit on the slots is layered. -/
theorem isLayered_layer : (C.layer d c).IsLayered :=
  ⟨fun _ x h => slotLevel_of_slotW_ne_zero C d c _ x h,
    fun _ _ h => C.slotLevel_of_slotV_ne_zero d c _ _ h⟩

private theorem sum_layer {M : Type*} [AddCommMonoid M] (g : Fin (C.layer d c).N → M) :
    ∑ j, g j = ∑ t, g (C.slotEquiv d t) := (Equiv.sum_comp (C.slotEquiv d) g).symm

/-- The slots that matter: the gates themselves and the copies that some gate above reads. -/
@[expose] def Active : C.Slot d → Prop
  | (Sum.inl j, ℓ) => ℓ.val = C.level j ∨ (C.level j < ℓ.val ∧ C.NeedsGate j ℓ.val)
  | (Sum.inr x, ℓ) => 1 ≤ ℓ.val ∧ C.NeedsInput x ℓ.val

/-- The value a slot should compute: the value of its gate or variable. -/
@[expose] def slotValue (α : BitString n) : C.Slot d → Bool
  | (Sum.inl j, _) => C.eval α j
  | (Sum.inr x, _) => α x

private theorem sum_slot {M : Type*} [AddCommMonoid M] (g : C.Slot d → M) :
    ∑ t, g t = ∑ i, ∑ ℓ, g (Sum.inl i, ℓ) + ∑ x, ∑ ℓ, g (Sum.inr x, ℓ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- A slot index `ℓ ≥ 1` has a predecessor. -/
private theorem exists_pred_index {ℓ : Fin (d + 1)} (h : 1 ≤ ℓ.val) :
    ∃ ℓm : Fin (d + 1), ℓm.val + 1 = ℓ.val :=
  ⟨⟨ℓ.val - 1, (Nat.sub_le _ _).trans_lt ℓ.isLt⟩, Nat.sub_add_cancel h⟩

/-- A sum over the slots read by a slot of index `ℓm + 1` runs over the slots of index `ℓm`. -/
private theorem sum_slotV_eq {M : Type*} [AddCommMonoid M] (s : C.Slot d) {ℓm : Fin (d + 1)}
    (hℓm : ℓm.val + 1 = s.2.val) (g : C.Slot d → R → M) (hg : ∀ t, g t 0 = 0) :
    ∑ t, g t (C.slotV d c s t) = ∑ z, g (z, ℓm) (C.slotV d c s (z, ℓm)) := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_eq_single ℓm fun ℓ' hne => ?_
  by_cases h : C.slotV d c s (z, ℓ') = 0
  · rw [h, hg]
  · have := (C.index_of_slotV_ne_zero d c h).2
    exact absurd (Fin.ext (by omega)) hne

/-- Every slot that some slot reads is active. -/
private theorem active_of_slotV_ne_zero {s t : C.Slot d} (h : C.slotV d c s t ≠ 0) :
    C.Active d t := by
  rcases s with ⟨j | y, ℓ⟩ <;> rcases t with ⟨i | x, ℓ'⟩
  · suffices C.level i ≤ ℓ'.val ∧ C.NeedsGate i ℓ'.val from
      this.1.eq_or_lt.imp Eq.symm fun hlt => ⟨hlt, this.2⟩
    simp only [slotV] at h
    split_ifs at h with h1 h2
    · have hlt : C.level i < C.level j := by
        by_contra h3
        exact h (C.v_eq_zero j i h3)
      exact ⟨by omega, j, h, by omega⟩
    · obtain ⟨rfl, hlt, hn, hℓ⟩ := h2
      exact ⟨by omega, hn.mono (by omega)⟩
    · exact absurd rfl h
  · simp only [slotV] at h
    split_ifs at h with h1
    · exact ⟨by omega, j, h, by omega⟩
    · exact absurd rfl h
  · simp [slotV] at h
  · simp only [slotV] at h
    split_ifs at h with h1
    · obtain ⟨rfl, h2, hn, hℓ⟩ := h1
      exact ⟨by omega, hn.mono (by omega)⟩
    · exact absurd rfl h

variable {c}

/-- Every active slot of the layered circuit computes the value of its gate or variable. -/
theorem eval_layer (hc : 0 < c) (α : BitString n) : ∀ m, ∀ s, C.slotLevel d s = m → C.Active d s →
    (C.layer d c).eval α (C.slotEquiv d s) = C.slotValue d α s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s hs ha
  rw [(C.layer d c).eval_gate α (C.slotEquiv d s)]
  unfold gateValue
  simp only [Equiv.symm_apply_apply]
  rw [sum_layer]
  simp only [Equiv.symm_apply_apply]
  -- the slots that `s` reads are active, one level lower, and compute their values
  have hread : ∀ t, (if (C.layer d c).eval α (C.slotEquiv d t) then C.slotV d c s t else 0) =
      if C.slotValue d α t then C.slotV d c s t else 0 := by
    intro t
    by_cases ht : C.slotV d c s t = 0
    · simp [ht]
    · have := C.slotLevel_of_slotV_ne_zero d c s t ht
      rw [ih _ (by omega) t rfl (C.active_of_slotV_ne_zero d c ht)]
  simp only [hread]
  rcases s with ⟨z, ℓ⟩
  have h1 : 1 ≤ ℓ.val := by
    rcases z with j | y
    · have := C.one_le_level j
      rcases ha with h | ⟨h, -⟩ <;> omega
    · exact ha.1
  obtain ⟨ℓm, hℓm⟩ := exists_pred_index d h1
  rw [C.sum_slotV_eq d c _ hℓm (fun t r => if C.slotValue d α t then r else 0) (by simp),
    Fintype.sum_sum_type]
  rcases z with j | y
  · rcases ha with hr | ⟨hlt, hn⟩
    · -- the gate `j` itself
      rw [show C.slotValue d α (Sum.inl j, ℓ) = C.eval α j from rfl]
      by_cases hj : C.level j = 1
      · rw [C.eval_of_level_one α hj]
        simp [gateValue, slotW, slotV, slotB, hr, hj]
      · have h2 : 2 ≤ C.level j := by
          have := C.one_le_level j
          omega
        rw [C.eval_gate α j, gateValue]
        simp only [slotB, hr, ↓reduceIte, slotW, hj, and_false, ite_self, sum_const_zero, slotValue,
          slotV, h2, hℓm, and_self, zero_add, decide_eq_decide]
        rw [add_comm]
    · -- a copy of gate `j`
      have hne : ℓ.val ≠ C.level j := by omega
      simp only [slotB, hne, ↓reduceIte, slotW, false_and, ite_self, sum_const_zero, slotValue,
        slotV, hℓm, and_true, hlt, hn, and_self, add_zero, zero_add]
      rw [Fintype.sum_eq_single j fun x hx => by simp [hx]]
      simp [decide_copy hc]
  · -- a copy of the variable `y`
    obtain ⟨-, hn⟩ := ha
    have h0 : ∀ i, C.slotV d c (Sum.inr y, ℓ) (Sum.inl i, ℓm) = 0 := fun _ => rfl
    simp only [h0, ite_self, sum_const_zero, zero_add]
    rcases (by omega : ℓ.val = 1 ∨ 2 ≤ ℓ.val) with h | h
    · rw [h] at hn
      simp only [slotB, slotW, h, hn, and_true, true_and, slotValue, slotV, Nat.not_ofNat_le_one,
        Nat.add_eq_right, Fin.val_eq_zero_iff, false_and, and_false, ↓reduceIte, ite_self,
        sum_const_zero, add_zero]
      rw [Fintype.sum_eq_single y fun x hx => by simp [hx]]
      simp [decide_copy hc]
    · have h' : ℓ.val ≠ 1 := by omega
      simp only [slotB, slotW, h', false_and, ↓reduceIte, ite_self, sum_const_zero, slotValue,
        slotV, h, hn, hℓm, and_self, and_true, zero_add]
      rw [Fintype.sum_eq_single y fun x hx => by simp [hx]]
      simp [decide_copy hc]

/-! ### The wires of the layered circuit -/

variable (c)

/-- The number of gates reading the variable `x`. -/
private def readers (x : Fin n) : ℕ := (univ.filter (fun i => C.w i x ≠ 0)).card

/-- The number of wires into gate `j`. -/
private def gateFanIn (j : Fin C.N) : ℕ :=
  (univ.filter (fun x => C.w j x ≠ 0)).card + (univ.filter (fun i => C.v j i ≠ 0)).card

variable {C} in
private theorem one_le_fanout {j : Fin C.N} {m : ℕ} (h : C.NeedsGate j m) : 1 ≤ C.fanout j := by
  obtain ⟨i, hi, _⟩ := h
  exact card_pos.2 ⟨i, by simp [hi]⟩

variable {C} in
private theorem one_le_readers {x : Fin n} {m : ℕ} (h : C.NeedsInput x m) : 1 ≤ C.readers x := by
  obtain ⟨i, hi, _⟩ := h
  exact card_pos.2 ⟨i, by simp [hi]⟩

private theorem sum_readers : ∑ x, C.readers x = C.inputWires univ := by
  unfold readers inputWires
  simp only [card_filter]
  exact sum_comm

/-- A slot of gate `j` has the wires of `j` on the level of `j`, and at most one wire above it,
present only where some gate above reads `j`. -/
private theorem wires_slot_gate_le (j : Fin C.N) (ℓ : Fin (d + 1)) :
    (univ.filter (fun x => C.slotW d c (Sum.inl j, ℓ) x ≠ 0)).card +
      (univ.filter (fun t => C.slotV d c (Sum.inl j, ℓ) t ≠ 0)).card
      ≤ (if ℓ.val = C.level j then C.gateFanIn j else 0) +
        (if C.NeedsGate j ℓ.val then 1 else 0) := by
  have := C.one_le_level j
  rw [card_filter (fun t => C.slotV d c (Sum.inl j, ℓ) t ≠ 0)]
  by_cases h2 : 2 ≤ ℓ.val
  · obtain ⟨ℓm, hℓm⟩ := exists_pred_index d (by omega : 1 ≤ ℓ.val)
    rw [C.sum_slotV_eq d c _ hℓm (fun _ r => if r ≠ 0 then 1 else 0) (by simp),
      Fintype.sum_sum_type]
    by_cases hr : ℓ.val = C.level j
    · have h1 : C.level j ≠ 1 := by omega
      rw [hr] at h2 hℓm
      simp only [slotW, hr, h1, and_false, ↓reduceIte, ne_eq, not_true_eq_false, filter_false,
        card_empty, slotV, h2, hℓm, and_self, ite_not, zero_add, gateFanIn, ge_iff_le]
      simp only [card_filter, ite_not]
      omega
    · rw [Fintype.sum_eq_single j fun i hi => by simp [slotV, hi, hr]]
      by_cases hn : C.NeedsGate j ℓ.val <;> simp [slotW, slotV, hr, hℓm, hn]
      split_ifs <;> omega
  · have hV : ∀ t, C.slotV d c (Sum.inl j, ℓ) t = 0 := fun t =>
      not_not.1 fun h => h2 (C.index_of_slotV_ne_zero d c h).1
    by_cases hq : ℓ.val = C.level j ∧ C.level j = 1 <;> simp [slotW, hV, gateFanIn, hq]
    omega

/-- A slot of the variable `y` has at most one wire, present only where some gate reads `y`. -/
private theorem wires_slot_input_le (y : Fin n) (ℓ : Fin (d + 1)) :
    (univ.filter (fun x => C.slotW d c (Sum.inr y, ℓ) x ≠ 0)).card +
      (univ.filter (fun t => C.slotV d c (Sum.inr y, ℓ) t ≠ 0)).card ≤ C.readers y := by
  rw [card_filter, card_filter, Fintype.sum_eq_single y fun x hx => by simp [slotW, hx]]
  by_cases h2 : 2 ≤ ℓ.val
  · obtain ⟨ℓm, hℓm⟩ := exists_pred_index d (by omega : 1 ≤ ℓ.val)
    rw [C.sum_slotV_eq d c _ hℓm (fun _ r => if r ≠ 0 then 1 else 0) (by simp),
      Fintype.sum_sum_type, Fintype.sum_eq_single y fun x hx => by simp [slotV, hx]]
    have h1 : ℓ.val ≠ 1 := by omega
    simp only [slotW, h1, true_and, false_and, ↓reduceIte, ne_eq, not_true_eq_false, slotV,
      sum_const_zero, h2, hℓm, and_true, ite_eq_right_iff, not_imp, zero_add, ge_iff_le]
    split_ifs with h
    · exact one_le_readers h.1
    · exact Nat.zero_le _
  · have hV : ∀ t, C.slotV d c (Sum.inr y, ℓ) t = 0 := fun t =>
      not_not.1 fun h => h2 (C.index_of_slotV_ne_zero d c h).1
    simp only [slotW, true_and, ne_eq, ite_eq_right_iff, and_imp, not_imp, hV, not_true_eq_false,
      ↓reduceIte, sum_const_zero, add_zero, ge_iff_le]
    split_ifs with h
    · exact one_le_readers h.2.1
    · exact Nat.zero_le _

/-- The layered circuit has at most `d + 2` times as many wires. -/
theorem wires_layer_le (hd : ∀ j, C.level j ≤ d) :
    (C.layer d c).wires univ ≤ (d + 2) * C.wires univ := by
  unfold wires
  rw [sum_layer]
  simp only [Equiv.symm_apply_apply]
  have hc (t : C.Slot d) :
      (univ.filter (fun i : Fin (C.layer d c).N => C.slotV d c t ((C.slotEquiv d).symm i) ≠ 0)).card
      = (univ.filter (fun t' => C.slotV d c t t' ≠ 0)).card := by
    rw [card_filter, card_filter, sum_layer]
    simp only [Equiv.symm_apply_apply]
  simp only [hc]
  rw [sum_slot]
  have hG (j : Fin C.N) : ∑ ℓ : Fin (d + 1), ((if ℓ.val = C.level j then C.gateFanIn j else 0) +
      (if C.NeedsGate j ℓ.val then 1 else 0)) ≤ C.gateFanIn j + (d + 1) * C.fanout j := by
    rw [sum_add_distrib]
    refine Nat.add_le_add ?_ ((sum_le_sum fun ℓ _ => by
        split_ifs with h
        · exact one_le_fanout h
        · exact Nat.zero_le _).trans (by simp))
    rw [Finset.sum_eq_single ⟨C.level j, Nat.lt_succ_of_le (hd j)⟩
      (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h)) (by simp)]
    simp only [↓reduceIte, le_refl]
  calc _ ≤ ∑ j, (C.gateFanIn j + (d + 1) * C.fanout j) + ∑ y, (d + 1) * C.readers y :=
        Nat.add_le_add
          (sum_le_sum fun j _ => (sum_le_sum fun ℓ _ => C.wires_slot_gate_le d c j ℓ).trans (hG j))
          (sum_le_sum fun y _ =>
            (sum_le_sum fun ℓ _ => C.wires_slot_input_le d c y ℓ).trans (by simp))
    _ = C.wires univ + (d + 1) * C.gateWires + (d + 1) * C.inputWires univ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_fanout, sum_readers]
        rfl
    _ = (d + 2) * C.wires univ := by
        rw [wires_eq_add]
        ring

end LeveledCircuit

/-- A variant of Corollary 4 of [Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997], not the
cited result, for leveled circuits that need not be layered: a leveled threshold circuit with all
levels at most `d` and at most `n K` wires (`K ≥ 1` an integer) computing parity has
`n ≤ c_d · ((d + 2) K)^(ν_d - 1)`. The original states at least `(n / 11)^(1 + 1/(ν_d - 1))`
edges for `d ≥ 2` and asserts without proof that layering costs a factor `d`; here layering costs
the factor `(d + 2)^(ν_d - 1)`, the constant `c_d` is not compared with the original's, and `K`
is an integer. The faithful Corollary 4 remains open, tracked in
[#16265](https://github.com/cslib-community/cslib-frontier/issues/16265). -/
theorem parity_wire_bound_general (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ)
    (hd : ∀ j, C.level j ≤ d) (K : ℕ) (hK : 1 ≤ K)
    (hw : C.wires univ ≤ n * K) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ (layerConst (d - 1)).2 * ((d + 2) * K) ^ (depthExponent d - 1) := by
  have hd1 : 1 ≤ d := (C.one_le_level out).trans (hd out)
  by_cases hR : ∃ c : R, 0 < c
  · obtain ⟨c, hc⟩ := hR
    let s : C.Slot d := (Sum.inl out, ⟨C.level out, Nat.lt_succ_of_le (hd out)⟩)
    have hw' : (C.layer d c).wires univ ≤ n * ((d + 2) * K) :=
      calc (C.layer d c).wires univ ≤ (d + 2) * C.wires univ := C.wires_layer_le d c hd
        _ ≤ (d + 2) * (n * K) := Nat.mul_le_mul_left _ hw
        _ = n * ((d + 2) * K) := by ring
    have hpar' : ∀ α, (C.layer d c).eval α (C.slotEquiv d s) = parity n α := by
      intro α
      rw [C.eval_layer d hc α _ s rfl (Or.inl rfl)]
      exact hpar α
    exact parity_wire_bound_of_isLayered (C.layer d c) (C.slotEquiv d s) d
      (fun j => LeveledCircuit.slotLevel_le C d hd1 _) (C.isLayered_layer d c) ((d + 2) * K)
      (Nat.mul_pos (by omega) hK) hw' hpar'
  · -- without positive elements all weights vanish and every gate is constant
    have h0 : ∀ r : R, r = 0 := by
      intro r
      rcases lt_trichotomy r 0 with h | h | h
      · exact absurd ⟨-r, neg_pos.2 h⟩ hR
      · exact h
      · exact absurd ⟨r, h⟩ hR
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]
      exact Nat.zero_le _
    exfalso
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    apply not_constOn_parity (fun _ => false) hne
    intro α α' _ _
    rw [← hpar, ← hpar, C.eval_gate α out, C.eval_gate α' out]
    unfold gateValue
    rw [h0 (_ + _), h0 (_ + _)]

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
