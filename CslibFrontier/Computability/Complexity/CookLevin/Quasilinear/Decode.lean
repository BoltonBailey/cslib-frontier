/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Meaning
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Sorted
public import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.IntervalCases

/-!
# The machine data of the quasilinear formula and decoding records

The formula of `Cslib.Complexity.CookLevin.Quasilinear.Layout` reads three things from the machine
(`machineData`): the bits of the initial state, of the halted state, and of every allowed pair of
finite parts (`allowedPairs`). An assignment of its variables is read back as step records
(`Layout.recOf`): the finite part of each record is decoded from its bits, the work-head positions
are read in binary, and the input head is where a machine that sweeps its input has it
(`StepRecord.sweepPos`).

This file also collects the arithmetic of the layout: literals of fields and binary digits.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.allowedPairs`, `machineData`.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.ctrlOf`, `Layout.posVal`, `Layout.recOf`:
  records read from an assignment.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Cslib.BitonicSort

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Fields of the finite part -/

/-- Symbols with the same two bits are equal. -/
theorem symBit_injective {s s' : Option Bool} (h : ∀ i < 2, symBit s i = symBit s' i) :
    s = s' := by
  rw [← decSym_symBit s, ← decSym_symBit s', decSym_congr h]

/-- States with the same bits are equal. -/
theorem stateBit_injective {q q' : Option State} (h : ∀ i < stWidth State, stateBit q i =
    stateBit q' i) : q = q' := by
  rw [← decState_stateBit q, ← decState_stateBit q', decState_congr h]

/-- Views of the output with the same two bits are equal. -/
theorem outBit_injective {o o' : OutView} (h : ∀ i < 2, outBit o i = outBit o' i) : o = o' := by
  rw [← decOut_outBit o, ← decOut_outBit o', decOut_congr h]

/-- Moves with the same two bits are equal. -/
theorem moveBit_injective {m m' : SignType} (h : ∀ i < 2, moveBit m i = moveBit m' i) :
    m = m' := by
  rw [← decMove_moveBit m, ← decMove_moveBit m', decMove_congr h]

/-! ### The machine data -/

open Classical in
/-- The allowed pairs of finite parts of `ntm`. -/
noncomputable def allowedPairs (ntm : MultiTapeNTM k Bool State) :
    List (Ctrl k State × Ctrl k State) :=
  (Finset.univ.filter fun p : Ctrl k State × Ctrl k State => Ctrl.Allowed ntm p.1 p.2).toList

/-- A pair is allowed exactly when `Ctrl.Allowed` holds. -/
@[simp, scoped grind =]
theorem mem_allowedPairs {ntm : MultiTapeNTM k Bool State} {p : Ctrl k State × Ctrl k State} :
    p ∈ allowedPairs ntm ↔ Ctrl.Allowed ntm p.1 p.2 := by
  simp [allowedPairs]

/-- The bits of a pair of finite parts. -/
noncomputable def pairBits (c c' : Ctrl k State) : List Bool :=
  (List.range (2 * ctrlWidth k State)).map fun i =>
    if i < ctrlWidth k State then ctrlBit c i else ctrlBit c' (i - ctrlWidth k State)

/-- The length of `pairBits` is twice `ctrlWidth`. -/
@[simp, scoped grind =]
theorem length_pairBits (c c' : Ctrl k State) :
    (pairBits c c').length = 2 * ctrlWidth k State := by
  simp [pairBits]

/-- Reading bit `i` of `pairBits c c'` selects from `c` below `ctrlWidth` and from `c'` above. -/
@[scoped grind =]
theorem getD_pairBits (c c' : Ctrl k State) {i : ℕ} (hi : i < 2 * ctrlWidth k State) :
    (pairBits c c').getD i false =
      if i < ctrlWidth k State then ctrlBit c i else ctrlBit c' (i - ctrlWidth k State) := by
  simp [pairBits, List.getD_eq_getElem?_getD, hi]

/-- What the formula reads from the machine. -/
noncomputable def machineData (ntm : MultiTapeNTM k Bool State) : MachineData :=
  ⟨(List.range (stWidth State)).map (stateBit (some ntm.q₀)),
    (List.range (stWidth State)).map (stateBit (none : Option State)),
    (allowedPairs ntm).map fun p => pairBits p.1 p.2⟩

/-- The layout for a machine with `k` work tapes and states `State`, with times of `κ + 1` bits. -/
def layoutOf (k : ℕ) (State : Type) [Fintype State] (κ : ℕ) : Layout :=
  ⟨k, stWidth State, κ⟩

/-- The layout of a machine has its number of work tapes. -/
@[simp, scoped grind =] theorem layoutOf_k {κ : ℕ} : (layoutOf k State κ).k = k := rfl

/-- The layout of a machine has the width of its state code. -/
@[simp, scoped grind =] theorem layoutOf_S {κ : ℕ} : (layoutOf k State κ).S = stWidth State := rfl

/-- The width of the finite part of `layoutOf` is that of a finite part. -/
@[simp, scoped grind =] theorem layoutOf_C {κ : ℕ} :
    (layoutOf k State κ).C = ctrlWidth k State := rfl

/-- The offset of a work tape in the layout of a machine. -/
@[simp, scoped grind =] theorem layoutOf_offTape {κ : ℕ} (j : ℕ) :
    (layoutOf k State κ).offTape j = tapeOff State j := rfl

/-- A swept run fits in the records: if `n + 1` and `a` are at most `2 ^ M` and `c₁ + c₂ + 2 ≤ K`,
the `2 n + 2` steps of sweeping an input of length `n` and `c₁ a + c₂` further steps are fewer than
the records of the layout with times of `M + K + 1` bits. -/
theorem sweptTime_lt_layoutOf_N {n a M K c₁ c₂ : ℕ} (hn : n + 1 ≤ 2 ^ M) (ha : a ≤ 2 ^ M)
    (hK : c₁ + c₂ + 2 ≤ K) : 2 * n + 2 + (c₁ * a + c₂) < (layoutOf k State (M + K)).N := by
  change _ < 2 ^ (M + K + 1)
  have hK' : c₁ + c₂ + 2 < 2 ^ (K + 1) :=
    hK.trans_lt ((Nat.lt_succ_self K).trans Nat.lt_two_pow_self)
  have h1 : c₁ * a ≤ c₁ * 2 ^ M := Nat.mul_le_mul_left _ ha
  have h2 : c₂ ≤ c₂ * 2 ^ M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  calc 2 * n + 2 + (c₁ * a + c₂) ≤ (c₁ + c₂ + 2) * 2 ^ M := by
        rw [Nat.add_mul, Nat.add_mul]; omega
    _ < 2 ^ (K + 1) * 2 ^ M := Nat.mul_lt_mul_of_pos_right hK' (Nat.two_pow_pos _)
    _ = 2 ^ (M + K + 1) := by rw [← Nat.pow_add]; congr 1; omega

/-! ### Arithmetic of the layout -/

namespace Layout

variable (Λ : Layout)

/-- The literals of a field hold exactly when the bits of the record at the field are `bs`. -/
theorem litsHold_fieldLits {σ : ℕ → Bool} {t off : ℕ} {bs : List Bool} :
    LitsHold σ (Λ.fieldLits t off bs) ↔
      ∀ i < bs.length, σ (Λ.vRec t (off + i)) = bs.getD i false := by
  simp [LitsHold, fieldLits]

/-- The list of two bits has length two. -/
@[simp, scoped grind =] theorem length_two (f : ℕ → Bool) : (two f).length = 2 := rfl

/-- Reading one of the two bits. -/
@[scoped grind =]
theorem getD_two (f : ℕ → Bool) {i : ℕ} (hi : i < 2) : (two f).getD i false = f i := by
  interval_cases i <;> rfl

/-- Digits determine a number below `2 ^ w`. -/
theorem digits_iff {f : ℕ → Bool} {w v : ℕ} (hv : v < 2 ^ w) :
    (∀ i < w, f i = v.testBit i) ↔ bitsVal f w = v :=
  ⟨fun h => by rw [bitsVal_congr h, bitsVal_testBit _ _ hv],
   fun h => bitsVal_injective (by rw [h, bitsVal_testBit _ _ hv])⟩

/-- Applying `addTarget` with the two bits of a `SignType` move adds `m : ℤ` to `bitsVal` without
wrapping whenever `1 ≤ bitsVal f w` and `bitsVal f w + 1 < 2 ^ w`. -/
theorem bitsVal_addTarget_moveBit (m : SignType) (f : ℕ → Bool) {w : ℕ}
    (hlo : 1 ≤ bitsVal f w) (hhi : bitsVal f w + 1 < 2 ^ w) :
    (bitsVal (addTarget (moveBit m 0) (moveBit m 1) f) w : ℤ) = bitsVal f w + (m : ℤ) := by
  cases m with
  | zero =>
    rw [bitsVal_congr (g := f) fun _ _ => by simp [addTarget, moveBit]]
    simp
  | neg_one =>
    have hd := bitsVal_decDigit_add_one f w
    have hne : ¬ ∀ j < w, f j = false := fun hall => by
      rw [bitsVal_congr hall, bitsVal_false] at hlo; omega
    rw [bitsVal_congr (g := decDigit f) fun _ _ => by simp [addTarget, moveBit]]
    rw [ite_eq_right hne] at hd
    simp only [SignType.coe_neg_one]
    omega
  | one =>
    rw [bitsVal_congr (g := incDigit f) fun _ _ => by simp [addTarget, moveBit],
      bitsVal_incDigit, Nat.mod_eq_of_lt hhi]
    simp

/-! ### Records read from an assignment -/

/-- The finite part of record `t`. -/
noncomputable def ctrlOf (σ : ℕ → Bool) (t : ℕ) : Ctrl k State :=
  decCtrl fun i => σ (Λ.vRec t i)

/-- The offset position of work head `j` in record `t`. -/
def posVal (σ : ℕ → Bool) (t j : ℕ) : ℕ := bitsVal (fun i => σ (Λ.vRec t (Λ.offPos j + i))) Λ.W

/-- Record `t`, read from an assignment, for an input of length `n`. -/
noncomputable def recOf (n : ℕ) (σ : ℕ → Bool) (t : ℕ) : StepRecord k State :=
  ⟨(Λ.ctrlOf σ t : Ctrl k State).state, StepRecord.sweepPos n t,
    fun j => (Λ.posVal σ t j : ℤ) - Λ.N,
    (Λ.ctrlOf σ t : Ctrl k State).read, (Λ.ctrlOf σ t : Ctrl k State).out,
    (Λ.ctrlOf σ t : Ctrl k State).action (Λ.ctrlOf σ (t + 1) : Ctrl k State).state⟩

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
