/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native address lookup for one compressor scalar entry

A base-map entry has a finite rectangular code: selector, party, eight source
coordinates in supply order, and the target coordinate. Nonincident slots are
zero. Padding the coordinate numbers to one fixed radix is injective. A fixed
four-instruction native operation maps this code to its dense scalar counter
and emits the absolute address. The lookup table is built from the finite base
map coordinate family.

## Main definitions

* `Shape`, `partyOrder` and `digits` specify the rectangular layout.
* `key` selects a slot in `tableWord`. The equations `tableWord_key` and
  `tableWord_of_not_mem_range` describe occupied and unused slots.
* `code` loads the scalar number and computes the counter address.

## Main results

* `key_injective` recovers the entry from the padded scalar key.
* `exec` stores its counter address in four steps.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeScalar

open Cslib.WordRAM

/-- Constant base-map bounds for the rectangular label representation. -/
structure Shape {N : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ) where
  /-- Each local coordinate number is padded to this many bits. -/
  bits : ℕ
  /-- All source coordinates fit in the common box. -/
  source_fits : ∀ k e, width k e ≤ bits
  /-- All target coordinates fit in the same box. -/
  target_fits : ∀ v, targetWidth target v ≤ bits

/-- Parties in the physical order for scalar keys. -/
@[expose] def partyOrder : Fin 6 ≃ Party where
  toFun := ![.a, .b, .c, .d, .m, .n]
  invFun
    | .a => 0
    | .b => 1
    | .c => 2
    | .d => 3
    | .m => 4
    | .n => 5
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

variable {N : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}

private def digit {n w : ℕ} (fits : n ≤ w) (word : BitString n) : Fin (2 ^ w) :=
  ⟨(BitString.equivFin n word).val, (BitString.equivFin n word).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) fits)⟩

/-- The nine fixed-radix digits in the key. Only the actual incident source fields
and the actual padded exterior field are read. -/
def digits (S : Shape width target) (e : EntryIndex width target) : Fin 9 → Fin (2 ^ S.bits) :=
  fun j => Fin.addCases (m := 8) (n := 1) (motive := fun _ => Fin (2 ^ S.bits))
    (fun i => if h : supplySrc (supplyOrder i) = e.party ∨
        supplyTgt (supplyOrder i) = e.party then
      digit (S.source_fits e.selector (supplyOrder i)) (e.source ⟨_, h⟩)
    else ⟨0, Nat.pow_pos (by decide)⟩)
    (fun _ => digit (S.target_fits e.party) e.output) j

/-- An incident coordinate occupies the slot of its actual supply edge. -/
theorem sourceDigit (S : Shape width target) (entry : EntryIndex width target)
    (e : Incident entry.party) :
    (digits S entry (Fin.castAdd 1 (supplyOrder.symm e.val))).val =
      (BitString.equivFin (width entry.selector e.val) (entry.source e)).val := by
  let other := supplyOrder (supplyOrder.symm e.val)
  have heq : other = e.val := supplyOrder.apply_symm_apply e.val
  have matched : supplySrc other = entry.party ∨ supplyTgt other = entry.party :=
    heq.symm ▸ e.property
  have transport (f : Supply) (hf : f = e.val)
      (incident : supplySrc f = entry.party ∨ supplyTgt f = entry.party) :
      (digit (S.source_fits entry.selector f) (entry.source ⟨f, incident⟩)).val =
        (BitString.equivFin (width entry.selector e.val) (entry.source e)).val := by
    subst f
    rfl
  dsimp only [other] at matched
  rw [show digits S entry (Fin.castAdd 1 (supplyOrder.symm e.val)) =
    digit (S.source_fits entry.selector other) (entry.source ⟨other, matched⟩) by
      simp only [digits, Fin.addCases_left, dite_eq_left matched]
      rfl]
  exact transport other heq matched

/-- A supply coordinate outside this party's incident fields is stored as zero. -/
theorem unusedDigit (S : Shape width target) (entry : EntryIndex width target)
    (j : Fin 8) (h : ¬(supplySrc (supplyOrder j) = entry.party ∨
      supplyTgt (supplyOrder j) = entry.party)) :
    (digits S entry (Fin.castAdd 1 j)).val = 0 := by
  simp only [digits, Fin.addCases_left, dite_eq_right h]

/-- The last coordinate is the actual demand field of the base map. -/
theorem targetDigit (S : Shape width target) (entry : EntryIndex width target) :
    (digits S entry (Fin.natAdd 8 (0 : Fin 1))).val =
      (BitString.equivFin (targetWidth target entry.party) entry.output).val := by
  simp only [digits, Fin.addCases_right]
  rfl

/-- The finite lookup table cardinality is constant for a fixed base identity. -/
@[expose] def slots (N B : ℕ) : ℕ := (N * 6) * (2 ^ B) ^ 9

/-- Encode a local scalar using its selector, party and packed coordinate block. -/
@[expose] def key (S : Shape width target) (e : EntryIndex width target) : Fin (slots N S.bits) :=
  finProdFinEquiv (finProdFinEquiv (e.selector, partyOrder.symm e.party),
    finFunctionFinEquiv (digits S e))

/-- Distinct local base entries have distinct keys, even with unused coordinate slots. -/
theorem key_injective (S : Shape width target) : (key S).Injective := by
  rintro ⟨i, v, x, y⟩ ⟨j, q, x', y'⟩ h
  have hPair := finProdFinEquiv.injective h
  have hStart := finProdFinEquiv.injective (congrArg Prod.fst hPair)
  have hi : i = j := congrArg Prod.fst hStart
  subst j
  have hv : v = q := partyOrder.symm.injective (congrArg Prod.snd hStart)
  subst q
  have hd : digits S ⟨i, v, x, y⟩ = digits S ⟨i, v, x', y'⟩ :=
    finFunctionFinEquiv.injective (congrArg Prod.snd hPair)
  have hx : x = x' := by
    funext e
    have hVal :=
      congrArg Fin.val (congrFun hd (Fin.castAdd 1 (supplyOrder.symm e.val)))
    rw [sourceDigit, sourceDigit] at hVal
    exact (BitString.equivFin _).injective (Fin.ext hVal)
  have hy : y = y' := by
    have hVal := congrArg Fin.val (congrFun hd (Fin.natAdd 8 (0 : Fin 1)))
    rw [targetDigit, targetDigit] at hVal
    exact (BitString.equivFin _).injective (Fin.ext hVal)
  subst x'
  subst y'
  rfl

/-- The literal dense numbering table. Unused rectangular slots contain zero. -/
noncomputable def tableWord {k : ℕ} (S : Shape width target)
    (number : EntryIndex width target → Fin k) : Fin (slots N S.bits) → ℕ :=
  Function.extend (key S) (fun e => (number e).val) (fun _ => 0)

/-- On every real base-map entry the table returns its exact dense number. -/
theorem tableWord_key {k : ℕ} (S : Shape width target) (number : EntryIndex width target → Fin k)
    (e : EntryIndex width target) : tableWord S number (key S e) = (number e).val :=
  (key_injective S).extend_apply _ _ e

/-- Any slot outside the key image contains the default word zero. -/
theorem tableWord_of_not_mem_range {k : ℕ} (S : Shape width target)
    (number : EntryIndex width target → Fin k) {slot : Fin (slots N S.bits)}
    (h : slot ∉ Set.range (key S)) : tableWord S number slot = 0 :=
  Function.extend_apply' _ _ _ h

/-- Four exact instructions resolve and write an absolute scalar counter address. -/
def code : Code .exact 6 :=
  .seq (.op (.exactBin .add 4 0 1)) <|
    .seq (.op (.load 5 4)) <|
      .seq (.op (.exactBin .add 5 2 5)) (.op (.store 3 5))

/-- Registers hold the table base, packed key, counter base and output address. -/
@[expose] def initial (table rawKey counter destination : ℕ) (mem : ℕ → ℕ) : Data 6 :=
  ⟨![table, rawKey, counter, destination, 0, 0], mem⟩

/-- Read the scalar number at an actual table slot and emit its shared counter address. -/
theorem exec_slot {w k capacity : ℕ} (slot : Fin capacity) (entry : Fin k)
    (table counters destination : ℕ) (mem : ℕ → ℕ)
    (hTable : Fits w (table + capacity)) (hCounters : Fits w (counters + k))
    (hRead : mem (table + slot.val) = entry.val) :
    let x := initial table slot.val counters destination mem
    ∃ y, ExecWithin w code x y 4 ∧
      y.mem = Function.update mem destination (counters + entry.val) := by
  intro x
  let a := table + slot.val
  let b := counters + entry.val
  have hA : Fits w a := by dsimp [a]; fits
  have hB : Fits w b := by dsimp [b]; fits
  let y := ((x.set 4 a).set 5 b).write destination b
  refine ⟨y, ?_, rfl⟩
  refine WP.execWithin ?_
  wram_exec [code, initial, x, y, a, b, hA, hB, hRead]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  · exact hB

/-- A literal key writes its genuine `EntryIndex` counter address in four ticks,
leaving memory unchanged outside the destination. -/
theorem exec {w k : ℕ} (S : Shape width target) (number : EntryIndex width target → Fin k)
    (e : EntryIndex width target) (table counters destination : ℕ) (mem : ℕ → ℕ)
    (hTable : Fits w (table + slots N S.bits)) (hCounters : Fits w (counters + k))
    (hRead : ∀ slot : Fin (slots N S.bits), mem (table + slot.val) = tableWord S number slot) :
    let x := initial table (key S e).val counters destination mem
    ∃ y, ExecWithin w code x y 4 ∧
      y.mem = Function.update mem destination (counters + (number e).val) :=
  exec_slot (key S e) (number e) table counters destination mem hTable hCounters
    ((hRead (key S e)).trans (tableWord_key S number e))

end Cslib.Circuits.Frontier.SixPartyLayout.NativeScalar
