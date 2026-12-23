/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryCheck
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# Check a sorted memory row from two packed payloads

## Main definitions

* `scanInput` assembles the six reader banks.
* `initial` supplies two addresses, the public widths and the presence bit.
* `code` decodes six fields and feeds them to the sorted memory check.
* `verdict` holds the resulting bit.

## Main results

* `exec` relates the verdict to the optional-predecessor memory predicate.
  Without a predecessor, the two preceding fields can contain arbitrary data.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryRead

open Layers SortedMemoryCheck

private def scanFields : Code .exact 48 :=
  Code.followedBy PackedFieldScan.code <| Code.followedBy PackedFieldScan.code <|
    Code.followedBy PackedFieldScan.code <| Code.followedBy PackedFieldScan.code <|
      Code.followedBy PackedFieldScan.code PackedFieldScan.code

/-- Consecutive input banks for the tag, three current fields and two predecessor fields. -/
@[expose] def scanInput (cur prev a w : ℕ) (mem : ℕ → ℕ) : Data 48 :=
  let pair {r s : ℕ} (x : Data r) (y : Data s) := x.banks y.regs
  pair (PackedFieldScan.initial cur 1 mem) <|
    pair (PackedFieldScan.initial (cur + 1) a mem) <|
      pair (PackedFieldScan.initial (cur + 1 + a) w mem) <|
        pair (PackedFieldScan.initial (cur + 1 + a + w) w mem) <|
          pair (PackedFieldScan.initial (prev + 1) a mem)
            (PackedFieldScan.initial (prev + 1 + a) w mem)

private def outputs : Fin 6 → Fin 48 := ![5, 13, 21, 29, 37, 45]

private def decoded (a w : ℕ) (current previous : BitString (Memory.fields a w)) : Fin 6 → ℕ :=
  ![(current 0).toNat, (BitString.equivFin a (Memory.addr a w current) : ℕ),
    (BitString.equivFin w (Memory.value a w current) : ℕ),
    (BitString.equivFin w (Memory.initial a w current) : ℕ),
    (BitString.equivFin a (Memory.addr a w previous) : ℕ),
    (BitString.equivFin w (Memory.value a w previous) : ℕ)]

private theorem address_image {a w base : ℕ} (mem : ℕ → ℕ) (row : BitString (Memory.fields a w))
    (image : ∀ j : Fin (Memory.fields a w), mem (base + j.val) = (row j).toNat) :
    ∀ j : Fin a, mem (base + 1 + j.val) = (Memory.addr a w row j).toNat := by
  intro j
  simpa only [Memory.addr, Fin.val_succ, Fin.val_castAdd, Nat.add_comm j.val 1, Nat.add_assoc]
    using image (Fin.succ (Fin.castAdd (w + w) j))

private theorem value_image {a w base : ℕ} (mem : ℕ → ℕ) (row : BitString (Memory.fields a w))
    (image : ∀ j : Fin (Memory.fields a w), mem (base + j.val) = (row j).toNat) :
    ∀ j : Fin w, mem (base + 1 + a + j.val) = (Memory.value a w row j).toNat := by
  intro j
  simpa only [Memory.value, Fin.val_succ, Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc,
    Nat.add_left_comm 1 a, Nat.add_comm 1 j.val] using
      image (Fin.succ (Fin.natAdd a (Fin.castAdd w j)))

private theorem initial_image {a w base : ℕ} (mem : ℕ → ℕ) (row : BitString (Memory.fields a w))
    (image : ∀ j : Fin (Memory.fields a w), mem (base + j.val) = (row j).toNat) :
    ∀ j : Fin w, mem (base + 1 + a + w + j.val) = (Memory.initial a w row j).toNat := by
  intro j
  simpa only [Memory.initial, Fin.val_succ, Fin.val_natAdd, Nat.add_assoc,
    Nat.add_left_comm 1 a, Nat.add_left_comm 1 w, Nat.add_comm 1 j.val] using
      image (Fin.succ (Fin.natAdd a (Fin.natAdd w j)))

private theorem bits_addr {a w : ℕ} (mem : ℕ → ℕ) (prev : ℕ) :
    Memory.addr a w (PackedFieldScan.bits mem prev (Memory.fields a w)) =
      PackedFieldScan.bits mem (prev + 1) a := by
  funext j
  simp only [Memory.addr, PackedFieldScan.bits, Fin.val_succ, Fin.val_castAdd,
    Nat.add_comm j.val 1, Nat.add_assoc]

private theorem bits_value {a w : ℕ} (mem : ℕ → ℕ) (prev : ℕ) :
    Memory.value a w (PackedFieldScan.bits mem prev (Memory.fields a w)) =
      PackedFieldScan.bits mem (prev + 1 + a) w := by
  funext j
  simp only [Memory.value, PackedFieldScan.bits, Fin.val_succ, Fin.val_natAdd, Fin.val_castAdd,
    Nat.add_assoc, Nat.add_left_comm 1 a, Nat.add_comm 1 j.val]

private theorem gather_exec {m a w cur prev : ℕ} (current : BitString (Memory.fields a w))
    (mem : ℕ → ℕ) (hCur : Fits m (cur + Memory.fields a w))
    (hPrev : Fits m (prev + 1 + a + w))
    (addrWidth : a ≤ m) (wordWidth : w ≤ m)
    (hCurrent : ∀ j : Fin (Memory.fields a w), mem (cur + j.val) = (current j).toNat) :
    ∃ y, ExecWithin m scanFields (scanInput cur prev a w mem) y (22 * a + 33 * w + 23) ∧
      y.mem = mem ∧ ∀ i, y.regs (outputs i) = decoded a w current
        (PackedFieldScan.bits mem prev (Memory.fields a w)) i := by
  have hCur' : Fits m (cur + (a + (w + w) + 1)) := hCur
  have tagWidth : 1 ≤ m := by
    by_contra! h
    have eq : m = 0 := by omega
    simp [Fits, eq] at hCur'
  have hTag (j : Fin 1) : mem (cur + j.val) = (current 0).toNat := by
    simpa [Fin.fin_one_eq_zero j] using hCurrent 0
  obtain ⟨x₀, run₀, mem₀, val₀, _⟩ := PackedFieldScan.exec_encoded (length := 1) cur mem
    (fun _ => current 0) (hCur'.of_le (by omega)) tagWidth hTag
  obtain ⟨x₁, run₁, mem₁, val₁, _⟩ := PackedFieldScan.exec_encoded (cur + 1) mem
    (Memory.addr a w current) (hCur'.of_le (by omega)) addrWidth
      (address_image mem current hCurrent)
  obtain ⟨x₂, run₂, mem₂, val₂, _⟩ := PackedFieldScan.exec_encoded (cur + 1 + a) mem
    (Memory.value a w current) (hCur'.of_le (by omega)) wordWidth (value_image mem current hCurrent)
  obtain ⟨x₃, run₃, mem₃, val₃, _⟩ := PackedFieldScan.exec_encoded (cur + 1 + a + w) mem
    (Memory.initial a w current) (hCur'.of_le (by omega)) wordWidth
      (initial_image mem current hCurrent)
  obtain ⟨x₄, run₄, mem₄, val₄, _⟩ := PackedFieldScan.exec (prev + 1) a mem
    (hPrev.of_le (by omega)) addrWidth
  obtain ⟨x₅, run₅, mem₅, val₅, _⟩ := PackedFieldScan.exec (prev + 1 + a) w mem hPrev wordWidth
  have h₄ := run₄.followedBy_banks run₅ mem₄.symm (mem₅.trans mem₄.symm)
  have h₃ := run₃.followedBy_banks h₄ mem₃.symm (mem₄.trans mem₃.symm)
  have h₂ := run₂.followedBy_banks h₃ mem₂.symm (mem₃.trans mem₂.symm)
  have h₁ := run₁.followedBy_banks h₂ mem₁.symm (mem₂.trans mem₁.symm)
  have run := run₀.followedBy_banks h₁ mem₀.symm (mem₁.trans mem₀.symm)
  rw [← bits_addr (w := w)] at val₄
  rw [← bits_value (a := a)] at val₅
  exact ⟨_, run.mono (by omega), mem₀, fun j => by
    fin_cases j
    exacts [val₀.trans (show _ = (current 0).toNat by cases current 0 <;> decide), val₁, val₂,
      val₃, val₄, val₅]⟩

private abbrev sourceBank : Fin 48 → Fin 58 := Fin.castAdd 10
private abbrev checkBank : Fin 10 → Fin 58 := Fin.natAdd 48
private def source (i : Fin 6) : Fin 58 := sourceBank (outputs i)
private def argument : Fin 6 → Fin 10 := ![0, 2, 3, 4, 5, 6]
private def destination (i : Fin 6) : Fin 58 := checkBank (argument i)

private def loadArgs : Code .exact 58 :=
  copyBank source destination (checkBank SortedMemoryCheck.verdict)

/-- Read both physical payloads and compare the active read's value. -/
def code : Code .exact 58 :=
  .seq (scanFields.rename sourceBank) <| .seq loadArgs (SortedMemoryCheck.code.rename checkBank)

/-- The only independent branch argument is whether a preceding row exists. -/
@[expose] def initial (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ) : Data 58 :=
  (scanInput cur prev a w mem).banks
    (SortedMemoryCheck.initial false hasPrevious 0 0 0 0 0 mem).regs

/-- Exact verdict of the memory row check. -/
abbrev verdict : Fin 58 := Fin.natAdd 48 SortedMemoryCheck.verdict

/-- Read the actual six field images and check the sorted-memory predicate. On the first
row the previous address space must fit, but the cells may contain arbitrary words. -/
theorem exec {m a w cur prev : ℕ} (current previous : BitString (Memory.fields a w))
    (hasPrevious : Bool) (mem : ℕ → ℕ) (hCur : Fits m (cur + Memory.fields a w))
    (hPrev : Fits m (prev + 1 + a + w))
    (addrWidth : a ≤ m) (wordWidth : w ≤ m)
    (hCurrent : ∀ j : Fin (Memory.fields a w), mem (cur + j.val) = (current j).toNat)
    (hPrevious : hasPrevious = true →
      PackedFieldScan.bits mem (prev + 1) a = Memory.addr a w previous ∧
      PackedFieldScan.bits mem (prev + 1 + a) w = Memory.value a w previous) :
    ∃ y, ExecWithin m code (initial cur prev a w hasPrevious mem) y (22 * a + 33 * w + 39) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        Memory.check a w current (if hasPrevious then some previous else none)) := by
  obtain ⟨x, hx, hxm, hRead⟩ := gather_exec current mem hCur hPrev addrWidth
    wordWidth hCurrent
  let old := PackedFieldScan.bits mem prev (Memory.fields a w)
  let args := (SortedMemoryCheck.initial false hasPrevious 0 0 0 0 0 mem).regs
  let b := x.banks args
  have hCheckInj : checkBank.Injective := Fin.natAdd_injective _ _
  have runB := hx.banks_left args
  have hd : destination.Injective := by
    change ∀ (i j : Fin 6), destination i = destination j → i = j
    decide
  obtain ⟨c, hc, hcm, hTransfer, hFrame⟩ := copyBank_exec (B := .exact)
    source destination (checkBank SortedMemoryCheck.verdict) hd
    (fun i j => Fin.castAdd_ne_natAdd (outputs i) (argument j)) m b
  have ready : c.comap checkBank = payloadInitial a w current old hasPrevious mem := by
    apply Data.ext
    · funext j
      by_cases hj : ∃ i : Fin 6, argument i = j
      · obtain ⟨i, rfl⟩ := hj
        change c.regs (destination i) = _
        simp only [hTransfer, source, b, Data.banks, sourceBank, Fin.addCases_left, hRead]
        fin_cases i <;> rfl
      · rw [Data.comap_regs, hFrame _ (fun i he => hj ⟨i, hCheckInj he⟩)]
        simp only [b, Data.banks, checkBank, Fin.addCases_right]
        fin_cases j <;> first | rfl | exact (hj (by decide)).elim
    · exact hcm.trans hxm
  have hOne : Fits m 1 := hCur.of_le (by unfold Memory.fields; omega)
  obtain ⟨d, hdRun, hdm, hdb, hdv⟩ :=
    payload_exec current old hasPrevious mem hOne
  let y := d.extend checkBank c
  have runY : ExecWithin m (SortedMemoryCheck.code.rename checkBank) c y 9 :=
    (ready.symm ▸ hdRun).rename hCheckInj
  have hv : y.regs verdict = d.regs SortedMemoryCheck.verdict :=
    Data.extend_regs_of_eq hCheckInj d c _ _ rfl
  refine ⟨y, (runB.seq (hc.seq runY)).mono (by omega), hdm, hv ▸ hdb, ?_⟩
  rw [hv, hdv]
  cases hasPrevious with
  | false => rfl
  | true =>
    obtain ⟨ha, hv⟩ := hPrevious rfl
    simp only [Memory.check, old, bits_addr, bits_value, ha, hv, ite_true]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryRead
