/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorHeaderCheck
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectorAdmission

/-!
# A private native admission check for a six-party local map

A single program checks every incident header, packs the anchor bits into a
selector-word buffer, and tests the selected payload widths. Its final bit is
exactly the option-admission predicate for the six-party scalar monomial. The
selector scratch remains available for reading the actual source slices.

## Main definitions

* `Layout` locates the input headers, width table and selector buffer.
* `code` combines the three tests and stores the result in `verdict`.

## Main results

* `exec` proves that the machine accepts exactly when `localEntry` returns a value.
  It also specifies the contents of the selector buffer and the unchanged memory.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeAdmission

open Cslib.WordRAM

/-- Physical input and selector addresses for the incident supply fields. -/
abbrev Layout (v : Party) := SelectorAdmission.Layout (Incident v)

/-- The shared layout conditions for the eight supply columns. -/
abbrev Layout.Valid {v : Party} (L : Layout v) (w N u s : ℕ) :=
  SelectorAdmission.Layout.Valid L 8 w N u s

/-- Final validity bit for the raw headers and selected payload widths. -/
abbrev verdict : Fin 143 := SelectorAdmission.verdict 24 8

/-- The fixed local admission program uses the same order as `localEntry`. -/
def code : Code .exact 143 := SelectorAdmission.code NativeHeader.code NativeHeader.verdict 8

/-- Install the three independent register banks for a map's physical description. -/
@[expose] def initial {v : Party} (L : Layout v) (N u s : ℕ) (payload : Supply → ℕ)
    (mem : ℕ → ℕ) : Data 143 :=
  SelectorAdmission.initial (NativeHeader.initial v L.header (u * s) mem).regs
    (anchor v) supplyOrder L N u s payload mem

/-- Common clock for the header, packing, all width scans and their conjunction. -/
@[expose] def ticks (u s : ℕ) : ℕ :=
  SelectorAdmission.ticks (30 * (u * s) + 8) 8 u s

private theorem admitted {N u s : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (v : Party) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) :
    (localEntry width target v payload fields output).isSome ↔
      HeadersAgree v (fun e => (fields e).header) ∧
        ∃ selector, decodeSelectors N (fields (anchor v)).header = some selector ∧
          payloadWidth width selector = payload := by
  by_cases h : HeadersAgree v (fun e => (fields e).header)
  · rw [localEntry, ite_eq_left h]
    cases hSel : decodeSelectors N (fields (anchor v)).header with
    | none => simp
    | some selector =>
      by_cases hWidth : payloadWidth width selector = payload <;> simp [h, hWidth]
  · simp [localEntry, h]

/-- The native local map admits exactly the canonical selector/payload descriptor.
The raw fields and the base table are preserved, and the numeric selector buffer
contains exactly the read selectors even when the width declaration is rejected. -/
theorem exec {w N u s : ℕ} (v : Party) (L : Layout v) (valid : L.Valid w N u s)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (hBudget : ∀ e, Fits w (∑ i : Fin u,
      let j := (BitString.equivFin s ((fields (anchor v)).header i)).val
      if h : j < N then width ⟨j, h⟩ e else 0))
    (hTable : ∀ (i : Fin N) (j : Fin 8),
      mem (L.table + 8 * i.val + j.val) = width i (supplyOrder j))
    (hRead : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = ((fields e).header i j).toNat) :
    ∃ y, ExecWithin w code (initial L N u s payload mem) y (ticks u s) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → y.mem a = mem a) ∧
      (∀ i : Fin u, y.mem (L.numbers + i.val) =
        (BitString.equivFin s ((fields (anchor v)).header i)).val) ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (localEntry width target v payload fields output).isSome) := by
  obtain ⟨y, run, frame, packed, hb, hv⟩ := SelectorAdmission.exec
    (NativeHeader.initial v L.header (u * s) mem).regs (anchor v) supplyOrder L payload
    (fun e => (fields e).header) mem supplyOrder.surjective (by decide) width valid
    hBudget hTable hRead (NativeHeader.exec_selectors v L.header mem payload fields)
  exact ⟨y, run, frame, packed, hb, hv.trans (admitted width target v payload fields output).symm⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeAdmission

end
