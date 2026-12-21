/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordGuess

/-!
# Running the native coefficient verifier on guessed records

Installing a raw certificate in the reserved prefix leaves the wiring bits and query
unchanged. The deterministic verifier can therefore start from its original registers,
return the indicator of `Matches` and preserve memory outside its scratch region.

## Main results

* `exec_installed` verifies the deterministic stage after a draw, including malformed records.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
open Cslib.WordRAM Traversal

/-- Initial registers are independent of the data later written into the certificate bank. -/
theorem initial_replace_mem (L : CoefficientQuery.Layout) (s n k p : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(initial L s n k p mem).regs, mem'⟩ : Data 97) = initial L s n k p mem' := by
  exact Data.ext (congrArg (Fin.append (m := 25) (Forest.initial L.records p mem |>.data
    (n * 2) s n k (stackBase L s n)).regs)
    (congrArg Data.regs (CoefficientQuery.initial_replace_mem L s n k p mem mem'))) rfl

open Classical in
/-- Installing guessed records preserves the supplied wires and query. The same verifier
therefore checks a literal wiring and a wiring just produced by the linker. -/
theorem exec_installed {w s n k p : ℕ} (z : RawCertificate p k w)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p))
    (hwire : ∀ i j, mem ((packedLayout s n k p).wires + i.val * n + j.val) = (words i j).toNat)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a) :
    let L := packedLayout s n k p
    let after := installCertificate mem 0 z
    ∃ y, ExecWithin w code ⟨(initial L s n k p mem).regs, after⟩ y (ticks s n k p) ∧
      y.regs 13 = (decide (Matches (rawWords z) words ν)).toNat ∧
      ∀ a, a < L.leaves ∨ space s n k p ≤ a → y.mem a = after a := by
  intro L after
  have keep (i j : ℕ) : after (L.wires + i + j) = mem (L.wires + i + j) :=
    installCertificate_outside mem 0 z (.inr ((Nat.zero_add _).le.trans
      ((Nat.le_add_right _ i).trans (Nat.le_add_right _ j))))
  obtain ⟨y, run, bound, verdict, frame⟩ := exec L (packedLayout_valid hc hp)
    (rawWords z) words ν after hc (installCertificate_read mem 0 z)
    (fun i j => (keep _ _).trans (hwire i j))
    (fun a => (keep (p * n) _).trans (hquery a))
  refine ⟨y, ?_, ?_, frame⟩
  · rw [initial_replace_mem]
    exact run
  · by_cases ok : Matches (rawWords z) words ν
    · simpa [ok] using verdict.mpr ok
    · have hno := mt verdict.mp ok
      simp [ok]
      omega

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
