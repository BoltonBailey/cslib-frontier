/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketCompare
public import CslibFrontier.Computability.WordRAM.RepeatedWordCheck
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Verify a full comparator output after key selection

## Main definitions

* `code` copies the address computed by the comparator to the word checker.
* `initial` supplies the comparator inputs, output address and length.

## Main results

* `exec` characterizes acceptance by equality with the selected source over
  the entire output, assuming address bounds only for the cells read.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare.Check

private abbrev comparatorBank : Fin 13 → Fin 22 := Fin.castAdd 9
private abbrev checkBank : Fin 9 → Fin 22 := Fin.natAdd 13

/-- The running verdict after comparing the selected suffix with the emitted word. -/
def verdict : Fin 22 := checkBank RepeatedWordCheck.verdict

private def install : Code .exact 22 :=
  .op (.copy (checkBank RepeatedWordCheck.finalRow) (comparatorBank Update.source))

/-- One fixed program for a full suffix comparison at one physical stage and offset. -/
def code : Code .exact 22 :=
  .seq (Update.code.rename comparatorBank) (.seq install (RepeatedWordCheck.code.rename checkBank))

/-- The comparison address is installed from the actual data-dependent selection. -/
@[expose] def initial (cmp : Data 13) (dst length : ℕ) : Data 22 :=
  cmp.banks (RepeatedWordCheck.initial length length dst 0 cmp.mem).regs

open Classical in
/-- Read both keys, select a payload address, then verify every emitted cell.
An idle stage keeps its own payload. The strict lexicographic test also handles ties. -/
theorem exec {m left right n own other dst length : ℕ} (mem : ℕ → ℕ) (run up : Bool)
    (u v : BitString n) (ha : ∀ i < n, Fits m (left + i)) (hb : ∀ i < n, Fits m (right + i))
    (hu : ∀ i : Fin n, mem (left + i.val) = (u i).toNat)
    (hv : ∀ i : Fin n, mem (right + i.val) = (v i).toNat)
    (hl : Fits m length) (hdst : ∀ i < length, Fits m (dst + i)) :
    let src := if run && (up == decide (toLex u < toLex v)) then other else own
    (∀ i < length, Fits m (src + i)) →
    ∃ z, ExecWithin m code
        (initial (Update.initial left right n own other run up mem) dst length) z
        (14 * n + 11 * length + 11) ∧ z.mem = mem ∧ z.regs verdict ≤ 1 ∧
      (z.regs verdict = 1 ↔ ∀ i < length, mem (dst + i) = mem (src + i)) := by
  intro src hsrc
  obtain ⟨y, hy, hm, hs⟩ := Update.exec mem run up u v ha hb hu hv
  let regs := (RepeatedWordCheck.initial length length dst 0 mem).regs
  let b := y.banks regs
  have hSet : (b.set (checkBank RepeatedWordCheck.finalRow)
        (b.regs (comparatorBank Update.source))).comap checkBank =
      RepeatedWordCheck.initial length length dst src mem := by
    rw [← RepeatedWordCheck.initial_set_finalRow (before := 0)]
    refine Data.ext (funext fun j => ?_) hm
    simp only [Data.comap_regs, Data.set_regs, Function.update_apply,
      (Fin.natAdd_injective 9 13).eq_iff, b, Data.banks, comparatorBank, checkBank,
      Fin.addCases_left, Fin.addCases_right, hs]
    rfl
  have hCopy := RepeatedWordCheck.exec mem (fun h => h) hl hdst
    (last := src) (fun i hi => by rw [Nat.mod_eq_of_lt hi]; exact hsrc i hi)
  rw [← hSet] at hCopy
  obtain ⟨z, hz, hzm, hbit, hval⟩ := hCopy
  have move : ExecWithin m install b
      (b.set (checkBank RepeatedWordCheck.finalRow) (b.regs (comparatorBank Update.source))) 1 :=
    .op rfl
  let c := b.set (checkBank RepeatedWordCheck.finalRow) (b.regs (comparatorBank Update.source))
  have eq : (z.extend checkBank c).regs verdict = z.regs RepeatedWordCheck.verdict :=
    Data.extend_regs_of_eq (Fin.natAdd_injective 9 13) z c _ _ rfl
  exact ⟨_, ((hy.banks_left regs).seq (move.seq (hz.rename (Fin.natAdd_injective 9 13)))).mono
    (by omega), hzm, eq ▸ hbit, eq ▸ (hval.trans
      (forall_congr' fun i => imp_congr_right fun hi => by rw [Nat.mod_eq_of_lt hi]))⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare.Check
