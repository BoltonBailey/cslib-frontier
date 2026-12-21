/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape
public import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# Short-circuiting two consecutive segments of a physical shrinking tape

The prefix chooses the decoder for the remaining rows. On success it preserves the remaining rows.
A failed prefix skips the suffix. A failed suffix propagates its verdict to the original
result register.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedTape

open WordRAM

/-- Eight consecutive words per row, starting at the supplied address. -/
@[expose] def words (m ptr : ℕ) (mem : ℕ → ℕ) : PayloadTape m :=
  fun i col => mem (ptr + i.val * 8 + col.val)

/-- The dependent decoder reads its suffix from the memory left by the prefix. -/
private theorem read_append {m n : ℕ} {I : Type*} {J : I → Type*} (a : PayloadCodec m I)
    (b : ∀ i, PayloadCodec n (J i)) (ptr : ℕ) (old newMem : ℕ → ℕ)
    (frame : ∀ i, a.read (words m ptr old) = some i →
      ∀ u, ptr + m * 8 ≤ u → u < ptr + (m + n) * 8 → newMem u = old u) :
    (a.append b).read (words (m + n) ptr old) = (a.read (words m ptr old)).bind fun i =>
      ((b i).read (words n (ptr + m * 8) newMem)).map (Sigma.mk i) := by
  change ((a.read (words m ptr old)).bind fun i =>
    ((b i).read (words (m + n) ptr old ∘ Fin.natAdd m)).map (Sigma.mk i)) = _
  cases h : a.read (words m ptr old) with
  | none => rfl
  | some i =>
    have frame := frame i h
    have suffix : words (m + n) ptr old ∘ Fin.natAdd m =
        words n (ptr + m * 8) newMem := by
      funext i c
      have hi := i.isLt
      have hc := c.isLt
      change old (ptr + (m + i.val) * 8 + c.val) = newMem (ptr + m * 8 + i.val * 8 + c.val)
      rw [Nat.add_mul, Nat.add_assoc ptr]
      rw [frame _ (by omega) (by omega)]
      congr 1
      omega
    rw [suffix]

/-- Compose native executions on the very words read by the appended codec. Successful
terminal evidence is indexed by the whole history. The exterior memory claim includes tapes
rejected by either pass. -/
theorem exec {B : Basis} {m n r s w t u ptr : ℕ} {I : Type*} {J : I → Type*}
    (a : PayloadCodec m I) (b : ∀ i, PayloadCodec n (J i))
    {p : Code B r} {q : Code B s} {x y : Data r} (result : Fin r)
    (zero childResult : Fin s) (regs : Fin s → ℕ) (zeroAt : regs zero = 0)
    (first : ExecWithin w p x y t)
    (headBit : y.regs result = (a.read (words m ptr x.mem)).isSome.toNat)
    (frame : ∀ i, a.read (words m ptr x.mem) = some i →
      ∀ v, ptr + m * 8 ≤ v → v < ptr + (m + n) * 8 → y.mem v = x.mem v)
    (outside : (ℕ → ℕ) → Prop) (headFrame : outside y.mem)
    (accepted : Sigma J → (ℕ → ℕ) → Prop)
    (next : ∀ i, a.read (words m ptr x.mem) = some i →
      let child := (b i).read (words n (ptr + m * 8) y.mem)
      ∃ z, ExecWithin w q ⟨regs, y.mem⟩ z u ∧ z.regs childResult = child.isSome.toNat ∧
        outside z.mem ∧ ∀ j, child = some j → accepted ⟨i, j⟩ z.mem) :
    let head := a.read (words m ptr x.mem)
    let whole := (a.append b).read (words (m + n) ptr x.mem)
    ∃ z, ExecWithin w (CheckedChoice.code p result q zero childResult)
        (x.banks regs) z (t + (if head.isSome then u + 2 else 2)) ∧
      z.regs (result.castAdd s) = whole.isSome.toNat ∧ outside z.mem ∧
      ∀ v, whole = some v → accepted v z.mem := by
  intro head whole
  let child (i : I) := (b i).read (words n (ptr + m * 8) y.mem)
  let tail (i : I) := (child i).map (Sigma.mk i)
  have decoded : whole = head.bind tail := read_append a b ptr x.mem y.mem frame
  let P (i : I) (z : Data s) :=
    outside z.mem ∧ ∀ j, child i = some j → accepted ⟨i, j⟩ z.mem
  obtain ⟨z, run, bit, skipped, ran⟩ := CheckedChoice.exec result zero childResult regs
    first zeroAt head tail headBit P (by
      intro i hi
      obtain ⟨v, run, ans, kept, yes⟩ := next i hi
      refine ⟨v, run, ?_, kept, yes⟩
      simpa only [tail, Option.isSome_map] using ans)
  refine ⟨z, run, decoded.symm ▸ bit, ?_⟩
  cases h : head with
  | none =>
    rw [skipped h]
    refine ⟨headFrame, ?_⟩
    intro v hv
    rw [decoded, h] at hv
    cases hv
  | some i =>
    obtain ⟨kept, yes⟩ := ran i h
    refine ⟨kept, ?_⟩
    intro v hv
    rw [decoded, h, Option.bind_some] at hv
    change (child i).map (Sigma.mk i) = some v at hv
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact yes j hj

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedTape
