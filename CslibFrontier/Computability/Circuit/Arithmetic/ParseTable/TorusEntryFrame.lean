/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameHeader

/-!
# Prepare the shared Cartier input from a boxed pair of indices

The frame program reads its destination, descriptor table and length from
a three-word header. The code depends only on the register embedding.

## Main results

* `exec_boxed` gives the memory contract for the ensuing guess frame, preserves
  the configuration pointer and frames every cell outside the packed prefix.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.TorusEntryInput

open Cslib.ForMathlib.FiniteField.Laurent
open WordRAM CartierRow

variable {ι : Type*} {h c : ℕ}

private theorem exec_pins {w n cfg dst table : ℕ}
    (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (L : Layout) (I M A : ℕ)
    (bank : Fin 10 ↪ Fin n) (x : Data (2 + n))
    (ptr : x.regs (Fin.castAdd n 0) = cfg)
    (header : Block.HoldsList cfg [dst, table, span c I M A] x.mem)
    (ht : BitFrame.Loop.Table x.mem table (pins I M A (addresses param axes L)))
    (hf : Fits w (cfg + 2)) (room : Fits w (dst + span c I M A))
    (sep : table + 2 * span c I M A ≤ dst)
    (below : (addresses param axes L).Below dst)
    (read : ∀ a i, BitFrame.Source.bit a i ∈ pins I M A (addresses param axes L) →
      Fits w (x.mem a)) :
    ∃ y, ExecWithin w (BitFrame.Header.code bank) x y (17 * span c I M A + 14) ∧
      y.regs (Fin.castAdd n 0) = cfg ∧
      y.mem = install x.mem dst I M A ((addresses param axes L).load x.mem) ∧
      ∀ z, z < dst ∨ dst + span c I M A ≤ z → y.mem z = x.mem z := by
  have width : max A (max I M) ≤ span c I M A := by
    have := Nat.le_mul_of_pos_left (2 * I + M) (Nat.zero_lt_of_lt (axes none).isLt)
    unfold span
    omega
  have run := BitFrame.Header.exec (w := w) (dst := dst) (table := table)
    bank (pins I M A (addresses param axes L)) x ptr
    (by rwa [pins_length]) hf (by rwa [pins_length]) (by rwa [pins_length]) ht
    (fun a i hi => ⟨(bit_mem_pins below hi).1, read a i hi⟩)
    (fun a i hi => room.of_le (((bit_mem_pins below hi).2.le.trans width).trans
      (Nat.le_add_left ..)))
  rw [pins_length] at run
  obtain ⟨y, hy, hp, hm⟩ := run
  exact ⟨y, hy, hp, hm.trans (install_pins ..), fun z hz => by
    rw [hm]; exact ScratchInput.installPrefix_outside hz⟩

variable [Fintype ι] [DecidableEq ι] {a H : ℕ} {k : Type*} [Field k] [Finite k] {p b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- Install the packed prefix before drawing the public torus entry. Only words
selected by a bit descriptor need to fit. The header can overlap the destination. -/
theorem exec_boxed {w n cfg dst table : ℕ} (bank : Fin 10 ↪ Fin n)
    (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c)
    (L : Layout) (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (m : ι → ℕ)
    (entryCode : List (ArithOp ℕ × List ℕ) × List ℕ) (x : Data (2 + n))
    (hx : Boxed L param i j m x.mem) (ptr : x.regs (Fin.castAdd n 0) = cfg) :
    let A := Nat.clog 2 a
    let len := span c I M A
    let sources := pins I M A (addresses param axes L)
    let μ := fun l : Option ι => l.elim 0 m
    let addr := TorusEntryAddresses.packed c I M A dst
    let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
    let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
      (fun _ _ _ => false) entryCode (fun _ => false)
    Block.HoldsList cfg [dst, table, len] x.mem → BitFrame.Loop.Table x.mem table sources →
    Fits w (cfg + 2) → Fits w (dst + len) → table + 2 * len ≤ dst →
    (addresses param axes L).Below dst →
    (∀ a i, BitFrame.Source.bit a i ∈ sources → Fits w (x.mem a)) →
    ∃ y, ExecWithin w (BitFrame.Header.code bank) x y (17 * len + 14) ∧
      y.regs (Fin.castAdd n 0) = cfg ∧
      (∀ z, z < dst ∨ dst + len ≤ z → y.mem z = x.mem z) ∧
      addr.Ready axis fixed b (Nat.clog 2 p) y := by
  intro A len sources μ addr axis fixed header ht hf room sep below read
  obtain ⟨y, hy, hp, hm, outside⟩ := exec_pins param axes L I M A bank x ptr header ht hf room sep
    below read
  obtain ⟨bits, ok, image⟩ := boxed_ready param axes L B u S W I M dst V i j m entryCode x hx
  exact ⟨y, hy, hp, outside, bits, ok, fun z hz => by rw [hm]; exact image z hz⟩

end Cslib.Circuits.Arithmetic.ParseTable.TorusEntryInput
