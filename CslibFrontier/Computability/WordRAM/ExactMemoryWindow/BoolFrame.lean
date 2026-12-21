/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow.BoolCall
public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Calling a polynomial-time Boolean evaluator from a framed input

One exact-basis program installs a length-prefixed input into scratch memory,
clears the rest of the window and runs the relocated evaluator. A bound on the
encoded length fixes both the required allocation and the total clock.

## Main definitions

* `Cslib.WordRAM.ExactMemoryWindow.installerBank` locates the source, destination
  and size registers of the scratch installer in the combined program.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.exists_exactWordRAM_bool_from_frame`
  preserves all memory outside the scratch window.
-/

public section

namespace Cslib.WordRAM.ExactMemoryWindow

/-- The input installer's register bank above the evaluator registers. -/
abbrev installerBank (r : ℕ) : Fin 8 → Fin (r + 2 + 8) := Fin.natAdd (r + 2)

end Cslib.WordRAM.ExactMemoryWindow

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib Cslib.WordRAM ExactMemoryWindow

/-- A framed input and a disjoint scratch window suffice to evaluate a polynomial-time
Boolean function. The clock includes installation and register setup. Neither scratch
contents nor initial evaluator registers are constrained. -/
theorem exists_exactWordRAM_bool_from_frame {α : Type*} {f : α → Bool} {enc : α ↪ List Bool}
    (h : ComputableInPolyTime f enc Cslib.Encoding.encBool) :
    ∃ (r : ℕ) (code : Code .exact (r + 2 + 8)) (out : Fin (r + 2 + 8)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ U, U < L U) ∧
      ∀ (a : α) (U W : ℕ) (x : Data (r + 2 + 8)),
        let input := (enc a).map Bool.toNat
        let src := x.regs (installerBank r ScratchInput.source)
        let base := x.regs (installerBank r ScratchInput.dest)
        (enc a).length ≤ U →
        x.regs (installerBank r ScratchInput.size) = L U →
        Fits W (src + input.length) → Fits W (base + L U) →
        (src + input.length < base ∨ base + L U ≤ src) →
        (∀ j ≤ input.length, x.mem (src + j) = (Data.init input : Data 8).mem j) →
        ∃ y, ExecWithin W code x y (T U) ∧ y.regs out = (f a).toNat ∧
          ∀ j, j < base ∨ base + L U ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, code, out, T, S, hT, hS, run⟩ := h.exists_exactWordRAM_bool_window
  obtain ⟨c, d, bound⟩ := polynomiallyBounded_iff_le.mp (hT.max hS)
  let L (n : ℕ) := max (c * (n + 1) ^ d) (n + 1)
  have hL : PolynomiallyBounded L :=
    (show PolynomiallyBounded (fun n => c * (n + 1) ^ d) from
      .of_forall_le c d fun _ => le_rfl).max (PolynomiallyBounded.id.add (.const 1))
  let loader := installerBank r
  let eval : Fin (r + 2) → Fin (r + 2 + 8) := Fin.castAdd 8
  let initBase : Code .exact (r + 2 + 8) :=
    .op (.copy (eval ExactMemoryWindow.base) (loader ScratchInput.dest))
  let p := (ScratchInput.program.rename loader).seq (initBase.seq (code.rename eval))
  refine ⟨r, p, eval out, fun n => 9 * L n + 5 + (1 + L n), L,
    (((PolynomiallyBounded.const 9).mul hL).add (.const 5)).add
      ((PolynomiallyBounded.const 1).add hL), hL,
    fun n => (Nat.lt_succ_self n).trans_le (le_max_right ..), ?_⟩
  intro a U W x input src base hU hsize hSrc hDst hsep hframe
  let n := (enc a).length
  obtain ⟨ht, hs⟩ : T n ≤ L U ∧ S n ≤ L U := max_le_iff.mp ((bound n).trans
    ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hU) d)).trans (le_max_left ..)))
  have hin : input.length < L U := by
    rw [List.length_map]
    exact (Nat.succ_le_succ hU).trans (le_max_right ..)
  have fits (v : ℕ) (hv : v ∈ input) : Fits W v := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact hDst.of_le ((Bool.toNat_le b).trans (by omega))
  have load := ScratchInput.exec (x.comap loader) input hSrc
  rw [show (x.comap loader).regs ScratchInput.size = L U from hsize] at load
  obtain ⟨a', ha, mem, dest, -⟩ := load hDst fits hin hsep hframe
  obtain ⟨y, hy, ⟨hm, hd⟩, -⟩ :=
    ExecWithin.rename_post (x := x) (Q := fun y => y.mem = ScratchInput.installPrefix x.mem
      ((Data.init input : Data 8).mem) base (L U) ∧ y.regs ScratchInput.dest = base)
      (Fin.natAdd_injective 8 (r + 2)) ⟨a', ha, mem, dest⟩
  let z := y.set (eval ExactMemoryWindow.base) base
  have hz : ExecWithin W initBase y z 1 := by
    simpa only [initBase, z, show y.regs (loader ScratchInput.dest) = base from hd] using
      (ExecWithin.copy (B := .exact) (w := W) (x := y)
        (d := eval ExactMemoryWindow.base) (s := loader ScratchInput.dest))
  have hzMem (j : ℕ) (hj : j < S n) :
      (z.comap eval).mem (base + j) = (Data.init input : Data r).mem j :=
    (congrFun hm _).trans (ScratchInput.installPrefix_read (hj.trans_le hs))
  obtain ⟨v, hv, ⟨hout, hkeep⟩, -⟩ :=
    ExecWithin.rename_post (x := z) (Q := fun v => v.regs out = (f a).toNat ∧
      ∀ j, j < base ∨ base + S n ≤ j → v.mem j = z.mem j) (Fin.castAdd_injective (r + 2) 8)
      (run a W base (z.comap eval) ((Nat.add_le_add_left hs base).trans (Nat.le_of_lt hDst))
        (by simp [z, Data.comap]) hzMem)
  refine ⟨v, hy.seq (hz.seq (hv.mono ht)), hout, fun j hj => ?_⟩
  exact (hkeep j (hj.imp_right ((Nat.add_le_add_left hs base).trans ·))).trans
    ((congrFun hm j).trans (ScratchInput.installPrefix_outside hj))

end Turing.MultiTapeTM.ComputableInPolyTime

end
