/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.State
public import CslibFrontier.Computability.WordRAM.Signed.Comparison
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Translating signed RAM data operations and tests

All five operations of `GenericRAM.Signed.Arithmetic` (addition, subtraction, multiplication,
Euclidean division and Euclidean remainder), together with constants, copies, memory operations
and signed comparisons, are translated to unsigned word-RAM code. The existing source
interpreter, including its signed range and address checks, determines successful source
steps. The target blocks operate on the separate register bank and encode every memory value.

## Main definitions

* `ToWordRAM.arithmeticCode`, `ToWordRAM.compileOp`: unsigned instruction blocks.
* `ToWordRAM.compileCond`: comparison returning a Boolean word and a constant one.

## Main results

* `ToWordRAM.exec_compileOp`: successful source data operations transfer within twenty-three steps.
* `ToWordRAM.exec_compileCond`: signed comparisons transfer with a preserved source state.

## References

The translation is an original implementation using the existing signed RAM semantics.
-/

@[expose] public section

namespace Cslib.GenericRAM.Signed.ToWordRAM

open WordRAM (Code ExecWithin Exec WP)
open WordRAM.Signed

variable {r : ℕ}

/-- Unsigned instruction block implementing each of the five signed arithmetic operations. -/
def arithmeticCode : Arithmetic → Code .standard (r + 9)
  | .add => WordRAM.Signed.add
  | .sub => subtract
  | .mul => multiply
  | .div => divide
  | .mod => modulo

/-- Decode a nonnegative signed address into scratch register `left`. -/
def addressCode (a : Fin r) : Code .standard (r + 9) :=
  .seq (.op (.const two 2)) (.op (.bin .div left (bank a) two))

/-- Copy both operands to scratch before updating any source register. -/
def operandsCode (a b : Fin r) : Code .standard (r + 9) :=
  .seq (.op (.copy left (bank a))) (.op (.copy right (bank b)))

/-- Translate one data operation, retaining source memory addresses. -/
def compileOp : GenericRAM.Op model r → Code .standard (r + 9)
  | .const d c => .op (.const (bank d) (encode c))
  | .copy d s => .op (.copy (bank d) (bank s))
  | .alu f d args =>
      .seq (operandsCode (args 0) (args 1))
        (.seq (arithmeticCode f) (.op (.copy (bank d) result)))
  | .load d a =>
      .seq (addressCode a) (.op (.load (bank d) left))
  | .store a s =>
      .seq (addressCode a) (.op (.store left (bank s)))

/-- Translate equality or signed ordering. `result` holds zero or one and `two` holds one. -/
def compileCond : GenericRAM.Cond model r → Code .standard (r + 9)
  | .test .eq args =>
      .seq (.op (.const two 1))
        (.branch (.eq (bank (args 0)) (bank (args 1)))
          (.op (.const result 1)) (.op (.const result 0)))
  | .test .lt args =>
      .seq (operandsCode (args 0) (args 1)) (.seq less (.op (.const two 1)))

private theorem two_fits (w : ℕ) : WordRAM.Fits (w + 2) 2 :=
  (show WordRAM.Fits 2 2 from by decide).mono (by omega)

private theorem encoded_fits {w : ℕ} {v : ℤ} (h : Signed.Fits w v) :
    WordRAM.Fits (w + 2) (encode v) := (encode_fits h).mono (by omega)

private theorem exec_arithmetic {w : ℕ} {a b : ℤ} (f : Arithmetic)
    (ha : Signed.Fits w a) (hb : Signed.Fits w b) (hv : Signed.Fits w (f.eval a b))
    (x : WordRAM.Data (r + 9)) (hxa : x.regs left = encode a) (hxb : x.regs right = encode b) :
    ∃ y, ExecWithin (w + 2) (arithmeticCode f) x y 20 ∧
      y.regs result = encode (f.eval a b) ∧ Frame x y := by
  have lift {t : ℕ} {c : Code .standard (r + 9)} {v : ℤ} (ht : t ≤ 20) :
      (∃ y, ExecWithin (w + 2) c x y t ∧ y.regs result = encode v ∧ Frame x y) →
      ∃ y, ExecWithin (w + 2) c x y 20 ∧ y.regs result = encode v ∧ Frame x y
    | ⟨y, hy, r⟩ => ⟨y, hy.mono ht, r⟩
  cases f with
  | add => exact lift (by decide) (exec_add ha hb x hxa hxb)
  | sub => exact lift (by decide) (exec_subtract ha hb x hxa hxb)
  | mul => exact lift (by decide) (exec_multiply ha hb hv x hxa hxb)
  | div => exact exec_divide ha hb x hxa hxb
  | mod => exact lift (by decide) (exec_modulo ha hb x hxa hxb)

/-- Nonnegative signed addresses are decoded in two instructions without changing source data. -/
theorem exec_address {w : ℕ} {s : GenericRAM.Data model r} {x : WordRAM.Data (r + 9)}
    (hx : Represents w s x) (a : Fin r) (ha : 0 ≤ s.regs a) :
    ∃ y, ExecWithin (w + 2) (addressCode a) x y 2 ∧
      y.regs left = (s.regs a).toNat ∧ Represents w s y := by
  have hv : encode (s.regs a) / 2 = (s.regs a).toNat := by
    rw [encode_div_two, ← Int.natAbs_natCast (s.regs a).toNat, Int.toNat_of_nonneg ha]
  have hf : WordRAM.Fits (w + 2) ((s.regs a).toNat) :=
    (encoded_fits (hx.fits a)).of_le (hv ▸ Nat.div_le_self _ _)
  wram_exec * [addressCode, hx.regs, hv, two_fits, hf]
  exact ⟨by wram_simp, (hx.scratch (i := two) (by simp) _).scratch (i := left) (by simp) _⟩

/-- Copy the operands to the arithmetic workspace without changing represented source data. -/
theorem exec_operands {w : ℕ} {s : GenericRAM.Data model r} {x : WordRAM.Data (r + 9)}
    (hx : Represents w s x) (a b : Fin r) :
    ∃ y, ExecWithin (w + 2) (operandsCode a b) x y 2 ∧
      y.regs left = encode (s.regs a) ∧ y.regs right = encode (s.regs b) ∧ Represents w s y := by
  wram_exec * [operandsCode, hx.regs]
  exact ⟨by wram_simp, by wram_simp,
    (hx.scratch (i := left) (by simp) _).scratch (i := right) (by simp) _⟩

/-- Every successful source data operation has an unsigned implementation in at most
twenty-three instructions at width `w + 2`. Aliased source/destination registers are allowed. -/
theorem exec_compileOp {w : ℕ} {s t : GenericRAM.Data model r} {x : WordRAM.Data (r + 9)}
    (o : GenericRAM.Op model r) (hx : Represents w s x)
    (he : o.eval w s = some t) :
    ∃ y, ExecWithin (w + 2) (compileOp o) x y 23 ∧ Represents w t y := by
  refine WP.exists_execWithin ?_
  cases o <;> simp only [compileOp, GenericRAM.Op.eval, model, GenericRAM.Data.put,
    GenericRAM.Data.move, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, Option.some.injEq,
    decide_eq_true_eq, Function.comp_def] at he ⊢
  · obtain ⟨hc, rfl⟩ := he
    wram_exec * [encoded_fits hc]
    exact hx.set _ hc
  · obtain ⟨hi, rfl⟩ := he
    wram_exec * [hx.regs]
    exact hx.set _ hi
  · obtain ⟨hv, rfl⟩ := he
    wram_call (exec_operands hx _ _) with z ⟨hza, hzb, hz⟩
    wram_call (exec_arithmetic _ (hx.fits _) (hx.fits _) hv z hza hzb) with y ⟨hyr, hyf⟩
    wram_exec * [hyr]
    exact (hz.of_frame hyf).set _ hv
  · obtain ⟨_, ⟨hn, rfl⟩, hv, rfl⟩ := he
    wram_call (exec_address hx _ (not_lt.mp fun h => hn (.inl h))) with y ⟨hya, hyr⟩
    wram_exec * [hya, hyr.mem]
    exact hyr.set _ hv
  · obtain ⟨_, ⟨hn, rfl⟩, _, rfl⟩ := he
    wram_call (exec_address hx _ (not_lt.mp fun h => hn (.inl h))) with y ⟨hya, hyr⟩
    wram_exec * [hya, hyr.regs]
    exact hyr.write _ _

/-- Every successful source test is implemented within fourteen instructions, returning its
Boolean result and preserving the source data. Scratch register `two` is set to one. -/
theorem exec_compileCond {w : ℕ} {s : GenericRAM.Data model r} {x : WordRAM.Data (r + 9)}
    (c : GenericRAM.Cond model r) (hx : Represents w s x) {b : Bool}
    (he : c.eval w s = some b) :
    ∃ y, ExecWithin (w + 2) (compileCond c) x y 14 ∧
      y.regs result = (if b then 1 else 0) ∧ y.regs two = 1 ∧ Represents w s y := by
  obtain ⟨f, args⟩ := c
  refine WP.exists_execWithin ?_
  cases f <;> obtain rfl : decide _ = b := Option.some.inj he <;> simp only [compileCond]
  · wram_exec * [hx.regs, WordRAM.fits_one (w := w + 2) (by omega)] <;>
      exact ⟨by
        wram_simp
        simp only [encode_injective.eq_iff] at hc
        simp [hc], by wram_simp,
        (hx.scratch (i := two) (by simp) 1).scratch (i := result) (by simp) _⟩
  · wram_call (exec_operands hx (args 0) (args 1)) with z ⟨hza, hzb, hzr⟩
    wram_call (exec_less (two_fits w) z hza hzb) with y ⟨hyr, hyf⟩
    wram_exec * [WordRAM.fits_one (w := w + 2) (by omega)]
    exact ⟨by wram_simp [hyr, decide_eq_true_iff, Function.comp_apply], by wram_simp,
      (hzr.of_frame hyf).scratch (i := two) (by simp) _⟩

end Cslib.GenericRAM.Signed.ToWordRAM
