/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Physical counter addresses for parse-table records

A leaf uses the mixed-radix order on its gate and input. An ordered split
uses the order on its gate, degree, cut and two child slots. The split
block immediately follows the leaf block in the counter bank.

## Main results

* `counterOffset_encode` identifies the mixed-radix offset of an encoded parameter.
* `counterAddressCode_exec` bounds the running time of the address computation.

## References

* [OpenAI2026HamiltonianPermanent], Section 16, `build/parse.tex` lines 97–121.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords

open Cslib.WordRAM

/-- Number of cells in the packed parameter counter bank. -/
abbrev counterSpan (m s n : ℕ) : ℕ :=
  (s + 1) * m + (s + 1) * ((n + 1) * ((n + 1) * ((s + 1) * (s + 1))))

/-- The counter bank bounds its leaf offset and each mixed-radix input dimension. -/
theorem counterSpan_fits_dimensions {m s n w : ℕ} (hspan : Fits w (counterSpan m s n)) :
    Fits w ((s + 1) * m) ∧ Fits w m ∧ Fits w (s + 1) ∧ Fits w (n + 1) := by
  have hleaf := hspan.of_le (Nat.le_add_right ((s + 1) * m) _)
  have hm := hleaf.of_le (Nat.le_mul_of_pos_left m (Nat.succ_pos s))
  have htail := hspan.of_le (Nat.le_add_left
    ((s + 1) * ((n + 1) * ((n + 1) * ((s + 1) * (s + 1))))) ((s + 1) * m))
  have hs := htail.of_le (Nat.le_mul_of_pos_right (s + 1) (by positivity))
  have hn : Fits w (n + 1) := htail.of_le <|
    (Nat.le_mul_of_pos_right (n + 1) (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
  exact ⟨hleaf, hm, hs, hn⟩

private def prependDigit {α : Type} {radix span : ℕ} (e : α ≃ Fin span) :
    Fin radix × α ≃ Fin (radix * span) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv

/-- Every parameter owns one cell of the packed mixed-radix counter bank. -/
def counterIndex (m s n : ℕ) : Param m s n ≃ Fin (counterSpan m s n) :=
  (Equiv.sumCongr finProdFinEquiv
    (prependDigit (prependDigit (prependDigit finProdFinEquiv)))).trans finSumFinEquiv

/-- The zero-based offset of a canonical six-word record in the counter bank. -/
@[expose] def counterOffset (m s n : ℕ) (z : Fin 6 → ℕ) : ℕ :=
  if z 0 = 0 then z 1 * m + z 2
  else (s + 1) * m +
    ((((z 1 * (n + 1) + z 2) * (n + 1) + z 3) * (s + 1) + z 4) * (s + 1) + z 5)

variable {m s n : ℕ}

/-- The runtime row arithmetic agrees with the bijective packed counter order. -/
theorem counterOffset_encode (a : Param m s n) :
    counterOffset m s n (encode a) = (counterIndex m s n a).val := by
  rcases a with ⟨g, i⟩ | ⟨g, d, e, l, r⟩
  · simp [counterOffset, encode, counterIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  · simp only [counterOffset, encode, Fin.isValue, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val, counterIndex, finProdFinEquiv, prependDigit,
      Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_fn_mk, Equiv.coe_trans,
      Equiv.prodCongr_apply, Equiv.coe_refl, Sum.map_inr, Function.comp_apply, Prod.map_apply,
      id_eq, finSumFinEquiv_apply_right, Fin.natAdd_mk, Nat.add_left_cancel_iff]
    ring

/-- Every raw row that passed the decoder has its parameter's physical offset. -/
theorem counterOffset_of_decode {z : Fin 6 → ℕ} {a : Param m s n}
    (h : decode m s n z = some a) : counterOffset m s n z = (counterIndex m s n a).val :=
  (encode_of_decode h) ▸ counterOffset_encode a

/-- The mixed-radix span contains precisely the parse-table parameter count. -/
theorem counterSpan_eq_card (m s n : ℕ) : counterSpan m s n = Fintype.card (Param m s n) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (counterIndex m s n)).symm

private def tag : Fin 13 := 0
private def gate : Fin 13 := 1
private def input : Fin 13 := 2
private def cut : Fin 13 := 3
private def left : Fin 13 := 4
private def right : Fin 13 := 5
private def variableRadix : Fin 13 := 6
private def gateRadix : Fin 13 := 7
private def degreeRadix : Fin 13 := 8
private def leafSpan : Fin 13 := 9
private def baseReg : Fin 13 := 10
private def zero : Fin 13 := 11

/-- Output register of the counter address subroutine. -/
abbrev addressOut : Fin 13 := 12

private def leafAddress : Code .exact 13 := ram_exact[
  addressOut ← gate * variableRadix; addressOut ← addressOut + input;
  addressOut ← baseReg + addressOut ]

private def splitAddress : Code .exact 13 := ram_exact[
  addressOut ← gate * degreeRadix; addressOut ← addressOut + input;
  addressOut ← addressOut * degreeRadix; addressOut ← addressOut + cut;
  addressOut ← addressOut * gateRadix; addressOut ← addressOut + left;
  addressOut ← addressOut * gateRadix; addressOut ← addressOut + right;
  addressOut ← leafSpan + addressOut; addressOut ← baseReg + addressOut ]

/-- Calculate the physical counter address of a row that has passed validation. -/
def counterAddressCode : Code .exact 13 := .branch (.eq tag zero) leafAddress splitAddress

/-- The row-address block has fifteen flat instructions, including its two branches. -/
theorem counterAddressCode_size : counterAddressCode.size = 15 := by
  unfold counterAddressCode
  rfl

/-- The first six registers are the raw row. The remaining inputs store its radices,
the size of the leaf block, the counter base and zero. -/
@[expose] def counterAddressInput (m s n base : ℕ) (z : Fin 6 → ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨![z 0, z 1, z 2, z 3, z 4, z 5, m, s + 1, n + 1, (s + 1) * m, base, 0, 0], mem⟩

private theorem prefix_le (a radix digit : ℕ) (hr : 1 ≤ radix) : a ≤ a * radix + digit :=
  (Nat.le_mul_of_pos_right a hr).trans (Nat.le_add_right _ _)

/-- The RAM block computes the checked row's counter address in at most twelve ticks.
Every intermediate arithmetic value fits if the whole counter interval fits. -/
theorem counterAddressCode_exec {w base : ℕ} {z : Fin 6 → ℕ} {a : Param m s n}
    (hvalid : decode m s n z = some a) (hfit : Fits w (base + counterSpan m s n))
    (mem : ℕ → ℕ) :
    let x := counterAddressInput m s n base z mem
    ExecWithin w counterAddressCode x
      (x.set addressOut (base + (counterIndex m s n a).val)) 12 := by
  intro x
  have hOut : Fits w (base + (counterIndex m s n a).val) :=
    hfit.of_le (Nat.add_le_add_left (counterIndex m s n a).isLt.le _)
  rw [← counterOffset_of_decode hvalid] at hOut ⊢
  by_cases htag : z 0 = 0
  · have ht : (Cond.eq tag zero).Holds x := htag
    simp only [counterOffset, htag, ↓reduceIte] at hOut ⊢
    have hs := hOut.of_le (Nat.le_add_left (z 1 * m + z 2) base)
    have hp := hs.of_le (Nat.le_add_right (z 1 * m) (z 2))
    have hleaf : ExecWithin w leafAddress x (x.set addressOut (base + (z 1 * m + z 2))) 3 := by
      wram_exec [leafAddress, x, counterAddressInput, gate, variableRadix, input, baseReg,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, hs, hp, hOut]
      simp only [Data.set_set]
    exact (ExecWithin.branch_pos (neg := splitAddress) ht hleaf).mono (by decide)
  · have ht : ¬(Cond.eq tag zero).Holds x := htag
    simp only [counterOffset, htag, ↓reduceIte] at hOut ⊢
    let t₁ := z 1 * (n + 1) + z 2
    let t₂ := t₁ * (n + 1) + z 3
    let t₃ := t₂ * (s + 1) + z 4
    let t₄ := t₃ * (s + 1) + z 5
    change Fits w (base + ((s + 1) * m + t₄)) at hOut
    have hfinal : Fits w ((s + 1) * m + t₄) := hOut.of_le (Nat.le_add_left _ _)
    have h₄ : Fits w t₄ := hfinal.of_le (Nat.le_add_left _ _)
    have h₃ : Fits w t₃ := h₄.of_le (prefix_le _ _ _ (by omega))
    have h₂ : Fits w t₂ := h₃.of_le (prefix_le _ _ _ (by omega))
    have h₁ : Fits w t₁ := h₂.of_le (prefix_le _ _ _ (by omega))
    have hmul₄ := h₄.of_le (Nat.le_add_right (t₃ * (s + 1)) (z 5))
    have hmul₃ := h₃.of_le (Nat.le_add_right (t₂ * (s + 1)) (z 4))
    have hmul₂ := h₂.of_le (Nat.le_add_right (t₁ * (n + 1)) (z 3))
    have hmul₁ := h₁.of_le (Nat.le_add_right (z 1 * (n + 1)) (z 2))
    have hsplit : ExecWithin w splitAddress x
        (x.set addressOut (base + ((s + 1) * m + t₄))) 10 := by
      wram_exec [splitAddress, x, counterAddressInput, gate, degreeRadix, gateRadix,
        input, cut, left, right, leafSpan, baseReg, t₁, t₂, t₃, t₄,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        h₁, h₂, h₃, h₄, hmul₁, hmul₂, hmul₃, hmul₄, hfinal, hOut]
      simp only [Data.set_set, t₁, t₂, t₃, t₄]
    exact ExecWithin.branch_neg (pos := leafAddress) ht hsplit

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords

end
