/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Foundations.Data.BitString.Counter

/-!
# Expand bit fields and literals with two shared constant gates

Each output word copies a zero-extended field of the input or a literal.
`eval_expand` specifies every output bit. The whole array uses two gates, and
`expand_uniform` constructs the code in polynomial time from the slice descriptors.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Boolean.SliceExpansion

open Turing.MultiTapeTM ComputableInPolyTime

/-- A positive-width physical field or a literal word when its width is zero. -/
structure Slice where
  /-- Index of the first bit of a copied field. -/
  offset : ℕ
  /-- Number of bits copied from the input. -/
  width : ℕ
  /-- Constant on a zero-width slice. -/
  literal : ℕ

/-- Value of a zero-extended field or fixed literal. -/
@[expose] def Slice.value (s : Slice) (u : List Bool) : ℕ :=
  if s.width = 0 then s.literal else BitString.lsbValue ((u.drop s.offset).take s.width)

private def pin (n j : ℕ) (s : Slice) : Fin n ⊕ Bool :=
  if s.width = 0 then .inr (s.literal.testBit j)
  else if h : j < s.width ∧ s.offset + j < n then .inl ⟨s.offset + j, h.2⟩
  else .inr false

/-- Form a rectangular array of output words by selecting physical fields and constants. -/
def expand (n words k : ℕ) (s : ℕ → Slice) : Circuit signature n (words * k) :=
  substituteCircuit (fun i => pin n (i.val % k) (s (i.val / k)))

/-- All fields, zero padding and lane numerals share the same two gates. -/
theorem size_expand (n words k : ℕ) (s : ℕ → Slice) : (expand n words k s).size = 2 := by
  simp [expand]

private theorem pin_eq (n j : ℕ) (s : Slice) (x : BitString n) :
    (pin n j s).elim x id = (s.value (List.ofFn x)).testBit j := by
  by_cases hw : s.width = 0
  · simp [pin, Slice.value, hw]
  · by_cases hh : j < s.width ∧ s.offset + j < n
    · simp only [pin, hw, ite_false, dite_eq_left hh, Sum.elim_inl, Slice.value,
        BitString.testBit_lsbValue, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hh.1, List.getElem?_drop, List.getElem?_ofFn, dite_eq_left hh.2,
        Option.getD_some]
    · have hh' : ((List.ofFn x).drop s.offset |>.take s.width)[j]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [pin, Slice.value, hw, hh,
        List.getD_eq_getElem?_getD, hh']

/-- The selected bits are exactly the low output-width bits of the field values. -/
theorem eval_expand (n words k : ℕ) (s : ℕ → Slice) (x : BitString n) (i : Fin (words * k)) :
    (expand n words k s).eval interpretation x i =
      ((s (i.val / k)).value (List.ofFn x)).testBit (i.val % k) := by
  rw [expand, eval_substituteCircuit]
  exact pin_eq ..

-- Only bit two remains in the input. The field pads it with two zeros,
-- then the zero-width descriptor emits the literal six, least significant bit first.
private example :
    let s : ℕ → Slice := fun i => if i = 0 then ⟨2, 3, 0⟩ else ⟨0, 0, 6⟩
    let x : BitString 3 := fun i => decide (i.val = 2)
    List.ofFn ((expand 3 2 3 s).eval interpretation x) =
      [true, false, false, false, true, true] := by
  decide

/-- Compute every output reference in native polynomial time from the arities and the
offset, width and value of each numbered output field. -/
theorem expand_uniform {α : Type} {enc : α ↪ List Bool} {n f k : α → ℕ} {s : α → ℕ → Slice}
    (hn : ComputableInPolyTime n enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (ho : ComputableInPolyTime (fun p : α × ℕ => (s p.1 p.2).offset)
      (encProd enc encUnary) encUnary)
    (hw : ComputableInPolyTime (fun p : α × ℕ => (s p.1 p.2).width)
      (encProd enc encUnary) encUnary)
    (hv : ComputableInPolyTime (fun p : α × ℕ => (s p.1 p.2).literal)
      (encProd enc encUnary) encNat) :
    ComputableInPolyTime (fun a => (expand (n a) (f a) (k a) (s a)).code) enc encCode := by
  let ei := Circuit.encWithFinUnary enc (fun a => f a * k a)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hbit := unary_mod' hi (hk.comp hp)
  have hword := unary_div' hi (hk.comp hp)
  have hex := hp.prod hword
  have hpos := ho.comp hex
  have hsize := hw.comp hex
  have hlit := hv.comp hex
  have htest := binary_testBit hlit hbit
  have hnn := hn.comp hp
  unfold expand
  apply computableInPolyTime_substituteCircuit (unary_mul' hf hk)
  have hval (N j : ℕ) (u : Slice) :
      (pin N j u).elim Fin.val (fun b => N + if b then 1 else 0) =
      (if u.width = 0 then (if u.literal.testBit j then N + 1 else N)
       else if j < u.width ∧ u.offset + j < N then u.offset + j else N) := by
    unfold pin
    split_ifs <;> simp_all
  simp only [toNat_outputs_substituteCircuit, hval]
  apply unary_to_binary.comp
  exact ite_decide (by fun_prop) (htest.ite' (unary_add' hnn (const 1)) hnn)
    (ite_decide (by fun_prop) (unary_add' hpos hbit) hnn)

end Cslib.Circuits.Boolean.SliceExpansion
