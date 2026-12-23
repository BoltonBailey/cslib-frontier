/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Foundations.Data.List.FixedWidth
import Mathlib.Data.List.GetD

/-!
# Literal bits of the processor template in polynomial time

A private processor reads the template `processorSlots program n`: the pinned prefix
`processorSlotPrefix program n` (the framed program, then the doubled chunk parameters), a `true`
marker before each of the `n / 8` raw chunk bits, then `false`. When every raw chunk bit reads
`false`, each column of the template carries a fixed literal bit.

`processorRowLiteral` computes that bit from the framed program header, the width `n` and the
column alone, by arithmetic on the block lengths, and `processorRowLiteral_eq` shows it equals the
template bit. Taking the header as input, the bit is polynomial-time computable
(`processorRowLiteral_polyTime`), and so is the length of the pinned prefix, which locates every
raw chunk slot (`processorSlotPrefix_length`, `processorSlotPrefixLength_polyTime`). On the way,
`headerWidth_polyTime` computes the record header width.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Jobs.processorSlotPrefixLength`: the closed-form length of the
  pinned prefix for a header of a given length.
* `Cslib.WordRAM.RegisterTrace.Jobs.processorRowLiteral`: the closed-form literal bit of a column.

## Main results

* `Cslib.WordRAM.RegisterTrace.Jobs.processorRowLiteral_eq`: the closed form is the literal bit of
  the template with every raw chunk bit `false`.
* `Cslib.WordRAM.RegisterTrace.Jobs.processorRowLiteral_polyTime`: the closed form is
  polynomial-time in the header, the width and the column.
* `Cslib.WordRAM.RegisterTrace.Jobs.processorSlotPrefix_length` and
  `Cslib.WordRAM.RegisterTrace.Jobs.processorSlotPrefixLength_polyTime`: the prefix length in
  closed form, and in polynomial time.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.Signed
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Doubled words and appends -/

private theorem length_doubled (xs : List Bool) : (doubled xs).length = 2 * xs.length := by
  simp [doubled, List.length_flatMap, Nat.mul_comm]

private theorem getElem?_doubled (xs : List Bool) (i : ℕ) :
    (doubled xs)[i]? =
      if i / 2 < xs.length then
        if i % 2 = 0 then some true else xs[i / 2]?
      else none := by
  rw [doubled, Cslib.ForMathlib.List.getElem?_flatMap_of_forall_length_eq xs (fun b => [true, b])
    (m := 2) (fun _ _ => rfl)]
  by_cases h : i / 2 < xs.length
  · rw [dite_eq_left h, ite_eq_left h, List.getElem?_eq_getElem h]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [hi]
  · rw [dite_eq_right h, ite_eq_right h]

private theorem getElem?_append_getD {α : Type*} (xs ys : List α) (d : α) (i : ℕ) :
    (xs ++ ys)[i]?.getD d = if i < xs.length then xs[i]?.getD d else ys[i - xs.length]?.getD d := by
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (le_of_not_gt h)]

/-! ### The pinned chunk parameters -/

/-- Closed-form bit `j` of the chunk parameters `eChunkInput (processorChunkInput n [])`: three
unary fields, each a run of `true` bits closed by one `false`. -/
private def chunkParamBit (n j : ℕ) : Bool :=
  let a := 2 * headerWidth n + 1
  let b := 2 * n.sqrt + 1
  let c := 2 * (n / 8) + 1
  if j < a then decide (j + 1 < a)
  else if j < a + b then decide (j - a + 1 < b)
  else if j < a + b + c then decide (j - (a + b) + 1 < c)
  else false

private theorem getElem?_delimit_replicate_getD (m i : ℕ) :
    (delimit (List.replicate m true))[i]?.getD false =
      if i < 2 * m + 1 then decide (i + 1 < 2 * m + 1) else false := by
  rw [delimit_eq_doubled, getElem?_append_getD, length_doubled,
    List.length_replicate, getElem?_doubled, List.length_replicate]
  by_cases h : i < 2 * m
  · simp only [h, ↓reduceIte, show i / 2 < m by omega, List.getElem?_replicate, ite_self,
      Option.getD_some, show i < 2 * m + 1 by omega, show i + 1 < 2 * m + 1 by omega,
      decide_true]
  · rw [ite_eq_right h, show ([false][i - 2 * m]?).getD false = false by cases i - 2 * m <;> rfl]
    split_ifs
    · exact (decide_eq_false (by omega)).symm
    · rfl

private theorem chunkParamBit_eq (n j : ℕ) :
    chunkParamBit n j = (eChunkInput (processorChunkInput n []))[j]?.getD false := by
  have h1 : eChunkInput (processorChunkInput n []) =
      delimit (List.replicate (headerWidth n) true) ++
        (delimit (List.replicate n.sqrt true) ++ delimit (List.replicate (n / 8) true)) := by
    simp [processorChunkInput, eChunkInput_apply, encProd_apply, encUnary_apply, encBits_apply]
  unfold chunkParamBit
  rw [h1, getElem?_append_getD, getElem?_append_getD]
  simp only [length_delimit, List.length_replicate, getElem?_delimit_replicate_getD]
  split_ifs <;> simp_all <;> omega

private theorem length_chunkParams (n : ℕ) :
    (eChunkInput (processorChunkInput n [])).length =
      2 * headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3 := by
  simp [processorChunkInput, eChunkInput_apply, encUnary_apply, encBits_apply]
  omega

/-! ### Closed forms -/

/-- The length of the pinned prefix `processorSlotPrefix` of a processor template whose framed
program header has length `hdrLen`. -/
def processorSlotPrefixLength (hdrLen n : ℕ) : ℕ :=
  hdrLen + 2 * (2 * headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3)

/-- The pinned prefix has length `processorSlotPrefixLength` of the framed program header. -/
theorem processorSlotPrefix_length (program : Desc) (n : ℕ) :
    (processorSlotPrefix program n).length =
      processorSlotPrefixLength (delimit (eDesc program)).length n := by
  rw [processorSlotPrefix, List.length_append, length_doubled, length_chunkParams,
    processorSlotPrefixLength]

/-- The literal bit at column `col` of a processor template with framed program header `hdr`, when
every raw chunk bit reads `false`: the header, the doubled chunk parameters, a `true` marker
before each of the `n / 8` raw bits, then `false`. -/
def processorRowLiteral (hdr : List Bool) (n col : ℕ) : Bool :=
  let pre := processorSlotPrefixLength hdr.length n
  if col < hdr.length then hdr.getD col false
  else if col < pre then
    if (col - hdr.length) % 2 = 0 then true else chunkParamBit n ((col - hdr.length) / 2)
  else if col < pre + 2 * (n / 8) then decide ((col - pre) % 2 = 0)
  else false

/-- `processorRowLiteral` of the framed program header is the bit at column `col` of the processor
template read with every raw chunk bit `false`, and `false` past the end of the template. -/
theorem processorRowLiteral_eq (program : Desc) (n col : ℕ) :
    processorRowLiteral (delimit (eDesc program)) n col =
      (((processorSlots program n).map (Sum.elim id fun _ => false))[col]?).getD false := by
  rw [processorSlots_map, List.ofFn_const, processorSlotPrefix]
  unfold processorRowLiteral processorSlotPrefixLength
  simp only [List.append_assoc, getElem?_append_getD, ← List.replicate_succ,
    List.getElem?_getD_replicate_default_eq, length_doubled, length_chunkParams,
    List.length_replicate, List.getD_eq_getElem?_getD]
  generalize (delimit (eDesc program)).length = L
  generalize hK : 2 * headerWidth n + 2 * n.sqrt + 2 * (n / 8) + 3 = K
  by_cases h1 : col < L
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : col < L + 2 * K
  · have hd : (col - L) / 2 < K := by omega
    rw [ite_eq_left h2, ite_eq_left (show col - L < 2 * K by omega), getElem?_doubled,
      length_chunkParams, hK, ite_eq_left hd]
    split_ifs
    · rfl
    · exact chunkParamBit_eq ..
  rw [ite_eq_right h2, ite_eq_right (show ¬col - L < 2 * K by omega)]
  by_cases h3 : col < L + 2 * K + 2 * (n / 8)
  · have hd : (col - L - 2 * K) / 2 < n / 8 := by omega
    rw [ite_eq_left h3, ite_eq_left (show col - L - 2 * K < 2 * (n / 8) by omega),
      getElem?_doubled, List.length_replicate, ite_eq_left hd, Nat.sub_sub]
    split_ifs with h4
    · exact decide_eq_true h4
    · rw [List.getElem?_replicate, ite_eq_left (show (col - (L + 2 * K)) / 2 < n / 8 by omega)]
      exact decide_eq_false h4
  · rw [ite_eq_right h3, ite_eq_right (show ¬col - L - 2 * K < 2 * (n / 8) by omega)]

/-! ### Polynomial time -/

private theorem headerWidth_eq (n : ℕ) : headerWidth n = Nat.clog 2 (n.sqrt + 1) :=
  le_antisymm (headerWidth_le_iff.mpr (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)))
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (headerWidth_le_iff.mp le_rfl))

/-- `headerWidth` is polynomial-time on binary naturals. -/
@[fun_prop]
theorem headerWidth_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => headerWidth (n x)) encIn encNat := by
  simp only [headerWidth_eq]
  fun_prop

attribute [local fun_prop] binary_mod'

@[local fun_prop]
private theorem bitsLength_polyTime {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List Bool}
    (hl : ComputableInPolyTime l encIn encBits) :
    ComputableInPolyTime (fun x => (l x).length) encIn encNat :=
  unary_to_binary.comp (length_bits_comp hl)

@[local fun_prop]
private theorem chunkParamBit_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n j : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => chunkParamBit (n x) (j x)) encIn encBool := by
  unfold chunkParamBit; fun_prop

/-- `processorSlotPrefixLength` is polynomial-time on binary naturals. -/
@[fun_prop]
theorem processorSlotPrefixLength_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hdrLen n : γ → ℕ} (hhdr : ComputableInPolyTime hdrLen encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => processorSlotPrefixLength (hdrLen x) (n x)) encIn encNat := by
  unfold processorSlotPrefixLength; fun_prop

/-- `processorRowLiteral` is polynomial-time in the header bits and the binary width and column. -/
@[fun_prop]
theorem processorRowLiteral_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hdr : γ → List Bool} {n col : γ → ℕ} (hhdr : ComputableInPolyTime hdr encIn encBits)
    (hn : ComputableInPolyTime n encIn encNat) (hcol : ComputableInPolyTime col encIn encNat) :
    ComputableInPolyTime (fun x => processorRowLiteral (hdr x) (n x) (col x)) encIn encBool := by
  obtain ⟨g, hg, hgx⟩ : ∃ g : γ → Bool, ComputableInPolyTime g encIn encBool ∧
      ∀ x, (hdr x).getD (col x) false = g x :=
    ⟨_, listGetD_binary (encA := encBool) (encL := encBits) false hhdr hcol, fun _ => rfl⟩
  unfold processorRowLiteral
  simp only [hgx]
  fun_prop

end Cslib.WordRAM.RegisterTrace.Jobs
