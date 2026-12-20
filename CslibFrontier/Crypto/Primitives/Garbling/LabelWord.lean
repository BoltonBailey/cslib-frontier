/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Label
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.UniformRelabel

/-!
# Garbling labels as words

At parameter `k` a garbling label is a `(k + 1)`-bit key and a colour bit,
`BitString (k + 1) × Bool`. Garbling schemes that work on words, and the circular correlation
robustness assumption on word hash families, write a label as its word `labelBits`: the key's bits
followed by the colour, `k + 2` bits, which is the reply of `labelCodec k`. The word of a sum of
labels is the XOR of their words (`labelBits_add`).

This module also reads labels back from words. `labelEquiv k` identifies `(k + 2)`-bit strings
with labels, splitting off the last bit as the colour, and `labelOfWord k word` is the label of the
first `k + 2` bits of `word`, padded with `false`. On a word of `k + 2` bits, `labelBits` undoes it
(`labelBits_labelOfWord`), and in general `labelBits (labelOfWord k word)` pads or truncates `word`
to `k + 2` bits (`labelBits_labelOfWord_eq_take`). Uniform `(n * (k + 2))`-bit coins map row-wise
through `labelOfWord` to `n` uniform labels (`uniformList_map_labelOfWord`, or along any
equivalence `α ≃ Fin n` via `uniformList_map_labelOfWord_equiv`).

## Main definitions

* `Cslib.Crypto.Garbling.labelBits`: the word of a label.
* `Cslib.Crypto.Garbling.labelEquiv`: labels as `(k + 2)`-bit strings.
* `Cslib.Crypto.Garbling.labelOfWord`: the label of a word.
* `Cslib.Crypto.Garbling.padLabel`: pad or truncate a word to `k + 2` bits with trailing `false`.

## Main results

* `Cslib.Crypto.Garbling.labelBits_zero`: the word of the zero label is `k + 2` `false` bits.
* `Cslib.Crypto.Garbling.labelBits_labelOfWord`: the word of the label of a `(k + 2)`-bit word is
  that word.
* `Cslib.Crypto.Garbling.labelBits_labelOfWord_eq_take`: the word of the label of any word is its
  first `k + 2` bits, padded with `false`.
* `Cslib.Crypto.Garbling.uniformList_map_labelOfWord_equiv`,
  `Cslib.Crypto.Garbling.uniformList_map_labelOfWord`,
  `Cslib.Crypto.Garbling.uniformList_map_labelOfWord_prod`: uniform `(n * (k + 2))`-bit coins give
  `n` uniform labels (along `α ≃ Fin n`, on `Fin n`, or as independent label families along
  `α ⊕ β ≃ Fin n`) via `labelOfWord`.
* `Cslib.Crypto.Garbling.labelOfWord_labelBits`, `Cslib.Crypto.Garbling.labelOfWord_take`:
  round-trip and truncation invariance for `labelOfWord`.
-/

public section

namespace Cslib.Crypto.Garbling

/-! ### Words of labels -/

/-- The word of a label: the bits of its key, then its colour. It is the reply of `labelCodec k`,
through which a label oracle answers on words; that reply does not depend on the tweak, so
`labelBits label = (labelCodec k).encodeReply t label` by `rfl` for every tweak `t`. -/
@[expose] def labelBits {k : ℕ} (label : BitString (k + 1) × Bool) : List Bool :=
  (labelCodec k).encodeReply 0 label

/-- A label word is the bits of its key followed by its colour. -/
theorem labelBits_apply {k : ℕ} (label : BitString (k + 1) × Bool) :
    labelBits label = List.ofFn label.1 ++ [label.2] :=
  rfl

/-- A label word has `k + 2` bits. -/
@[simp] theorem length_labelBits {k : ℕ} (label : BitString (k + 1) × Bool) :
    (labelBits label).length = k + 2 := by
  simp [labelBits_apply]

/-- The word of a sum of labels is the XOR of their words. -/
theorem labelBits_add {k : ℕ} (x y : BitString (k + 1) × Bool) :
    labelBits (x + y) = List.zipWith xor (labelBits x) (labelBits y) := by
  simp only [labelBits_apply, Prod.fst_add, Prod.snd_add, BitString.ofFn_add]
  rw [List.zipWith_append (by simp)]
  simp [Bool.add_eq_xor]

/-- The zero label as a word: `k + 2` `false` bits. -/
theorem labelBits_zero (k : ℕ) :
    labelBits (0 : BitString (k + 1) × Bool) = List.replicate (k + 2) false := by
  rw [labelBits_apply, List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hb
  rcases hb with ⟨_, rfl⟩ | rfl <;> rfl

/-- The colour of a label word is its last bit. -/
theorem getD_labelBits {k : ℕ} (label : BitString (k + 1) × Bool) :
    (labelBits label).getD (k + 1) false = label.2 := by
  simp [labelBits_apply, List.getD_eq_getElem?_getD]

/-- The key of a label word is its first `k + 1` bits. -/
@[simp] theorem take_labelBits {k : ℕ} (label : BitString (k + 1) × Bool) :
    (labelBits label).take (k + 1) = List.ofFn label.1 := by
  simp [labelBits_apply]

/-! ### Labels of words -/

/-- A label as a `(k + 2)`-bit string: the `k + 1` bits of its key, then its colour. -/
@[expose] def labelEquiv (k : ℕ) : BitString (k + 2) ≃ BitString (k + 1) × Bool where
  toFun bits := (Fin.init bits, bits (Fin.last _))
  invFun label := Fin.snoc label.1 label.2
  left_inv bits := Fin.snoc_init_self bits
  right_inv label := by simp

/-- The word of the label of a bit string is the bit string. -/
private theorem labelBits_labelEquiv {k : ℕ} (bits : BitString (k + 2)) :
    labelBits (labelEquiv k bits) = List.ofFn bits := by
  simp only [labelBits_apply, labelEquiv, Equiv.coe_fn_mk]
  rw [List.ofFn_succ' bits, List.concat_eq_append]
  rfl

/-- The label of a `(k + 2)`-bit word. -/
@[expose] def labelOfWord (k : ℕ) (word : List Bool) : BitString (k + 1) × Bool :=
  labelEquiv k (BitString.ofList (k + 2) word)

/-- The label of a `(k + 2)`-bit word has that word. -/
theorem labelBits_labelOfWord {k : ℕ} {word : List Bool} (hword : word.length = k + 2) :
    labelBits (labelOfWord k word) = word := by
  rw [labelOfWord, labelBits_labelEquiv, BitString.ofFn_ofList hword]

/-- The word of the label of any word is its first `k + 2` bits, padded with `false`. -/
theorem labelBits_labelOfWord_eq_take (k : ℕ) (word : List Bool) :
    labelBits (labelOfWord k word) = (word ++ List.replicate (k + 2) false).take (k + 2) := by
  rw [labelOfWord, labelBits_labelEquiv, BitString.ofFn_ofList_eq_take]

/-- The key of the label of a `(k + 2)`-bit word is its first `k + 1` bits. -/
theorem ofFn_labelOfWord_fst {k : ℕ} {word : List Bool} (hword : word.length = k + 2) :
    List.ofFn (labelOfWord k word).1 = word.take (k + 1) := by
  rw [← take_labelBits, labelBits_labelOfWord hword]

/-- The colour of the label of a word is its bit `k + 1`. -/
theorem labelOfWord_snd (k : ℕ) (word : List Bool) :
    (labelOfWord k word).2 = word.getD (k + 1) false := rfl

/-- Uniform `(n * (k + 2))`-bit coins read row-wise along an equivalence `e : α ≃ Fin n` map
through `labelOfWord` to a uniform `α`-indexed family of labels. -/
theorem uniformList_map_labelOfWord_equiv {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : α ≃ Fin n) (k : ℕ) :
    (BitString.uniformList (n * (k + 2))).map
        (fun word (a : α) => labelOfWord k (BitString.listRow (k + 2) (e a) word)) =
      Probability.PMF.uniformOfFintype (α → BitString (k + 1) × Bool) := by
  let E : (α → BitString (k + 2)) ≃ (α → BitString (k + 1) × Bool) :=
    Equiv.arrowCongr (Equiv.refl α) (labelEquiv k)
  have hcomp : (fun word (a : α) => labelOfWord k (BitString.listRow (k + 2) (e a) word)) =
      (E : _ → _) ∘ fun word a =>
        BitString.ofList (k + 2) (BitString.listRow (k + 2) (e a) word) := rfl
  rw [hcomp, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv e (k + 2)]
  relabel_uniform E

/-- Uniform `(n * (k + 2))`-bit coins map row-wise through `labelOfWord` to `n` uniform
labels. -/
theorem uniformList_map_labelOfWord (k n : ℕ) :
    (BitString.uniformList (n * (k + 2))).map
        (fun word (i : Fin n) => labelOfWord k (BitString.listRow (k + 2) i word)) =
      Probability.PMF.uniformOfFintype (Fin n → BitString (k + 1) × Bool) :=
  uniformList_map_labelOfWord_equiv (Equiv.refl (Fin n)) k

/-- Uniform `(n * (k + 2))`-bit coins split along an equivalence `e : α ⊕ β ≃ Fin n` map row-wise
through `labelOfWord` to independent uniform label families on `α` and `β`. -/
theorem uniformList_map_labelOfWord_prod {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} (e : α ⊕ β ≃ Fin n) (k : ℕ) :
    (BitString.uniformList (n * (k + 2))).map
        (fun word => (fun a : α => labelOfWord k (BitString.listRow (k + 2) (e (.inl a)) word),
          fun b : β => labelOfWord k (BitString.listRow (k + 2) (e (.inr b)) word))) =
      Probability.PMF.uniformOfFintype
        ((α → BitString (k + 1) × Bool) × (β → BitString (k + 1) × Bool)) := by
  let E : (α ⊕ β → BitString (k + 2)) ≃
      (α → BitString (k + 1) × Bool) × (β → BitString (k + 1) × Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
      (Equiv.arrowCongr (Equiv.refl _) (labelEquiv k))
      (Equiv.arrowCongr (Equiv.refl _) (labelEquiv k)))
  have h : (fun word => (fun a : α => labelOfWord k (BitString.listRow (k + 2) (e (.inl a)) word),
        fun b : β => labelOfWord k (BitString.listRow (k + 2) (e (.inr b)) word))) =
      (E : _ → _) ∘ fun word i =>
        BitString.ofList (k + 2) (BitString.listRow (k + 2) (e i) word) := rfl
  rw [h, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv e (k + 2)]
  exact Probability.PMF.uniformOfFintype_map_equiv E

/-- Reading a label back from its own word recovers the label. -/
theorem labelOfWord_labelBits {k : ℕ} (r : BitString (k + 1) × Bool) :
    labelOfWord k (labelBits r) = r := by
  apply ((labelCodec k).encodeReply 0).injective
  exact labelBits_labelOfWord (length_labelBits r)

/-- Truncating a word to `k + 2` bits does not change the label read from it. -/
theorem labelOfWord_take (k : ℕ) (w : List Bool) :
    labelOfWord k (w.take (k + 2)) = labelOfWord k w := by
  apply ((labelCodec k).encodeReply 0).injective
  change labelBits _ = labelBits _
  rw [labelBits_labelOfWord_eq_take, labelBits_labelOfWord_eq_take,
    List.take_append, List.take_append, List.take_take, min_self, List.length_take]
  congr 2
  omega

/-- Pad or truncate a word to `k + 2` bits with trailing `false`, matching
`labelBits (labelOfWord k w)`. -/
@[expose] def padLabel (k : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate (k + 2) false).take (k + 2)

end Cslib.Crypto.Garbling
