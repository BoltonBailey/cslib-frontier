/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.BMR16
public import CslibFrontier.Crypto.Primitives.Garbling.BMR16.Word
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Data.List.GetD

/-!
# Mixed-modulus CCR assumption and typed-word bridge for BMR16

This module provides the word-channel oracle codec (`codec`), the novel asymptotic mixed-modulus
circular correlation robustness assumption (`MixedModulusCCR`), and the typed-to-word translation
connecting `Cslib.Crypto.Garbling.BMR16` with `Cslib.Crypto.Garbling.BMR16.Word` for the
mixed-modulus garbling scheme of Ball, Malkin, and Rosulek [BallMalkinRosulek2016].

The uniform strict-PPT simulator and dyadic sampling bounds live in
`CslibFrontier.Crypto.Primitives.Garbling.BMR16.Sim`, and the certified strict oracle-PPT reduction
and asymptotic simulation-based privacy theorem build on this layer in
`CslibFrontier.Crypto.Primitives.Garbling.BMR16.Privacy`.

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.sortMod`, `Cslib.Crypto.Garbling.BMR16.sortKeyLen`: typed modulus
  and key-dimension maps on `Fin ms.length`.
* `Cslib.Crypto.Garbling.BMR16.labelToWord`, `Cslib.Crypto.Garbling.BMR16.wordToLabel`,
  `Cslib.Crypto.Garbling.BMR16.hashAt`, `Cslib.Crypto.Garbling.BMR16.tweakAt`: label conversion,
  word-backed `MixedModulusHash`, and fixed-width gate tweaks.
* `Cslib.Crypto.Garbling.BMR16.WordCCRQuery`, `Cslib.Crypto.Garbling.BMR16.encWordCCRQuery`,
  `Cslib.Crypto.Garbling.BMR16.decWordCCRQuery`, `Cslib.Crypto.Garbling.BMR16.codec`: word-channel
  `OracleCodec` for `ccrSpec`.
* `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR`: novel asymptotic mixed-modulus circular
  correlation robustness assumption.
* `Cslib.Crypto.Garbling.BMR16.TypedChallenge`, `Cslib.Crypto.Garbling.BMR16.toTypedChallenge`,
  `Cslib.Crypto.Garbling.BMR16.viewToWord`: sound decoding of admissible word challenges to typed
  `MixedModulusCircuit` instances and word encoding of typed views.

## Main results

* `Cslib.Crypto.Garbling.BMR16.garbleViewFromCoins_eq_viewToWord`: word garbling equals the word
  encoding of typed `Garbled.ofKeys`.
* `Cslib.Crypto.Garbling.BMR16.viewToWord_simulateWith`: word simulation of projection tables
  matches the word encoding of typed `BMR16.simulate`.

## References

* [M. Ball, T. Malkin, M. Rosulek, *Garbling Gadgets for Boolean and Arithmetic
  Circuits*][BallMalkinRosulek2016]
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Garbling.MixedModulus
open _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Sort schedules, labels, tweaks, and hash family -/

/-- Modulus of typed sort `i : Fin ms.length`, clamped below at `2`. -/
abbrev sortMod (ms : List ℕ) (i : Fin ms.length) : ℕ :=
  sortModAt ms i.val

private theorem sortModAt_ge_two (ms : List ℕ) (i : ℕ) : 2 ≤ sortModAt ms i :=
  le_max_left 2 _

/-- Key dimension of typed sort `i : Fin n`. -/
abbrev sortKeyLen (ks : List ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  sortKeyLenAt ks i.val

/-- Fixed-width `k`-bit gate tweak for gate index `idx`. -/
@[expose] def tweakAt (k idx : ℕ) : BitString k :=
  BitString.ofList k (BitString.lowBits k idx)

/-- `tweakAt k` expands back to `BitString.lowBits k idx`. -/
@[simp] theorem ofFn_tweakAt (k idx : ℕ) : List.ofFn (tweakAt k idx) = BitString.lowBits k idx :=
  BitString.ofFn_ofList (BitString.length_lowBits k idx)

/-- `tweakAt k` is injective on gate indices strictly below `2 ^ k`. -/
theorem injOn_tweakAt (k n : ℕ) (hn : n ≤ 2 ^ k) : Set.InjOn (tweakAt k) (Set.Iio n) := by
  intro a ha b hb h
  have hbits : BitString.lowBits k a = BitString.lowBits k b := by
    rw [← ofFn_tweakAt, ← ofFn_tweakAt, h]
  exact BitString.lowBits_injective_of_lt (lt_of_lt_of_le ha hn) (lt_of_lt_of_le hb hn) hbits

/-- Encode a typed BMR16 wire label as a list of `sortKeyLenAt ks i + 1` residues (colour last). -/
@[expose] def labelToWord (ms ks : List ℕ) {i : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) i) : List ℕ :=
  (List.ofFn fun r : Fin (sortKeyLenAt ks i.val) => (L.1 r).val) ++ [L.2.val]

/-- Decode a list of natural residues into a typed BMR16 wire label of sort `i`. -/
@[expose] def wordToLabel (ms ks : List ℕ) (i : Fin ms.length) (w : List ℕ) :
    Label (sortMod ms) (sortKeyLen ks) i :=
  (fun r : Fin (sortKeyLenAt ks i.val) => (w.getD r.val 0 : ZMod (sortMod ms i)),
    (w.getD (sortKeyLenAt ks i.val) 0 : ZMod (sortMod ms i)))

/-- Length of `labelToWord`. -/
@[simp] theorem length_labelToWord (ms ks : List ℕ) {i : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) i) :
    (labelToWord ms ks L).length = sortKeyLenAt ks i.val + 1 := by
  simp [labelToWord]

/-- Every residue in `labelToWord` is strictly below `sortModAt ms i.val`. -/
theorem mem_labelToWord_lt (ms ks : List ℕ) {i : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) i) {x : ℕ} (hx : x ∈ labelToWord ms ks L) :
    x < sortModAt ms i.val := by
  simp only [labelToWord, List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
  rcases hx with ⟨r, rfl⟩ | rfl
  · exact (L.1 r).val_lt
  · exact L.2.val_lt

private theorem getD_labelToWord_key (ms ks : List ℕ) {i : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) i) (r : Fin (sortKeyLenAt ks i.val)) :
    (labelToWord ms ks L).getD r.val 0 = (L.1 r).val := by
  rw [labelToWord, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [r.isLt])]
  simp

/-- Reading the colour coordinate of `labelToWord` recovers `L.2.val`. -/
theorem getD_labelToWord_colour (ms ks : List ℕ) {i : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) i) :
    (labelToWord ms ks L).getD (sortKeyLenAt ks i.val) 0 = L.2.val := by
  rw [labelToWord, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

@[local simp] private theorem wordToLabel_labelToWord (ms ks : List ℕ) {i : Fin ms.length}
    (L : Label (sortMod ms) (sortKeyLen ks) i) :
    wordToLabel ms ks i (labelToWord ms ks L) = L := by
  ext r
  · simp only [wordToLabel, getD_labelToWord_key, ZMod.natCast_zmod_val]
  · simp only [wordToLabel, getD_labelToWord_colour, ZMod.natCast_zmod_val]

/-- `labelToWord` is injective for every sort `i`. -/
theorem labelToWord_injective (ms ks : List ℕ) (i : Fin ms.length) :
    Function.Injective (labelToWord ms ks (i := i)) := fun x y h => by
  rw [← wordToLabel_labelToWord ms ks x, ← wordToLabel_labelToWord ms ks y, h]

/-- `labelToWord` inverts `wordToLabel` on normalized words of sort `i`. -/
theorem labelToWord_wordToLabel (ms ks : List ℕ) (i : Fin ms.length) {w : List ℕ}
    (hlen : w.length = sortKeyLenAt ks i.val + 1)
    (hlt : ∀ x ∈ w, x < sortModAt ms i.val) :
    labelToWord ms ks (wordToLabel ms ks i w) = w := by
  refine List.ext_getElem (by simp [hlen]) fun r hr1 hr2 => ?_
  have hr : r < sortKeyLenAt ks i.val + 1 := by omega
  by_cases hkey : r < sortKeyLenAt ks i.val
  · have hget : (labelToWord ms ks (wordToLabel ms ks i w)).getD r 0 =
        ((wordToLabel ms ks i w).1 ⟨r, hkey⟩).val :=
      getD_labelToWord_key ms ks (wordToLabel ms ks i w) ⟨r, hkey⟩
    rw [← List.getD_eq_getElem _ 0 hr1, hget]
    simp only [wordToLabel, List.getD_eq_getElem _ 0 hr2]
    exact ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem hr2))
  · have hreq : r = sortKeyLenAt ks i.val := by omega
    subst hreq
    have hget : (labelToWord ms ks (wordToLabel ms ks i w)).getD (sortKeyLenAt ks i.val) 0 =
        (wordToLabel ms ks i w).2.val :=
      getD_labelToWord_colour ms ks (wordToLabel ms ks i w)
    rw [← List.getD_eq_getElem _ 0 hr1, hget]
    simp only [wordToLabel, List.getD_eq_getElem _ 0 hr2]
    exact ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem hr2))

/-- Typed `MixedModulusHash` backed by the word hash `hashWordAt`. -/
@[expose] def hashAt (hash : List Bool → List Bool → List Bool) (k : ℕ) (ms ks : List ℕ) :
    MixedModulusHash (BitString k) (sortMod ms) (sortKeyLen ks) :=
  fun t i L j =>
    wordToLabel ms ks j (hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord ms ks L) j.val)

/-- `labelToWord` of `hashAt` equals `hashWordAt`. -/
theorem labelToWord_hashAt (hash : List Bool → List Bool → List Bool) (k : ℕ) (ms ks : List ℕ)
    (t : BitString k) (i : Fin ms.length) (L : Label (sortMod ms) (sortKeyLen ks) i)
    (j : Fin ms.length) :
    labelToWord ms ks (hashAt hash k ms ks t i L j) =
      hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord ms ks L) j.val := by
  refine labelToWord_wordToLabel ms ks j (by simp [hashWordAt, digestToWord]) fun x hx => ?_
  simp only [hashWordAt, digestToWord, List.mem_map] at hx
  obtain ⟨r, -, rfl⟩ := hx
  exact Nat.mod_lt _ (sortModAt_pos ms j.val)

/-! ### Algebraic compatibility of `labelToWord` -/

private theorem labelToWord_ext (ms ks : List ℕ) {i : Fin ms.length}
    {L : Label (sortMod ms) (sortKeyLen ks) i} {w : List ℕ}
    (hlen : w.length = sortKeyLenAt ks i.val + 1)
    (hlt : ∀ x ∈ w, x < sortModAt ms i.val)
    (hkey : ∀ r : Fin (sortKeyLenAt ks i.val), (w.getD r.val 0 : ZMod (sortMod ms i)) = L.1 r)
    (hcol : (w.getD (sortKeyLenAt ks i.val) 0 : ZMod (sortMod ms i)) = L.2) :
    w = labelToWord ms ks L := by
  rw [← labelToWord_wordToLabel ms ks i hlen hlt]
  congr 1
  ext r
  · exact hkey r
  · exact hcol

/-- `labelToWord` maps `0` to `zeroModVec`. -/
theorem labelToWord_zero (ms ks : List ℕ) (i : Fin ms.length) :
    labelToWord ms ks (0 : Label (sortMod ms) (sortKeyLen ks) i) =
      zeroModVec (sortKeyLenAt ks i.val) := by
  refine (labelToWord_ext ms ks (by simp [zeroModVec]) (fun x hx => by
    rw [zeroModVec, List.mem_replicate] at hx
    rcases hx with ⟨-, rfl⟩
    exact sortModAt_pos ms i.val) (fun r => ?_) ?_).symm
  · rw [zeroModVec, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp [Option.getD]
  · rw [zeroModVec, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp [Option.getD]

/-- `labelToWord` maps label addition to `addModVec`. -/
theorem labelToWord_add (ms ks : List ℕ) {i : Fin ms.length}
    (a b : Label (sortMod ms) (sortKeyLen ks) i) :
    labelToWord ms ks (a + b) =
      addModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val)
        (labelToWord ms ks a) (labelToWord ms ks b) := by
  refine (labelToWord_ext ms ks (by simp [addModVec]) (fun x hx => by
    simp only [addModVec, List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact Nat.mod_lt _ (sortModAt_pos ms i.val)) (fun r => ?_) ?_).symm
  · rw [addModVec, List.getD_map_range _ _ (Nat.lt_succ_of_lt r.isLt),
      getD_labelToWord_key, getD_labelToWord_key, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl
  · rw [addModVec, List.getD_map_range _ _ (Nat.lt_succ_self _),
      getD_labelToWord_colour, getD_labelToWord_colour, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl

/-- `labelToWord` maps label negation to `negModVec`. -/
theorem labelToWord_neg (ms ks : List ℕ) {i : Fin ms.length}
    (a : Label (sortMod ms) (sortKeyLen ks) i) :
    labelToWord ms ks (-a) =
      negModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val) (labelToWord ms ks a) := by
  refine (labelToWord_ext ms ks (by simp [negModVec]) (fun x hx => by
    simp only [negModVec, List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact Nat.mod_lt _ (sortModAt_pos ms i.val)) (fun r => ?_) ?_).symm
  · rw [negModVec, List.getD_map_range _ _ (Nat.lt_succ_of_lt r.isLt),
      getD_labelToWord_key, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
      ZMod.natCast_zmod_val]
    rfl
  · rw [negModVec, List.getD_map_range _ _ (Nat.lt_succ_self _),
      getD_labelToWord_colour, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
      ZMod.natCast_zmod_val]
    rfl

/-- `labelToWord` maps label subtraction to `subModVec`. -/
theorem labelToWord_sub (ms ks : List ℕ) {i : Fin ms.length}
    (a b : Label (sortMod ms) (sortKeyLen ks) i) :
    labelToWord ms ks (a - b) =
      subModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val)
        (labelToWord ms ks a) (labelToWord ms ks b) := by
  refine (labelToWord_ext ms ks (by simp [subModVec]) (fun x hx => by
    simp only [subModVec, List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact Nat.mod_lt _ (sortModAt_pos ms i.val)) (fun r => ?_) ?_).symm
  · rw [subModVec, List.getD_map_range _ _ (Nat.lt_succ_of_lt r.isLt),
      getD_labelToWord_key, getD_labelToWord_key, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sub_eq_add_neg]
    rfl
  · rw [subModVec, List.getD_map_range _ _ (Nat.lt_succ_self _),
      getD_labelToWord_colour, getD_labelToWord_colour, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sub_eq_add_neg]
    rfl

/-- `labelToWord` maps scalar multiplication to `smulModVec`. -/
theorem labelToWord_smul (ms ks : List ℕ) {i : Fin ms.length} (c : ZMod (sortMod ms i))
    (a : Label (sortMod ms) (sortKeyLen ks) i) :
    labelToWord ms ks (c • a) =
      smulModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val) c.val (labelToWord ms ks a) := by
  refine (labelToWord_ext ms ks (by simp [smulModVec]) (fun x hx => by
    simp only [smulModVec, List.mem_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    exact Nat.mod_lt _ (sortModAt_pos ms i.val)) (fun r => ?_) ?_).symm
  · rw [smulModVec, List.getD_map_range _ _ (Nat.lt_succ_of_lt r.isLt),
      getD_labelToWord_key, ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl
  · rw [smulModVec, List.getD_map_range _ _ (Nat.lt_succ_self _),
      getD_labelToWord_colour, ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl

/-- `labelToWord` maps `List.sum` to `sumModVec`. -/
theorem labelToWord_sum (ms ks : List ℕ) {i : Fin ms.length}
    (ls : List (Label (sortMod ms) (sortKeyLen ks) i)) :
    labelToWord ms ks ls.sum =
      sumModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val) (ls.map (labelToWord ms ks)) := by
  unfold sumModVec
  suffices ∀ (acc : Label (sortMod ms) (sortKeyLen ks) i),
      labelToWord ms ks (acc + ls.sum) =
        (ls.map (labelToWord ms ks)).foldl
          (addModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val)) (labelToWord ms ks acc) by
    simpa only [zero_add, labelToWord_zero] using this 0
  induction ls with
  | nil => intro acc; simp
  | cons x xs ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, ← labelToWord_add, List.sum_cons, ← add_assoc, ih]

/-! ### Word CCR query codec and novel `MixedModulusCCR` assumption -/

/-- Word-level mixed-modulus CCR query `(tweak, source, target, label, a, b)`. -/
structure WordCCRQuery where
  /-- Fixed-width `k`-bit gate tweak. -/
  tweak : List Bool
  /-- Source sort index. -/
  source : ℕ
  /-- Target sort index. -/
  target : ℕ
  /-- Source wire label word. -/
  label : List ℕ
  /-- Source offset multiplier residue. -/
  a : ℕ
  /-- Target offset multiplier residue. -/
  b : ℕ
  deriving DecidableEq

/-- Canonical framed encoding and total decoder for `WordCCRQuery`. -/
dec_structure encWordCCRQuery decWordCCRQuery : WordCCRQuery where
  tweak : Decoder.bits,
  source : Decoder.unary,
  target : Decoder.unary,
  label : Decoder.unary.list,
  a : Decoder.unary,
  b : Decoder.unary

/-- Encode a typed mixed-modulus CCR query into a `WordCCRQuery`. -/
@[expose] def encodeCCRQueryWord (k : ℕ) (ms ks : List ℕ)
    (q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks)) : WordCCRQuery where
  tweak := List.ofFn q.1
  source := q.2.source.val
  target := q.2.target.val
  label := labelToWord ms ks q.2.label
  a := q.2.a.val
  b := q.2.b.val

private def decodeCCRQuery (k : ℕ) (ms ks : List ℕ) :
    Unit × List Bool → Option (BitString k × CCRInput (sortMod ms) (sortKeyLen ks))
  | ((), raw) =>
    let w := decWordCCRQuery.decode raw
    if h : encWordCCRQuery w = raw ∧ w.tweak.length = k ∧
        w.source < ms.length ∧ w.target < ms.length ∧
        w.label.length = sortKeyLenAt ks w.source + 1 ∧
        (∀ x ∈ w.label, x < sortModAt ms w.source) ∧
        w.a < sortModAt ms w.source ∧ w.b < sortModAt ms w.target then
      let i : Fin ms.length := ⟨w.source, h.2.2.1⟩
      let j : Fin ms.length := ⟨w.target, h.2.2.2.1⟩
      some (BitString.ofList k w.tweak,
        { source := i, target := j, label := wordToLabel ms ks i w.label,
          a := (w.a : ZMod (sortMod ms i)), b := (w.b : ZMod (sortMod ms j)) })
    else none

private theorem wordCCRQuery_eq {a b : WordCCRQuery}
    (h1 : a.tweak = b.tweak) (h2 : a.source = b.source) (h3 : a.target = b.target)
    (h4 : a.label = b.label) (h5 : a.a = b.a) (h6 : a.b = b.b) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private theorem decodeCCRQuery_eq_some_iff (k : ℕ) (ms ks : List ℕ)
    (raw : Unit × List Bool) (q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks)) :
    decodeCCRQuery k ms ks raw = some q ↔
      ((), encWordCCRQuery (encodeCCRQueryWord k ms ks q)) = raw := by
  rcases raw with ⟨⟨⟩, raw⟩
  rcases q with ⟨t, ⟨i, j, L, a, b⟩⟩
  dsimp only [decodeCCRQuery]
  set w := decWordCCRQuery.decode raw
  by_cases h : encWordCCRQuery w = raw ∧ w.tweak.length = k ∧
      w.source < ms.length ∧ w.target < ms.length ∧
      w.label.length = sortKeyLenAt ks w.source + 1 ∧
      (∀ x ∈ w.label, x < sortModAt ms w.source) ∧
      w.a < sortModAt ms w.source ∧ w.b < sortModAt ms w.target
  · rw [dite_eq_left h]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨ht, hq⟩
      have hsrc : w.source = i.val := congrArg (fun r => r.source.val) hq
      have htgt : w.target = j.val := congrArg (fun r => r.target.val) hq
      have hi : (⟨w.source, h.2.2.1⟩ : Fin ms.length) = i := Fin.ext hsrc
      have hj : (⟨w.target, h.2.2.2.1⟩ : Fin ms.length) = j := Fin.ext htgt
      subst hi
      subst hj
      obtain ⟨-, -, hL, ha, hb⟩ := CCRInput.mk.inj hq
      have hL' : wordToLabel ms ks ⟨w.source, h.2.2.1⟩ w.label = L := eq_of_heq hL
      have ha' : (w.a : ZMod (sortMod ms ⟨w.source, h.2.2.1⟩)) = a := eq_of_heq ha
      have hb' : (w.b : ZMod (sortMod ms ⟨w.target, h.2.2.2.1⟩)) = b := eq_of_heq hb
      have hwEq : encodeCCRQueryWord k ms ks
          (t, ⟨⟨w.source, h.2.2.1⟩, ⟨w.target, h.2.2.2.1⟩, L, a, b⟩) = w :=
        wordCCRQuery_eq
          (by
            dsimp [encodeCCRQueryWord]
            rw [← ht, BitString.ofFn_ofList h.2.1])
          rfl rfl
          (by
            dsimp [encodeCCRQueryWord]
            rw [← hL', labelToWord_wordToLabel ms ks ⟨w.source, h.2.2.1⟩
              h.2.2.2.2.1 h.2.2.2.2.2.1])
          (by
            dsimp [encodeCCRQueryWord]
            rw [← ha', ZMod.val_natCast_of_lt h.2.2.2.2.2.2.1])
          (by
            dsimp [encodeCCRQueryWord]
            rw [← hb', ZMod.val_natCast_of_lt h.2.2.2.2.2.2.2])
      rw [hwEq, h.1]
    · rintro rfl
      have hgen : ∀ (w : WordCCRQuery) (hw : w = encodeCCRQueryWord k ms ks (t, ⟨i, j, L, a, b⟩))
          (h1 : w.source < ms.length) (h2 : w.target < ms.length),
          BitString.ofList k w.tweak = t ∧
            ({ source := ⟨w.source, h1⟩, target := ⟨w.target, h2⟩,
               label := wordToLabel ms ks ⟨w.source, h1⟩ w.label,
               a := (w.a : ZMod (sortMod ms ⟨w.source, h1⟩)),
               b := (w.b : ZMod (sortMod ms ⟨w.target, h2⟩)) } :
              CCRInput (sortMod ms) (sortKeyLen ks)) = ⟨i, j, L, a, b⟩ := by
        rintro _ rfl h1 h2
        refine ⟨BitString.ofList_ofFn t, ?_⟩
        change (⟨i, j, wordToLabel ms ks i (labelToWord ms ks L),
          (a.val : ZMod (sortMod ms i)), (b.val : ZMod (sortMod ms j))⟩ :
          CCRInput (sortMod ms) (sortKeyLen ks)) = ⟨i, j, L, a, b⟩
        rw [wordToLabel_labelToWord, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hgen w (decWordCCRQuery.decode_enc _) h.2.2.1 h.2.2.2.1
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff, Prod.mk.injEq, true_and]
    rintro rfl
    have hw : w = encodeCCRQueryWord k ms ks (t, ⟨i, j, L, a, b⟩) :=
      decWordCCRQuery.decode_enc _
    exact h ⟨by rw [hw], by simp [hw, encodeCCRQueryWord], by simp [hw, encodeCCRQueryWord, i.isLt],
      by simp [hw, encodeCCRQueryWord, j.isLt], by simp [hw, encodeCCRQueryWord],
      by simpa [hw, encodeCCRQueryWord] using fun x hx => mem_labelToWord_lt ms ks L hx,
      by simp [hw, encodeCCRQueryWord, a.val_lt], by simp [hw, encodeCCRQueryWord, b.val_lt]⟩

/-- Word-channel `OracleCodec` for `ccrSpec (BitString k) (sortMod ms) (sortKeyLen ks)`:
queries travel as `encWordCCRQuery`, replies as `encList encUnary (labelToWord ms ks L)`. -/
def codec (k : ℕ) (ms ks : List ℕ) :
    OracleCodec Unit (BitString k × CCRInput (sortMod ms) (sortKeyLen ks))
      (ccrSpec (BitString k) (sortMod ms) (sortKeyLen ks)) where
  encodeQuery q := ((), encWordCCRQuery (encodeCCRQueryWord k ms ks q))
  decodeQuery := decodeCCRQuery k ms ks
  decodeQuery_eq_some_iff := decodeCCRQuery_eq_some_iff k ms ks
  encodeReply q :=
    ⟨fun L => encList encUnary (labelToWord ms ks L),
      (encList encUnary).injective.comp (labelToWord_injective ms ks q.2.target)⟩

/-- Wire encoding of a typed query under `codec k ms ks`. -/
theorem codec_encodeQuery (k : ℕ) (ms ks : List ℕ)
    (q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks)) :
    (codec k ms ks).encodeQuery q = ((), encWordCCRQuery (encodeCCRQueryWord k ms ks q)) := by
  rfl

/-- Wire encoding of a typed reply under `codec k ms ks`. -/
theorem codec_encodeReply (k : ℕ) (ms ks : List ℕ)
    (q : BitString k × CCRInput (sortMod ms) (sortKeyLen ks))
    (L : Label (sortMod ms) (sortKeyLen ks) q.2.target) :
    (codec k ms ks).encodeReply q L = encList encUnary (labelToWord ms ks L) := by
  rfl

/-- **Mixed-modulus circular correlation robustness** over sort-modulus schedule `ms`,
key-dimension schedule `ks`, and word hash `hash`, an assumption novel to this library
strengthening [BallMalkinRosulek2016], §4.3, Definition 1 (p. 7) from distinct-tweak adversaries
to the relaxed legality condition `MixedModulus.CCRAdversary.IsLegal` required by BMR16 projection
gates (which send `μ i - 1` ciphertexts under one gate tweak).

Plausible when `hash` behaves as a keyed tweakable circular-correlation-robust hash and every
sort's composite-modulus collision probability `Nat.minFac (sortModAt (ms k) i) ^ (-sortKeyLenAt
(ks k) i)` is negligible in `k` (see the composite-modulus discussion in `MixedModulus.lean`).
On schedules where a sort modulus is constant with bounded key dimension (or for the constant empty
hash), a legal PPT adversary distinguishes the real and ideal oracles with constant advantage, so
`MixedModulusCCR` is false there. -/
structure MixedModulusCCR (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop where
  /-- Modulus schedule `ms` is computable in polynomial time. -/
  ms_polyTime : ComputableInPolyTime ms encUnary (encList encUnary)
  /-- Key-dimension schedule `ks` is computable in polynomial time. -/
  ks_polyTime : ComputableInPolyTime ks encUnary (encList encUnary)
  /-- Word hash `hash` is computable in polynomial time. -/
  hash_polyTime : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits
  /-- No uniform strict oracle-PPT legal word distinguisher separates `ccrRealGame` from
  `ccrIdealGame` through `codec` with non-negligible advantage. -/
  secure : Game.Indistinguishable
    (fun (W : OracleDistinguisher) k =>
      ccrRealGame (hashAt hash k (ms k) (ks k)) ((codec k (ms k) (ks k)).adapt (W k [])))
    (fun (W : OracleDistinguisher) k =>
      ccrIdealGame ((codec k (ms k) (ks k)).adapt (W k [])))
    (fun W : OracleDistinguisher => IsOraclePPT encBool W ∧
      ∀ k, CCRAdversary.IsLegal ((codec k (ms k) (ks k)).adapt (W k [])))

/-! ### Typed-to-word environments, offsets, tables, and views -/

/-- Natural-number sort list of a typed sort context `Γ : List (Fin ms.length)`. -/
@[expose] def sortsOf {n : ℕ} (Γ : List (Fin n)) : List ℕ :=
  Γ.map Fin.val

/-- Encode a typed label environment into a list of label words. -/
@[expose] def envLabelsToWord (ms ks : List ℕ) :
    {Γ : List (Fin ms.length)} → Env (Label (sortMod ms) (sortKeyLen ks)) Γ → List (List ℕ)
  | [], _ => []
  | _ :: _, (L, E) => labelToWord ms ks L :: envLabelsToWord ms ks E

/-- Encode a typed residue environment into a list of natural residues. -/
@[expose] def envResiduesToWord (ms : List ℕ) :
    {Γ : List (Fin ms.length)} → Env (Residue (sortMod ms)) Γ → List ℕ
  | [], _ => []
  | _ :: _, (x, V) => x.val :: envResiduesToWord ms V

/-- Decode a list of natural residues into a typed residue environment. -/
@[expose] def wordToEnvResidues (ms : List ℕ) :
    (Γ : List (Fin ms.length)) → List ℕ → Env (Residue (sortMod ms)) Γ
  | [], _ => PUnit.unit
  | i :: Γ, xs => ((xs.headD 0 : ZMod (sortMod ms i)), wordToEnvResidues ms Γ xs.tail)

/-- Encode typed sort offsets `δ` into a list of offset key-coordinate lists. -/
@[expose] def offsetsToWord (ms ks : List ℕ)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i)) : List (List ℕ) :=
  (List.finRange ms.length).map fun i => List.ofFn fun r : Fin (sortKeyLen ks i) => (δ i r).val

/-- Decode a list of offset key-coordinate lists into typed sort offsets `δ`. -/
@[expose] def wordToOffsets (ms ks : List ℕ) (δs : List (List ℕ)) :
    ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i) :=
  fun i r => ((δs.getD i.val []).getD r.val 0 : ZMod (sortMod ms i))

/-- Construct a typed de Bruijn reference from a valid index `r < Γ.length`. -/
@[expose] def refOfNat {ι : Type} : (Γ : List ι) → (r : ℕ) → (hr : r < Γ.length) → Ref Γ Γ[r]
  | _ :: _, 0, _ => .here
  | _ :: Γ, r + 1, hr => .there (refOfNat Γ r (Nat.lt_of_succ_lt_succ hr))

/-- Indexing `envLabelsToWord` at `r < Γ.length` recovers
`labelToWord (E.get (refOfNat Γ r hr))`. -/
theorem getD_envLabelsToWord (ms ks : List ℕ) :
    {Γ : List (Fin ms.length)} → (E : Env (Label (sortMod ms) (sortKeyLen ks)) Γ) →
      (r : ℕ) → (hr : r < Γ.length) →
      (envLabelsToWord ms ks E).getD r [] = labelToWord ms ks (E.get (refOfNat Γ r hr))
  | _ :: _, _, 0, _ => rfl
  | _ :: _, (_, E), r + 1, hr =>
      getD_envLabelsToWord ms ks E r (Nat.lt_of_succ_lt_succ hr)

/-- Indexing `envResiduesToWord` at `r < Γ.length` recovers `(V.get (refOfNat Γ r hr)).val`. -/
theorem getD_envResiduesToWord (ms : List ℕ) :
    {Γ : List (Fin ms.length)} → (V : Env (Residue (sortMod ms)) Γ) →
      (r : ℕ) → (hr : r < Γ.length) →
      (envResiduesToWord ms V).getD r 0 = (V.get (refOfNat Γ r hr)).val
  | _ :: _, _, 0, _ => rfl
  | _ :: _, (_, V), r + 1, hr =>
      getD_envResiduesToWord ms V r (Nat.lt_of_succ_lt_succ hr)

private theorem envResiduesToWord_wordToEnvResidues (ms : List ℕ) :
    {Γ : List (Fin ms.length)} → {xs : List ℕ} →
      xs.length = Γ.length →
      (∀ r (hr : r < Γ.length), xs.getD r 0 < sortModAt ms Γ[r].val) →
      envResiduesToWord ms (wordToEnvResidues ms Γ xs) = xs
  | [], [], _, _ => rfl
  | i :: Γ, x :: xs, hlen, hlt => by
      simp only [wordToEnvResidues, envResiduesToWord, List.headD_cons, List.tail_cons]
      have h0 := hlt 0 (Nat.zero_lt_succ _)
      simp only [List.getD_cons_zero, List.getElem_cons_zero] at h0
      have htail := envResiduesToWord_wordToEnvResidues ms (Nat.succ.inj hlen)
        fun r hr => hlt (r + 1) (Nat.succ_lt_succ hr)
      rw [ZMod.val_natCast_of_lt h0, htail]

private theorem offsetWord_offsetsToWord (ms ks : List ℕ)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i)) (i : Fin ms.length) :
    offsetWord ms ks i.val (offsetsToWord ms ks δ) = labelToWord ms ks (offset δ i) := by
  have h1 : 1 < sortModAt ms i.val := lt_of_lt_of_le (by decide) (sortModAt_ge_two ms i.val)
  simp only [offsetWord, labelToWord, offset, offsetsToWord]
  congr 1
  · refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
    simp only [List.length_map, List.length_range] at hr1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show i.val < (List.finRange ms.length).length by simp [i.isLt]),
      List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some, Option.getD_some,
      List.getElem?_ofFn, hr1, ↓reduceDIte]
    exact Nat.mod_eq_of_lt (δ i ⟨r, hr1⟩).val_lt
  · have : Fact (1 < sortMod ms i) := ⟨h1⟩
    rw [Nat.mod_eq_of_lt h1, ZMod.val_one]

private theorem encodeLabelWord_eq_labelToWord (ms ks : List ℕ)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i)) (i : Fin ms.length)
    (v : ZMod (sortMod ms i)) (Z : Label (sortMod ms) (sortKeyLen ks) i) :
    encodeLabelWord ms ks (offsetsToWord ms ks δ) i.val v.val (labelToWord ms ks Z) =
      labelToWord ms ks (Z + v • offset δ i) := by
  rw [encodeLabelWord, offsetWord_offsetsToWord, ← labelToWord_smul, ← labelToWord_add]

private theorem encodeWord_eq_envLabelsToWord (ms ks : List ℕ)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i))
    {Γ : List (Fin ms.length)} (E : Env (Label (sortMod ms) (sortKeyLen ks)) Γ)
    (V : Env (Residue (sortMod ms)) Γ) :
    encodeWord ms ks (sortsOf Γ) (envLabelsToWord ms ks E) (offsetsToWord ms ks δ)
      (envResiduesToWord ms V) = envLabelsToWord ms ks (BMR16.encode δ E V) := by
  induction Γ with
  | nil => rfl
  | cons i Γ ih =>
      rcases E with ⟨L, E'⟩
      rcases V with ⟨v, V'⟩
      simp only [encodeWord, sortsOf, List.map_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ,
        envLabelsToWord, envResiduesToWord, BMR16.encode, Env.map₂]
      congr 1
      · exact encodeLabelWord_eq_labelToWord ms ks δ i v L
      · exact ih E' V'

private theorem coloursWord_eq_envResiduesToWord (ms ks : List ℕ) {Θ : List (Fin ms.length)}
    (Z : Env (Label (sortMod ms) (sortKeyLen ks)) Θ) :
    coloursWord ms ks (sortsOf Θ) (envLabelsToWord ms ks Z) =
      envResiduesToWord ms (BMR16.colours Z) := by
  induction Θ with
  | nil => rfl
  | cons i Θ ih =>
      rcases Z with ⟨L, Z'⟩
      simp only [coloursWord, sortsOf, List.map_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ,
        envLabelsToWord, envResiduesToWord, BMR16.colours, Env.map, getD_labelToWord_colour]
      congr 1
      · exact Nat.mod_eq_of_lt L.2.val_lt
      · exact ih Z'

/-- `decodeWord` matches `envResiduesToWord` of `BMR16.decode`. -/
theorem decodeWord_eq_envResiduesToWord (ms ks : List ℕ) {Θ : List (Fin ms.length)}
    (Y : Env (Label (sortMod ms) (sortKeyLen ks)) Θ) (d : Env (Residue (sortMod ms)) Θ) :
    decodeWord ms ks (sortsOf Θ) (envLabelsToWord ms ks Y) (envResiduesToWord ms d) =
      envResiduesToWord ms (BMR16.decode d Y) := by
  induction Θ with
  | nil => rfl
  | cons i Θ ih =>
      rcases Y with ⟨L, Y'⟩
      rcases d with ⟨c, d'⟩
      simp only [decodeWord, sortsOf, List.map_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ,
        envLabelsToWord, envResiduesToWord, BMR16.decode, Env.map₂, getD_labelToWord_colour]
      congr 1
      · have hcast : (((L.2.val % sortModAt ms i.val +
            (sortModAt ms i.val - c.val % sortModAt ms i.val)) % sortModAt ms i.val : ℕ) :
            ZMod (sortMod ms i)) = L.2 - c := by
          rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sub_eq_add_neg]
        rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (sortModAt_pos ms i.val))]
      · exact ih Y' d'

/-- Encode one typed projection table into `μ i - 1` label words indexed by `r ↦ colour (r + 1)`. -/
@[expose] def projTableToWord (ms ks : List ℕ) {i j : Fin ms.length}
    (R : {c : ZMod (sortMod ms i) // c ≠ 0} → Label (sortMod ms) (sortKeyLen ks) j) :
    List (List ℕ) :=
  (List.range (sortModAt ms i.val - 1)).map fun r =>
    if hr : r < sortModAt ms i.val - 1 then
      have hne : ((r + 1 : ℕ) : ZMod (sortMod ms i)) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega : r + 1 < sortModAt ms i.val), ZMod.val_zero] at hv
        omega
      labelToWord ms ks (R ⟨((r + 1 : ℕ) : ZMod (sortMod ms i)), hne⟩)
    else
      zeroModVec (sortKeyLenAt ks j.val)

/-- Encode all typed projection tables of a circuit into a list of word tables. -/
@[expose] def tablesToWord (ms ks : List ℕ) {P : Fin ms.length → Fin ms.length → Type} :
    {Γ Θ : List (Fin ms.length)} → (C : MixedModulusCircuit (sortMod ms) P Γ Θ) →
      Tables (sortKeyLen ks) C → List (List (List ℕ))
  | _, _, .output _, _ => []
  | _, _, .add _ next, R => tablesToWord ms ks next R
  | _, _, .mul _ _ next, R => tablesToWord ms ks next R
  | _, _, .proj _ _ next, R => projTableToWord ms ks R.1 :: tablesToWord ms ks next R.2

/-- Encode a typed BMR16 view into a word `BMRView`. -/
@[expose] def viewToWord (ms ks : List ℕ) {P : Fin ms.length → Fin ms.length → Type}
    {Γ Θ : List (Fin ms.length)} {C : MixedModulusCircuit (sortMod ms) P Γ Θ}
    (V : View (sortKeyLen ks) C) : BMRView where
  tables := tablesToWord ms ks C V.tables
  inputLabels := envLabelsToWord ms ks V.input
  decoding := envResiduesToWord ms V.decoding

private theorem rowWord_projTableToWord (ms ks : List ℕ) {i j : Fin ms.length}
    (R : {c : ZMod (sortMod ms i) // c ≠ 0} → Label (sortMod ms) (sortKeyLen ks) j)
    (c : ZMod (sortMod ms i)) :
    rowWord (sortModAt ms i.val) (sortKeyLenAt ks j.val) (projTableToWord ms ks R) c.val =
      labelToWord ms ks (BMR16.row R c) := by
  unfold rowWord BMR16.row
  have hclt : c.val < sortModAt ms i.val := c.val_lt
  rw [Nat.mod_eq_of_lt hclt]
  by_cases hc : c = 0
  · subst hc
    simp [ZMod.val_zero, labelToWord_zero]
  · have hpos : c.val ≠ 0 := fun h => hc (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
    have hlt : c.val - 1 < sortModAt ms i.val - 1 := by omega
    simp only [hpos, hc, ↓reduceIte, ↓reduceDIte, projTableToWord,
      List.getD_map_range _ _ hlt, hlt]
    congr 1
    apply congrArg R
    apply Subtype.ext
    dsimp only
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), ZMod.natCast_zmod_val]

/-! ### Decoding admissible word challenges to typed `MixedModulusCircuit` -/

/-- Decoded typed circuit and input bundle for an admissible `BMRChallenge`. -/
structure TypedChallenge (ms : List ℕ) where
  /-- Typed input sort list. -/
  inSorts : List (Fin ms.length)
  /-- Typed output sort list. -/
  outSorts : List (Fin ms.length)
  /-- Decoded typed mixed-modulus circuit. -/
  circuit : MixedModulusCircuit (sortMod ms) (Projection (sortMod ms)) inSorts outSorts
  /-- Decoded typed input residues. -/
  input : Env (Residue (sortMod ms)) inSorts

/-- Lift a validated list of sort indices to `List (Fin ms.length)`. -/
@[expose] def listToFinSorts (ms : List ℕ) :
    (sorts : List ℕ) → sorts.all (fun s => decide (s < ms.length)) = true → List (Fin ms.length)
  | [], _ => []
  | s :: ss, h =>
      ⟨s, by simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1⟩ ::
        listToFinSorts ms ss (by simp only [List.all_cons, Bool.and_eq_true] at h; exact h.2)

private theorem sortsOf_listToFinSorts (ms : List ℕ) :
    (sorts : List ℕ) → (h : sorts.all (fun s => decide (s < ms.length)) = true) →
      sortsOf (listToFinSorts ms sorts h) = sorts
  | [], _ => rfl
  | s :: ss, h => by
      simp only [listToFinSorts, sortsOf, List.map_cons]
      exact congrArg (s :: ·) (sortsOf_listToFinSorts ms ss _)

/-- Indexing `sortsOf Γ` at a valid wire index returns the wire's sort index. -/
theorem sortsOf_getD {n : ℕ} (Γ : List (Fin n)) (r : ℕ) (hr : r < Γ.length) :
    (sortsOf Γ).getD r 0 = Γ[r].val := by
  simp [sortsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

/-- Admissibility of a gate list starting at `g :: gs` implies admissibility of `g`. -/
theorem admissibleGate_of_foldl_cons (ms : List ℕ) (Γ : List (Fin ms.length))
    (g : WordBMRGate) (gs : List WordBMRGate)
    (hadm : ((g :: gs).foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true) :
    admissibleGate ms (sortsOf Γ) g = true := by
  by_contra h
  simp [admissibleGateStep, h, foldl_admissibleGateStep_false] at hadm

/-- Unpack an admissible addition gate (`g.kind = 0`). -/
theorem admissibleGate_add_parts (ms : List ℕ) (Γ : List (Fin ms.length)) (g : WordBMRGate)
    (hg : admissibleGate ms (sortsOf Γ) g = true) (h0 : g.kind = 0) :
    g.targetSort < ms.length ∧
      g.args.all (fun r => decide (r < Γ.length) &&
        decide ((sortsOf Γ).getD r 0 = g.targetSort)) = true := by
  simpa only [admissibleGate, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    sortsOf, List.length_map] using hg

/-- Unpack an admissible scalar-multiplication gate (`g.kind = 1`). -/
theorem admissibleGate_mul_parts (ms : List ℕ) (Γ : List (Fin ms.length)) (g : WordBMRGate)
    (hg : admissibleGate ms (sortsOf Γ) g = true) (h1 : g.kind = 1) :
    g.arg < Γ.length ∧ ∀ harg : g.arg < Γ.length, g.coeff < sortModAt ms Γ[g.arg].val := by
  simp only [admissibleGate, h1, one_ne_zero, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  have harg : g.arg < Γ.length := by simpa [sortsOf] using hg.1
  refine ⟨harg, fun _ => ?_⟩
  simpa only [sortsOf_getD Γ g.arg harg] using hg.2

/-- Unpack an admissible projection gate (`g.kind ≠ 0`, `g.kind ≠ 1`). -/
theorem admissibleGate_proj_parts (ms : List ℕ) (Γ : List (Fin ms.length)) (g : WordBMRGate)
    (hg : admissibleGate ms (sortsOf Γ) g = true) (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1) :
    g.kind = 2 ∧ g.arg < Γ.length ∧ g.targetSort < ms.length := by
  simp only [admissibleGate, h0, h1, ↓reduceIte] at hg
  by_cases hk : g.kind = 2
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, sortsOf,
      List.length_map] at hg
    exact ⟨hk, hg.1.1.1, hg.1.1.2⟩
  · simp only [hk, ↓reduceIte] at hg
    exact absurd hg Bool.false_ne_true

/-- One step of `foldl (admissibleGateStep ms)` when `g` is admissible and advances `sortsOf Γ`
to `sortsOf Γ'`. -/
theorem foldl_admissibleGateStep_cons_of_eq (ms : List ℕ) (Γ Γ' : List (Fin ms.length))
    (g : WordBMRGate) (gs : List WordBMRGate)
    (hg : admissibleGate ms (sortsOf Γ) g = true)
    (hstep : stepGateSorts (sortsOf Γ) g = sortsOf Γ') :
    (g :: gs).foldl (admissibleGateStep ms) (true, sortsOf Γ) =
      gs.foldl (admissibleGateStep ms) (true, sortsOf Γ') := by
  simp [admissibleGateStep, hg, hstep]

/-- Decode validated output wire references into a typed output sort list and reference bundle. -/
@[expose] def buildOuts {n : ℕ} (Γ : List (Fin n)) :
    (outs : List ℕ) → outs.all (fun r => decide (r < Γ.length)) = true →
      (Θ : List (Fin n)) × Env (Ref Γ) Θ
  | [], _ => ⟨[], PUnit.unit⟩
  | r :: rs, h =>
      have hr : r < Γ.length := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
      have hrs : rs.all (fun r => decide (r < Γ.length)) = true := by
        simp only [List.all_cons, Bool.and_eq_true] at h; exact h.2
      let rest := buildOuts Γ rs hrs
      ⟨Γ[r] :: rest.1, Env.cons (refOfNat Γ r hr) rest.2⟩

/-- Decode validated addition-gate argument wire references into typed `Ref Γ i` entries. -/
@[expose] def buildAddArgs {n : ℕ} (Γ : List (Fin n)) (i : Fin n) :
    (args : List ℕ) →
      args.all (fun r => decide (r < Γ.length) && decide ((sortsOf Γ).getD r 0 = i.val)) = true →
      List (Ref Γ i)
  | [], _ => []
  | r :: rs, h =>
      have h1 : r < Γ.length ∧ (sortsOf Γ).getD r 0 = i.val := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
      have h2 : rs.all (fun r =>
          decide (r < Γ.length) && decide ((sortsOf Γ).getD r 0 = i.val)) = true := by
        simp only [List.all_cons, Bool.and_eq_true] at h; exact h.2
      have hsort : Γ[r] = i := Fin.ext ((sortsOf_getD Γ r h1.1).symm.trans h1.2)
      (hsort ▸ refOfNat Γ r h1.1) :: buildAddArgs Γ i rs h2

/-- Decode a validated list of `WordBMRGate`s into a typed `MixedModulusCircuit`. -/
@[expose] def buildGates (ms : List ℕ) :
    (gs : List WordBMRGate) → (Γ : List (Fin ms.length)) → (outs : List ℕ) →
      (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true →
      outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true →
      (Θ : List (Fin ms.length)) × MixedModulusCircuit (sortMod ms) (Projection (sortMod ms)) Γ Θ
  | [], Γ, outs, _, houts =>
      let res := buildOuts Γ outs (by simpa [sortsOf] using houts)
      ⟨res.1, .output res.2⟩
  | g :: gs, Γ, outs, hadm, houts =>
      have hg := admissibleGate_of_foldl_cons ms Γ g gs hadm
      if h0 : g.kind = 0 then
        have hgi := admissibleGate_add_parts ms Γ g hg h0
        let i : Fin ms.length := ⟨g.targetSort, hgi.1⟩
        have hfold := foldl_admissibleGateStep_cons_of_eq ms Γ (i :: Γ) g gs hg
          (by simp [stepGateSorts, gateOutSort, h0, sortsOf, i])
        let next := buildGates ms gs (i :: Γ) outs (hfold ▸ hadm) (hfold ▸ houts)
        ⟨next.1, .add (buildAddArgs Γ i g.args hgi.2) next.2⟩
      else if h1 : g.kind = 1 then
        have harg := (admissibleGate_mul_parts ms Γ g hg h1).1
        let i : Fin ms.length := Γ[g.arg]
        have hfold := foldl_admissibleGateStep_cons_of_eq ms Γ (i :: Γ) g gs hg
          (by
            simp only [stepGateSorts, gateOutSort, h1, ↓reduceIte, sortsOf_getD Γ g.arg harg]
            rfl)
        let next := buildGates ms gs (i :: Γ) outs (hfold ▸ hadm) (hfold ▸ houts)
        ⟨next.1, .mul (g.coeff : ZMod (sortMod ms i)) (refOfNat Γ g.arg harg) next.2⟩
      else
        have h2 := admissibleGate_proj_parts ms Γ g hg h0 h1
        let i : Fin ms.length := Γ[g.arg]
        let j : Fin ms.length := ⟨g.targetSort, h2.2.2⟩
        let φ : Projection (sortMod ms) i j :=
          fun x => (g.projTable.getD x.val 0 : ZMod (sortMod ms j))
        have hfold := foldl_admissibleGateStep_cons_of_eq ms Γ (j :: Γ) g gs hg
          (by simp [stepGateSorts, gateOutSort, h1, sortsOf, j])
        let next := buildGates ms gs (j :: Γ) outs (hfold ▸ hadm) (hfold ▸ houts)
        ⟨next.1, .proj (refOfNat Γ g.arg h2.2.1) φ next.2⟩

/-- Decode an admissible `BMRChallenge` into a typed `TypedChallenge ms`. -/
@[expose] def toTypedChallenge (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) : TypedChallenge ms :=
  have hparts : (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).1 = true ∧
      ch.circuit.gates.length < 2 ^ k ∧
      ch.circuit.outputs.all (fun r =>
        decide (r < (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).2.length)) =
        true := by
    simp only [admissibleBMR, admissibleCircuit, Bool.and_eq_true, decide_eq_true_eq] at hadm
    exact ⟨hadm.1.1.1, hadm.1.1.2, hadm.1.2⟩
  have hinSorts : ch.circuit.inputSorts.all (fun s => decide (s < ms.length)) = true := by
    by_contra h
    have hf : (ch.circuit.inputSorts.all fun s => decide (s < ms.length)) = false := by
      cases hs : ch.circuit.inputSorts.all (fun s => decide (s < ms.length)) <;> simp_all
    have := hparts.1
    rw [admissibleGates, hf, foldl_admissibleGateStep_false] at this
    exact absurd this Bool.false_ne_true
  let Γ := listToFinSorts ms ch.circuit.inputSorts hinSorts
  have hΓ : sortsOf Γ = ch.circuit.inputSorts := by
    suffices ∀ (ss : List ℕ) (hs : ss.all (fun s => decide (s < ms.length)) = true),
        sortsOf (listToFinSorts ms ss hs) = ss from this ch.circuit.inputSorts hinSorts
    intro ss
    induction ss with
    | nil => intro _; rfl
    | cons s ss ih =>
        intro hs
        simp only [listToFinSorts, sortsOf, List.map_cons]
        exact congrArg (s :: ·) (ih _)
  have hfold : admissibleGates ms ch.circuit.inputSorts ch.circuit.gates =
      ch.circuit.gates.foldl (admissibleGateStep ms) (true, sortsOf Γ) := by
    rw [admissibleGates, hinSorts, hΓ]
  let built := buildGates ms ch.circuit.gates Γ ch.circuit.outputs
    (hfold ▸ hparts.1) (hfold ▸ hparts.2.2)
  ⟨Γ, built.1, built.2, wordToEnvResidues ms Γ ch.input⟩

/-- `sortsOf (toTypedChallenge k ms ch hadm).inSorts = ch.circuit.inputSorts`. -/
theorem sortsOf_toTypedChallenge_inSorts (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    sortsOf (toTypedChallenge k ms ch hadm).inSorts = ch.circuit.inputSorts :=
  sortsOf_listToFinSorts ms ch.circuit.inputSorts _

/-- Extract the gate-fold and output-bound obligations of `buildGates` from `admissibleBMR`. -/
theorem admissibleGates_of_admissibleBMR (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    (ch.circuit.gates.foldl (admissibleGateStep ms)
      (true, sortsOf (toTypedChallenge k ms ch hadm).inSorts)).1 = true ∧
    ch.circuit.outputs.all (fun r =>
      decide (r < (ch.circuit.gates.foldl (admissibleGateStep ms)
        (true, sortsOf (toTypedChallenge k ms ch hadm).inSorts)).2.length)) = true := by
  have hparts : (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).1 = true ∧
      ch.circuit.outputs.all (fun r =>
        decide (r < (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).2.length)) =
        true := by
    simp only [admissibleBMR, admissibleCircuit, Bool.and_eq_true] at hadm
    exact ⟨hadm.1.1.1, hadm.1.2⟩
  have hinSorts : ch.circuit.inputSorts.all (fun s => decide (s < ms.length)) = true := by
    by_contra h
    have hf : (ch.circuit.inputSorts.all fun s => decide (s < ms.length)) = false := by
      cases hs : ch.circuit.inputSorts.all (fun s => decide (s < ms.length)) <;> simp_all
    have := hparts.1
    rw [admissibleGates, hf, foldl_admissibleGateStep_false] at this
    exact absurd this Bool.false_ne_true
  have hfold : admissibleGates ms ch.circuit.inputSorts ch.circuit.gates =
      ch.circuit.gates.foldl (admissibleGateStep ms)
        (true, sortsOf (toTypedChallenge k ms ch hadm).inSorts) := by
    rw [admissibleGates, hinSorts, sortsOf_toTypedChallenge_inSorts]
  exact ⟨hfold ▸ hparts.1, hfold ▸ hparts.2⟩

/-- `envResiduesToWord` of `(toTypedChallenge k ms ch hadm).input` equals `ch.input`. -/
theorem envResiduesToWord_toTypedChallenge_input (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    envResiduesToWord ms (toTypedChallenge k ms ch hadm).input = ch.input := by
  have hin : admissibleInput ms ch.circuit.inputSorts ch.input = true := by
    simp only [admissibleBMR, Bool.and_eq_true] at hadm; exact hadm.2
  simp only [admissibleInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hin
  have hΓ := sortsOf_toTypedChallenge_inSorts k ms ch hadm
  refine envResiduesToWord_wordToEnvResidues ms (by rw [hin.1, ← hΓ, sortsOf, List.length_map])
    fun r hr => ?_
  have hlt := hin.2 r (by rw [hin.1, ← hΓ, sortsOf, List.length_map]; exact hr)
  have hsort : ch.circuit.inputSorts.getD r 0 = (toTypedChallenge k ms ch hadm).inSorts[r].val := by
    rw [← hΓ, sortsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]
  rwa [hsort] at hlt

private theorem size_buildGates (ms : List ℕ) :
    ∀ (gs : List WordBMRGate) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true),
      (buildGates ms gs Γ outs hadm houts).2.size = gs.length
  | [], _, _, _, _ => rfl
  | g :: gs, Γ, outs, hadm, houts => by
      rw [buildGates]
      by_cases h0 : g.kind = 0
      · rw [dite_eq_left h0]
        simp only [MixedModulusCircuit.size, List.length_cons, size_buildGates]
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · rw [dite_eq_left h1]
          simp only [MixedModulusCircuit.size, List.length_cons, size_buildGates]
        · rw [dite_eq_right h1]
          simp only [MixedModulusCircuit.size, List.length_cons, size_buildGates]

/-- The decoded typed circuit has `size = ch.circuit.gates.length`. -/
theorem size_toTypedChallenge (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    (toTypedChallenge k ms ch hadm).circuit.size = ch.circuit.gates.length :=
  size_buildGates ms ch.circuit.gates _ ch.circuit.outputs _ _

private theorem size_toTypedChallenge_lt (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    (toTypedChallenge k ms ch hadm).circuit.size < 2 ^ k := by
  rw [size_toTypedChallenge]
  simp only [admissibleBMR, admissibleCircuit, Bool.and_eq_true, decide_eq_true_eq] at hadm
  exact hadm.1.1.2

/-- Gate tweaks `tweakAt k` are injective on the gates of any decoded admissible challenge. -/
theorem injOn_tweakAt_toTypedChallenge (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    Set.InjOn (tweakAt k) (Set.Iio (toTypedChallenge k ms ch hadm).circuit.size) :=
  injOn_tweakAt k _ (Nat.le_of_lt (size_toTypedChallenge_lt k ms ch hadm))

/-- Gathering residues along `buildOuts` matches word-level indexing into `envResiduesToWord`. -/
theorem envResiduesToWord_gather_buildOuts (ms : List ℕ) {Γ : List (Fin ms.length)}
    (V : Env (Residue (sortMod ms)) Γ) :
    ∀ (outs : List ℕ) (houts : outs.all (fun r => decide (r < Γ.length)) = true),
      envResiduesToWord ms (V.gather (buildOuts Γ outs houts).2) =
        outs.map fun r => (envResiduesToWord ms V).getD r 0
  | [], _ => rfl
  | r :: rs, houts => by
      simp only [buildOuts, Env.gather, Env.cons, envResiduesToWord, List.map_cons]
      have hr : r < Γ.length := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at houts; exact houts.1
      rw [getD_envResiduesToWord ms V r hr, envResiduesToWord_gather_buildOuts ms V rs _]

/-- Gathering labels along `buildOuts` matches word-level indexing into `envLabelsToWord`. -/
theorem envLabelsToWord_gather_buildOuts (ms ks : List ℕ) {Γ : List (Fin ms.length)}
    (E : Env (Label (sortMod ms) (sortKeyLen ks)) Γ) :
    ∀ (outs : List ℕ) (houts : outs.all (fun r => decide (r < Γ.length)) = true),
      envLabelsToWord ms ks (E.gather (buildOuts Γ outs houts).2) =
        outs.map fun r => (envLabelsToWord ms ks E).getD r []
  | [], _ => rfl
  | r :: rs, houts => by
      simp only [buildOuts, Env.gather, Env.cons, envLabelsToWord, List.map_cons]
      have hr : r < Γ.length := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at houts; exact houts.1
      rw [getD_envLabelsToWord ms ks E r hr, envLabelsToWord_gather_buildOuts ms ks E rs _]

/-- Sort indices of `buildOuts` match word-level indexing into `sortsOf`. -/
theorem sortsOf_buildOuts {n : ℕ} (Γ : List (Fin n)) :
    ∀ (outs : List ℕ) (houts : outs.all (fun r => decide (r < Γ.length)) = true),
      sortsOf (buildOuts Γ outs houts).1 = outs.map fun r => (sortsOf Γ).getD r 0
  | [], _ => rfl
  | r :: rs, houts => by
      have hr : r < Γ.length := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at houts; exact houts.1
      change Γ[r].val :: sortsOf (buildOuts Γ rs _).1 =
        (sortsOf Γ).getD r 0 :: rs.map fun r => (sortsOf Γ).getD r 0
      rw [sortsOf_buildOuts Γ rs _]
      congr 1
      simp [sortsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

private theorem env_get_eqRec {ι : Type} {X : ι → Type} {Γ : List ι} (E : Env X Γ)
    {i j : ι} (h : j = i) (ref : Ref Γ j) :
    E.get (h ▸ ref) = h ▸ E.get ref := by
  subst h; rfl

/-- Residue sum along `buildAddArgs` equals the word-level `foldl` sum modulo `sortModAt ms i`. -/
theorem sum_map_buildAddArgs_vals (ms : List ℕ) {Γ : List (Fin ms.length)}
    (V : Env (Residue (sortMod ms)) Γ) (i : Fin ms.length) :
    ∀ (args : List ℕ)
      (hargs : args.all (fun r =>
        decide (r < Γ.length) && decide ((sortsOf Γ).getD r 0 = i.val)) = true),
      ((buildAddArgs Γ i args hargs).map V.get).sum.val =
        (args.foldl (fun acc r => acc + (envResiduesToWord ms V).getD r 0) 0) %
          sortModAt ms i.val := by
  intro args hargs
  suffices ∀ (acc : ℕ),
      ((acc : ZMod (sortMod ms i)) + ((buildAddArgs Γ i args hargs).map V.get).sum) =
        ((args.foldl (fun a r => a + (envResiduesToWord ms V).getD r 0) acc : ℕ) :
          ZMod (sortMod ms i)) by
    have h0 := this 0
    rw [Nat.cast_zero, zero_add] at h0
    rw [h0, ZMod.val_natCast]
  induction args with
  | nil => intro acc; simp [buildAddArgs]
  | cons r rs ih =>
      intro acc
      simp only [buildAddArgs, List.map_cons, List.sum_cons, List.foldl_cons]
      have h1 : r < Γ.length ∧ (sortsOf Γ).getD r 0 = i.val := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hargs; exact hargs.1
      have hsort : Γ[r] = i := Fin.ext (by
        have hg := h1.2
        simp only [sortsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem h1.1, Option.map_some, Option.getD_some] at hg
        exact hg)
      have hval : V.get (hsort ▸ refOfNat Γ r h1.1) =
          ((envResiduesToWord ms V).getD r 0 : ZMod (sortMod ms i)) := by
        rw [getD_envResiduesToWord ms V r h1.1, env_get_eqRec]
        have hcast : ∀ (j : Fin ms.length) (h : j = i) (v : Residue (sortMod ms) j),
            (h ▸ v : Residue (sortMod ms) i) = (v.val : ZMod (sortMod ms i)) := by
          rintro _ rfl v; simp
        exact hcast Γ[r] hsort (V.get (refOfNat Γ r h1.1))
      rw [← add_assoc, hval, ← Nat.cast_add, ih]

/-- Encoding labels along `buildAddArgs` matches word-level lookup in `envLabelsToWord`. -/
theorem map_labelToWord_buildAddArgs (ms ks : List ℕ) {Γ : List (Fin ms.length)}
    (E : Env (Label (sortMod ms) (sortKeyLen ks)) Γ) (i : Fin ms.length) :
    ∀ (args : List ℕ)
      (hargs : args.all (fun r =>
        decide (r < Γ.length) && decide ((sortsOf Γ).getD r 0 = i.val)) = true),
      ((buildAddArgs Γ i args hargs).map E.get).map (labelToWord ms ks) =
        args.map fun r => (envLabelsToWord ms ks E).getD r []
  | [], _ => rfl
  | r :: rs, hargs => by
      simp only [buildAddArgs, List.map_cons]
      have h1 : r < Γ.length ∧ (sortsOf Γ).getD r 0 = i.val := by
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hargs; exact hargs.1
      have hsort : Γ[r] = i := Fin.ext (by
        have hg := h1.2
        simp only [sortsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem h1.1, Option.map_some, Option.getD_some] at hg
        exact hg)
      have hhead : labelToWord ms ks (E.get (hsort ▸ refOfNat Γ r h1.1)) =
          (envLabelsToWord ms ks E).getD r [] := by
        rw [getD_envLabelsToWord ms ks E r h1.1, env_get_eqRec]
        have hcast : ∀ (j : Fin ms.length) (h : j = i) (L : Label (sortMod ms) (sortKeyLen ks) j),
            labelToWord ms ks (h ▸ L : Label (sortMod ms) (sortKeyLen ks) i) =
              labelToWord ms ks L := by
          rintro _ rfl _; rfl
        exact hcast Γ[r] hsort (E.get (refOfNat Γ r h1.1))
      rw [hhead, map_labelToWord_buildAddArgs ms ks E i rs _]

private theorem eval_buildGates (ms : List ℕ) :
    ∀ (gs : List WordBMRGate) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true)
      (V : Env (Residue (sortMod ms)) Γ),
      envResiduesToWord ms ((buildGates ms gs Γ outs hadm houts).2.eval V) =
        outs.map fun r =>
          (evalCircuitState ms (sortsOf Γ) (envResiduesToWord ms V) gs).2.getD r 0
  | [], Γ, outs, _, _, V => by
      simp only [buildGates, MixedModulusCircuit.eval, evalCircuitState, List.foldl_nil]
      exact envResiduesToWord_gather_buildOuts ms V outs _
  | g :: gs, Γ, outs, hadm, houts, V => by
      rw [buildGates]
      have hg := admissibleGate_of_foldl_cons ms Γ g gs hadm
      by_cases h0 : g.kind = 0
      · have hgi := admissibleGate_add_parts ms Γ g hg h0
        rw [dite_eq_left h0]
        simp only [MixedModulusCircuit.eval, evalCircuitState, List.foldl_cons]
        have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (⟨g.targetSort, hgi.1⟩ :: Γ) := by
          simp [stepGateSorts, gateOutSort, h0, sortsOf]
        have hval : evalGateVal ms (sortsOf Γ) (envResiduesToWord ms V) g =
            ((buildAddArgs Γ ⟨g.targetSort, hgi.1⟩ g.args hgi.2).map V.get).sum.val := by
          simp only [evalGateVal, h0, ↓reduceIte]
          exact (sum_map_buildAddArgs_vals ms V ⟨g.targetSort, hgi.1⟩ g.args hgi.2).symm
        rw [eval_buildGates ms gs _ outs _ _ _, evalCircuitState, hstepSorts]
        dsimp only [envResiduesToWord, Env.cons]
        rw [← hval]
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · obtain ⟨harg, _⟩ := admissibleGate_mul_parts ms Γ g hg h1
          rw [dite_eq_left h1]
          simp only [MixedModulusCircuit.eval, evalCircuitState, List.foldl_cons]
          have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (Γ[g.arg] :: Γ) := by
            simp only [stepGateSorts, gateOutSort, h1, ↓reduceIte, sortsOf_getD Γ g.arg harg]; rfl
          have hval : evalGateVal ms (sortsOf Γ) (envResiduesToWord ms V) g =
              (((g.coeff : ZMod (sortMod ms Γ[g.arg])) * V.get (refOfNat Γ g.arg harg)).val) := by
            simp only [evalGateVal, h1, one_ne_zero, ↓reduceIte, sortsOf_getD Γ g.arg harg,
              getD_envResiduesToWord ms V g.arg harg, ← ZMod.val_natCast, Nat.cast_mul,
              ZMod.natCast_zmod_val]
          rw [eval_buildGates ms gs _ outs _ _ _, evalCircuitState, hstepSorts]
          dsimp only [envResiduesToWord, Env.cons]
          rw [← hval]
        · have h2 := admissibleGate_proj_parts ms Γ g hg h0 h1
          rw [dite_eq_right h1]
          simp only [MixedModulusCircuit.eval, evalCircuitState, List.foldl_cons]
          have hstepSorts : stepGateSorts (sortsOf Γ) g =
              sortsOf (⟨g.targetSort, h2.2.2⟩ :: Γ) := by
            simp [stepGateSorts, gateOutSort, h1, sortsOf]
          have hval : evalGateVal ms (sortsOf Γ) (envResiduesToWord ms V) g =
              ((g.projTable.getD (V.get (refOfNat Γ g.arg h2.2.1)).val 0 :
                ZMod (sortMod ms ⟨g.targetSort, h2.2.2⟩)).val) := by
            simp only [evalGateVal, h0, h1, ↓reduceIte, getD_envResiduesToWord ms V g.arg h2.2.1,
              ZMod.val_natCast, sortMod]
          rw [eval_buildGates ms gs _ outs _ _ _, evalCircuitState, hstepSorts]
          dsimp only [envResiduesToWord, Env.cons]
          rw [← hval]

/-- Evaluating `(toTypedChallenge k ms ch hadm).circuit` on `.input` matches `evalOutputsWord`. -/
theorem evalOutputsWord_eq_envResiduesToWord (k : ℕ) (ms : List ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    evalOutputsWord ms ch =
      envResiduesToWord ms
        ((toTypedChallenge k ms ch hadm).circuit.eval (toTypedChallenge k ms ch hadm).input) := by
  have hΓ := sortsOf_toTypedChallenge_inSorts k ms ch hadm
  have hin := envResiduesToWord_toTypedChallenge_input k ms ch hadm
  dsimp only [toTypedChallenge] at hΓ hin ⊢
  rw [eval_buildGates, hΓ, hin]
  rfl

private theorem garble_buildGates (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (δ : ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i)) :
    ∀ (gs : List WordBMRGate) (idx : ℕ) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true)
      (E : Env (Label (sortMod ms) (sortKeyLen ks)) Γ),
      let built := buildGates ms gs Γ outs hadm houts
      let res := garbleWith (hashAt hash k ms ks) (tweakAt k) δ idx built.2 E
      let G := gs.foldl (garbleStep hash k ms ks (offsetsToWord ms ks δ))
        ⟨idx, sortsOf Γ, envLabelsToWord ms ks E, []⟩
      G.tablesRev.reverse = tablesToWord ms ks built.2 res.1 ∧
        (outs.map fun r => G.sorts.getD r 0) = sortsOf built.1 ∧
        (outs.map fun r => G.zeroLabels.getD r []) = envLabelsToWord ms ks res.2
  | [], _, Γ, outs, _, _, E => by
      simp only [buildGates, garbleWith, List.foldl_nil, List.reverse_nil, tablesToWord, true_and]
      exact ⟨(sortsOf_buildOuts Γ outs _).symm,
        (envLabelsToWord_gather_buildOuts ms ks E outs _).symm⟩
  | g :: gs, idx, Γ, outs, hadm, houts, E => by
      dsimp only
      rw [buildGates]
      have hg := admissibleGate_of_foldl_cons ms Γ g gs hadm
      by_cases h0 : g.kind = 0
      · have hgi := admissibleGate_add_parts ms Γ g hg h0
        rw [dite_eq_left h0]
        simp only [garbleWith, tablesToWord, List.foldl_cons, garbleStep, garbleGate, h0,
          ↓reduceIte, show ¬ (2 ≤ (0 : ℕ)) by decide,
          show stepGateSorts (sortsOf Γ) g = sortsOf (⟨g.targetSort, hgi.1⟩ :: Γ) by
            simp [stepGateSorts, gateOutSort, h0, sortsOf]]
        rw [← map_labelToWord_buildAddArgs ms ks E ⟨g.targetSort, hgi.1⟩ g.args hgi.2,
          ← labelToWord_sum (i := ⟨g.targetSort, hgi.1⟩)]
        exact garble_buildGates hash k ms ks δ gs (idx + 1) _ outs _ _
          (Env.cons ((buildAddArgs Γ ⟨g.targetSort, hgi.1⟩ g.args hgi.2).map E.get).sum E)
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · obtain ⟨harg, hcoeff⟩ := admissibleGate_mul_parts ms Γ g hg h1
          rw [dite_eq_left h1]
          have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (Γ[g.arg] :: Γ) := by
            simp only [stepGateSorts, gateOutSort, h1, ↓reduceIte, sortsOf_getD Γ g.arg harg]
            rfl
          simp only [garbleWith, List.foldl_cons, garbleStep, garbleGate, h1, one_ne_zero,
            ↓reduceIte, show ¬ (2 ≤ (1 : ℕ)) by decide, hstepSorts,
            sortsOf_getD Γ g.arg harg, getD_envLabelsToWord ms ks E g.arg harg]
          rw [show smulModVec (sortModAt ms Γ[g.arg].val) (sortKeyLenAt ks Γ[g.arg].val) g.coeff
                (labelToWord ms ks (E.get (refOfNat Γ g.arg harg))) =
              labelToWord ms ks
                ((g.coeff : ZMod (sortMod ms Γ[g.arg])) • E.get (refOfNat Γ g.arg harg)) by
              rw [labelToWord_smul, ZMod.val_natCast_of_lt (hcoeff harg)]]
          exact garble_buildGates hash k ms ks δ gs (idx + 1) (Γ[g.arg] :: Γ) outs _ _
            (Env.cons ((g.coeff : ZMod (sortMod ms Γ[g.arg])) • E.get (refOfNat Γ g.arg harg)) E)
        · have h2 := admissibleGate_proj_parts ms Γ g hg h0 h1
          rw [dite_eq_right h1]
          let i : Fin ms.length := Γ[g.arg]
          let j : Fin ms.length := ⟨g.targetSort, h2.2.2⟩
          let W₀ := E.get (refOfNat Γ g.arg h2.2.1)
          let φ : Projection (sortMod ms) i j :=
            fun x => (g.projTable.getD x.val 0 : ZMod (sortMod ms j))
          let u : ZMod (sortMod ms i) → Label (sortMod ms) (sortKeyLen ks) j :=
            fun x => hashAt hash k ms ks (tweakAt k idx) i (W₀ + x • offset δ i) j +
              φ x • offset δ j
          let row := garbleProjRow hash k ms ks idx i.val j.val (labelToWord ms ks W₀)
            (offsetsToWord ms ks δ) g.projTable
          have hrowEq (x : ZMod (sortMod ms i)) : row x.val = labelToWord ms ks (u x) := by
            simp only [row, garbleProjRow, u, Nat.mod_eq_of_lt x.val_lt,
              encodeLabelWord_eq_labelToWord, offsetWord_offsetsToWord]
            rw [show smulModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
                  (g.projTable.getD x.val 0) (labelToWord ms ks (offset δ j)) =
                smulModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
                  (φ x).val (labelToWord ms ks (offset δ j)) by
                simp only [smulModVec, φ, ZMod.val_natCast, Nat.mod_mul_mod, sortMod],
              ← ofFn_tweakAt k idx, ← labelToWord_hashAt, ← labelToWord_smul, ← labelToWord_add]
          have hnegTau : (sortModAt ms i.val -
              (labelToWord ms ks W₀).getD (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val) %
                sortModAt ms i.val = (-W₀.2).val := by
            rw [← show (((sortModAt ms i.val - (labelToWord ms ks W₀).getD (sortKeyLenAt ks i.val)
                0 % sortModAt ms i.val) % sortModAt ms i.val : ℕ) : ZMod (sortMod ms i)) = -W₀.2 by
                rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, getD_labelToWord_colour,
                  ZMod.natCast_zmod_val],
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (sortModAt_pos ms i.val))]
          have htbl : ((List.range (sortModAt ms i.val - 1)).map fun r =>
              subModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
                (row ((r + 1 + (-W₀.2).val) % sortModAt ms i.val)) (row (-W₀.2).val)) =
              projTableToWord ms ks (reduceRows u W₀.2).1 := by
            refine List.ext_getElem (by simp [projTableToWord]) fun r hr1 _ => ?_
            simp only [List.length_map, List.length_range] at hr1
            simp only [projTableToWord, List.getElem_map, List.getElem_range, hr1, ↓reduceDIte,
              reduceRows]
            rw [show (r + 1 + (-W₀.2).val) % sortModAt ms i.val =
                (((r + 1 : ℕ) : ZMod (sortMod ms i)) - W₀.2).val by
              rw [← show (((r + 1 + (-W₀.2).val) % sortModAt ms i.val : ℕ) : ZMod (sortMod ms i)) =
                  ((r + 1 : ℕ) : ZMod (sortMod ms i)) - W₀.2 by
                  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ← sub_eq_add_neg],
                ZMod.val_natCast_of_lt (Nat.mod_lt _ (sortModAt_pos ms i.val))],
              hrowEq, hrowEq, ← labelToWord_sub]
          have hlbl : negModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val) (row (-W₀.2).val) =
              labelToWord ms ks (reduceRows u W₀.2).2 := by
            rw [hrowEq (-W₀.2), ← labelToWord_neg]; rfl
          have hstepSorts : stepGateSorts (sortsOf Γ) g = sortsOf (j :: Γ) := by
            simp [stepGateSorts, gateOutSort, h1, sortsOf, j]
          have hfold := foldl_admissibleGateStep_cons_of_eq ms Γ (j :: Γ) g gs hg hstepSorts
          have hih := garble_buildGates hash k ms ks δ gs (idx + 1) (j :: Γ) outs
            (hfold ▸ hadm) (hfold ▸ houts) (Env.cons (reduceRows u W₀.2).2 E)
          dsimp only [i, j, W₀, row] at hnegTau hlbl htbl
          simp only [garbleWith, tablesToWord, List.foldl_cons, garbleStep, garbleGate,
            h2.1, le_refl, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
            sortsOf_getD Γ g.arg h2.2.1, getD_envLabelsToWord ms ks E g.arg h2.2.1, hnegTau]
          rw [hstepSorts, hlbl, htbl, foldl_garbleStep_tablesRev]
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append]
          exact ⟨congrArg (projTableToWord ms ks (reduceRows u W₀.2).1 :: ·) hih.1,
            hih.2.1, hih.2.2⟩

/-- Word-level deterministic garbling `garbleViewFromCoins` equals `viewToWord` of typed
`Garbled.ofKeys`. -/
theorem garbleViewFromCoins_eq_viewToWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) (hadm : admissibleBMR k ms ch = true)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i))
    (E : Env (Label (sortMod ms) (sortKeyLen ks)) (toTypedChallenge k ms ch hadm).inSorts) :
    garbleViewFromCoins hash k ms ks ch (offsetsToWord ms ks δ) (envLabelsToWord ms ks E) =
      viewToWord ms ks
        ((Garbled.ofKeys (hashAt hash k ms ks) (tweakAt k) δ
          (toTypedChallenge k ms ch hadm).circuit E).view
            (toTypedChallenge k ms ch hadm).input) := by
  have hΓ := sortsOf_toTypedChallenge_inSorts k ms ch hadm
  have hin := envResiduesToWord_toTypedChallenge_input k ms ch hadm
  obtain ⟨hadmG, houtsG⟩ := admissibleGates_of_admissibleBMR k ms ch hadm
  dsimp only [toTypedChallenge] at E hΓ hin hadmG houtsG ⊢
  simp only [garbleViewFromCoins, viewToWord, Garbled.view, Garbled.ofKeys, Garbled.encode,
    BMRView.mk.injEq]
  have hg := garble_buildGates hash k ms ks δ ch.circuit.gates 0 _ ch.circuit.outputs
    hadmG houtsG E
  rw [hΓ] at hg
  refine ⟨hg.1, ?_, ?_⟩
  · have he := encodeWord_eq_envLabelsToWord ms ks δ E (wordToEnvResidues ms _ ch.input)
    rw [hΓ, hin] at he; exact he
  · rw [hg.2.1, hg.2.2]
    exact coloursWord_eq_envResiduesToWord ms ks _

/-! ### Typed evaluation matches word `evalShapeState` -/

private theorem evalShapeState_buildGates (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) :
    ∀ (gs : List WordBMRGate) (idx : ℕ) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true)
      (R : Tables (sortKeyLen ks) (buildGates ms gs Γ outs hadm houts).2)
      (A : Env (Label (sortMod ms) (sortKeyLen ks)) Γ)
      (rest : List (List (List ℕ))),
      let built := buildGates ms gs Γ outs hadm houts
      let V := (gs.map WordBMRGate.toShape).foldl (evalShapeStep hash k ms ks)
        ⟨idx, sortsOf Γ, tablesToWord ms ks built.2 R ++ rest, envLabelsToWord ms ks A⟩
      (outs.map fun r => V.sorts.getD r 0) = sortsOf built.1 ∧
        (outs.map fun r => V.labels.getD r []) =
          envLabelsToWord ms ks (evaluate (hashAt hash k ms ks) (tweakAt k) idx built.2 R A)
  | [], _, Γ, outs, _, _, _, A, _ => by
      simp only [buildGates, evaluate, List.map_nil, List.foldl_nil]
      exact ⟨(sortsOf_buildOuts Γ outs _).symm,
        (envLabelsToWord_gather_buildOuts ms ks A outs _).symm⟩
  | g :: gs, idx, Γ, outs, hadm, houts, R, A, rest => by
      revert R
      dsimp only
      rw [buildGates]
      have hg := admissibleGate_of_foldl_cons ms Γ g gs hadm
      by_cases h0 : g.kind = 0
      · have hgi := admissibleGate_add_parts ms Γ g hg h0
        rw [dite_eq_left h0]
        intro R
        have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape =
            sortsOf (⟨g.targetSort, hgi.1⟩ :: Γ) := by
          simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h0, sortsOf]
        have hlbl : sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
            (g.args.map fun r => (envLabelsToWord ms ks A).getD r []) =
            labelToWord ms ks
              ((buildAddArgs Γ ⟨g.targetSort, hgi.1⟩ g.args hgi.2).map A.get).sum := by
          rw [labelToWord_sum, map_labelToWord_buildAddArgs]
        simp only [evaluate, tablesToWord, List.map_cons, List.foldl_cons, evalShapeStep,
          hstepSorts]
        simp only [evalShapeLabel, WordBMRGate.toShape, h0, ↓reduceIte,
          show ¬ (2 ≤ (0 : ℕ)) by decide]
        rw [hlbl]
        exact evalShapeState_buildGates hash k ms ks gs (idx + 1) _ outs _ _ R
          (Env.cons ((buildAddArgs Γ ⟨g.targetSort, hgi.1⟩ g.args hgi.2).map A.get).sum A) rest
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · obtain ⟨harg, hcoeff⟩ := admissibleGate_mul_parts ms Γ g hg h1
          rw [dite_eq_left h1]
          intro R
          have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape = sortsOf (Γ[g.arg] :: Γ) := by
            simp only [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h1, ↓reduceIte,
              sortsOf_getD Γ g.arg harg]
            rfl
          have hlbl : smulModVec (sortModAt ms ((sortsOf Γ).getD g.arg 0))
              (sortKeyLenAt ks ((sortsOf Γ).getD g.arg 0)) g.coeff
              ((envLabelsToWord ms ks A).getD g.arg []) =
              labelToWord ms ks ((g.coeff : ZMod (sortMod ms Γ[g.arg])) •
                A.get (refOfNat Γ g.arg harg)) := by
            rw [sortsOf_getD Γ g.arg harg, getD_envLabelsToWord ms ks A g.arg harg,
              labelToWord_smul, ZMod.val_natCast_of_lt (hcoeff harg)]
          simp only [evaluate, tablesToWord, List.map_cons, List.foldl_cons, evalShapeStep,
            hstepSorts]
          simp only [evalShapeLabel, WordBMRGate.toShape, h1, one_ne_zero, ↓reduceIte,
            show ¬ (2 ≤ (1 : ℕ)) by decide]
          rw [hlbl]
          exact evalShapeState_buildGates hash k ms ks gs (idx + 1) _ outs _ _ R
            (Env.cons ((g.coeff : ZMod (sortMod ms Γ[g.arg])) • A.get (refOfNat Γ g.arg harg)) A)
            rest
        · have h2 := admissibleGate_proj_parts ms Γ g hg h0 h1
          rw [dite_eq_right h1]
          intro ⟨R₁, R₂⟩
          let i : Fin ms.length := Γ[g.arg]
          let j : Fin ms.length := ⟨g.targetSort, h2.2.2⟩
          have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape = sortsOf (j :: Γ) := by
            simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h1, sortsOf, j]
          have hlbl : subModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
              (rowWord (sortModAt ms i.val) (sortKeyLenAt ks j.val) (projTableToWord ms ks R₁)
                ((labelToWord ms ks (A.get (refOfNat Γ g.arg h2.2.1))).getD
                  (sortKeyLenAt ks i.val) 0))
              (hashWordAt hash k ms ks (BitString.lowBits k idx) i.val
                (labelToWord ms ks (A.get (refOfNat Γ g.arg h2.2.1))) j.val) =
              labelToWord ms ks
                (BMR16.row R₁ (A.get (refOfNat Γ g.arg h2.2.1)).2 -
                  hashAt hash k ms ks (tweakAt k idx) i (A.get (refOfNat Γ g.arg h2.2.1)) j) := by
            rw [getD_labelToWord_colour, rowWord_projTableToWord, ← ofFn_tweakAt k idx,
              ← labelToWord_hashAt, ← labelToWord_sub]
          have hfold := foldl_admissibleGateStep_cons_of_eq ms Γ (j :: Γ) g gs hg
            (by simp [stepGateSorts, gateOutSort, h1, sortsOf, j])
          have hih := evalShapeState_buildGates hash k ms ks gs (idx + 1) (j :: Γ) outs
            (hfold ▸ hadm) (hfold ▸ houts) R₂ (Env.cons
              (BMR16.row R₁ (A.get (refOfNat Γ g.arg h2.2.1)).2 -
                hashAt hash k ms ks (tweakAt k idx) i (A.get (refOfNat Γ g.arg h2.2.1)) j) A) rest
          dsimp only [i, j] at hlbl
          simp only [evaluate, tablesToWord, List.cons_append, List.map_cons, List.foldl_cons,
            evalShapeStep, hstepSorts]
          simp only [evalShapeLabel, WordBMRGate.toShape, h2.1, le_refl,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
            List.headD_cons, List.tail_cons, sortsOf_getD Γ g.arg h2.2.1,
            getD_envLabelsToWord ms ks A g.arg h2.2.1]
          rw [hlbl]
          exact hih

/-- `simulateWith` encoded by `viewToWord` matches `evalShapeState` + `decodeWord`. -/
theorem viewToWord_simulateWith (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) (hadm : admissibleBMR k ms ch = true)
    (y : Env (Residue (sortMod ms)) (toTypedChallenge k ms ch hadm).outSorts)
    (A : Env (Label (sortMod ms) (sortKeyLen ks)) (toTypedChallenge k ms ch hadm).inSorts)
    (R : Tables (sortKeyLen ks) (toTypedChallenge k ms ch hadm).circuit) :
    let out := evalShapeState hash k ms ks ch.circuit.shape
      (tablesToWord ms ks (toTypedChallenge k ms ch hadm).circuit R) (envLabelsToWord ms ks A)
    viewToWord ms ks
        (simulateWith (hashAt hash k ms ks) (tweakAt k)
          (toTypedChallenge k ms ch hadm).circuit y A R) =
      ⟨tablesToWord ms ks (toTypedChallenge k ms ch hadm).circuit R, envLabelsToWord ms ks A,
        decodeWord ms ks out.1 out.2 (envResiduesToWord ms y)⟩ := by
  have hΓ := sortsOf_toTypedChallenge_inSorts k ms ch hadm
  dsimp only [toTypedChallenge] at y A R hΓ ⊢
  have hev := evalShapeState_buildGates hash k ms ks ch.circuit.gates 0 _ ch.circuit.outputs _ _
    R A []
  simp only [List.append_nil, hΓ] at hev
  simp only [viewToWord, simulateWith, evalShapeState, WordBMRCircuit.shape, BMRView.mk.injEq,
    true_and]
  rw [hev.1, hev.2]
  exact (decodeWord_eq_envResiduesToWord ms ks _ y).symm


end Cslib.Crypto.Garbling.BMR16
