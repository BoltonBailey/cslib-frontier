/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Switch.Oblivious
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.ZModPow2
public import CslibFrontier.Probability.BitString
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Arithmetic word labels, colour map, word arithmetic, and arithmetic CCR codec

Word-level representations of arithmetic switch-garbling labels in
`Fin (d + 1) → ZMod (2 ^ (b + 1))`, the coordinate-0 parity colour map `colOf`, modular
word-level ring/label arithmetic with polynomial-time certificates, and the word-channel oracle
codec `codec` for `CCR.Arithmetic.Query`.

## Main definitions

* `Cslib.Crypto.Garbling.Switch.colOf`: coordinate-0 parity colour map on arithmetic labels.
* `Cslib.Crypto.Garbling.Switch.switchLabelBits`,
  `Cslib.Crypto.Garbling.Switch.switchLabelOfWord`: bit-word encoding and decoding of labels.
* `Cslib.Crypto.Garbling.Switch.hashAt`: word hash lifted to arithmetic labels and natural tweaks.
* `Cslib.Crypto.Garbling.Switch.codec`: word-channel `OracleCodec` for `CCR.Arithmetic.Query`.
* `Cslib.Crypto.Garbling.Switch.encWireRef`, `Cslib.Crypto.Garbling.Switch.encTermList`:
  reusable encodings for wire references and affine term lists.

## Main results

* `Cslib.Crypto.Garbling.Switch.colOf_eq_one_iff`: bit `0` of `switchLabelBits` records `colOf`.
* `Cslib.Crypto.Garbling.Switch.codec_encodeQuery`,
  `Cslib.Crypto.Garbling.Switch.functionOracle_codec_encodeQuery`: wire format and oracle
  evaluation of `codec`.
* `Cslib.Crypto.Garbling.Switch.uniformList_map_switchLabelOfWord`: uniform bit-string rows decode
  to uniform arithmetic label vectors.
-/

public section

namespace Cslib.Crypto.Garbling.Switch

open Probability Turing.MultiTapeTM

/-! ### Arithmetic word labels, colour map, and word-channel codec -/

/-- Colour map on `Fin (d + 1) → ZMod (2 ^ (b + 1))`: parity of coordinate `0`. -/
@[expose] def colOf (b d : ℕ) :
    (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2 :=
  (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom (fun _ : Fin (d + 1) => ZMod (2 ^ (b + 1))) 0)

/-- Coordinate-1 vector always provides an offset of colour `1`. -/
instance nonemptyOffset (b d : ℕ) :
    Nonempty {Δ : Fin (d + 1) → ZMod (2 ^ (b + 1)) // colOf b d Δ = 1} :=
  ⟨⟨fun _ => 1, map_one (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2))⟩⟩

/-- Encoding abbreviation for wire references (`Sum.inl` input, `Sum.inr` internal). -/
abbrev encWireRef : (ℕ ⊕ ℕ) ↪ List Bool := encSum encUnary encUnary

/-- Encoding abbreviation for affine-gate `(wire, coeff)` term lists. -/
abbrev encTermList : List ((ℕ ⊕ ℕ) × ℕ) ↪ List Bool :=
  encList (encProd encWireRef encNat)

/-- Encode a ring element in `ZMod (2 ^ (b + 1))` as `b + 1` LSB-first bits. -/
@[expose] def ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) : List Bool :=
  BitString.lowBits (b + 1) x.val

private def wordNat (b : ℕ) (w : List Bool) : ℕ :=
  BitString.binaryValue (w.take (b + 1)).reverse

private def wordToRing (b : ℕ) (w : List Bool) : ZMod (2 ^ (b + 1)) :=
  BitString.equivZModPow2 (b + 1) (BitString.ofList (b + 1) w)

@[local grind =]
private theorem length_ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) :
    (ringWord b x).length = b + 1 := by
  simp [ringWord]

private theorem ringWord_eq_ofFn_symm (b : ℕ) (x : ZMod (2 ^ (b + 1))) :
    ringWord b x = List.ofFn ((BitString.equivZModPow2 (b + 1)).symm x) :=
  BitString.lowBits_eq_ofFn_equivFin_symm (b + 1) ⟨x.val, x.val_lt⟩

private theorem wordToRing_ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) :
    wordToRing b (ringWord b x) = x := by
  rw [wordToRing, ringWord_eq_ofFn_symm, BitString.ofList_ofFn, Equiv.apply_symm_apply]

private theorem ringWord_wordToRing (b : ℕ) {w : List Bool} (hw : w.length = b + 1) :
    ringWord b (wordToRing b w) = w := by
  rw [wordToRing, ringWord_eq_ofFn_symm, Equiv.symm_apply_apply, BitString.ofFn_ofList hw]

private theorem wordNat_eq_val_wordToRing (b : ℕ) (w : List Bool) :
    wordNat b w = (wordToRing b w).val := by
  have htake : List.ofFn (BitString.ofList (b + 1) w) =
      w.take (b + 1) ++ List.replicate (b + 1 - w.length) false := by
    refine List.ext_getElem (by grind) fun i hi _ => ?_
    rw [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem_append, List.length_take, List.getElem_replicate]
    split_ifs
    · simp [List.getElem?_eq_getElem (by omega : i < w.length)]
    · simp [List.getElem?_eq_none (by omega : w.length ≤ i)]
  rw [wordToRing, BitString.equivZModPow2, Equiv.coe_fn_mk,
    ZMod.val_natCast_of_lt (BitString.equivFin (b + 1) _).isLt, ← BitString.lsbValue_ofFn, htake,
    BitString.lsbValue_append, BitString.lsbValue_replicate_false, mul_zero, add_zero,
    BitString.lsbValue_eq_binaryValue_reverse, wordNat]

/-- Flatten a label `Fin (d + 1) → ZMod (2 ^ (b + 1))` into `(d + 1) * (b + 1)` bits. -/
@[expose] def switchLabelBits (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) : List Bool :=
  (List.ofFn fun i : Fin (d + 1) => BitString.lowBits (b + 1) (lbl i).val).flatten

/-- Decode a word of `(d + 1) * (b + 1)` bits (padded with `false` if short) to a label. -/
@[expose] def switchLabelOfWord (b d : ℕ) (w : List Bool) :
    Fin (d + 1) → ZMod (2 ^ (b + 1)) :=
  fun i => BitString.equivZModPow2 (b + 1)
    (BitString.ofList (b + 1) (BitString.listRow (b + 1) i.val w))

/-- Every encoded label word has length `(d + 1) * (b + 1)`. -/
@[simp, scoped grind =] theorem length_switchLabelBits (b d : ℕ)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    (switchLabelBits b d lbl).length = (d + 1) * (b + 1) := by
  simp only [switchLabelBits, List.length_flatten, List.map_ofFn, Function.comp_def,
    BitString.length_lowBits, List.sum_ofFn, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem listRow_switchLabelBits (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (i : Fin (d + 1)) :
    BitString.listRow (b + 1) i.val (switchLabelBits b d lbl) = ringWord b (lbl i) :=
  BitString.listRow_flatten_ofFn (fun j : Fin (d + 1) => ringWord b (lbl j))
    (fun j => length_ringWord b (lbl j)) i

/-- Decoding an encoded label recovers the label. -/
@[simp] theorem switchLabelOfWord_switchLabelBits (b d : ℕ)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    switchLabelOfWord b d (switchLabelBits b d lbl) = lbl := by
  funext i
  rw [switchLabelOfWord, listRow_switchLabelBits]
  exact wordToRing_ringWord b (lbl i)

private theorem switchLabelBits_injective (b d : ℕ) :
    Function.Injective (switchLabelBits b d) := fun x y h => by
  rw [← switchLabelOfWord_switchLabelBits b d x, ← switchLabelOfWord_switchLabelBits b d y, h]

/-- Re-encoding a `((d + 1) * (b + 1))`-bit word after `switchLabelOfWord` recovers the word. -/
theorem switchLabelBits_switchLabelOfWord (b d : ℕ) {w : List Bool}
    (hw : w.length = (d + 1) * (b + 1)) :
    switchLabelBits b d (switchLabelOfWord b d w) = w := by
  have hrow : (fun i : Fin (d + 1) =>
        BitString.lowBits (b + 1) (switchLabelOfWord b d w i).val) =
      fun i : Fin (d + 1) => BitString.listRow (b + 1) i.val w :=
    funext fun _ => ringWord_wordToRing b (BitString.length_listRow _ _ _)
  rw [switchLabelBits, hrow]
  simpa only [BitString.listRows, List.map_range_eq_ofFn] using
    BitString.flatten_listRows_of_length hw

private def labelEquiv (b d : ℕ) :
    (Fin (d + 1) → ZMod (2 ^ (b + 1))) ≃ BitString ((d + 1) * (b + 1)) where
  toFun lbl := BitString.ofList ((d + 1) * (b + 1)) (switchLabelBits b d lbl)
  invFun u := switchLabelOfWord b d (List.ofFn u)
  left_inv lbl := by
    dsimp only
    rw [BitString.ofFn_ofList (length_switchLabelBits b d lbl), switchLabelOfWord_switchLabelBits]
  right_inv u := by
    dsimp only
    rw [switchLabelBits_switchLabelOfWord b d (by rw [List.length_ofFn]), BitString.ofList_ofFn]

/-- Decoding `n` rows of a uniform bit string produces uniform arithmetic labels. -/
theorem uniformList_map_switchLabelOfWord (b d n : ℕ) :
    (BitString.uniformList (n * ((d + 1) * (b + 1)))).map
        (fun coins (i : Fin n) =>
          switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) =
      PMF.uniformOfFintype (Fin n → Fin (d + 1) → ZMod (2 ^ (b + 1))) := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin n)) (labelEquiv b d).symm
  have hcomp : (fun coins (i : Fin n) =>
      switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) =
      e ∘ fun word i => BitString.ofList ((d + 1) * (b + 1))
        (BitString.listRow ((d + 1) * (b + 1)) (Equiv.refl (Fin n) i) word) := by
    funext coins i
    simp only [e, Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
      Equiv.symm_mk, Equiv.coe_fn_mk, labelEquiv, id_eq]
    rw [BitString.ofFn_ofList (BitString.length_listRow _ _ _)]
  rw [hcomp, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv,
    ← PMF.map_id (PMF.uniformOfFintype _)]
  relabel_uniform e

/-- Slicing `coins` into `n` label-width rows agrees with re-encoding the decoded labels. -/
theorem listRow_toX_switchLabelBits (b d n : ℕ) (coins : List Bool) :
    BitString.listRows n ((d + 1) * (b + 1)) coins =
      List.ofFn fun i : Fin n =>
        switchLabelBits b d
          (switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [BitString.listRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact (switchLabelBits_switchLabelOfWord b d (BitString.length_listRow _ _ _)).symm

/-- Colour bit of a label word: bit `0` encodes `colOf b d lbl = 1`. -/
theorem colOf_eq_one_iff (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    decide (colOf b d lbl = 1) = (switchLabelBits b d lbl).getD 0 false := by
  have h0 : (switchLabelBits b d lbl).getD 0 false = (lbl 0).val.testBit 0 := by
    have hr := BitString.getD_listRow (width := b + 1) (row := 0)
      (word := switchLabelBits b d lbl) (Nat.succ_pos b)
    have hrow : BitString.listRow (b + 1) 0 (switchLabelBits b d lbl) = ringWord b (lbl 0) :=
      listRow_switchLabelBits b d lbl 0
    simp only [Nat.zero_mul, Nat.zero_add, hrow] at hr
    rw [← hr, ringWord, BitString.lowBits_eq_ofFn]
    simp [List.getD_eq_getElem?_getD]
  have hval : (colOf b d lbl).val = (lbl 0).val % 2 := by
    simp only [colOf, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Pi.evalAddMonoidHom_apply]
    conv_lhs => rw [← ZMod.natCast_zmod_val (lbl 0), map_natCast, ZMod.val_natCast]
  rw [h0, Nat.testBit_zero]
  simp only [← (ZMod.val_injective 2).eq_iff, hval, ZMod.val_one]

/-- Flipping `colOf b d lbl` corresponds to negating bit `0` of `switchLabelBits b d lbl`. -/
theorem colOf_add_one_eq_not (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    decide (colOf b d lbl + 1 = 1) = !(switchLabelBits b d lbl).getD 0 false := by
  rw [← colOf_eq_one_iff b d lbl]
  generalize colOf b d lbl = c
  fin_cases c <;> decide

/-- Hash family at `(b, d)` on labels `Fin (d + 1) → ZMod (2 ^ (b + 1))` and tweaks `t : ℕ`,
hashing the `(d + 1) * (b + 1)`-bit label word with `encNat t`. -/
@[expose] def hashAt (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) (t : ℕ) :
    Fin (d + 1) → ZMod (2 ^ (b + 1)) :=
  switchLabelOfWord b d (hash (switchLabelBits b d lbl) (encNat t))

private def codecDecodeQuery (b d : ℕ) :
    Unit × List Bool →
      Option (CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))))
  | ((), word) =>
    let lblLen := (d + 1) * (b + 1)
    let hdrLen := lblLen + (b + 1)
    if hdrLen ≤ word.length ∧ encNat (ofBits (word.drop hdrLen)) = word.drop hdrLen then
      some ⟨switchLabelOfWord b d (word.take lblLen),
        ofBits (word.drop hdrLen),
        wordToRing b ((word.drop lblLen).take (b + 1))⟩
    else none

private theorem drop_hdr_append {b d : ℕ} {lbl shift rest : List Bool}
    (hl : lbl.length = (d + 1) * (b + 1)) (hs : shift.length = b + 1) :
    (lbl ++ shift ++ rest).drop ((d + 1) * (b + 1) + (b + 1)) = rest :=
  List.drop_left' (by grind)

private theorem codec_decodeQuery_eq_some_iff (b d : ℕ) :
    ∀ (raw : Unit × List Bool)
      (q : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1)))),
      codecDecodeQuery b d raw = some q ↔
        ((), switchLabelBits b d q.label ++ ringWord b q.shift ++ encNat q.tweak) = raw := by
  rintro ⟨⟨⟩, word⟩ ⟨lbl, tweak, shift⟩
  dsimp only [codecDecodeQuery]
  set lblLen := (d + 1) * (b + 1)
  set hdrLen := lblLen + (b + 1)
  by_cases hcond : hdrLen ≤ word.length ∧ encNat (ofBits (word.drop hdrLen)) = word.drop hdrLen
  · simp only [hcond, ↓reduceIte, Option.some.injEq, CCR.Arithmetic.Query.mk.injEq,
      Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      rw [switchLabelBits_switchLabelOfWord b d (by grind),
        ringWord_wordToRing b (by grind), hcond.2, List.append_assoc,
        show word.drop hdrLen = (word.drop lblLen).drop (b + 1) by
          dsimp only [hdrLen]
          rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop, List.take_append_drop]
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [List.append_assoc, List.take_left' (length_switchLabelBits b d lbl),
          switchLabelOfWord_switchLabelBits]
      · rw [drop_hdr_append (length_switchLabelBits b d lbl) (length_ringWord b shift)]
        exact Decoder.nat.decode_enc tweak
      · rw [List.append_assoc, List.drop_left' (length_switchLabelBits b d lbl),
          List.take_left' (length_ringWord b shift), wordToRing_ringWord]
  · simp only [hcond, ↓reduceIte, reduceCtorEq, false_iff, Prod.mk.injEq, true_and]
    rintro rfl
    have hdrop := drop_hdr_append (rest := encNat tweak)
      (length_switchLabelBits b d lbl) (length_ringWord b shift)
    have hdec : ofBits (encNat tweak) = tweak := Decoder.nat.decode_enc tweak
    exact hcond ⟨by grind, by
      change encNat (ofBits ((switchLabelBits b d lbl ++ ringWord b shift ++ encNat tweak).drop
        ((d + 1) * (b + 1) + (b + 1)))) = _
      rw [hdrop, hdec]⟩

/-- Word-channel codec for `CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1)))
(ZMod (2 ^ (b + 1)))`: fixed-width label and shift words followed by canonical `encNat tweak`. -/
def codec (b d : ℕ) :
    OracleCodec Unit
      (CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))))
      fun _ => Fin (d + 1) → ZMod (2 ^ (b + 1)) where
  encodeQuery q :=
    ((), switchLabelBits b d q.label ++ ringWord b q.shift ++ encNat q.tweak)
  decodeQuery := codecDecodeQuery b d
  decodeQuery_eq_some_iff := codec_decodeQuery_eq_some_iff b d
  encodeReply _ := ⟨switchLabelBits b d, switchLabelBits_injective b d⟩

/-- Tweak-indicator cost on word-channel requests for tweak `t`. -/
def tweakCost (b d t : ℕ) (request : Unit × List Bool) : ℕ :=
  let hdrLen := (d + 1) * (b + 1) + (b + 1)
  if hdrLen ≤ request.2.length ∧ request.2.drop hdrLen = encNat t then 1 else 0

/-- A fixed-width label prefix, `(b + 1)`-bit shift word, and `encNat idx` has tweak cost `1`
iff `idx = t`. -/
@[scoped grind =] theorem tweakCost_hdr_append {b d idx t : ℕ} {lbl shift : List Bool}
    (hl : lbl.length = (d + 1) * (b + 1)) (hs : shift.length = b + 1) :
    tweakCost b d t ((), lbl ++ shift ++ encNat idx) = if idx = t then 1 else 0 := by
  have hlen : (d + 1) * (b + 1) + (b + 1) ≤ (lbl ++ shift ++ encNat idx).length := by grind
  simp only [tweakCost, hlen, true_and, drop_hdr_append hl hs, EmbeddingLike.apply_eq_iff_eq]

/-- Word-channel tweak cost dominates the typed tweak indicator on encoded queries. -/
theorem tweakCost_encodeQuery (b d t : ℕ)
    (q : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1)))) :
    (if q.tweak = t then 1 else 0) ≤ tweakCost b d t ((codec b d).encodeQuery q) := by
  change (if q.tweak = t then 1 else 0) ≤
    tweakCost b d t ((), switchLabelBits b d q.label ++ ringWord b q.shift ++ encNat q.tweak)
  grind

/-- Wire representation of an arithmetic CCR query under `codec b d`. -/
theorem codec_encodeQuery (b d : ℕ)
    (q : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1)))) :
    (codec b d).encodeQuery q =
      ((), switchLabelBits b d q.label ++ BitString.lowBits (b + 1) q.shift.val ++
        encNat q.tweak) := by
  rfl

/-- Function oracle of a typed arithmetic oracle answers an encoded query with the label bits of the
sampled reply. -/
theorem functionOracle_codec_encodeQuery {b d : ℕ}
    (O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1))))
    (q : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1)))) :
    (codec b d).functionOracle O ((codec b d).encodeQuery q) = switchLabelBits b d <$> O q := by
  rw [OracleCodec.functionOracle_encodeQuery]
  rfl

/-! ### Modular word arithmetic on labels -/

private def ringAddWord (b : ℕ) (x y : List Bool) : List Bool :=
  BitString.lowBits (b + 1) (wordNat b x + wordNat b y)

/-- Subtract two `(b + 1)`-bit ring words modulo `2 ^ (b + 1)`. -/
def ringSubWord (b : ℕ) (x y : List Bool) : List Bool :=
  BitString.lowBits (b + 1) (2 ^ (b + 1) + wordNat b x - wordNat b y)

private def ringSmulWord (b c : ℕ) (x : List Bool) : List Bool :=
  BitString.lowBits (b + 1) (c * wordNat b x)

/-- Zero label word of `(d + 1) * (b + 1)` `false` bits. -/
def labelZeroWord (b d : ℕ) : List Bool :=
  List.replicate ((d + 1) * (b + 1)) false

/-- Read the label word of wire `w` from a flat table of `n` input and `N` internal labels. -/
@[expose] def labelGet (n : ℕ) (labels : List (List Bool)) (w : ℕ ⊕ ℕ) : List Bool :=
  w.elim (fun i => labels.getD i []) (fun j => labels.getD (n + j) [])

/-- Update internal wire `y` in a flat label table starting after `n` input wires. -/
@[expose] def setLabel (n : ℕ) (labels : List (List Bool)) (y : ℕ) (lbl : List Bool) :
    List (List Bool) :=
  labels.set (n + y) lbl

/-- Pad or truncate a bit word `bs` to exact width `w` with trailing `false` bits. -/
def padWord (w : ℕ) (bs : List Bool) : List Bool :=
  bs.take w ++ List.replicate (w - bs.length) false

private def labelBinWord (op : ℕ → List Bool → List Bool → List Bool)
    (b d : ℕ) (x y : List Bool) : List Bool :=
  ((List.range (d + 1)).map fun i =>
    op b (BitString.listRow (b + 1) i x) (BitString.listRow (b + 1) i y)).flatten

/-- Coordinatewise addition of label words modulo `2 ^ (b + 1)`. -/
def labelAddWord (b d : ℕ) (x y : List Bool) : List Bool :=
  labelBinWord ringAddWord b d x y

/-- Coordinatewise subtraction of label words modulo `2 ^ (b + 1)`. -/
def labelSubWord (b d : ℕ) (x y : List Bool) : List Bool :=
  labelBinWord ringSubWord b d x y

/-- Coordinatewise scalar multiplication of a label word modulo `2 ^ (b + 1)`. -/
def labelSmulWord (b d c : ℕ) (x : List Bool) : List Bool :=
  ((List.range (d + 1)).map fun i => ringSmulWord b c (BitString.listRow (b + 1) i x)).flatten

/-- Fold an affine linear combination of label words modulo `2 ^ (b + 1)`. -/
@[expose] def labelTermSumWord (b d n : ℕ) (labels : List (List Bool))
    (terms : List ((ℕ ⊕ ℕ) × ℕ)) : List Bool :=
  terms.foldl
    (fun acc p => labelAddWord b d acc (labelSmulWord b d p.2 (labelGet n labels p.1)))
    (labelZeroWord b d)

private theorem length_ringAddWord (b : ℕ) (x y : List Bool) :
    (ringAddWord b x y).length = b + 1 := by
  simp [ringAddWord]

/-- `ringSubWord` produces `b + 1` bits. -/
@[simp, scoped grind =] theorem length_ringSubWord (b : ℕ) (x y : List Bool) :
    (ringSubWord b x y).length = b + 1 := by
  simp [ringSubWord]

/-- `labelZeroWord` has length `(d + 1) * (b + 1)`. -/
@[simp, scoped grind =] theorem length_labelZeroWord (b d : ℕ) :
    (labelZeroWord b d).length = (d + 1) * (b + 1) := by
  simp [labelZeroWord]

/-- `setLabel` preserves the length of the label table. -/
@[simp, scoped grind =] theorem length_setLabel (n : ℕ) (labels : List (List Bool))
    (y : ℕ) (lbl : List Bool) :
    (setLabel n labels y lbl).length = labels.length := by
  simp [setLabel]

/-- `padWord w bs` always has length `w`. -/
@[simp, scoped grind =] theorem length_padWord (w : ℕ) (bs : List Bool) :
    (padWord w bs).length = w := by
  simp only [padWord, List.length_append, List.length_take, List.length_replicate]
  omega

/-- `padWord w bs` is the identity when `bs.length = w`. -/
@[simp] theorem padWord_eq_self {w : ℕ} {bs : List Bool} (h : bs.length = w) :
    padWord w bs = bs := by
  simp [padWord, h]

private theorem length_flatten_map_range (b d : ℕ) (f : ℕ → List Bool)
    (hf : ∀ i, (f i).length = b + 1) :
    ((List.range (d + 1)).map f).flatten.length = (d + 1) * (b + 1) := by
  rw [List.map_range_eq_ofFn]
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, hf, List.sum_ofFn,
    Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- `labelAddWord` produces `(d + 1) * (b + 1)` bits. -/
@[simp, scoped grind =] theorem length_labelAddWord (b d : ℕ) (x y : List Bool) :
    (labelAddWord b d x y).length = (d + 1) * (b + 1) :=
  length_flatten_map_range b d _ fun _ => length_ringAddWord b _ _

/-- `labelSubWord` produces `(d + 1) * (b + 1)` bits. -/
@[simp, scoped grind =] theorem length_labelSubWord (b d : ℕ) (x y : List Bool) :
    (labelSubWord b d x y).length = (d + 1) * (b + 1) :=
  length_flatten_map_range b d _ fun _ => length_ringSubWord b _ _

/-- `labelTermSumWord` produces `(d + 1) * (b + 1)` bits. -/
@[simp, scoped grind =] theorem length_labelTermSumWord (b d n : ℕ) (labels : List (List Bool))
    (terms : List ((ℕ ⊕ ℕ) × ℕ)) :
    (labelTermSumWord b d n labels terms).length = (d + 1) * (b + 1) := by
  unfold labelTermSumWord
  refine List.foldlRecOn terms _ (motive := fun acc : List Bool => acc.length = (d + 1) * (b + 1))
    ?_ fun _ _ _ _ => by grind
  grind

private theorem wordNat_ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) :
    wordNat b (ringWord b x) = x.val := by
  rw [wordNat_eq_val_wordToRing, wordToRing_ringWord]

/-- Low `b + 1` bits of any natural casting to `z` coincide with `ringWord b z`. -/
theorem lowBits_eq_ringWord_of_cast_eq {b v : ℕ} {z : ZMod (2 ^ (b + 1))}
    (h : (v : ZMod (2 ^ (b + 1))) = z) :
    BitString.lowBits (b + 1) v = ringWord b z := by
  rw [← BitString.lowBits_mod_two_pow, ringWord, ← ZMod.val_natCast, h]

private theorem ringAddWord_ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) (w : List Bool) :
    ringAddWord b (ringWord b x) w = ringWord b (x + wordToRing b w) := by
  apply lowBits_eq_ringWord_of_cast_eq
  rw [Nat.cast_add, wordNat_ringWord, ZMod.natCast_zmod_val, wordNat_eq_val_wordToRing,
    ZMod.natCast_zmod_val]

/-- Word subtraction on encoded ring elements agrees with ring subtraction. -/
theorem ringSubWord_ringWord (b : ℕ) (x y : ZMod (2 ^ (b + 1))) :
    ringSubWord b (ringWord b x) (ringWord b y) = ringWord b (x - y) := by
  apply lowBits_eq_ringWord_of_cast_eq
  rw [wordNat_ringWord, wordNat_ringWord,
    Nat.cast_sub ((ZMod.val_lt y).le.trans (Nat.le_add_right _ _)),
    Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem ringSmulWord_ringWord (b c : ℕ) (x : ZMod (2 ^ (b + 1))) :
    ringSmulWord b c (ringWord b x) = ringWord b ((c : ZMod (2 ^ (b + 1))) * x) := by
  apply lowBits_eq_ringWord_of_cast_eq
  rw [Nat.cast_mul, wordNat_ringWord, ZMod.natCast_zmod_val]

/-- `labelZeroWord` encodes the zero label. -/
theorem labelZeroWord_eq_switchLabelBits (b d : ℕ) :
    labelZeroWord b d = switchLabelBits b d 0 := by
  have hzero : BitString.lowBits (b + 1) 0 = List.replicate (b + 1) false :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [BitString.lowBits]
  simp only [switchLabelBits, Pi.zero_apply, ZMod.val_zero, hzero, List.ofFn_const,
    List.flatten_replicate_replicate, labelZeroWord]

private theorem flatten_map_range_eq_switchLabelBits {b d : ℕ} (f : ℕ → List Bool)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) (h : ∀ i : Fin (d + 1), f i.val = ringWord b (lbl i)) :
    ((List.range (d + 1)).map f).flatten = switchLabelBits b d lbl := by
  rw [List.map_range_eq_ofFn, switchLabelBits]
  exact congrArg List.flatten (congrArg List.ofFn (funext h))

/-- Adding a label word and an arbitrary word corresponds to adding decoded labels. -/
theorem labelAddWord_switchLabelBits (b d : ℕ) (lbl₁ : Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (w : List Bool) :
    labelAddWord b d (switchLabelBits b d lbl₁) w =
      switchLabelBits b d (lbl₁ + switchLabelOfWord b d w) :=
  flatten_map_range_eq_switchLabelBits _ _ fun i => by
    rw [listRow_switchLabelBits]
    exact ringAddWord_ringWord b (lbl₁ i) _

/-- Subtracting two encoded label words corresponds to label subtraction. -/
theorem labelSubWord_switchLabelBits (b d : ℕ)
    (lbl₁ lbl₂ : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    labelSubWord b d (switchLabelBits b d lbl₁) (switchLabelBits b d lbl₂) =
      switchLabelBits b d (lbl₁ - lbl₂) :=
  flatten_map_range_eq_switchLabelBits _ _ fun i => by
    rw [listRow_switchLabelBits, listRow_switchLabelBits]
    exact ringSubWord_ringWord b (lbl₁ i) (lbl₂ i)

/-- Scalar-multiplying an encoded label word corresponds to scalar multiplication of labels. -/
theorem labelSmulWord_switchLabelBits (b d c : ℕ)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    labelSmulWord b d c (switchLabelBits b d lbl) =
      switchLabelBits b d ((c : ZMod (2 ^ (b + 1))) • lbl) :=
  flatten_map_range_eq_switchLabelBits _ _ fun i => by
    rw [listRow_switchLabelBits]
    exact ringSmulWord_ringWord b c (lbl i)

/-! ### Polynomial-time certificates for word arithmetic -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Eliminating a `ℕ ⊕ ℕ` wire reference with polynomial-time input and internal branches is
polynomial-time computable. -/
theorem wireRef_elim_polyTime {δ : Type} {encOut : δ ↪ List Bool}
    {w : γ → ℕ ⊕ ℕ} {left right : γ → ℕ → δ}
    (hw : ComputableInPolyTime w encIn encWireRef)
    (hl : ComputableInPolyTime (fun p : γ × ℕ => left p.1 p.2) (encProd encIn encUnary) encOut)
    (hr : ComputableInPolyTime (fun p : γ × ℕ => right p.1 p.2) (encProd encIn encUnary) encOut) :
    ComputableInPolyTime (fun a => (w a).elim (left a) (right a)) encIn encOut :=
  (ComputableInPolyTime.sumElimSnd hl hr).comp
    ((by fun_prop : ComputableInPolyTime id encIn encIn).prod hw)

@[local fun_prop]
private theorem wordNat_polyTime {b : γ → ℕ} {w : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => wordNat (b a) (w a)) encIn encNat := by
  unfold wordNat
  fun_prop

@[local fun_prop]
private theorem ringAddWord_polyTime {b : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => ringAddWord (b a) (x a) (y a)) encIn encBits := by
  unfold ringAddWord
  fun_prop

/-- `ringSubWord` is polynomial-time computable in its ring width and operands. -/
@[scoped fun_prop]
theorem ringSubWord_polyTime {b : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => ringSubWord (b a) (x a) (y a)) encIn encBits := by
  unfold ringSubWord
  polytime

@[local fun_prop]
private theorem ringSmulWord_polyTime {b c : γ → ℕ} {x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat) (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => ringSmulWord (b a) (c a) (x a)) encIn encBits := by
  unfold ringSmulWord
  fun_prop

/-- `labelZeroWord` is polynomial-time computable in unary `(b, d)`. -/
@[scoped fun_prop]
theorem labelZeroWord_polyTime {b d : γ → ℕ}
    (hb : ComputableInPolyTime b encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => labelZeroWord (b a) (d a)) encIn encBits := by
  unfold labelZeroWord
  polytime

/-- `labelGet` is polynomial-time computable in input count, label table, and wire reference. -/
@[scoped fun_prop]
theorem labelGet_polyTime {n : γ → ℕ} {labels : γ → List (List Bool)} {w : γ → ℕ ⊕ ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime labels encIn (encList encBits))
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun a => labelGet (n a) (labels a) (w a)) encIn encBits := by
  unfold labelGet
  exact wireRef_elim_polyTime hw (by polytime) (by polytime)

/-- `setLabel` is polynomial-time computable in input count, label table, wire index, and label. -/
@[scoped fun_prop]
theorem setLabel_polyTime {n : γ → ℕ} {labels : γ → List (List Bool)}
    {y : γ → ℕ} {lbl : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime labels encIn (encList encBits))
    (hy : ComputableInPolyTime y encIn encUnary)
    (hlbl : ComputableInPolyTime lbl encIn encBits) :
    ComputableInPolyTime (fun a => setLabel (n a) (labels a) (y a) (lbl a))
      encIn (encList encBits) := by
  unfold setLabel
  polytime

/-- `padWord` is polynomial-time computable in unary width and bit word. -/
@[scoped fun_prop]
theorem padWord_polyTime {w : γ → ℕ} {bs : γ → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun a => padWord (w a) (bs a)) encIn encBits := by
  unfold padWord
  polytime

/-- `labelAddWord` is polynomial-time computable. -/
@[scoped fun_prop]
theorem labelAddWord_polyTime {b d : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => labelAddWord (b a) (d a) (x a) (y a)) encIn encBits := by
  unfold labelAddWord labelBinWord
  polytime

/-- `labelSubWord` is polynomial-time computable. -/
@[scoped fun_prop]
theorem labelSubWord_polyTime {b d : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => labelSubWord (b a) (d a) (x a) (y a)) encIn encBits := by
  unfold labelSubWord labelBinWord
  polytime

@[local fun_prop]
private theorem labelSmulWord_polyTime {b d c : γ → ℕ} {x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat) (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => labelSmulWord (b a) (d a) (c a) (x a)) encIn encBits := by
  unfold labelSmulWord
  polytime

private structure LabelSumCtx where
  b : ℕ
  d : ℕ
  numInputs : ℕ
  labels : List (List Bool)

private enc_structure encLabelSumCtx : LabelSumCtx where
  b : encUnary,
  d : encUnary,
  numInputs : encUnary,
  labels : (encList encBits)

/-- `labelTermSumWord` is polynomial-time computable. -/
@[scoped fun_prop]
theorem labelTermSumWord_polyTime {b d n : γ → ℕ} {labels : γ → List (List Bool)}
    {ts : γ → List ((ℕ ⊕ ℕ) × ℕ)}
    (hb : ComputableInPolyTime b encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime labels encIn (encList encBits))
    (hts : ComputableInPolyTime ts encIn encTermList) :
    ComputableInPolyTime (fun a => labelTermSumWord (b a) (d a) (n a) (labels a) (ts a))
      encIn encBits := by
  unfold labelTermSumWord
  refine ComputableInPolyTime.foldlWith_inv (encIn := encIn) (encP := encLabelSumCtx)
    (encA := encProd encWireRef encNat) (encB := encBits)
    (par := fun a => ⟨b a, d a, n a, labels a⟩) (list := ts)
    (init := fun a => labelZeroWord (b a) (d a))
    (step := fun ctx acc t =>
      labelAddWord ctx.b ctx.d acc
        (labelSmulWord ctx.b ctx.d t.2 (labelGet ctx.numInputs ctx.labels t.1)))
    (inv := fun a acc => acc.length = (d a + 1) * (b a + 1))
    (encLabelSumCtx_mk_polyTime hb hd hn hl) hts (by fun_prop) (by fun_prop)
    (fun _ => by grind) (fun _ _ _ _ _ => by grind)
    (size := fun a => (d a + 1) * (b a + 1))
    (by growth_poly [hb, hd]) (fun _ _ hacc => by enc_len [hacc])

end PolyTime

end Cslib.Crypto.Garbling.Switch
