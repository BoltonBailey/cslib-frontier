/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Switch.Oblivious
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.ZModPow2
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.Rows
import Batteries.Data.List.Lemmas
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Asymptotic control-bit-conditioned security for garbled switch systems

This module lifts the per-instance control-bit-conditioned CCR reduction
`Cslib.Crypto.Garbling.Switch.reduction` of
`CslibFrontier.Crypto.Primitives.Garbling.Switch.Oblivious` to an asymptotic uniform strict PPT
simulator `switchSimWord`, a uniform strict oracle-PPT reduction `switchReduction`, and a
family security theorem under a novel asymptotic arithmetic CCR assumption.

At security parameter `k` with polynomial-time ring width `b = ringBits k` and label dimension
`d = labelDims k`, labels live in `Fin (d + 1) → ZMod (2 ^ (b + 1))`, represented on words as
`(d + 1) * (b + 1)` bits (`switchLabelBits`, `switchLabelOfWord`), with coordinate-0 parity as the
colour map (`colOf`). A two-stage adversary `B` chooses a `SwitchChallenge` carrying a switch
system `S`, input `x`, and internal assignment `σ`. An admissible challenge (`admissibleSwitch`) is
guaranteed to decode to a well-formed `SwitchSystem` and a satisfying assignment `σ`.

The reduction `switchReduction` talks through `codec b d` (which encodes arithmetic CCR queries
`(label, tweak, shift)` as fixed-width label and shift words followed by binary `encNat tweak`).
Because arbitrary gate indices `tweak : ℕ` are supported without truncation, the identity
`eval_run_switchReduction` and advantage equality `switchControlSimAdvantage_eq` hold at every
parameter `k : ℕ`, with no size cutoff. Under `ArithmeticCCR ringBits labelDims hash`, every
PPT adversary has negligible advantage against `switchSimWord`. This establishes asymptotic
control-bit-conditioned security via the two-stage PPT challenge interface (`SwitchAdversary`,
`SwitchControlSimSecure`); reaching full [Heath2024] Theorem 4 obliviousness (#5293) additionally
requires randomized oblivious switch systems whose control-bit distribution is statistically
independent of the inputs. Nontrivial security under `ArithmeticCCR` requires super-logarithmic
label width `(labelDims k + 1) * (ringBits k + 1) ∈ ω(log k)` (at constant or `O(log k)`
schedules only `2 ^ ((labelDims k + 1) * (ringBits k + 1))` offsets `Δ` exist—at `ringBits k =
labelDims k = 0` only `Δ = fun _ => 1` has parity `1`—so constant-schedule instantiations hold
vacuously). Moreover, `admissibleSwitch` is verified for soundness (`toSystem` succeeds with a
well-formed satisfying system whenever `admissibleSwitch = true`; malformed or unreduced challenges
branch to `none` in the experiments, which suffices for security over arbitrary adversaries).

## Main definitions

* `Cslib.Crypto.Garbling.Switch.ArithmeticCCR`: novel asymptotic arithmetic circular correlation
  robustness over `ZMod (2 ^ (ringBits k + 1))` and
  `Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))`.
* `Cslib.Crypto.Garbling.Switch.WordSwitchGate`, `Cslib.Crypto.Garbling.Switch.SwitchChallenge`,
  `Cslib.Crypto.Garbling.Switch.SwitchSimInput`, `Cslib.Crypto.Garbling.Switch.WordSwitchView`,
  `Cslib.Crypto.Garbling.Switch.SwitchAdversary`: word-level ASTs, encodings, and two-stage
  adversary type for switch systems, challenges, simulator inputs, and views.
* `Cslib.Crypto.Garbling.Switch.switchSimWord`: PPT control-bit-conditioned word simulator.
* `Cslib.Crypto.Garbling.Switch.switchReduction`: certified oracle-PPT CCR reduction.
* `Cslib.Crypto.Garbling.Switch.SwitchControlSimSecure`: asymptotic control-bit-conditioned
  security predicate.

## Main results

* `Cslib.Crypto.Garbling.Switch.isPPTOn_switchSimWord`: `switchSimWord` is uniform strict PPT.
* `Cslib.Crypto.Garbling.Switch.isTweakUnique_switchReduction`: `switchReduction` asks each tweak
  at most once at every level `k`.
* `Cslib.Crypto.Garbling.Switch.isOraclePPT_switchReduction`: `switchReduction` is uniform strict
  oracle PPT.
* `Cslib.Crypto.Garbling.Switch.eval_run_switchReduction`: `switchReduction` runs `Switch.reduction`
  against every typed arithmetic CCR oracle `O`.
* `Cslib.Crypto.Garbling.Switch.switchControlSimAdvantage_eq`: exact equality between real/sim
  word distinguishing advantage and finite `CCR.Arithmetic.advantage` of `switchReduction`.
* `Cslib.Crypto.Garbling.Switch.ArithmeticCCR.negligible_switchControlSimAdvantage`,
  `Cslib.Crypto.Garbling.Switch.ArithmeticCCR.switchControlSimSecure`: asymptotic security under
  `ArithmeticCCR`.

## References

* [D. Heath, *Efficient Arithmetic in Garbled Circuits*][Heath2024]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling.Switch

open Probability Turing.MultiTapeTM

/-! ### Arithmetic word labels, colour map, and arithmetic CCR codec -/

section ArithmeticCodec

/-- Colour map on `Fin (d + 1) → ZMod (2 ^ (b + 1))`: parity of coordinate `0`. -/
@[expose] def colOf (b d : ℕ) :
    (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2 :=
  (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom (fun _ : Fin (d + 1) => ZMod (2 ^ (b + 1))) 0)

/-- Coordinate-1 vector always provides an offset of colour `1`. -/
instance nonemptyOffset (b d : ℕ) :
    Nonempty {Δ : Fin (d + 1) → ZMod (2 ^ (b + 1)) // colOf b d Δ = 1} :=
  ⟨⟨fun _ => 1, map_one (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2))⟩⟩

private def wordNat (b : ℕ) (w : List Bool) : ℕ :=
  BitString.binaryValue (w.take (b + 1)).reverse

private def ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) : List Bool :=
  BitString.lowBits (b + 1) x.val

private def wordToRing (b : ℕ) (w : List Bool) : ZMod (2 ^ (b + 1)) :=
  BitString.equivZModPow2 (b + 1) (BitString.ofList (b + 1) w)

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
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    rw [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem_append, List.length_take, List.getElem_replicate]
    split_ifs with h1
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

@[simp] theorem length_switchLabelBits (b d : ℕ)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    (switchLabelBits b d lbl).length = (d + 1) * (b + 1) := by
  simp only [switchLabelBits, List.length_flatten, List.map_ofFn, Function.comp_def,
    BitString.length_lowBits, List.sum_ofFn, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem listRow_switchLabelBits (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (i : Fin (d + 1)) :
    BitString.listRow (b + 1) i.val (switchLabelBits b d lbl) = ringWord b (lbl i) :=
  BitString.listRow_flatten_ofFn (fun j : Fin (d + 1) => ringWord b (lbl j))
    (fun j => length_ringWord b (lbl j)) i

private theorem switchLabelOfWord_switchLabelBits (b d : ℕ)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    switchLabelOfWord b d (switchLabelBits b d lbl) = lbl := by
  funext i
  rw [switchLabelOfWord, listRow_switchLabelBits]
  exact wordToRing_ringWord b (lbl i)

private theorem switchLabelBits_injective (b d : ℕ) :
    Function.Injective (switchLabelBits b d) := fun x y h => by
  rw [← switchLabelOfWord_switchLabelBits b d x, ← switchLabelOfWord_switchLabelBits b d y, h]

private theorem switchLabelBits_switchLabelOfWord (b d : ℕ) {w : List Bool}
    (hw : w.length = (d + 1) * (b + 1)) :
    switchLabelBits b d (switchLabelOfWord b d w) = w := by
  have hrow : (fun i : Fin (d + 1) =>
        BitString.lowBits (b + 1) (switchLabelOfWord b d w i).val) =
      fun i : Fin (d + 1) => BitString.listRow (b + 1) i.val w := by
    funext i
    exact ringWord_wordToRing b (BitString.length_listRow _ _ _)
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

private theorem uniformList_map_switchLabelOfWord (b d n : ℕ) :
    (BitString.uniformList (n * ((d + 1) * (b + 1)))).map
        (fun coins (i : Fin n) =>
          switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) =
      PMF.uniformOfFintype (Fin n → Fin (d + 1) → ZMod (2 ^ (b + 1))) := by
  have hcomp : (fun coins (i : Fin n) =>
      switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) =
      ((Equiv.arrowCongr (Equiv.refl (Fin n)) (labelEquiv b d).symm) : _ → _) ∘
        fun word i => BitString.ofList ((d + 1) * (b + 1))
          (BitString.listRow ((d + 1) * (b + 1)) (Equiv.refl (Fin n) i) word) := by
    funext coins i
    rw [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl]
    change switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins) =
      switchLabelOfWord b d (List.ofFn (BitString.ofList ((d + 1) * (b + 1))
        (BitString.listRow ((d + 1) * (b + 1)) i.val coins)))
    rw [BitString.ofFn_ofList (BitString.length_listRow _ _ _)]
  rw [hcomp, ← PMF.map_comp, BitString.uniformList_map_listRow_equiv]
  rw [← PMF.map_id (PMF.uniformOfFintype (Fin n → Fin (d + 1) → ZMod (2 ^ (b + 1))))]
  relabel_uniform (Equiv.arrowCongr (Equiv.refl (Fin n)) (labelEquiv b d).symm)

/-- Colour bit of a label word: bit `0` encodes `colOf b d lbl = 1`. -/
theorem colOf_eq_one_iff (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    decide (colOf b d lbl = 1) = (switchLabelBits b d lbl).getD 0 false := by
  have h0 : (switchLabelBits b d lbl).getD 0 false = (lbl 0).val.testBit 0 := by
    have hlt : 0 < b + 1 := Nat.succ_pos b
    have hr := BitString.getD_listRow (width := b + 1) (row := (0 : Fin (d + 1)).val)
      (word := switchLabelBits b d lbl) hlt
    have hrow : BitString.listRow (b + 1) 0 (switchLabelBits b d lbl) = ringWord b (lbl 0) := by
      simpa using listRow_switchLabelBits b d lbl 0
    simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, hrow] at hr
    rw [← hr, ringWord, BitString.lowBits_eq_ofFn]
    simp [List.getD_eq_getElem?_getD]
  rw [h0, Nat.testBit_zero]
  simp only [colOf, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, Pi.evalAddMonoidHom_apply]
  have hnat : ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2) (lbl 0) =
      ((lbl 0).val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (lbl 0), map_natCast]
  have hval : (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2) (lbl 0)).val =
      (lbl 0).val % 2 := by
    rw [hnat, ZMod.val_natCast]
  rcases Nat.mod_two_eq_zero_or_one (lbl 0).val with hmod | hmod
  · have hzero : ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2) (lbl 0) = 0 :=
      ZMod.val_injective 2 (by simpa [ZMod.val_zero] using hval.trans hmod)
    simp [hzero, hmod]
  · have hone : ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero b)) (ZMod 2) (lbl 0) = 1 :=
      ZMod.val_injective 2 (by simpa [ZMod.val_one] using hval.trans hmod)
    simp [hone, hmod]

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
      have hlen1 : (word.take lblLen).length = lblLen := by
        rw [List.length_take]; omega
      have hlen2 : ((word.drop lblLen).take (b + 1)).length = b + 1 := by
        rw [List.length_take, List.length_drop]; omega
      rw [switchLabelBits_switchLabelOfWord b d hlen1, ringWord_wordToRing b hlen2, hcond.2]
      have hdrop : (word.drop lblLen).take (b + 1) ++ word.drop hdrLen = word.drop lblLen := by
        have h1 : word.drop hdrLen = (word.drop lblLen).drop (b + 1) := by
          dsimp only [hdrLen]
          rw [List.drop_drop, Nat.add_comm]
        rw [h1, List.take_append_drop]
      rw [List.append_assoc, hdrop, List.take_append_drop]
    · rintro rfl
      have hlenL : (switchLabelBits b d lbl).length = lblLen := length_switchLabelBits b d lbl
      have hlenS : (ringWord b shift).length = b + 1 := length_ringWord b shift
      have hhdr : (switchLabelBits b d lbl ++ ringWord b shift).length = hdrLen := by
        simp [hdrLen, hlenL, hlenS]
      have hdrop1 : (switchLabelBits b d lbl ++ ringWord b shift ++ encNat tweak).drop lblLen =
          ringWord b shift ++ encNat tweak := by
        rw [List.append_assoc, List.drop_left' hlenL]
      have hdrop2 : (switchLabelBits b d lbl ++ ringWord b shift ++ encNat tweak).drop hdrLen =
          encNat tweak := by
        rw [List.drop_left' hhdr]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.append_assoc, List.take_left' hlenL, switchLabelOfWord_switchLabelBits]
      · rw [hdrop2]
        exact Decoder.nat.decode_enc tweak
      · rw [hdrop1, List.take_left' hlenS, wordToRing_ringWord]
  · simp only [hcond, ↓reduceIte, reduceCtorEq, false_iff, Prod.mk.injEq, true_and]
    rintro rfl
    have hlenL : (switchLabelBits b d lbl).length = lblLen := length_switchLabelBits b d lbl
    have hlenS : (ringWord b shift).length = b + 1 := length_ringWord b shift
    have hhdr : (switchLabelBits b d lbl ++ ringWord b shift).length = hdrLen := by
      simp [hdrLen, hlenL, hlenS]
    have hlenAll : hdrLen ≤
        (switchLabelBits b d lbl ++ ringWord b shift ++ encNat tweak).length := by
      simp [hdrLen, hlenL, hlenS]
    have hdrop : (switchLabelBits b d lbl ++ ringWord b shift ++ encNat tweak).drop hdrLen =
        encNat tweak := List.drop_left' hhdr
    have hdec : ofBits (encNat tweak) = tweak := Decoder.nat.decode_enc tweak
    exact hcond ⟨hlenAll, by rw [hdrop, hdec]⟩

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

private def tweakCost (b d t : ℕ) (request : Unit × List Bool) : ℕ :=
  let hdrLen := (d + 1) * (b + 1) + (b + 1)
  if hdrLen ≤ request.2.length ∧ request.2.drop hdrLen = encNat t then 1 else 0

private theorem tweakCost_encodeQuery (b d t : ℕ)
    (q : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1)))) :
    (if q.tweak = t then 1 else 0) ≤ tweakCost b d t ((codec b d).encodeQuery q) := by
  obtain ⟨lbl, t', shift⟩ := q
  dsimp only
  split_ifs with h
  · subst h
    have hlenL : (switchLabelBits b d lbl).length = (d + 1) * (b + 1) :=
      length_switchLabelBits b d lbl
    have hlenS : (ringWord b shift).length = b + 1 := length_ringWord b shift
    have hhdr : (switchLabelBits b d lbl ++ ringWord b shift).length =
        (d + 1) * (b + 1) + (b + 1) := by
      simp [hlenL, hlenS]
    have hlenAll : (d + 1) * (b + 1) + (b + 1) ≤
        (switchLabelBits b d lbl ++ ringWord b shift ++ encNat t').length := by
      simp [hlenL, hlenS]
    have hdrop : (switchLabelBits b d lbl ++ ringWord b shift ++ encNat t').drop
        ((d + 1) * (b + 1) + (b + 1)) = encNat t' := List.drop_left' hhdr
    have htweakCost : tweakCost b d t' ((codec b d).encodeQuery ⟨lbl, t', shift⟩) = 1 := by
      simp only [codec, tweakCost, hlenAll, hdrop, and_self, ↓reduceIte]
    rw [htweakCost]
  · exact Nat.zero_le _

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

end ArithmeticCodec

/-- **Arithmetic circular correlation robustness** over `ZMod (2 ^ (ringBits k + 1))` and
`Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))`, an assumption novel to this library
extending `CCR.Arithmetic` and adapting Boolean `CircularCorrelationRobust`
([ZahurRosulekEvans2015], §4.1) to arithmetic Free-XOR switch-system labels; neither direction is
implied by or proved from Boolean `CircularCorrelationRobust`. At level `k`, evaluating `hash` on
label words of `(labelDims k + 1) * (ringBits k + 1)` bits and binary tweaks `encNat t` gives an
arithmetic hash `hashAt (ringBits k) (labelDims k) hash` such that no tweak-unique uniform strict
oracle-PPT word distinguisher separates the keyed circular oracle
`(lbl, t, shift) ↦ H(lbl - Δ, t) + shift • Δ` (for uniform `Δ` with coordinate-0 parity `1`) from
fresh uniform random labels, except with negligible advantage.

Plausible whenever `hash` acts as a keyed tweakable circular-correlation-robust PRF on sufficiently
wide keys and `(labelDims k + 1) * (ringBits k + 1) ∈ ω(log k)`. When `(labelDims k + 1) *
(ringBits k + 1) = O(log k)` (for example constant schedules, and in particular `ringBits k =
labelDims k = 0` where only `Δ = fun _ => 1` has parity `1`), only `2 ^ ((labelDims k + 1) *
(ringBits k + 1))` offsets `Δ` exist, so a PPT adversary can test/recover `Δ` and `ArithmeticCCR`
fails cleanly (making downstream security theorems vacuous on constant schedules). -/
structure ArithmeticCCR (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop where
  /-- Ring bit-width schedule is polynomial-time in the unary security parameter. -/
  ringBits_polyTime : ComputableInPolyTime ringBits encUnary encUnary
  /-- Label dimension schedule is polynomial-time in the unary security parameter. -/
  labelDims_polyTime : ComputableInPolyTime labelDims encUnary encUnary
  /-- One deterministic machine evaluates `hash` on word inputs in polynomial time. -/
  polyTime : ComputableInPolyTime (fun (label, tweak) => hash label tweak)
    (encProd encBits encBits) encBits
  /-- At level `k`, the keyed arithmetic circular oracle and fresh uniform random labels, read
  through `codec (ringBits k) (labelDims k)`, are indistinguishable to every tweak-unique uniform
  strict oracle-PPT word distinguisher. -/
  secure : Game.Indistinguishable
    (fun W k => CCR.Arithmetic.realGame (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k))
      ((codec (ringBits k) (labelDims k)).adapt (W k [])))
    (fun W k => CCR.Arithmetic.idealGame ((codec (ringBits k) (labelDims k)).adapt (W k [])))
    (fun W : OracleDistinguisher => IsOraclePPT encBool W ∧
      ∀ k, CCR.Arithmetic.IsTweakUnique ((codec (ringBits k) (labelDims k)).adapt (W k [])))

/-! ### Word AST, admissibility checker, word simulator, and asymptotic experiments -/

/-- Encoding abbreviation for wire references (`Sum.inl` input, `Sum.inr` internal). -/
abbrev encWireRef : (ℕ ⊕ ℕ) ↪ List Bool := encSum encUnary encUnary

/-- An arithmetic switch-system gate over `ZMod (2 ^ (b + 1))`, represented with natural-number
coefficients and unary wire indices. -/
structure WordSwitchGate where
  /-- Gate kind tag: `0` for affine, `1` for switch, `2` for join. -/
  kind : ℕ
  /-- `(wire, coeff)` summands for an affine gate. -/
  terms : List ((ℕ ⊕ ℕ) × ℕ)
  /-- Constant bias for an affine gate. -/
  bias : ℕ
  /-- Source wire (`switch`) or left wire (`join`). -/
  src : ℕ ⊕ ℕ
  /-- Right wire (`join`). -/
  rhs : ℕ ⊕ ℕ
  /-- Output internal wire index (`affine`, `switch`). -/
  out : ℕ
  /-- Control wire (`switch`). -/
  ctrl : ℕ ⊕ ℕ
  deriving DecidableEq

/-- Default fallback gate (an empty affine gate writing wire `0`). -/
instance : Inhabited WordSwitchGate :=
  ⟨⟨0, [], 0, .inl 0, .inl 0, 0, .inl 0⟩⟩

/-- Construct an affine `WordSwitchGate`. -/
@[expose] def WordSwitchGate.affine (terms : List ((ℕ ⊕ ℕ) × ℕ)) (bias out : ℕ) :
    WordSwitchGate :=
  ⟨0, terms, bias, .inl 0, .inl 0, out, .inl 0⟩

/-- Construct a switch `WordSwitchGate`. -/
@[expose] def WordSwitchGate.switch (src : ℕ ⊕ ℕ) (out : ℕ) (ctrl : ℕ ⊕ ℕ) :
    WordSwitchGate :=
  ⟨1, [], 0, src, .inl 0, out, ctrl⟩

/-- Construct a join `WordSwitchGate`. -/
@[expose] def WordSwitchGate.join (left right : ℕ ⊕ ℕ) : WordSwitchGate :=
  ⟨2, [], 0, left, right, 0, .inl 0⟩

/-- Encoding for a `WordSwitchGate`, framing all fields in field order before `ctrl`. -/
enc_structure encWordSwitchGate : WordSwitchGate where
  kind : encUnary,
  terms : (encList (encProd encWireRef encNat)),
  bias : encNat,
  src : encWireRef,
  rhs : encWireRef,
  out : encUnary,
  ctrl : encWireRef

/-- An adversary's challenge tuple for control-bit-conditioned switch garbling: a switch system,
input values, and an internal assignment. -/
structure SwitchChallenge where
  /-- Number of input wires `n`. -/
  numInputs : ℕ
  /-- Number of output wires `m`. -/
  numOutputs : ℕ
  /-- Number of internal wires `N`. -/
  numInternal : ℕ
  /-- Gates of the switch system, in order. -/
  gates : List WordSwitchGate
  /-- Output wires (`numOutputs` entries). -/
  outputs : List (ℕ ⊕ ℕ)
  /-- Input values (`numInputs` entries, each `< 2 ^ (b + 1)`). -/
  input : List ℕ
  /-- Internal wire values (`numInternal` entries, each `< 2 ^ (b + 1)`). -/
  internal : List ℕ
  deriving DecidableEq

/-- Encoding for a `SwitchChallenge`, framing dimensions, gates, outputs, and wire values. -/
enc_structure encSwitchChallenge : SwitchChallenge where
  numInputs : encUnary,
  numOutputs : encUnary,
  numInternal : encUnary,
  gates : (encList encWordSwitchGate),
  outputs : (encList encWireRef),
  input : (encList encNat),
  internal : (encList encNat)

/-- Public skeleton and control bits supplied to a control-bit-conditioned simulator. -/
structure SwitchSimInput where
  /-- Number of input wires `n`. -/
  numInputs : ℕ
  /-- Number of internal wires `N`. -/
  numInternal : ℕ
  /-- Gates of the switch system, in order. -/
  gates : List WordSwitchGate
  /-- Input-dependent control bits, one per gate. -/
  controls : List Bool
  deriving DecidableEq

/-- Encoding for a `SwitchSimInput`, framing dimensions and gate list before `controls`. -/
enc_structure encSwitchSimInput : SwitchSimInput where
  numInputs : encUnary,
  numInternal : encUnary,
  gates : (encList encWordSwitchGate),
  controls : encBits

/-- Encoded material of one garbled gate: `none` for affine, `some (.inl bit)` for switch colour,
`some (.inr diffWord)` for join shift. -/
abbrev WordMaterial := Option (Bool ⊕ List Bool)

/-- Encoding for `WordMaterial`, kept named to avoid repeating compound combinators. -/
abbrev encWordMaterial : WordMaterial ↪ List Bool :=
  encSilentOption (encSum encBool encBits)

/-- Word-level view of a garbled switch system. -/
structure WordSwitchView where
  /-- Emitted gate materials in gate order. -/
  material : List WordMaterial
  /-- Garbled label words for the input wires. -/
  input : List (List Bool)
  deriving DecidableEq

/-- Encoding for a `WordSwitchView`, framing gate `material` before `input` labels. -/
enc_structure encWordSwitchView : WordSwitchView where
  material : (encList encWordMaterial),
  input : (encList encBits)

/-- Encode a typed `Material` entry as a `WordMaterial`. -/
@[expose] def wordMaterialOf (b d : ℕ) :
    Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) → WordMaterial
  | .none => none
  | .colour bit => some (.inl (decide (bit = 1)))
  | .shift diff => some (.inr (switchLabelBits b d diff))

/-- Encode a typed `SwitchView` as a `WordSwitchView`. -/
@[expose] def wordViewOf (b d : ℕ) {n : ℕ}
    (V : SwitchView (Fin (d + 1) → ZMod (2 ^ (b + 1))) n) : WordSwitchView :=
  ⟨V.material.map (wordMaterialOf b d), List.ofFn fun i => switchLabelBits b d (V.input i)⟩

/-- A two-stage adversary against control-bit-conditioned switch garbling. -/
abbrev SwitchAdversary (σ : Type) :=
  TwoStage Unit SwitchChallenge (Option WordSwitchView) Bool σ

/-! #### Decoding word challenges to typed switch systems and admissibility -/

private def wireValid (n N : ℕ) (w : ℕ ⊕ ℕ) : Bool :=
  w.elim (fun i => decide (i < n)) (fun j => decide (j < N))

private def wireDefined (n : ℕ) (defined : List Bool) (w : ℕ ⊕ ℕ) : Bool :=
  w.elim (fun i => decide (i < n)) (fun j => defined.getD j false)

private def wireValNat (input internal : List ℕ) (w : ℕ ⊕ ℕ) : ℕ :=
  w.elim (fun i => input.getD i 0) (fun j => internal.getD j 0)

private def wordTermSum (M : ℕ) (input internal : List ℕ)
    (terms : List ((ℕ ⊕ ℕ) × ℕ)) : ℕ :=
  terms.foldl (fun acc p => (acc + p.2 * wireValNat input internal p.1) % M) 0

private def stepAffineOk (b n N : ℕ) (input internal : List ℕ) (defBits : List Bool)
    (g : WordSwitchGate) : Bool :=
  let M := 2 ^ (b + 1)
  g.terms.all (fun p => wireDefined n defBits p.1 && decide (p.2 < M)) &&
    decide (g.bias < M) && decide (g.out < N) && !(defBits.getD g.out false) &&
    decide (internal.getD g.out 0 % M = (wordTermSum M input internal g.terms + g.bias) % M)

private def stepSwitchOk (b n N : ℕ) (input internal : List ℕ) (defBits : List Bool)
    (g : WordSwitchGate) : Bool :=
  let M := 2 ^ (b + 1)
  let cv := wireValNat input internal g.ctrl % M
  wireDefined n defBits g.src && wireDefined n defBits g.ctrl &&
    decide (g.out < N) && !(defBits.getD g.out false) &&
    (decide (cv = 0) || decide (cv = 1)) &&
    if decide (cv = 0) then
      decide (internal.getD g.out 0 % M = wireValNat input internal g.src % M)
    else true

private def stepJoinOk (b n : ℕ) (input internal : List ℕ) (defBits : List Bool)
    (g : WordSwitchGate) : Bool :=
  let M := 2 ^ (b + 1)
  wireDefined n defBits g.src && wireDefined n defBits g.rhs &&
    decide (wireValNat input internal g.src % M = wireValNat input internal g.rhs % M)

private def stepGateOk (b n N : ℕ) (input internal : List ℕ) (defBits : List Bool)
    (g : WordSwitchGate) : Bool :=
  if decide (g.kind = 0) then stepAffineOk b n N input internal defBits g
  else if decide (g.kind = 1) then stepSwitchOk b n N input internal defBits g
  else if decide (g.kind = 2) then stepJoinOk b n input internal defBits g
  else false

private def stepAdmissible (b n N : ℕ) (input internal : List ℕ)
    (st : Bool × List Bool) (g : WordSwitchGate) : Bool × List Bool :=
  if st.1 && stepGateOk b n N input internal st.2 g then
    (true, if decide (g.kind = 0) || decide (g.kind = 1) then st.2.set g.out true else st.2)
  else (false, st.2)

/-- Runtime admissibility predicate for a `SwitchChallenge` at ring bit-width `b`: dimensions and
output wire references match, every coordinate is canonically reduced (`< 2 ^ (b + 1)`), every
gate is well-placed with distinct outputs, and every gate holds modulo `2 ^ (b + 1)`. Verified for
soundness (`toSystem` succeeds with a well-formed satisfying system when `admissibleSwitch = true`;
malformed or unreduced challenges evaluate `guess state none`, so completeness is unneeded). -/
@[expose] def admissibleSwitch (b : ℕ) (ch : SwitchChallenge) : Bool :=
  let M := 2 ^ (b + 1)
  let n := ch.numInputs
  let N := ch.numInternal
  let inp := ch.input
  let int_ := ch.internal
  let wireVal (w : ℕ ⊕ ℕ) := w.elim (fun i => inp.getD i 0) (fun j => int_.getD j 0)
  let wireDef (defB : List Bool) (w : ℕ ⊕ ℕ) :=
    w.elim (fun i => decide (i < n)) (fun j => defB.getD j false)
  let stepGate (defB : List Bool) (g : WordSwitchGate) :=
    if decide (g.kind = 0) then
      let termSum := g.terms.foldl (fun acc p => (acc + p.2 * wireVal p.1) % M) 0
      g.terms.all (fun p => wireDef defB p.1 && decide (p.2 < M)) &&
        decide (g.bias < M) && decide (g.out < N) && !(defB.getD g.out false) &&
        decide (int_.getD g.out 0 % M = (termSum + g.bias) % M)
    else if decide (g.kind = 1) then
      let cv := wireVal g.ctrl % M
      wireDef defB g.src && wireDef defB g.ctrl &&
        decide (g.out < N) && !(defB.getD g.out false) &&
        (decide (cv = 0) || decide (cv = 1)) &&
        if decide (cv = 0) then
          decide (int_.getD g.out 0 % M = wireVal g.src % M)
        else true
    else if decide (g.kind = 2) then
      wireDef defB g.src && wireDef defB g.rhs &&
        decide (wireVal g.src % M = wireVal g.rhs % M)
    else false
  decide (inp.length = n) &&
    decide (int_.length = N) &&
    decide (ch.outputs.length = ch.numOutputs) &&
    inp.all (fun v => decide (v < M)) &&
    int_.all (fun v => decide (v < M)) &&
    ch.outputs.all (Sum.elim (fun i => decide (i < n)) (fun j => decide (j < N))) &&
    (ch.gates.foldl
      (fun (st : Bool × List Bool) g =>
        if st.1 && stepGate st.2 g then
          (true, if decide (g.kind = 0) || decide (g.kind = 1) then st.2.set g.out true else st.2)
        else (false, st.2))
      (true, List.replicate N false)).1

private def isOpenWord (b : ℕ) (input internal : List ℕ) (g : WordSwitchGate) : Bool :=
  if decide (g.kind = 1) then decide (0 < wireValNat input internal g.ctrl % 2 ^ (b + 1))
  else false

/-- Input-dependent control bits of a `SwitchChallenge` at ring bit-width `b`. -/
@[expose] def SwitchChallenge.controls (b : ℕ) (ch : SwitchChallenge) : List Bool :=
  ch.gates.map fun g =>
    if decide (g.kind = 1) then
      decide (0 < g.ctrl.elim (fun i => ch.input.getD i 0) (fun j => ch.internal.getD j 0) %
        2 ^ (b + 1))
    else false

/-- Simulator input extracted from a `SwitchChallenge`. -/
@[expose] def SwitchChallenge.toSimInput (b : ℕ) (ch : SwitchChallenge) : SwitchSimInput :=
  ⟨ch.numInputs, ch.numInternal, ch.gates, ch.controls b⟩

private def toWire? (n N : ℕ) : ℕ ⊕ ℕ → Option (Fin n ⊕ Fin N)
  | .inl i => if h : i < n then some (.inl ⟨i, h⟩) else none
  | .inr j => if h : j < N then some (.inr ⟨j, h⟩) else none

private def toGate? (b n N : ℕ) (g : WordSwitchGate) :
    Option (SwitchGate n N (ZMod (2 ^ (b + 1)))) :=
  if g.kind == 0 then
    (g.terms.mapM fun p => (toWire? n N p.1).map fun w' =>
        (w', (p.2 : ZMod (2 ^ (b + 1))))).bind fun terms =>
      if h : g.out < N then
        some (.affine terms (g.bias : ZMod (2 ^ (b + 1))) ⟨g.out, h⟩)
      else none
  else if g.kind == 1 then
    (toWire? n N g.src).bind fun src => (toWire? n N g.ctrl).bind fun ctrl =>
      if h : g.out < N then some (.switch src ⟨g.out, h⟩ ctrl) else none
  else if g.kind == 2 then
    (toWire? n N g.src).bind fun lhs => (toWire? n N g.rhs).map fun rhs => .join lhs rhs
  else none

/-- Typed switch system decoded from an admissible `SwitchChallenge`. -/
def toSystem (b : ℕ) (ch : SwitchChallenge) :
    Option (SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (b + 1)))) := do
  let gates ← ch.gates.mapM (toGate? b ch.numInputs ch.numInternal)
  let outs ← ch.outputs.mapM (toWire? ch.numInputs ch.numInternal)
  if hlen : outs.length = ch.numOutputs then
    return ⟨gates, fun i => outs[i.val]'(by omega)⟩
  else none

/-- Typed input `Fin ch.numInputs → ZMod (2 ^ (b + 1))` from `ch.input`. -/
@[expose] def SwitchChallenge.toInput (b : ℕ) (ch : SwitchChallenge) :
    Fin ch.numInputs → ZMod (2 ^ (b + 1)) :=
  fun i => (ch.input.getD i.val 0 : ZMod (2 ^ (b + 1)))

/-- Typed wire assignment `Fin ch.numInputs ⊕ Fin ch.numInternal → ZMod (2 ^ (b + 1))`
extending `ch.toInput` by `ch.internal`. -/
@[expose] def SwitchChallenge.toAssignment (b : ℕ) (ch : SwitchChallenge) :
    Fin ch.numInputs ⊕ Fin ch.numInternal → ZMod (2 ^ (b + 1)) :=
  Sum.elim (ch.toInput b) fun j => (ch.internal.getD j.val 0 : ZMod (2 ^ (b + 1)))

private abbrev rawAssign (b n N : ℕ) (inp int_ : List ℕ) :
    Fin n ⊕ Fin N → ZMod (2 ^ (b + 1)) :=
  Sum.elim (fun i => (inp.getD i.val 0 : ZMod (2 ^ (b + 1))))
    fun j => (int_.getD j.val 0 : ZMod (2 ^ (b + 1)))

private theorem foldl_stepAdmissible_false (b n N : ℕ) (inp int_ : List ℕ)
    (defB : List Bool) (gs : List WordSwitchGate) :
    (gs.foldl (stepAdmissible b n N inp int_) (false, defB)).1 = false := by
  induction gs generalizing defB with
  | nil => rfl
  | cons _ gs ih => simp [stepAdmissible, ih]

private theorem wireDefined_of_length {n N : ℕ} {defBits : List Bool}
    (hlen : defBits.length = N) {w : ℕ ⊕ ℕ} (hw : wireDefined n defBits w = true) :
    wireValid n N w = true ∧
      ∃ w', toWire? n N w = some w' ∧
        match w' with
        | .inl _ => True
        | .inr j => defBits.getD j.val false = true := by
  cases w with
  | inl i =>
    simp only [wireDefined, Sum.elim_inl, decide_eq_true_eq] at hw
    exact ⟨by simp [wireValid, hw], .inl ⟨i, hw⟩, by simp [toWire?, hw], trivial⟩
  | inr j =>
    have hj : j < defBits.length := by
      by_contra hge
      have hnone : defBits[j]? = none := List.getElem?_eq_none (by omega)
      simp [wireDefined, List.getD_eq_getElem?_getD, hnone] at hw
    have hjN : j < N := hlen ▸ hj
    exact ⟨by simp [wireValid, hjN], .inr ⟨j, hjN⟩, by simp [toWire?, hjN], hw⟩

private def setFromBits {n N : ℕ} (defBits : List Bool) : Set (Fin n ⊕ Fin N) :=
  {w | match w with | .inl _ => True | .inr j => defBits.getD j.val false = true}

private theorem setFromBits_replicate_false (n N : ℕ) :
    setFromBits (n := n) (N := N) (List.replicate N false) = Set.range Sum.inl := by
  ext w
  cases w with
  | inl i => simp [setFromBits]
  | inr j => simp [setFromBits, List.getD_eq_getElem?_getD]

private theorem setFromBits_set_true {n N : ℕ} {defBits : List Bool} (hlen : defBits.length = N)
    {out : ℕ} (hout : out < N) :
    setFromBits (n := n) (N := N) (defBits.set out true) =
      insert (.inr ⟨out, hout⟩) (setFromBits defBits) := by
  ext w
  cases w with
  | inl i => simp [setFromBits]
  | inr j =>
    have hj : j.val < defBits.length := hlen ▸ j.isLt
    by_cases hjo : j.val = out
    · subst hjo
      simp [setFromBits, List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
    · simp [setFromBits, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjo),
        Fin.ext_iff, hjo]

private theorem wireValNat_cast_of_toWire? {b n N : ℕ} {inp int_ : List ℕ}
    {w : ℕ ⊕ ℕ} {w' : Fin n ⊕ Fin N} (hw : toWire? n N w = some w') :
    (wireValNat inp int_ w : ZMod (2 ^ (b + 1))) = rawAssign b n N inp int_ w' := by
  cases w with
  | inl i =>
    simp only [toWire?] at hw
    split_ifs at hw with hi
    obtain rfl := Option.some.inj hw.symm
    rfl
  | inr j =>
    simp only [toWire?] at hw
    split_ifs at hw with hj
    obtain rfl := Option.some.inj hw.symm
    rfl

private theorem wordTermSum_cast {b n N : ℕ} {inp int_ : List ℕ} {defBits : List Bool}
    (hlen : defBits.length = N) (terms : List ((ℕ ⊕ ℕ) × ℕ))
    (ht : ∀ p ∈ terms, wireDefined n defBits p.1 = true) :
    ∃ typedTerms : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1))),
      terms.mapM (fun p => (toWire? n N p.1).map fun w' =>
          (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTerms ∧
      (wordTermSum (2 ^ (b + 1)) inp int_ terms : ZMod (2 ^ (b + 1))) =
        SwitchGate.termSum (rawAssign b n N inp int_) typedTerms := by
  suffices h : ∀ (init : ℕ) (ts : List ((ℕ ⊕ ℕ) × ℕ)),
      (∀ p ∈ ts, wireDefined n defBits p.1 = true) →
      ∃ typedTs : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1))),
        ts.mapM (fun p => (toWire? n N p.1).map fun w' =>
            (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTs ∧
        ((ts.foldl (fun acc p => (acc + p.2 * wireValNat inp int_ p.1) % 2 ^ (b + 1)) init : ℕ) :
            ZMod (2 ^ (b + 1))) =
          (init : ZMod (2 ^ (b + 1))) + SwitchGate.termSum (rawAssign b n N inp int_) typedTs by
    simpa [wordTermSum] using h 0 terms ht
  intro init ts
  induction ts generalizing init with
  | nil => intro _; exact ⟨[], rfl, by simp [SwitchGate.termSum]⟩
  | cons p ts ih =>
    intro hts
    obtain ⟨_, w', hw', _⟩ := wireDefined_of_length hlen (hts p List.mem_cons_self)
    obtain ⟨typedTs, hm, hsum⟩ := ih ((init + p.2 * wireValNat inp int_ p.1) % 2 ^ (b + 1))
      fun q hq => hts q (List.mem_cons_of_mem _ hq)
    refine ⟨(w', (p.2 : ZMod (2 ^ (b + 1)))) :: typedTs,
      by simp [List.mapM_cons, hw', hm], ?_⟩
    simp only [List.foldl_cons, hsum, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_assoc,
      SwitchGate.termSum, List.map_cons, List.sum_cons, smul_eq_mul, wireValNat_cast_of_toWire? hw']

private theorem mem_of_mapM_toWire? {b n N : ℕ}
    {ts : List ((ℕ ⊕ ℕ) × ℕ)} {typedTs : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1)))}
    (hm : ts.mapM (fun p => (toWire? n N p.1).map fun w' =>
        (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTs) :
    ∀ p ∈ typedTs, ∃ q ∈ ts, toWire? n N q.1 = some p.1 := by
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm
  induction hfa with
  | nil => intro p hp; exact nomatch hp
  | @cons q hd ts' rest hq _ ih =>
    intro p hp
    simp only [Option.map_eq_some_iff] at hq
    rcases hq with ⟨w', hw', rfl⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨q, List.mem_cons_self, hw'⟩
    · obtain ⟨r, hr, hwr⟩ := ih p hrest
      exact ⟨r, List.mem_cons_of_mem _ hr, hwr⟩

private theorem stepAdmissible_affine_sound {b n N : ℕ} {inp int_ : List ℕ}
    {defB : List Bool} (hlen : defB.length = N) (g : WordSwitchGate) (hk : g.kind = 0)
    (hs : stepGateOk b n N inp int_ defB g = true) :
    ∃ g' defB', toGate? b n N g = some g' ∧
      stepAdmissible b n N inp int_ (true, defB) g = (true, defB') ∧
      defB'.length = N ∧ setFromBits (n := n) (N := N) defB' = g'.define (setFromBits defB) ∧
      g'.WellPlaced (setFromBits defB) ∧ g'.Holds (rawAssign b n N inp int_) := by
  have haff : stepAffineOk b n N inp int_ defB g = true := by simpa [stepGateOk, hk] using hs
  simp only [stepAffineOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at haff
  rcases haff with ⟨⟨⟨⟨ht, _⟩, hout⟩, hfresh⟩, heq⟩
  obtain ⟨typedTerms, hm, hsum⟩ := wordTermSum_cast (b := b) (inp := inp) (int_ := int_)
    hlen g.terms fun p hp => (ht p hp).1
  refine ⟨.affine typedTerms (g.bias : ZMod (2 ^ (b + 1))) ⟨g.out, hout⟩,
    defB.set g.out true, ?_, by simp [stepAdmissible, hs, hk], by simp [hlen],
    setFromBits_set_true hlen hout, ⟨fun p hp => ?_, ?_⟩, ?_⟩
  · simp only [toGate?, hk, beq_self_eq_true, ↓reduceIte, hm, Option.bind_some, hout, ↓reduceDIte]
  · obtain ⟨q, hqmem, hqeq⟩ := mem_of_mapM_toWire? hm p hp
    obtain ⟨_, w', hw', hdef⟩ := wireDefined_of_length hlen (ht q hqmem).1
    simpa [setFromBits, Option.some.inj (hw'.symm.trans hqeq)] using hdef
  · simpa [setFromBits, List.getD_eq_getElem?_getD] using hfresh
  · have hz := congrArg (fun k : ℕ => (k : ZMod (2 ^ (b + 1)))) heq
    simp only [ZMod.natCast_mod] at hz
    simp only [SwitchGate.Holds, rawAssign, Sum.elim_inr, hz, Nat.cast_add, hsum]

private theorem stepAdmissible_switch_sound {b n N : ℕ} {inp int_ : List ℕ}
    {defB : List Bool} (hlen : defB.length = N) (g : WordSwitchGate) (hk : g.kind = 1)
    (hs : stepGateOk b n N inp int_ defB g = true) :
    ∃ g' defB', toGate? b n N g = some g' ∧
      stepAdmissible b n N inp int_ (true, defB) g = (true, defB') ∧
      defB'.length = N ∧ setFromBits (n := n) (N := N) defB' = g'.define (setFromBits defB) ∧
      g'.WellPlaced (setFromBits defB) ∧ g'.Holds (rawAssign b n N inp int_) := by
  have hsw : stepSwitchOk b n N inp int_ defB g = true := by simpa [stepGateOk, hk] using hs
  simp only [stepSwitchOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_true] at hsw
  rcases hsw with ⟨⟨⟨⟨⟨hsrcD, hctrlD⟩, hout⟩, hfresh⟩, hcv⟩, heq⟩
  obtain ⟨_, src', hsrc, hsrcSet⟩ := wireDefined_of_length hlen hsrcD
  obtain ⟨_, ctrl', hctrl, hctrlSet⟩ := wireDefined_of_length hlen hctrlD
  have hcvMod : ((wireValNat inp int_ g.ctrl % 2 ^ (b + 1) : ℕ) : ZMod (2 ^ (b + 1))) =
      rawAssign b n N inp int_ ctrl' := by
    rw [ZMod.natCast_mod, wireValNat_cast_of_toWire? hctrl]
  refine ⟨.switch src' ⟨g.out, hout⟩ ctrl', defB.set g.out true,
    by simp [toGate?, hk, hsrc, hctrl, hout], by simp [stepAdmissible, hs, hk], by simp [hlen],
    setFromBits_set_true hlen hout,
    ⟨hsrcSet, hctrlSet, by simpa [setFromBits, List.getD_eq_getElem?_getD] using hfresh⟩,
    ⟨hcv.imp (fun h0 => by rw [← hcvMod, h0, Nat.cast_zero])
      (fun h1 => by rw [← hcvMod, h1, Nat.cast_one]), fun hσ0 => ?_⟩⟩
  have hcv0 : wireValNat inp int_ g.ctrl % 2 ^ (b + 1) = 0 :=
    hcv.resolve_right fun h1 => by
      have hv := congrArg ZMod.val (hcvMod.trans hσ0)
      simp [h1, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero b))] at hv
  have hz := congrArg (fun k : ℕ => (k : ZMod (2 ^ (b + 1)))) (by simpa [hcv0] using heq)
  simpa [ZMod.natCast_mod, wireValNat_cast_of_toWire? hsrc] using hz

private theorem stepAdmissible_join_sound {b n N : ℕ} {inp int_ : List ℕ}
    {defB : List Bool} (hlen : defB.length = N) (g : WordSwitchGate) (hk : g.kind = 2)
    (hs : stepGateOk b n N inp int_ defB g = true) :
    ∃ g' defB', toGate? b n N g = some g' ∧
      stepAdmissible b n N inp int_ (true, defB) g = (true, defB') ∧
      defB'.length = N ∧ setFromBits (n := n) (N := N) defB' = g'.define (setFromBits defB) ∧
      g'.WellPlaced (setFromBits defB) ∧ g'.Holds (rawAssign b n N inp int_) := by
  have hj : stepJoinOk b n inp int_ defB g = true := by simpa [stepGateOk, hk] using hs
  simp only [stepJoinOk, Bool.and_eq_true, decide_eq_true_eq] at hj
  rcases hj with ⟨⟨hsrcD, hrhsD⟩, heq⟩
  obtain ⟨_, src', hsrc, hsrcSet⟩ := wireDefined_of_length hlen hsrcD
  obtain ⟨_, rhs', hrhs, hrhsSet⟩ := wireDefined_of_length hlen hrhsD
  refine ⟨.join src' rhs', defB, by simp [toGate?, hk, hsrc, hrhs],
    by simp [stepAdmissible, hs, hk], hlen, rfl, ⟨hsrcSet, hrhsSet⟩, ?_⟩
  have hz := congrArg (fun k : ℕ => (k : ZMod (2 ^ (b + 1)))) heq
  simpa only [ZMod.natCast_mod, SwitchGate.Holds, ← wireValNat_cast_of_toWire? hsrc,
    ← wireValNat_cast_of_toWire? hrhs] using hz

private theorem foldl_stepAdmissible_sound {b n N : ℕ} {inp int_ : List ℕ} :
    ∀ (gs : List WordSwitchGate) (defB : List Bool), defB.length = N →
      (gs.foldl (stepAdmissible b n N inp int_) (true, defB)).1 = true →
      ∃ typedGs, gs.mapM (toGate? b n N) = some typedGs ∧
        SwitchSystem.WellFormedFrom (setFromBits defB) typedGs ∧
        ∀ g' ∈ typedGs, g'.Holds (rawAssign b n N inp int_)
  | [], _, _, _ => ⟨[], rfl, trivial, fun _ hm => nomatch hm⟩
  | g :: gs, defB, hlen, hs => by
    have hex : ∃ g' defB', toGate? b n N g = some g' ∧
        stepAdmissible b n N inp int_ (true, defB) g = (true, defB') ∧
        defB'.length = N ∧ setFromBits (n := n) (N := N) defB' = g'.define (setFromBits defB) ∧
        g'.WellPlaced (setFromBits defB) ∧ g'.Holds (rawAssign b n N inp int_) := by
      by_cases hstep : stepGateOk b n N inp int_ defB g = true
      · by_cases hk0 : g.kind = 0
        · exact stepAdmissible_affine_sound hlen g hk0 hstep
        · by_cases hk1 : g.kind = 1
          · exact stepAdmissible_switch_sound hlen g hk1 hstep
          · by_cases hk2 : g.kind = 2
            · exact stepAdmissible_join_sound hlen g hk2 hstep
            · simp [stepGateOk, hk0, hk1, hk2] at hstep
      · simp [List.foldl_cons, stepAdmissible, hstep, foldl_stepAdmissible_false] at hs
    obtain ⟨g', defB', hg', hstepEq, hlen', hset, hwp, hholds⟩ := hex
    simp only [List.foldl_cons, hstepEq] at hs
    obtain ⟨typedGs, hgs, hwf, hholdGs⟩ := foldl_stepAdmissible_sound gs defB' hlen' hs
    exact ⟨g' :: typedGs, by simp [List.mapM_cons, hg', hgs], ⟨hwp, hset ▸ hwf⟩,
      fun g'' hg'' => (List.mem_cons.mp hg'').elim (· ▸ hholds) (hholdGs g'')⟩

private theorem mapM_toWire_of_valid {n N : ℕ} (outs : List (ℕ ⊕ ℕ))
    (hw : ∀ w ∈ outs, wireValid n N w = true) :
    ∃ typedOuts, outs.mapM (toWire? n N) = some typedOuts ∧ typedOuts.length = outs.length := by
  obtain ⟨typedOuts, hto⟩ := (List.exists_mapM_eq_some_iff (f := toWire? n N)).mpr fun w h => by
    have h0 := hw w h
    cases w with
    | inl i =>
      simp only [wireValid, Sum.elim_inl, decide_eq_true_eq] at h0
      exact ⟨.inl ⟨i, h0⟩, by simp [toWire?, h0]⟩
    | inr j =>
      simp only [wireValid, Sum.elim_inr, decide_eq_true_eq] at h0
      exact ⟨.inr ⟨j, h0⟩, by simp [toWire?, h0]⟩
  exact ⟨typedOuts, hto, (List.mapM_eq_some_iff_forall₂.mp hto).length_eq.symm⟩

private theorem isOpen_of_toGate? {b n N : ℕ} {inp int_ : List ℕ}
    {g : WordSwitchGate} {g' : SwitchGate n N (ZMod (2 ^ (b + 1)))}
    (hg : toGate? b n N g = some g') :
    SwitchGate.isOpen (rawAssign b n N inp int_) g' = isOpenWord b inp int_ g := by
  by_cases hk0 : g.kind = 0
  · simp only [toGate?, hk0, beq_self_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hg
    rcases hg with ⟨_, _, hg⟩
    split_ifs at hg with ho
    obtain rfl := Option.some.inj hg
    simp [isOpenWord, hk0, SwitchGate.isOpen]
  · by_cases hk1 : g.kind = 1
    · simp only [toGate?, hk1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Option.bind_eq_some_iff] at hg
      rcases hg with ⟨_, _, ctrl', hctrl, hg⟩
      split_ifs at hg with ho
      obtain rfl := Option.some.inj hg
      simp only [SwitchGate.isOpen, isOpenWord, hk1, decide_true, ↓reduceIte]
      have hcv : rawAssign b n N inp int_ ctrl' =
          (wireValNat inp int_ g.ctrl : ZMod (2 ^ (b + 1))) :=
        (wireValNat_cast_of_toWire? hctrl).symm
      rw [hcv]
      have hmod : (wireValNat inp int_ g.ctrl : ZMod (2 ^ (b + 1))) = 0 ↔
          wireValNat inp int_ g.ctrl % 2 ^ (b + 1) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      simp [hmod, Nat.pos_iff_ne_zero]
    · by_cases hk2 : g.kind = 2
      · simp only [toGate?, hk2, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
        rcases hg with ⟨_, _, _, _, rfl⟩
        simp [isOpenWord, hk2, SwitchGate.isOpen]
      · have h0 : (g.kind == 0) = false := beq_false_of_ne hk0
        have h1 : (g.kind == 1) = false := beq_false_of_ne hk1
        have h2 : (g.kind == 2) = false := beq_false_of_ne hk2
        simp [toGate?, h0, h1, h2] at hg

private theorem controls_map_gate {b n N : ℕ} {inp int_ : List ℕ}
    {gs : List WordSwitchGate} {typedGs : List (SwitchGate n N (ZMod (2 ^ (b + 1))))}
    (hm : gs.mapM (toGate? b n N) = some typedGs) :
    typedGs.map (SwitchGate.isOpen (rawAssign b n N inp int_)) =
      gs.map (isOpenWord b inp int_) := by
  induction gs generalizing typedGs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rfl
  | cons g gs ih =>
    rcases List.forall₂_cons_left_iff.mp (List.mapM_eq_some_iff_forall₂.mp hm) with
      ⟨g', gs', hg, hgs, rfl⟩
    simp only [List.map_cons, isOpen_of_toGate? hg, ih (List.mapM_eq_some_iff_forall₂.mpr hgs)]

/-- An admissible `SwitchChallenge` decodes via `toSystem` to a well-formed `SwitchSystem` whose
assignment satisfies every gate and matches `ch.controls b`. -/
theorem toSystem_of_admissible {b : ℕ} {ch : SwitchChallenge}
    (h : admissibleSwitch b ch = true) :
    ∃ S, toSystem b ch = some S ∧ S.WellFormed ∧
      S.Satisfies (ch.toInput b) (ch.toAssignment b) ∧
      S.controls (ch.toAssignment b) = ch.controls b := by
  change (decide (ch.input.length = ch.numInputs) &&
    decide (ch.internal.length = ch.numInternal) &&
    decide (ch.outputs.length = ch.numOutputs) &&
    ch.input.all (fun v => decide (v < 2 ^ (b + 1))) &&
    ch.internal.all (fun v => decide (v < 2 ^ (b + 1))) &&
    ch.outputs.all (wireValid ch.numInputs ch.numInternal) &&
    (ch.gates.foldl (stepAdmissible b ch.numInputs ch.numInternal ch.input ch.internal)
      (true, List.replicate ch.numInternal false)).1) = true at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hm⟩, _⟩, _⟩, houts⟩, hfold⟩
  obtain ⟨typedGs, hgs, hwf, hholds⟩ :=
    foldl_stepAdmissible_sound ch.gates (List.replicate ch.numInternal false)
      (List.length_replicate) hfold
  obtain ⟨typedOuts, hto, hlen⟩ := mapM_toWire_of_valid ch.outputs houts
  refine ⟨⟨typedGs, fun i => typedOuts[i.val]'(by omega)⟩, ?_, ?_, ⟨fun _ => rfl, hholds⟩, ?_⟩
  · simp [toSystem, hgs, hto, hlen, hm]
  · simp only [SwitchSystem.WellFormed, ← setFromBits_replicate_false ch.numInputs ch.numInternal]
    exact hwf
  · change typedGs.map
        (SwitchGate.isOpen (rawAssign b ch.numInputs ch.numInternal ch.input ch.internal)) =
      ch.gates.map (isOpenWord b ch.input ch.internal)
    exact controls_map_gate hgs

/-! #### Polynomial-time certificates for admissibility checkers and simulator inputs -/

attribute [local fun_prop] encWordSwitchGate_kind_polyTime encWordSwitchGate_terms_polyTime
  encWordSwitchGate_bias_polyTime encWordSwitchGate_src_polyTime encWordSwitchGate_rhs_polyTime
  encWordSwitchGate_out_polyTime encWordSwitchGate_ctrl_polyTime encWordSwitchGate_mk_polyTime
  encSwitchChallenge_numInputs_polyTime encSwitchChallenge_numOutputs_polyTime
  encSwitchChallenge_numInternal_polyTime encSwitchChallenge_gates_polyTime
  encSwitchChallenge_outputs_polyTime encSwitchChallenge_input_polyTime
  encSwitchChallenge_internal_polyTime encSwitchChallenge_mk_polyTime
  encSwitchSimInput_numInputs_polyTime encSwitchSimInput_numInternal_polyTime
  encSwitchSimInput_gates_polyTime encSwitchSimInput_controls_polyTime
  encSwitchSimInput_mk_polyTime encWordSwitchView_material_polyTime
  encWordSwitchView_input_polyTime encWordSwitchView_mk_polyTime
  ComputableInPolyTime.binary_mod'

@[local fun_prop]
private theorem wireValid_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ ⊕ ℕ) => wireValid p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encWireRef) encBool := by
  unfold wireValid
  refine ComputableInPolyTime.sumElimSnd (eg := encProd encUnary encUnary)
    (ea := encUnary) (eb := encUnary) (ed := encBool)
    (left := fun a i => decide (i < a.1)) (right := fun a j => decide (j < a.2)) ?_ ?_
  · polytime
  · polytime

@[local fun_prop]
private theorem wireValid_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n N : γ → ℕ} {w : γ → ℕ ⊕ ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun x => wireValid (n x) (N x) (w x)) encIn encBool :=
  wireValid_polyTime.comp ((hn.prod hN).prod hw)

@[local fun_prop]
private theorem wireDefined_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ ⊕ ℕ) => wireDefined p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encWireRef) encBool := by
  unfold wireDefined
  refine ComputableInPolyTime.sumElimSnd (eg := encProd encUnary encBits)
    (ea := encUnary) (eb := encUnary) (ed := encBool)
    (left := fun a i => decide (i < a.1)) (right := fun a j => a.2.getD j false) ?_ ?_
  · polytime
  · polytime

@[local fun_prop]
private theorem wireDefined_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {defB : γ → List Bool} {w : γ → ℕ ⊕ ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hdef : ComputableInPolyTime defB encIn encBits)
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun x => wireDefined (n x) (defB x) (w x)) encIn encBool :=
  wireDefined_polyTime.comp ((hn.prod hdef).prod hw)

private abbrev encWireValues : (List ℕ × List ℕ) ↪ List Bool :=
  encProd (encList encNat) (encList encNat)

private abbrev encTermList : List ((ℕ ⊕ ℕ) × ℕ) ↪ List Bool :=
  encList (encProd encWireRef encNat)

@[local fun_prop]
private theorem wireValNat_polyTime :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × (ℕ ⊕ ℕ) => wireValNat p.1.1 p.1.2 p.2)
      (encProd encWireValues encWireRef) encNat := by
  unfold wireValNat
  refine ComputableInPolyTime.sumElimSnd (eg := encWireValues)
    (ea := encUnary) (eb := encUnary) (ed := encNat)
    (left := fun a i => a.1.getD i 0) (right := fun a j => a.2.getD j 0) ?_ ?_
  · polytime
  · polytime

@[local fun_prop]
private theorem wireValNat_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {inp int_ : γ → List ℕ} {w : γ → ℕ ⊕ ℕ}
    (hinp : ComputableInPolyTime inp encIn (encList encNat))
    (hint : ComputableInPolyTime int_ encIn (encList encNat))
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun x => wireValNat (inp x) (int_ x) (w x)) encIn encNat :=
  wireValNat_polyTime.comp ((hinp.prod hint).prod hw)

@[local fun_prop]
private theorem wordTermSum_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ × List ((ℕ ⊕ ℕ) × ℕ) =>
        wordTermSum (2 ^ (p.1 + 1)) p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encList encNat) (encProd (encList encNat) encTermList)))
      encNat := by
  unfold wordTermSum
  let encIn := encProd encUnary (encProd (encList encNat) (encProd (encList encNat) encTermList))
  let encP := encProd encNat (encProd (encList encNat) (encList encNat))
  refine ComputableInPolyTime.foldlWith_nat_le (encIn := encIn) (encP := encP)
    (encA := encProd encWireRef encNat)
    (par := fun p => (2 ^ (p.1 + 1), p.2.1, p.2.2.1))
    (list := fun p => p.2.2.2)
    (init := fun _ => 0)
    (bound := fun p => 2 ^ (p.1 + 1))
    (step := fun par acc t => (acc + t.2 * wireValNat par.2.1 par.2.2 t.1) % par.1)
    (by polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ × List ((ℕ ⊕ ℕ) × ℕ) =>
      (2 ^ (p.1 + 1), p.2.1, p.2.2.1)) encIn encP)
    (by polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ × List ((ℕ ⊕ ℕ) × ℕ) =>
      p.2.2.2) encIn (encList (encProd encWireRef encNat)))
    (by polytime : ComputableInPolyTime (fun _ : ℕ × List ℕ × List ℕ × List ((ℕ ⊕ ℕ) × ℕ) => 0)
      encIn encNat)
    (by polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ × List ((ℕ ⊕ ℕ) × ℕ) =>
      2 ^ (p.1 + 1)) encIn encNat)
    (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × List ℕ) × ℕ) × ((ℕ ⊕ ℕ) × ℕ) =>
        (q.1.2 + q.2.2 * wireValNat q.1.1.2.1 q.1.1.2.2 q.2.1) % q.1.1.1)
      (encProd (encProd encP encNat) (encProd encWireRef encNat)) encNat)
    (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => (Nat.mod_lt _ (by positivity)).le)

@[local fun_prop]
private theorem wordTermSum_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {inp int_ : γ → List ℕ} {ts : γ → List ((ℕ ⊕ ℕ) × ℕ)}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn (encList encNat))
    (hint : ComputableInPolyTime int_ encIn (encList encNat))
    (hts : ComputableInPolyTime ts encIn encTermList) :
    ComputableInPolyTime (fun x => wordTermSum (2 ^ (b x + 1)) (inp x) (int_ x) (ts x))
      encIn encNat :=
  wordTermSum_polyTime.comp (hb.prod (hinp.prod (hint.prod hts)))

private abbrev GateCheckInput := (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List Bool × WordSwitchGate

/-- Keep the wire format at the complexity boundary, with one shared interpretation for
both wire lists and all three gate checkers. -/
private def GateCheckInput.check
    (checkGate : ℕ → ℕ → ℕ → List ℕ → List ℕ → List Bool → WordSwitchGate → Bool)
    (p : GateCheckInput) : Bool :=
  let bits := p.1.1
  let inputCount := p.1.2.1
  let internalCount := p.1.2.2.1
  let input := p.1.2.2.2.1
  let internal := p.1.2.2.2.2
  checkGate bits inputCount internalCount input internal p.2.1 p.2.2

private abbrev encGateCheckInput : GateCheckInput ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary (encProd encUnary encWireValues)))
    (encProd encBits encWordSwitchGate)

@[local fun_prop]
private theorem stepAffineOk_polyTime :
    ComputableInPolyTime
      (GateCheckInput.check stepAffineOk)
      encGateCheckInput
      encBool := by
  let E := encGateCheckInput
  have h1 : ComputableInPolyTime
      (fun p : GateCheckInput =>
        p.2.2.terms.all (fun t => wireDefined p.1.2.1 p.2.1 t.1 && decide (t.2 < 2 ^ (p.1.1 + 1))))
      E encBool := by
    polytime
  have h2 : ComputableInPolyTime
      (fun p : GateCheckInput =>
        decide (p.2.2.bias < 2 ^ (p.1.1 + 1)) && decide (p.2.2.out < p.1.2.2.1) &&
          !(p.2.1.getD p.2.2.out false))
      E encBool := by
    polytime
  have hlhs : ComputableInPolyTime
      (fun p : GateCheckInput =>
        p.1.2.2.2.2.getD p.2.2.out 0 % 2 ^ (p.1.1 + 1)) E encNat := by
    polytime
  have htsum : ComputableInPolyTime
      (fun p : GateCheckInput =>
        wordTermSum (2 ^ (p.1.1 + 1)) p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.terms) E encNat :=
    wordTermSum_comp_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
  have hrhs : ComputableInPolyTime
      (fun p : GateCheckInput =>
        (wordTermSum (2 ^ (p.1.1 + 1)) p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.terms +
          p.2.2.bias) % 2 ^ (p.1.1 + 1)) E encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' htsum (by polytime))
      (by polytime)
  have h3 := ComputableInPolyTime.decide_eq' hlhs hrhs
  unfold GateCheckInput.check
  dsimp only [stepAffineOk]
  polytime

@[local fun_prop]
private theorem stepSwitchOk_polyTime :
    ComputableInPolyTime
      (GateCheckInput.check stepSwitchOk)
      encGateCheckInput
      encBool := by
  let E := encGateCheckInput
  have heq : ComputableInPolyTime
      (fun p : GateCheckInput =>
        decide (p.1.2.2.2.2.getD p.2.2.out 0 % 2 ^ (p.1.1 + 1) =
          wireValNat p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.src % 2 ^ (p.1.1 + 1))) E encBool :=
    ComputableInPolyTime.decide_eq' (by polytime) (by polytime)
  have hcv0 : ComputableInPolyTime
      (fun p : GateCheckInput =>
        decide (wireValNat p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.ctrl % 2 ^ (p.1.1 + 1) = 0))
      E encBool :=
    ComputableInPolyTime.decide_eq' (by polytime) (by polytime)
  have hcv1 : ComputableInPolyTime
      (fun p : GateCheckInput =>
        decide (wireValNat p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.ctrl % 2 ^ (p.1.1 + 1) = 1))
      E encBool :=
    ComputableInPolyTime.decide_eq' (by polytime) (by polytime)
  unfold GateCheckInput.check
  dsimp only [stepSwitchOk]
  polytime

@[local fun_prop]
private theorem stepJoinOk_polyTime :
    ComputableInPolyTime
      (GateCheckInput.check (fun b n _ => stepJoinOk b n))
      encGateCheckInput
      encBool := by
  let E := encGateCheckInput
  have heq : ComputableInPolyTime
      (fun p : GateCheckInput =>
        decide (wireValNat p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.src % 2 ^ (p.1.1 + 1) =
          wireValNat p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.rhs % 2 ^ (p.1.1 + 1))) E encBool :=
    ComputableInPolyTime.decide_eq' (by polytime) (by polytime)
  unfold GateCheckInput.check
  dsimp only [stepJoinOk]
  polytime

@[local fun_prop]
private theorem stepGateOk_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × (Bool × List Bool)) × WordSwitchGate =>
        stepGateOk p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encUnary (encProd encUnary encWireValues)))
        (encProd encBool encBits)) encWordSwitchGate)
      encBool := by
  let E := encProd (encProd (encProd encUnary (encProd encUnary (encProd encUnary encWireValues)))
    (encProd encBool encBits)) encWordSwitchGate
  have hmap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × (Bool × List Bool)) × WordSwitchGate =>
        (p.1.1, p.1.2.2, p.2))
      E encGateCheckInput := by
    polytime
  have haff := stepAffineOk_polyTime.comp hmap
  have hsw := stepSwitchOk_polyTime.comp hmap
  have hjoin := stepJoinOk_polyTime.comp hmap
  unfold stepGateOk
  exact ComputableInPolyTime.ite (encC := encBool) (by polytime) haff
    (ComputableInPolyTime.ite (encC := encBool) (by polytime) hsw
      (ComputableInPolyTime.ite (encC := encBool) (by polytime) hjoin (by polytime)))

@[local fun_prop]
private theorem stepAdmissible_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × (Bool × List Bool)) × WordSwitchGate =>
        stepAdmissible p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encUnary (encProd encUnary encWireValues)))
        (encProd encBool encBits)) encWordSwitchGate)
      (encProd encBool encBits) := by
  unfold stepAdmissible
  refine ComputableInPolyTime.ite (encC := encBool) ?_ ?_ (by polytime)
  · have hok : ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × (Bool × List Bool)) × WordSwitchGate =>
          stepGateOk p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2.2 p.2)
        (encProd (encProd (encProd encUnary (encProd encUnary (encProd encUnary encWireValues)))
          (encProd encBool encBits)) encWordSwitchGate)
        encBool := stepGateOk_polyTime
    polytime
  · refine ComputableInPolyTime.pair (enc₁ := encBool) (enc₂ := encBits)
        (ComputableInPolyTime.const true) ?_
    let encS :=
      encProd (encProd (encProd encUnary (encProd encUnary (encProd encUnary encWireValues)))
        (encProd encBool encBits)) encWordSwitchGate
    have hls : ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × (Bool × List Bool)) × WordSwitchGate => p.1.2.2)
        encS (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp (by fun_prop)
    have hidx : ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × (Bool × List Bool)) × WordSwitchGate => p.2.out)
        encS encUnary := by fun_prop
    have hset := ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.listSetWithInput encBool hls hidx (ComputableInPolyTime.const true))
    exact ComputableInPolyTime.ite (encC := encBool) (by polytime) hset (by polytime)

@[local fun_prop]
private theorem admissibleSwitch_fold_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × SwitchChallenge =>
        p.2.gates.foldl
          (stepAdmissible p.1 p.2.numInputs p.2.numInternal p.2.input p.2.internal)
          (true, List.replicate p.2.numInternal false))
      (encProd encUnary encSwitchChallenge) (encProd encBool encBits) := by
  let encIn := encProd encUnary encSwitchChallenge
  let encP := encProd encUnary (encProd encUnary (encProd encUnary encWireValues))
  refine ComputableInPolyTime.foldlWith_inv (encIn := encIn) (encP := encP)
    (encA := encWordSwitchGate) (encB := encProd encBool encBits)
    (par := fun p : ℕ × SwitchChallenge =>
      (p.1, p.2.numInputs, p.2.numInternal, p.2.input, p.2.internal))
    (list := fun p : ℕ × SwitchChallenge => p.2.gates)
    (init := fun p : ℕ × SwitchChallenge => (true, List.replicate p.2.numInternal false))
    (step := fun par acc g =>
      stepAdmissible par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc g)
    (inv := fun p st => st.2.length = p.2.numInternal)
    (by polytime) (by polytime) (by polytime) stepAdmissible_polyTime
    (fun _ => by simp)
    (fun p acc g _ hacc => by
      simp only [stepAdmissible]
      split_ifs <;> simp [hacc])
    (size := fun p : ℕ × SwitchChallenge => p.2.numInternal + 3)
    (by growth_poly)
    (fun p acc hacc => by
      enc_len [hacc])

@[local fun_prop]
private theorem admissibleSwitch_polyTime :
    ComputableInPolyTime (fun p : ℕ × SwitchChallenge => admissibleSwitch p.1 p.2)
      (encProd encUnary encSwitchChallenge) encBool := by
  change ComputableInPolyTime
    (fun p : ℕ × SwitchChallenge =>
      decide (p.2.input.length = p.2.numInputs) &&
        decide (p.2.internal.length = p.2.numInternal) &&
        decide (p.2.outputs.length = p.2.numOutputs) &&
        p.2.input.all (fun v => decide (v < 2 ^ (p.1 + 1))) &&
        p.2.internal.all (fun v => decide (v < 2 ^ (p.1 + 1))) &&
        p.2.outputs.all (wireValid p.2.numInputs p.2.numInternal) &&
        (p.2.gates.foldl
          (stepAdmissible p.1 p.2.numInputs p.2.numInternal p.2.input p.2.internal)
          (true, List.replicate p.2.numInternal false)).1)
    (encProd encUnary encSwitchChallenge) encBool
  polytime

@[local fun_prop]
private theorem isOpenWord_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ × WordSwitchGate =>
        isOpenWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encList encNat) (encProd (encList encNat) encWordSwitchGate)))
      encBool := by
  unfold isOpenWord
  fun_prop

/-! #### Modular word arithmetic for labels and the control-bit-conditioned word simulator -/

private def ringAddWord (b : ℕ) (x y : List Bool) : List Bool :=
  BitString.lowBits (b + 1) (wordNat b x + wordNat b y)

private def ringSubWord (b : ℕ) (x y : List Bool) : List Bool :=
  BitString.lowBits (b + 1) (2 ^ (b + 1) + wordNat b x - wordNat b y)

private def ringSmulWord (b c : ℕ) (x : List Bool) : List Bool :=
  BitString.lowBits (b + 1) (c * wordNat b x)

private def labelZeroWord (b d : ℕ) : List Bool :=
  List.replicate ((d + 1) * (b + 1)) false

private def labelGet (n : ℕ) (labels : List (List Bool)) (w : ℕ ⊕ ℕ) : List Bool :=
  w.elim (fun i => labels.getD i []) (fun j => labels.getD (n + j) [])

private def setLabel (n : ℕ) (labels : List (List Bool)) (y : ℕ) (lbl : List Bool) :
    List (List Bool) :=
  labels.set (n + y) lbl

private def labelBinWord (op : ℕ → List Bool → List Bool → List Bool)
    (b d : ℕ) (x y : List Bool) : List Bool :=
  ((List.range (d + 1)).map fun i =>
    op b (BitString.listRow (b + 1) i x) (BitString.listRow (b + 1) i y)).flatten

private abbrev labelAddWord (b d : ℕ) (x y : List Bool) : List Bool :=
  labelBinWord ringAddWord b d x y

private abbrev labelSubWord (b d : ℕ) (x y : List Bool) : List Bool :=
  labelBinWord ringSubWord b d x y

private def labelSmulWord (b d c : ℕ) (x : List Bool) : List Bool :=
  ((List.range (d + 1)).map fun i => ringSmulWord b c (BitString.listRow (b + 1) i x)).flatten

private def labelTermSumWord (b d n : ℕ) (labels : List (List Bool))
    (terms : List ((ℕ ⊕ ℕ) × ℕ)) : List Bool :=
  terms.foldl
    (fun acc p => labelAddWord b d acc (labelSmulWord b d p.2 (labelGet n labels p.1)))
    (labelZeroWord b d)

private theorem length_ringAddWord (b : ℕ) (x y : List Bool) :
    (ringAddWord b x y).length = b + 1 := by
  simp [ringAddWord]

private theorem length_ringSubWord (b : ℕ) (x y : List Bool) :
    (ringSubWord b x y).length = b + 1 := by
  simp [ringSubWord]

private theorem length_labelZeroWord (b d : ℕ) :
    (labelZeroWord b d).length = (d + 1) * (b + 1) := by
  simp [labelZeroWord]

private theorem length_flatten_map_range (b d : ℕ) (f : ℕ → List Bool)
    (hf : ∀ i, (f i).length = b + 1) :
    ((List.range (d + 1)).map f).flatten.length = (d + 1) * (b + 1) := by
  rw [List.map_range_eq_ofFn]
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, hf, List.sum_ofFn,
    Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem length_labelAddWord (b d : ℕ) (x y : List Bool) :
    (labelAddWord b d x y).length = (d + 1) * (b + 1) :=
  length_flatten_map_range b d _ fun _ => length_ringAddWord b _ _

private theorem length_labelSubWord (b d : ℕ) (x y : List Bool) :
    (labelSubWord b d x y).length = (d + 1) * (b + 1) :=
  length_flatten_map_range b d _ fun _ => length_ringSubWord b _ _

private theorem length_labelTermSumWord (b d n : ℕ) (labels : List (List Bool))
    (terms : List ((ℕ ⊕ ℕ) × ℕ)) :
    (labelTermSumWord b d n labels terms).length = (d + 1) * (b + 1) := by
  unfold labelTermSumWord
  suffices h : ∀ (init : List Bool) (ts : List ((ℕ ⊕ ℕ) × ℕ)),
      init.length = (d + 1) * (b + 1) →
      (ts.foldl (fun acc p => labelAddWord b d acc (labelSmulWord b d p.2 (labelGet n labels p.1)))
        init).length = (d + 1) * (b + 1) from
    h _ terms (length_labelZeroWord b d)
  intro init ts hinit
  induction ts generalizing init with
  | nil => exact hinit
  | cons _ ts ih =>
    simp only [List.foldl_cons]
    exact ih _ (length_labelAddWord _ _ _ _)

private theorem colOf_add_one_eq_not (b d : ℕ) (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    decide (colOf b d lbl + 1 = 1) = !(switchLabelBits b d lbl).getD 0 false := by
  rw [← colOf_eq_one_iff b d lbl]
  generalize colOf b d lbl = c
  fin_cases c <;> decide

private theorem wordNat_ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) :
    wordNat b (ringWord b x) = x.val := by
  rw [wordNat_eq_val_wordToRing, wordToRing_ringWord]

private theorem lowBits_eq_ringWord_of_cast_eq {b v : ℕ} {z : ZMod (2 ^ (b + 1))}
    (h : (v : ZMod (2 ^ (b + 1))) = z) :
    BitString.lowBits (b + 1) v = ringWord b z := by
  rw [← BitString.lowBits_mod_two_pow, ringWord]
  congr 1
  rw [← ZMod.val_natCast, h]

private theorem ringAddWord_ringWord (b : ℕ) (x : ZMod (2 ^ (b + 1))) (w : List Bool) :
    ringAddWord b (ringWord b x) w = ringWord b (x + wordToRing b w) := by
  apply lowBits_eq_ringWord_of_cast_eq
  rw [Nat.cast_add, wordNat_ringWord, ZMod.natCast_zmod_val, wordNat_eq_val_wordToRing,
    ZMod.natCast_zmod_val]

private theorem ringSubWord_ringWord (b : ℕ) (x y : ZMod (2 ^ (b + 1))) :
    ringSubWord b (ringWord b x) (ringWord b y) = ringWord b (x - y) := by
  apply lowBits_eq_ringWord_of_cast_eq
  rw [wordNat_ringWord, wordNat_ringWord]
  have hy : y.val ≤ 2 ^ (b + 1) + x.val := (ZMod.val_lt y).le.trans (Nat.le_add_right _ _)
  rw [Nat.cast_sub hy, Nat.cast_add, ZMod.natCast_self, zero_add,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem ringSmulWord_ringWord (b c : ℕ) (x : ZMod (2 ^ (b + 1))) :
    ringSmulWord b c (ringWord b x) = ringWord b ((c : ZMod (2 ^ (b + 1))) * x) := by
  apply lowBits_eq_ringWord_of_cast_eq
  rw [Nat.cast_mul, wordNat_ringWord, ZMod.natCast_zmod_val]

private theorem labelZeroWord_eq_switchLabelBits (b d : ℕ) :
    labelZeroWord b d = switchLabelBits b d 0 := by
  symm
  rw [switchLabelBits]
  have hzero : (fun i : Fin (d + 1) =>
        BitString.lowBits (b + 1) ((0 : Fin (d + 1) → ZMod (2 ^ (b + 1))) i).val) =
      fun _ => List.replicate (b + 1) false := by
    funext i
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [BitString.lowBits]
  rw [hzero, List.ofFn_const, List.flatten_replicate_replicate]
  rfl

private theorem labelAddWord_switchLabelBits (b d : ℕ) (lbl₁ : Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (w : List Bool) :
    labelAddWord b d (switchLabelBits b d lbl₁) w =
      switchLabelBits b d (lbl₁ + switchLabelOfWord b d w) := by
  rw [labelAddWord, labelBinWord, List.map_range_eq_ofFn]
  conv_rhs => rw [switchLabelBits]
  congr 1
  exact congrArg List.ofFn (funext fun i => by
    rw [listRow_switchLabelBits, ringAddWord_ringWord]
    rfl)

private theorem labelSubWord_switchLabelBits (b d : ℕ)
    (lbl₁ lbl₂ : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    labelSubWord b d (switchLabelBits b d lbl₁) (switchLabelBits b d lbl₂) =
      switchLabelBits b d (lbl₁ - lbl₂) := by
  rw [labelSubWord, labelBinWord, List.map_range_eq_ofFn]
  conv_rhs => rw [switchLabelBits]
  congr 1
  exact congrArg List.ofFn (funext fun i => by
    rw [listRow_switchLabelBits, listRow_switchLabelBits, ringSubWord_ringWord]
    rfl)

private theorem labelSmulWord_switchLabelBits (b d c : ℕ)
    (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    labelSmulWord b d c (switchLabelBits b d lbl) =
      switchLabelBits b d ((c : ZMod (2 ^ (b + 1))) • lbl) := by
  rw [labelSmulWord, List.map_range_eq_ofFn]
  conv_rhs => rw [switchLabelBits]
  congr 1
  exact congrArg List.ofFn (funext fun i => by
    rw [listRow_switchLabelBits, ringSmulWord_ringWord]
    rfl)

private theorem labelTermSumWord_switchLabelBits {b d n N : ℕ} {labels : List (List Bool)}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hlabels : ∀ w w', toWire? n N w = some w' →
      labelGet n labels w = switchLabelBits b d (A w')) :
    ∀ {terms : List ((ℕ ⊕ ℕ) × ℕ)} {typedTerms : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1)))},
      terms.mapM (fun p => (toWire? n N p.1).map fun w' =>
          (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTerms →
      labelTermSumWord b d n labels terms =
        switchLabelBits b d (SwitchGate.termSum A typedTerms) := by
  suffices h : ∀ (initLbl : Fin (d + 1) → ZMod (2 ^ (b + 1)))
      (ts : List ((ℕ ⊕ ℕ) × ℕ)) (typedTs : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1)))),
      ts.mapM (fun p => (toWire? n N p.1).map fun w' =>
          (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTs →
      ts.foldl
        (fun acc p => labelAddWord b d acc (labelSmulWord b d p.2 (labelGet n labels p.1)))
        (switchLabelBits b d initLbl) =
        switchLabelBits b d (initLbl + SwitchGate.termSum A typedTs) by
    intro terms typedTerms hm
    simpa [labelTermSumWord, labelZeroWord_eq_switchLabelBits] using h 0 terms typedTerms hm
  intro initLbl ts
  induction ts generalizing initLbl with
  | nil =>
    intro typedTs hm
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp [SwitchGate.termSum]
  | cons p ts ih =>
    intro typedTs hm
    rcases List.forall₂_cons_left_iff.mp (List.mapM_eq_some_iff_forall₂.mp hm) with
      ⟨hd, rest, hp, hrest, rfl⟩
    simp only [Option.map_eq_some_iff] at hp
    rcases hp with ⟨w', hw', rfl⟩
    simp only [List.foldl_cons, hlabels p.1 w' hw', labelSmulWord_switchLabelBits,
      labelAddWord_switchLabelBits, switchLabelOfWord_switchLabelBits]
    rw [ih (initLbl + (p.2 : ZMod (2 ^ (b + 1))) • A w') rest
      (List.mapM_eq_some_iff_forall₂.mpr hrest)]
    simp [SwitchGate.termSum, add_assoc]

/-! ##### Polynomial-time certificates for word arithmetic -/

@[local fun_prop]
private theorem wordNat_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => wordNat p.1 p.2)
      (encProd encUnary encBits) encNat := by
  unfold wordNat
  fun_prop

@[local fun_prop]
private theorem ringAddWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => ringAddWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  unfold ringAddWord
  fun_prop

@[local fun_prop]
private theorem ringAddWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => ringAddWord (b a) (x a) (y a)) encIn encBits :=
  ringAddWord_polyTime.comp (hb.prod (hx.prod hy))

@[local fun_prop]
private theorem ringSubWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => ringSubWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  let E := encProd encUnary (encProd encBits encBits)
  have hsum : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 ^ (p.1 + 1) + wordNat p.1 p.2.1) E encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop)
  have hdiff : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => 2 ^ (p.1 + 1) + wordNat p.1 p.2.1 - wordNat p.1 p.2.2)
      E encNat :=
    ComputableInPolyTime.binary_sub' hsum (by fun_prop)
  unfold ringSubWord
  exact ComputableInPolyTime.bitsLow (by fun_prop) hdiff

@[local fun_prop]
private theorem ringSubWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => ringSubWord (b a) (x a) (y a)) encIn encBits :=
  ringSubWord_polyTime.comp (hb.prod (hx.prod hy))

@[local fun_prop]
private theorem ringSmulWord_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => ringSmulWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encBits) encBits := by
  unfold ringSmulWord
  fun_prop

@[local fun_prop]
private theorem ringSmulWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b c : γ → ℕ} {x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => ringSmulWord (b a) (c a) (x a)) encIn encBits :=
  ringSmulWord_polyTime.comp ((hb.prod hc).prod hx)

@[local fun_prop]
private theorem labelZeroWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => labelZeroWord p.1 p.2)
      (encProd encUnary encUnary) encBits := by
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 + 1) * (p.1 + 1))
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (by fun_prop) (by fun_prop)
  unfold labelZeroWord
  exact (ComputableInPolyTime.bitsReplicate false).comp hw

@[local fun_prop]
private theorem labelZeroWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b d : γ → ℕ}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => labelZeroWord (b a) (d a)) encIn encBits :=
  labelZeroWord_polyTime.comp (hb.prod hd)

private abbrev encLabelTable : (ℕ × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encList encBits)

@[local fun_prop]
private theorem labelGet_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × (ℕ ⊕ ℕ) => labelGet p.1.1 p.1.2 p.2)
      (encProd encLabelTable encWireRef) encBits := by
  unfold labelGet
  refine ComputableInPolyTime.sumElimSnd (eg := encLabelTable)
    (ea := encUnary) (eb := encUnary) (ed := encBits)
    (left := fun a i => a.2.getD i []) (right := fun a j => a.2.getD (a.1 + j) []) ?_ ?_
  · fun_prop
  · have hidx : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.1.1 + q.2)
        (encProd encLabelTable encUnary) encUnary :=
      ComputableInPolyTime.unary_add' (by fun_prop) (by fun_prop)
    fun_prop

@[local fun_prop]
private theorem labelGet_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {labels : γ → List (List Bool)} {w : γ → ℕ ⊕ ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime labels encIn (encList encBits))
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun a => labelGet (n a) (labels a) (w a)) encIn encBits :=
  labelGet_polyTime.comp ((hn.prod hl).prod hw)

@[local fun_prop]
private theorem setLabel_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × (ℕ × List Bool) =>
        setLabel p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encLabelTable (encProd encUnary encBits))
      (encList encBits) := by
  have hidx : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (ℕ × List Bool) => p.1.1 + p.2.1)
      (encProd encLabelTable (encProd encUnary encBits)) encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop) (by fun_prop)
  unfold setLabel
  exact ComputableInPolyTime.listSetWithInput encBits (by fun_prop) hidx (by fun_prop)

@[local fun_prop]
private theorem setLabel_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {labels : γ → List (List Bool)} {y : γ → ℕ} {lbl : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime labels encIn (encList encBits))
    (hy : ComputableInPolyTime y encIn encUnary)
    (hlbl : ComputableInPolyTime lbl encIn encBits) :
    ComputableInPolyTime (fun a => setLabel (n a) (labels a) (y a) (lbl a))
      encIn (encList encBits) :=
  setLabel_polyTime.comp ((hn.prod hl).prod (hy.prod hlbl))

private theorem bitsRow_fst_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → ℕ} {x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun q : γ × ℕ => BitString.listRow (b q.1 + 1) q.2 (x q.1))
      (encProd encIn encUnary) encBits := by
  have hfst := ComputableInPolyTime.fst encIn encUnary
  exact ComputableInPolyTime.bitsRowWithInput
    (ComputableInPolyTime.unary_add' (hb.comp hfst) (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.snd encIn encUnary) (hx.comp hfst)

private theorem labelRangeFlatten_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → ℕ} {coord : γ × ℕ → List Bool}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcoord : ComputableInPolyTime coord (encProd encIn encUnary) encBits) :
    ComputableInPolyTime (fun a => ((List.range (d a + 1)).map fun i => coord (a, i)).flatten)
      encIn encBits :=
  ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)))
    hcoord)

private theorem labelBinWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {op : ℕ → List Bool → List Bool → List Bool}
    (hop : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => op p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits)
    {b d : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => labelBinWord op (b a) (d a) (x a) (y a)) encIn encBits :=
  labelRangeFlatten_comp_polyTime hd
    (hop.comp ((hb.comp (ComputableInPolyTime.fst encIn encUnary)).prod
      ((bitsRow_fst_polyTime hb hx).prod (bitsRow_fst_polyTime hb hy))))

@[local fun_prop]
private theorem labelAddWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b d : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => labelAddWord (b a) (d a) (x a) (y a)) encIn encBits :=
  labelBinWord_comp_polyTime ringAddWord_polyTime hb hd hx hy

@[local fun_prop]
private theorem labelSubWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b d : γ → ℕ} {x y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => labelSubWord (b a) (d a) (x a) (y a)) encIn encBits :=
  labelBinWord_comp_polyTime ringSubWord_polyTime hb hd hx hy

@[local fun_prop]
private theorem labelSmulWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b d c : γ → ℕ} {x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => labelSmulWord (b a) (d a) (c a) (x a)) encIn encBits :=
  labelRangeFlatten_comp_polyTime hd
    (ringSmulWord_comp_polyTime (hb.comp (ComputableInPolyTime.fst encIn encUnary))
      (hc.comp (ComputableInPolyTime.fst encIn encUnary)) (bitsRow_fst_polyTime hb hx))

@[local fun_prop]
private theorem labelTermSumWord_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List ((ℕ ⊕ ℕ) × ℕ) =>
        labelTermSumWord p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encLabelTable) encTermList)
      encBits := by
  let encP := encProd (encProd encUnary encUnary) encLabelTable
  let encIn := encProd encP encTermList
  let encStep := encProd (encProd encP encBits) (encProd encWireRef encNat)
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) × ((ℕ ⊕ ℕ) × ℕ) =>
        labelAddWord q.1.1.1.1 q.1.1.1.2 q.1.2
          (labelSmulWord q.1.1.1.1 q.1.1.1.2 q.2.2 (labelGet q.1.1.2.1 q.1.1.2.2 q.2.1)))
      encStep encBits := by
    have hb : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.1.1.1.1) encStep encUnary := by fun_prop
    have hd : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.1.1.1.2) encStep encUnary := by fun_prop
    have hn : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.1.1.2.1) encStep encUnary := by fun_prop
    have hl : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.1.1.2.2) encStep (encList encBits) := by fun_prop
    have hw : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.2.1) encStep encWireRef := by fun_prop
    have hc : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.2.2) encStep encNat := by fun_prop
    have hacc : ComputableInPolyTime (fun q : (((ℕ × ℕ) × (ℕ × List (List Bool))) × List Bool) ×
        ((ℕ ⊕ ℕ) × ℕ) => q.1.2) encStep encBits := by fun_prop
    have hlbl := labelGet_comp_polyTime hn hl hw
    have hsmul := labelSmulWord_comp_polyTime hb hd hc hlbl
    exact labelAddWord_comp_polyTime hb hd hacc hsmul
  unfold labelTermSumWord
  refine ComputableInPolyTime.foldlWith_inv (encIn := encIn) (encP := encP)
    (encA := encProd encWireRef encNat) (encB := encBits)
    (par := Prod.fst) (list := Prod.snd)
    (init := fun p => labelZeroWord p.1.1.1 p.1.1.2)
    (step := fun par acc t =>
      labelAddWord par.1.1 par.1.2 acc
        (labelSmulWord par.1.1 par.1.2 t.2 (labelGet par.2.1 par.2.2 t.1)))
    (inv := fun p acc => acc.length = (p.1.1.2 + 1) * (p.1.1.1 + 1))
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (fun _ => length_labelZeroWord _ _)
    (fun _ _ _ _ _ => length_labelAddWord _ _ _ _)
    (size := fun p => (p.1.1.2 + 1) * (p.1.1.1 + 1))
    (by growth_poly)
    (fun p acc hacc => by enc_len [hacc])

@[local fun_prop]
private theorem labelTermSumWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b d n : γ → ℕ} {labels : γ → List (List Bool)} {ts : γ → List ((ℕ ⊕ ℕ) × ℕ)}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime labels encIn (encList encBits))
    (hts : ComputableInPolyTime ts encIn encTermList) :
    ComputableInPolyTime (fun a => labelTermSumWord (b a) (d a) (n a) (labels a) (ts a))
      encIn encBits := by
  have h : ComputableInPolyTime (fun a => (((b a, d a), (n a, labels a)), ts a)) encIn
      (encProd (encProd (encProd encUnary encUnary) encLabelTable) encTermList) :=
    ((hb.prod hd).prod (hn.prod hl)).prod hts
  exact ComputableInPolyTime.comp'
    (f := fun p : ((ℕ × ℕ) × (ℕ × List (List Bool))) × List ((ℕ ⊕ ℕ) × ℕ) =>
      labelTermSumWord p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
    (g := fun a => (((b a, d a), (n a, labels a)), ts a))
    labelTermSumWord_polyTime h

private def simGateWord (b d n : ℕ) (hash : List Bool → List Bool → List Bool)
    (coins : List Bool) (st : List (List Bool) × List WordMaterial)
    (gc : WordSwitchGate × Bool) : List (List Bool) × List WordMaterial :=
  let lbls := st.1
  let mats := st.2
  let idx := mats.length
  let g := gc.1
  let isOpen := gc.2
  if decide (g.kind = 0) then
    (setLabel n lbls g.out (labelTermSumWord b d n lbls g.terms), mats ++ [none])
  else if decide (g.kind = 1) then
    let srcLbl := labelGet n lbls g.src
    let ctrlLbl := labelGet n lbls g.ctrl
    let ctrlBit := ctrlLbl.getD 0 false
    let w := (d + 1) * (b + 1)
    if isOpen then
      let rLbl := BitString.listRow w (n + idx) coins
      (setLabel n lbls g.out (labelAddWord b d srcLbl rLbl), mats ++ [some (.inl (!ctrlBit))])
    else
      let hLbl := hash ctrlLbl (encNat idx)
      (setLabel n lbls g.out (labelAddWord b d srcLbl hLbl), mats ++ [some (.inl ctrlBit)])
  else if decide (g.kind = 2) then
    let srcLbl := labelGet n lbls g.src
    let rhsLbl := labelGet n lbls g.rhs
    (lbls, mats ++ [some (.inr (labelSubWord b d rhsLbl srcLbl))])
  else (lbls, mats ++ [none])

private def simLoop (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (inp : SwitchSimInput) (coins : List Bool) : List (List Bool) × List WordMaterial :=
  let w := (d + 1) * (b + 1)
  let initLabels := BitString.listRows inp.numInputs w coins ++
    List.replicate inp.numInternal (labelZeroWord b d)
  (inp.gates.zip inp.controls).foldl (simGateWord b d inp.numInputs hash coins) (initLabels, [])

private def simViewWord (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (inp : SwitchSimInput) (coins : List Bool) : WordSwitchView :=
  let res := simLoop b d hash inp coins
  ⟨res.2, BitString.listRows inp.numInputs ((d + 1) * (b + 1)) coins⟩

/-- Uniform control-bit-conditioned PPT word simulator for garbled switch systems. -/
noncomputable def switchSimWord (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (inp : SwitchSimInput) :
    ProbComp WordSwitchView :=
  let b := ringBits k
  let d := labelDims k
  (simViewWord b d hash inp) <$>
    BitString.sampleList ((inp.numInputs + inp.gates.length) * ((d + 1) * (b + 1)))

private theorem length_encWordMaterial_le {w : ℕ} :
    ∀ {m : WordMaterial}, (∀ d, m = some (.inr d) → d.length = w) →
      (encWordMaterial m).length ≤ w + 4
  | none, _ => by simp [encWordMaterial]
  | some (.inl _), _ => by
    simp only [encWordMaterial, encSilentOption_some, encSum_inl, encBool_apply,
      List.length_cons, List.length_nil]
    omega
  | some (.inr d), hd => by
    have h := hd d rfl
    simp only [encWordMaterial, encSilentOption_some, encSum_inr, encBits_apply,
      List.length_cons, h]
    omega

private abbrev SimStepArg :=
  (((ℕ × ℕ) × (ℕ × List Bool)) × (List (List Bool) × List WordMaterial)) × (WordSwitchGate × Bool)

@[local fun_prop]
private theorem wordMaterial_colour_polyTime :
    ComputableInPolyTime (fun b : Bool => (some (.inl b) : WordMaterial)) encBool encWordMaterial :=
  by polytime

@[local fun_prop]
private theorem wordMaterial_shift_polyTime :
    ComputableInPolyTime (fun d : List Bool => (some (.inr d) : WordMaterial))
      encBits encWordMaterial :=
  by polytime

private abbrev encSimStepArg :=
  encProd (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encBits))
      (encProd (encList encBits) (encList encWordMaterial)))
    (encProd encWordSwitchGate encBool)

private theorem simGateWord_polyTime {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : SimStepArg =>
        simGateWord p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 hash p.1.1.2.2 p.1.2 p.2)
      encSimStepArg (encProd (encList encBits) (encList encWordMaterial)) := by
  have hh : ComputableInPolyTime (fun p : SimStepArg =>
      hash (labelGet p.1.1.2.1 p.1.2.1 p.2.1.ctrl) (encNat p.1.2.2.length))
      encSimStepArg encBits :=
    hhash.comp ((by fun_prop : ComputableInPolyTime (fun p : SimStepArg =>
      labelGet p.1.1.2.1 p.1.2.1 p.2.1.ctrl) encSimStepArg encBits).prod
      (ComputableInPolyTime.encoding_comp
        (ComputableInPolyTime.length_list_binary' (enc := encWordMaterial) (by fun_prop))))
  let hset (rhs : SimStepArg → List Bool)
      (hrhs : ComputableInPolyTime rhs encSimStepArg encBits) :
      ComputableInPolyTime (fun p : SimStepArg =>
        setLabel p.1.1.2.1 p.1.2.1 p.2.1.out
          (labelAddWord p.1.1.1.1 p.1.1.1.2 (labelGet p.1.1.2.1 p.1.2.1 p.2.1.src) (rhs p)))
        encSimStepArg (encList encBits) :=
    setLabel_comp_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (labelAddWord_comp_polyTime (by fun_prop) (by fun_prop)
        (labelGet_comp_polyTime (by fun_prop) (by fun_prop) (by fun_prop)) hrhs)
  have hopenLbl := hset _ (by polytime : ComputableInPolyTime (fun p : SimStepArg =>
    BitString.listRow ((p.1.1.1.2 + 1) * (p.1.1.1.1 + 1)) (p.1.1.2.1 + p.1.2.2.length)
      p.1.1.2.2) encSimStepArg encBits)
  have hclosedLbl := hset _ hh
  unfold simGateWord
  refine ComputableInPolyTime.ite (encC := encBool) (by polytime) (by polytime) ?_
  refine ComputableInPolyTime.ite (encC := encBool) (by polytime) ?_ ?_
  · exact ComputableInPolyTime.ite (encC := encBool) (by polytime)
      (hopenLbl.prod (by polytime)) (hclosedLbl.prod (by polytime))
  · exact ComputableInPolyTime.ite (encC := encBool) (by polytime) (by polytime) (by polytime)

private def simLoopInv (x : (ℕ × ℕ) × SwitchSimInput × List Bool)
    (consumed : List (WordSwitchGate × Bool))
    (st : List (List Bool) × List WordMaterial) : Prop :=
  st.2.length = consumed.length ∧
    st.1.length = x.2.1.numInputs + x.2.1.numInternal ∧
    (∀ l ∈ st.1, l.length = (x.1.2 + 1) * (x.1.1 + 1)) ∧
    (∀ m ∈ st.2, ∀ d, m = some (.inr d) → d.length = (x.1.2 + 1) * (x.1.1 + 1))

private theorem mem_append_wordMaterial_length {w : ℕ} {ms : List WordMaterial}
    (hms : ∀ m ∈ ms, ∀ d, m = some (.inr d) → d.length = w)
    {m₀ : WordMaterial} (hm₀ : ∀ d, m₀ = some (.inr d) → d.length = w) :
    ∀ m ∈ ms ++ [m₀], ∀ d, m = some (.inr d) → d.length = w := by
  intro m hm d hd
  rcases List.mem_append.mp hm with hm | hm
  · exact hms m hm d hd
  · obtain rfl := List.mem_singleton.mp hm
    exact hm₀ d hd

private theorem simLoopInv_preserve (hash : List Bool → List Bool → List Bool)
    (x : (ℕ × ℕ) × SwitchSimInput × List Bool)
    (consumed : List (WordSwitchGate × Bool))
    (st : List (List Bool) × List WordMaterial) (gc : WordSwitchGate × Bool)
    (hinv : simLoopInv x consumed st) :
    simLoopInv x (consumed ++ [gc])
      (simGateWord x.1.1 x.1.2 x.2.1.numInputs hash x.2.2 st gc) := by
  rcases hinv with ⟨h2, h1, hl, hm⟩
  simp only [simLoopInv, simGateWord]
  split_ifs <;>
    first
    | refine ⟨by simp [h2], by simp [setLabel, h1], fun l hl' => ?_,
        mem_append_wordMaterial_length hm fun _ h => nomatch h⟩;
      rcases List.mem_or_eq_of_mem_set hl' with hl' | rfl; exact hl l hl';
      first | exact length_labelTermSumWord _ _ _ _ _ | exact length_labelAddWord _ _ _ _
    | exact ⟨by simp [h2], h1, hl, mem_append_wordMaterial_length hm fun d hd => by
        cases hd; exact length_labelSubWord _ _ _ _⟩
    | exact ⟨by simp [h2], h1, hl, mem_append_wordMaterial_length hm fun _ h => nomatch h⟩

private theorem simLoopInv_enc_bound (p : (ℕ × ℕ) × SwitchSimInput × List Bool)
    (consumed : List (WordSwitchGate × Bool)) (st : List (List Bool) × List WordMaterial)
    (hpre : consumed <+: p.2.1.gates.zip p.2.1.controls)
    (hinv : simLoopInv p consumed st) :
    (encProd (encList encBits) (encList encWordMaterial) st).length ≤
      2 * ((p.2.1.numInputs + p.2.1.numInternal) * (2 * ((p.1.2 + 1) * (p.1.1 + 1)) + 1)) +
        1 + p.2.1.gates.length * (2 * ((p.1.2 + 1) * (p.1.1 + 1) + 4) + 1) := by
  rcases hinv with ⟨h2, h1, hl, hm⟩
  have hlen2 : st.2.length ≤ p.2.1.gates.length := by
    have hp := hpre.length_le
    have hz : (p.2.1.gates.zip p.2.1.controls).length ≤ p.2.1.gates.length := by simp
    omega
  have he1 : (encList encBits st.1).length ≤
      (p.2.1.numInputs + p.2.1.numInternal) * (2 * ((p.1.2 + 1) * (p.1.1 + 1)) + 1) :=
    length_encList_le_mul encBits h1.le fun l hl' => by
      rw [encBits_apply, hl l hl']
  have he2 : (encList encWordMaterial st.2).length ≤
      p.2.1.gates.length * (2 * ((p.1.2 + 1) * (p.1.1 + 1) + 4) + 1) :=
    length_encList_le_mul encWordMaterial hlen2 fun m hm' =>
      length_encWordMaterial_le (hm m hm')
  enc_len [he1, he2]

@[local fun_prop]
private theorem simLoop_polyTime {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => simLoop p.1.1 p.1.2 hash p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encSwitchSimInput encBits))
      (encProd (encList encBits) (encList encWordMaterial)) := by
  let encIn := encProd (encProd encUnary encUnary) (encProd encSwitchSimInput encBits)
  let encP := encProd (encProd encUnary encUnary) (encProd encUnary encBits)
  let encB := encProd (encList encBits) (encList encWordMaterial)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => p.1.1)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => p.1.2)
      encIn encUnary := by fun_prop
  have hni : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => p.2.1.numInputs) encIn encUnary := by
    fun_prop
  have hnum : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => p.2.1.numInternal) encIn encUnary := by
    fun_prop
  have hgates : ComputableInPolyTime (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => p.2.1.gates)
      encIn (encList encWordSwitchGate) := by fun_prop
  have hglen := ComputableInPolyTime.length_list' hgates
  exact (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encP := encP)
    (encA := encProd encWordSwitchGate encBool) (encB := encB)
    (par := fun p => ((p.1.1, p.1.2), (p.2.1.numInputs, p.2.2)))
    (list := fun p => p.2.1.gates.zip p.2.1.controls)
    (init := fun p => (BitString.listRows p.2.1.numInputs ((p.1.2 + 1) * (p.1.1 + 1)) p.2.2 ++
      List.replicate p.2.1.numInternal (labelZeroWord p.1.1 p.1.2), []))
    (step := fun par st gc => simGateWord par.1.1 par.1.2 par.2.1 hash par.2.2 st gc)
    (by polytime)
    ((ComputableInPolyTime.zip encWordSwitchGate encBool).comp (hgates.prod
      (ComputableInPolyTime.bitsToList.comp (by fun_prop : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × SwitchSimInput × List Bool => p.2.1.controls) encIn encBits))))
    (by polytime) (simGateWord_polyTime hhash)
    simLoopInv
    (fun p => by
      refine ⟨rfl, by simp [BitString.length_listRows], fun l hl => ?_, fun _ hm => nomatch hm⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact BitString.length_of_mem_listRows hl
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
        exact length_labelZeroWord _ _)
    (fun p consumed st gc _ hinv => simLoopInv_preserve hash p consumed st gc hinv)
    (size := fun p =>
      2 * ((p.2.1.numInputs + p.2.1.numInternal) * (2 * ((p.1.2 + 1) * (p.1.1 + 1)) + 1)) +
        1 + p.2.1.gates.length * (2 * ((p.1.2 + 1) * (p.1.1 + 1) + 4) + 1))
    (by growth_poly [hb, hd, hni, hnum, hglen])
    (fun p consumed st hpre hinv =>
      simLoopInv_enc_bound p consumed st hpre hinv)).1

@[local fun_prop]
private theorem simViewWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {b d : γ → ℕ} {inp : γ → SwitchSimInput} {coins : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn encSwitchSimInput)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun a => simViewWord (b a) (d a) hash (inp a) (coins a))
      encIn encWordSwitchView := by
  have hloop : ComputableInPolyTime (fun a => (simLoop (b a) (d a) hash (inp a) (coins a)).2)
      encIn (encList encWordMaterial) :=
    ComputableInPolyTime.snd' (enc₁ := encList encBits)
      (f := fun a => simLoop (b a) (d a) hash (inp a) (coins a))
      (ComputableInPolyTime.comp'
        (f := fun p : (ℕ × ℕ) × SwitchSimInput × List Bool =>
          simLoop p.1.1 p.1.2 hash p.2.1 p.2.2)
        (g := fun a => ((b a, d a), (inp a, coins a)))
        (simLoop_polyTime hhash) ((hb.prod hd).prod (hinp.prod hcoins)))
  unfold simViewWord
  exact encWordSwitchView_mk_polyTime hloop (by polytime)

theorem isPPTOn_switchSimWord {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool}
    (hring : ComputableInPolyTime ringBits encUnary encUnary)
    (hdim : ComputableInPolyTime labelDims encUnary encUnary)
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encUnary encSwitchSimInput) encWordSwitchView
      (fun p => switchSimWord ringBits labelDims hash p.1 p.2) := by
  have := hring
  have := hdim
  have := simViewWord_comp_polyTime hhash
    (encIn := encProd (encProd encUnary encSwitchSimInput) encBits)
    (b := fun q : (ℕ × SwitchSimInput) × List Bool => ringBits q.1.1)
    (d := fun q => labelDims q.1.1) (inp := fun q => q.1.2) (coins := fun q => q.2)
    (hring.comp (by fun_prop)) (hdim.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  ppt [switchSimWord]

/-- The real asymptotic control-bit switch garbling experiment against a two-stage adversary. -/
@[expose] noncomputable def switchRealExperiment (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, state) ← (B k).choose ()
    if admissibleSwitch (ringBits k) ch then
      match toSystem (ringBits k) ch with
      | some S =>
        let G ← garble S (hashAt (ringBits k) (labelDims k) hash)
          (colOf (ringBits k) (labelDims k))
        let V : SwitchView _ ch.numInputs := ⟨G.material, G.encode (ch.toInput (ringBits k))⟩
        (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V))
      | none => (B k).guess state none
    else (B k).guess state none

/-- The simulated asymptotic experiment calling `sim` on the challenge's public skeleton and
input-dependent control bits `ch.controls (ringBits k)`. -/
@[expose] noncomputable def switchSimExperiment (ringBits : ℕ → ℕ)
    {σ : Type} (sim : ℕ → SwitchSimInput → ProbComp WordSwitchView)
    (B : ℕ → SwitchAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, state) ← (B k).choose ()
    if admissibleSwitch (ringBits k) ch then
      let V ← sim k (ch.toSimInput (ringBits k))
      (B k).guess state (some V)
    else (B k).guess state none

/-- Distinguishing advantage of a two-stage adversary between real switch garbling and `sim`. -/
@[expose] noncomputable def switchControlSimAdvantage (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (sim : ℕ → SwitchSimInput → ProbComp WordSwitchView)
    (B : ℕ → SwitchAdversary σ) (k : ℕ) : NNReal :=
  Game.advantage (switchRealExperiment ringBits labelDims hash B k)
    (switchSimExperiment ringBits sim B k)

/-- Asymptotic control-bit-conditioned security: a single uniform strict PPT simulator on
`SwitchSimInput` induces views indistinguishable from real garbling to every uniform strict PPT
two-stage adversary. This exposes the two-stage PPT word-challenge interface needed by `#5293`
rather than full `[Heath2024]` Theorem 4 obliviousness (which additionally requires simulation
without input-dependent `controls`). -/
@[expose] def SwitchControlSimSecure (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop :=
  ∃ sim : ℕ → SwitchSimInput → ProbComp WordSwitchView,
    IsPPTOn (encProd encUnary encSwitchSimInput) encWordSwitchView (fun p => sim p.1 p.2) ∧
    ∀ {σ : Type} {encσ : σ ↪ List Bool} (B : ℕ → SwitchAdversary σ),
      TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
        encBool encσ B →
      Negligible fun k => switchControlSimAdvantage ringBits labelDims hash sim B k

private structure SwitchOracleCtx where
  /-- Ring bit-width `b` (`2 ^ (b + 1)`). -/
  b : ℕ
  /-- Label dimension index `d` (`d + 1` ring coordinates). -/
  d : ℕ
  /-- Number of input wires `n`. -/
  numInputs : ℕ
  /-- Gates of the switch system, in order. -/
  gates : List WordSwitchGate
  /-- Input values in `ZMod (2 ^ (b + 1))`. -/
  input : List ℕ
  /-- Internal wire values in `ZMod (2 ^ (b + 1))`. -/
  internal : List ℕ
  deriving DecidableEq

private enc_structure encSwitchOracleCtx : SwitchOracleCtx where
  b : encUnary,
  d : encUnary,
  numInputs : encUnary,
  gates : (encList encWordSwitchGate),
  input : (encList encNat),
  internal : (encList encNat)

private def SwitchChallenge.toOracleCtx (b d : ℕ) (ch : SwitchChallenge) :
    SwitchOracleCtx :=
  ⟨b, d, ch.numInputs, ch.gates, ch.input, ch.internal⟩

@[local fun_prop]
private theorem SwitchChallenge.toOracleCtx_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {b d : γ → ℕ} {ch : γ → SwitchChallenge}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hch : ComputableInPolyTime ch encIn encSwitchChallenge) :
    ComputableInPolyTime (fun a => (ch a).toOracleCtx (b a) (d a)) encIn
      encSwitchOracleCtx := by
  unfold SwitchChallenge.toOracleCtx
  fun_prop

private structure GateState where
  /-- Active label words for input and internal wires (`numInputs + numInternal` entries). -/
  labels : List (List Bool)
  /-- Garbled gate materials emitted so far. -/
  mats : List WordMaterial
  deriving DecidableEq

private enc_structure encGateState : GateState where
  labels : (encList encBits),
  mats : (encList encWordMaterial)

private def padWord (w : ℕ) (bs : List Bool) : List Bool :=
  bs.take w ++ List.replicate (w - bs.length) false

@[simp] private theorem length_padWord (w : ℕ) (bs : List Bool) : (padWord w bs).length = w := by
  simp only [padWord, List.length_append, List.length_take, List.length_replicate]
  omega

@[simp] private theorem padWord_eq_self {w : ℕ} {bs : List Bool} (h : bs.length = w) :
    padWord w bs = bs := by
  simp [padWord, h]

@[local fun_prop]
private theorem padWord_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {bs : γ → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun a => padWord (w a) (bs a)) encIn encBits := by
  unfold padWord
  polytime

private def wordGateStepSwitch (hash : List Bool → List Bool → List Bool)
    (ctx : SwitchOracleCtx) (st : GateState) (g : WordSwitchGate) :
    FunctionOracleComp Unit GateState :=
  let idx := st.mats.length
  let srcLbl := labelGet ctx.numInputs st.labels g.src
  let ctrlLbl := labelGet ctx.numInputs st.labels g.ctrl
  let ctrlBit := ctrlLbl.getD 0 false
  let w := (ctx.d + 1) * (ctx.b + 1)
  if isOpenWord ctx.b ctx.input ctx.internal g then
    let outWord := BitString.lowBits (ctx.b + 1) (ctx.internal.getD g.out 0)
    let srcWord := BitString.lowBits (ctx.b + 1) (wireValNat ctx.input ctx.internal g.src)
    let shiftWord := ringSubWord ctx.b outWord srcWord
    let req := padWord w ctrlLbl ++ shiftWord ++ encNat idx
    (fun reply =>
      ⟨setLabel ctx.numInputs st.labels g.out (labelAddWord ctx.b ctx.d srcLbl reply),
        st.mats ++ [some (.inl (!ctrlBit))]⟩) <$>
      (List.take w <$> ProbOracleComp.query ((), req))
  else
    let hLbl := hash ctrlLbl (encNat idx)
    pure ⟨setLabel ctx.numInputs st.labels g.out (labelAddWord ctx.b ctx.d srcLbl hLbl),
      st.mats ++ [some (.inl ctrlBit)]⟩

private def wordGateStep (hash : List Bool → List Bool → List Bool)
    (ctx : SwitchOracleCtx) (st : GateState) : FunctionOracleComp Unit GateState :=
  let idx := st.mats.length
  let g := ctx.gates.getD idx (WordSwitchGate.join (.inl 0) (.inl 0))
  if decide (g.kind = 0) then
    pure ⟨setLabel ctx.numInputs st.labels g.out
        (labelTermSumWord ctx.b ctx.d ctx.numInputs st.labels g.terms),
      st.mats ++ [none]⟩
  else if decide (g.kind = 1) then
    wordGateStepSwitch hash ctx st g
  else if decide (g.kind = 2) then
    let srcLbl := labelGet ctx.numInputs st.labels g.src
    let rhsLbl := labelGet ctx.numInputs st.labels g.rhs
    pure ⟨st.labels, st.mats ++ [some (.inr (labelSubWord ctx.b ctx.d rhsLbl srcLbl))]⟩
  else pure ⟨st.labels, st.mats ++ [none]⟩

private def switchReductionLoop (hash : List Bool → List Bool → List Bool)
    (ctx : SwitchOracleCtx) (initLabels : List (List Bool)) : FunctionOracleComp Unit GateState :=
  OracleComp.iterate ctx.gates.length (wordGateStep hash ctx) ⟨initLabels, []⟩

private noncomputable def switchReductionThen (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) (ch : SwitchChallenge) (state : σ) :
    FunctionOracleComp Unit Bool :=
  let b := ringBits k
  let d := labelDims k
  let w := (d + 1) * (b + 1)
  ProbOracleComp.sample (BitString.sampleList (ch.numInputs * w)) >>= fun coins =>
  switchReductionLoop hash (ch.toOracleCtx b d)
    (BitString.listRows ch.numInputs w coins ++
      List.replicate ch.numInternal (labelZeroWord b d)) >>= fun st =>
  ProbOracleComp.sample
    ((B k).guess state (some ⟨st.mats, BitString.listRows ch.numInputs w coins⟩))

/-- Uniform oracle-PPT CCR distinguisher reducing asymptotic switch-garbling privacy against
control-bit simulation (`switchSimWord`) to `ArithmeticCCR`. -/
noncomputable def switchReduction (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) : OracleDistinguisher := fun k _ => do
  let (ch, state) ← ProbOracleComp.sample ((B k).choose ())
  if admissibleSwitch (ringBits k) ch then
    switchReductionThen ringBits labelDims hash B k ch state
  else
    ProbOracleComp.sample ((B k).guess state none)

private theorem tweakCost_stepReq (b d idx t : ℕ) (ctrlLbl shiftWord : List Bool)
    (hshift : shiftWord.length = b + 1) :
    tweakCost b d t
        ((), padWord ((d + 1) * (b + 1)) ctrlLbl ++ shiftWord ++ encNat idx) =
      if idx = t then 1 else 0 := by
  let hdrLen := (d + 1) * (b + 1) + (b + 1)
  have hhdr : (padWord ((d + 1) * (b + 1)) ctrlLbl ++ shiftWord).length = hdrLen := by
    simp [hdrLen, hshift]
  have hlen : hdrLen ≤
      (padWord ((d + 1) * (b + 1)) ctrlLbl ++ shiftWord ++ encNat idx).length := by
    rw [List.length_append, hhdr]
    exact Nat.le_add_right _ _
  have hdrop : (padWord ((d + 1) * (b + 1)) ctrlLbl ++ shiftWord ++ encNat idx).drop hdrLen =
      encNat idx := List.drop_left' hhdr
  unfold tweakCost
  change (if hdrLen ≤ (padWord ((d + 1) * (b + 1)) ctrlLbl ++ shiftWord ++ encNat idx).length ∧
      (padWord ((d + 1) * (b + 1)) ctrlLbl ++ shiftWord ++ encNat idx).drop hdrLen = encNat t
    then 1 else 0) = if idx = t then 1 else 0
  rw [if_congr (and_iff_right hlen) rfl rfl, hdrop]
  by_cases h : idx = t
  · subst h; simp
  · simp [h]

private theorem mats_length_mem_wordGateStep (hash : List Bool → List Bool → List Bool)
    (ctx : SwitchOracleCtx) (st : GateState) (next : GateState)
    (hnext : next ∈ OracleComp.support (wordGateStep hash ctx st)) :
    next.mats.length = st.mats.length + 1 := by
  simp only [wordGateStep, wordGateStepSwitch] at hnext
  split_ifs at hnext <;> supp_cases hnext <;> simp

private theorem isCostBounded_wordGateStep (hash : List Bool → List Bool → List Bool)
    (ctx : SwitchOracleCtx) (st : GateState) (t : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (tweakCost ctx.b ctx.d t))
      (wordGateStep hash ctx st) (if st.mats.length = t then 1 else 0) := by
  unfold wordGateStep wordGateStepSwitch
  dsimp only
  split_ifs
  all_goals try exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  all_goals
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query _ _))).mono ?_
    rw [tweakCost_stepReq _ _ _ _ _ _ (length_ringSubWord _ _ _)]
    simp_all

private theorem isCostBounded_iterate_wordGateStep
    (hash : List Bool → List Bool → List Bool) (ctx : SwitchOracleCtx) (t : ℕ) :
    ∀ (kRem : ℕ) (st : GateState),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (tweakCost ctx.b ctx.d t))
        (OracleComp.iterate kRem (wordGateStep hash ctx) st)
        (if st.mats.length ≤ t then 1 else 0)
  | 0, st => .pure st _
  | kRem + 1, st => by
    rw [OracleComp.iterate_succ_bind]
    refine ((isCostBounded_wordGateStep hash ctx st t).bind_on_support
      (m := if st.mats.length + 1 ≤ t then 1 else 0) fun next hnext => ?_).mono ?_
    · rw [← mats_length_mem_wordGateStep hash ctx st next hnext]
      exact isCostBounded_iterate_wordGateStep hash ctx t kRem next
    · split_ifs <;> omega

/-- `switchReduction` makes at most one query with each tweak at every level `k`. -/
theorem isTweakUnique_switchReduction (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    CCR.Arithmetic.IsTweakUnique
      ((codec (ringBits k) (labelDims k)).adapt
        (switchReduction ringBits labelDims hash B k [])) := by
  intro t
  refine (codec (ringBits k) (labelDims k)).isCostBounded_adapt
    (wordCost := tweakCost (ringBits k) (labelDims k) t)
    (tweakCost_encodeQuery (ringBits k) (labelDims k) t) ?_
  unfold switchReduction switchReductionThen switchReductionLoop
  refine ((ProbOracleComp.isCostBounded_sample _ _).bind (m := 1) fun x => ?_).mono (by simp)
  rcases x with ⟨ch, state⟩
  dsimp only
  split_ifs
  · refine ((ProbOracleComp.isCostBounded_sample _ _).bind (m := 1) fun coins => ?_).mono
      (by simp)
    refine ((isCostBounded_iterate_wordGateStep hash (ch.toOracleCtx (ringBits k) (labelDims k))
      t ch.gates.length _).bind (m := 0) fun st =>
        ProbOracleComp.isCostBounded_sample _ _).mono ?_
    simp
  · exact (ProbOracleComp.isCostBounded_sample _ _).mono (by omega)

@[local fun_prop]
private theorem mkGateState_polyTime :
    ComputableInPolyTime
      (fun s : List (List Bool) × List WordMaterial => (⟨s.1, s.2⟩ : GateState))
      (encProd (encList encBits) (encList encWordMaterial)) encGateState := by
  fun_prop

@[local fun_prop]
private theorem mkGateState_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ls : γ → List (List Bool)} {ms : γ → List WordMaterial}
    (hls : ComputableInPolyTime ls encIn (encList encBits))
    (hms : ComputableInPolyTime ms encIn (encList encWordMaterial)) :
    ComputableInPolyTime (fun a => (⟨ls a, ms a⟩ : GateState)) encIn encGateState :=
  mkGateState_polyTime.comp (hls.prod hms)

private def ctxGate (p : SwitchOracleCtx × GateState) : WordSwitchGate :=
  p.1.gates.getD p.2.mats.length (WordSwitchGate.join (.inl 0) (.inl 0))

@[local fun_prop]
private theorem ctxGate_polyTime :
    ComputableInPolyTime ctxGate (encProd encSwitchOracleCtx encGateState) encWordSwitchGate := by
  unfold ctxGate
  exact ComputableInPolyTime.listGetDWithInput (by fun_prop)
    (ComputableInPolyTime.length_list' (encA := encWordMaterial) (by fun_prop)) _

private theorem wordGateStep_isOraclePPT {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (encProd encSwitchOracleCtx encGateState) encGateState
      (fun pair => wordGateStep hash pair.1 pair.2) := by
  have hh : ComputableInPolyTime (fun p : SwitchOracleCtx × GateState =>
      hash (labelGet p.1.numInputs p.2.labels (ctxGate p).ctrl) (encNat p.2.mats.length))
      (encProd encSwitchOracleCtx encGateState) encBits :=
    hhash.comp ((by fun_prop : ComputableInPolyTime (fun p : SwitchOracleCtx × GateState =>
      labelGet p.1.numInputs p.2.labels (ctxGate p).ctrl)
      (encProd encSwitchOracleCtx encGateState) encBits).prod
      (ComputableInPolyTime.encoding_comp
        (ComputableInPolyTime.length_list_binary' (enc := encWordMaterial) (by fun_prop))))
  let hlbls {γ : Type} {encIn : γ ↪ List Bool} (ctxFn : γ → SwitchOracleCtx × GateState)
      (hctx : ComputableInPolyTime ctxFn encIn (encProd encSwitchOracleCtx encGateState))
      (rhs : γ → List Bool) (hrhs : ComputableInPolyTime rhs encIn encBits) :
      ComputableInPolyTime (fun q =>
        setLabel (ctxFn q).1.numInputs (ctxFn q).2.labels (ctxGate (ctxFn q)).out
          (labelAddWord (ctxFn q).1.b (ctxFn q).1.d
            (labelGet (ctxFn q).1.numInputs (ctxFn q).2.labels (ctxGate (ctxFn q)).src) (rhs q)))
        encIn (encList encBits) :=
    setLabel_comp_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (labelAddWord_comp_polyTime (by fun_prop) (by fun_prop)
        (labelGet_comp_polyTime (by fun_prop) (by fun_prop) (by fun_prop)) hrhs)
  unfold wordGateStep
  refine IsOraclePPTOn.cond (by fun_prop) (ComputableInPolyTime.isOraclePPTOn (by polytime)) ?_
  refine IsOraclePPTOn.cond (by fun_prop) ?_ (IsOraclePPTOn.cond (by fun_prop)
    (ComputableInPolyTime.isOraclePPTOn (by polytime))
    (ComputableInPolyTime.isOraclePPTOn (by polytime)))
  unfold wordGateStepSwitch
  refine IsOraclePPTOn.cond (by fun_prop) ?_ ?_
  · have hreq : ComputableInPolyTime (fun p : SwitchOracleCtx × GateState =>
        padWord ((p.1.d + 1) * (p.1.b + 1)) (labelGet p.1.numInputs p.2.labels (ctxGate p).ctrl) ++
        ringSubWord p.1.b (BitString.lowBits (p.1.b + 1) (p.1.internal.getD (ctxGate p).out 0))
          (BitString.lowBits (p.1.b + 1) (wireValNat p.1.input p.1.internal (ctxGate p).src)) ++
        encNat p.2.mats.length) (encProd encSwitchOracleCtx encGateState) encBits := by polytime
    exact (IsOraclePPTOn.query_take () hreq (by polytime)).map_with
      (mkGateState_comp_polyTime (hlbls _ (by fun_prop) _ (by fun_prop)) (by polytime))
  · exact ComputableInPolyTime.isOraclePPTOn
      (mkGateState_comp_polyTime (hlbls id (by fun_prop) _ hh) (by polytime))

private def gateStateInv (x : SwitchOracleCtx × List (List Bool)) (i : ℕ) (st : GateState) : Prop :=
  let w := (x.1.d + 1) * (x.1.b + 1)
  st.labels.length = x.2.length ∧
    (∀ l ∈ st.labels, l ∈ x.2 ∨ l.length = w) ∧
    st.mats.length = i ∧
    ∀ m ∈ st.mats, ∀ d, m = some (.inr d) → d.length = w

private theorem gateStateInv_setLabel_len {n N : ℕ} {ls : List (List Bool)} {idx : ℕ}
    {v : List Bool} (hlen : ls.length = N) : (setLabel n ls idx v).length = N := by
  simp [setLabel, hlen]

private theorem gateStateInv_setLabel_mem {n w : ℕ} {orig ls : List (List Bool)} {idx : ℕ}
    {v : List Bool} (hmem : ∀ l ∈ ls, l ∈ orig ∨ l.length = w) (hv : v.length = w) :
    ∀ l ∈ setLabel n ls idx v, l ∈ orig ∨ l.length = w := by
  intro l hl
  simp only [setLabel] at hl
  rcases List.mem_or_eq_of_mem_set hl with h1 | rfl
  · exact hmem l h1
  · exact .inr hv

private theorem gateStateInv_preserve (hash : List Bool → List Bool → List Bool)
    (x : SwitchOracleCtx × List (List Bool)) (i : ℕ) (st : GateState)
    (_ : i < x.1.gates.length) (hinv : gateStateInv x i st)
    (next : GateState) (hnext : next ∈ OracleComp.support (wordGateStep hash x.1 st)) :
    gateStateInv x (i + 1) next := by
  rcases hinv with ⟨hlenL, hmemL, hlenM, hmemM⟩
  simp only [wordGateStep, wordGateStepSwitch] at hnext
  split_ifs at hnext <;> supp_cases hnext <;>
    first
    | exact ⟨gateStateInv_setLabel_len hlenL,
        gateStateInv_setLabel_mem hmemL (by first
          | exact length_labelTermSumWord _ _ _ _ _ | exact length_labelAddWord _ _ _ _),
        by simp [hlenM], mem_append_wordMaterial_length hmemM fun _ h => nomatch h⟩
    | exact ⟨hlenL, hmemL, by simp [hlenM], mem_append_wordMaterial_length hmemM fun d hd => by
        cases hd; exact length_labelSubWord _ _ _ _⟩
    | exact ⟨hlenL, hmemL, by simp [hlenM],
        mem_append_wordMaterial_length hmemM fun _ h => nomatch h⟩

private theorem gateStateInv_bound (a : SwitchOracleCtx × List (List Bool)) (i : ℕ) (st : GateState)
    (hi : i ≤ a.1.gates.length) (hinv : gateStateInv a i st) :
    (encGateState st).length ≤
      2 * (a.2.length * (2 * ((encList encBits a.2).length + (a.1.d + 1) * (a.1.b + 1)) + 1) +
        a.1.gates.length * (2 * ((a.1.d + 1) * (a.1.b + 1) + 4) + 1)) + 12 := by
  rcases hinv with ⟨hlenL, hmemL, hlenM, hmemM⟩
  have hlabels : (encList encBits st.labels).length ≤
      a.2.length * (2 * ((encList encBits a.2).length + (a.1.d + 1) * (a.1.b + 1)) + 1) := by
    rw [← hlenL]
    refine length_encList_le_mul encBits le_rfl fun l hl => ?_
    rcases hmemL l hl with h | h
    · have := length_le_encList_of_mem encBits h
      simp only [encBits_apply] at this ⊢
      omega
    · simp only [encBits_apply]; omega
  have hmats : (encList encWordMaterial st.mats).length ≤
      a.1.gates.length * (2 * ((a.1.d + 1) * (a.1.b + 1) + 4) + 1) :=
    length_encList_le_mul encWordMaterial (hlenM ▸ hi) fun m hm =>
      length_encWordMaterial_le (hmemM m hm)
  enc_len [encGateState_apply, hlabels, hmats]

private theorem switchReductionLoop_isOraclePPT {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (Operation := Unit) (encProd encSwitchOracleCtx (encList encBits)) encGateState
      (fun a => switchReductionLoop hash a.1 a.2) := by
  let encIn := encProd encSwitchOracleCtx (encList encBits)
  have hcount : ComputableInPolyTime
      (fun a : SwitchOracleCtx × List (List Bool) => a.1.gates.length) encIn encUnary :=
    ComputableInPolyTime.length_list' (encA := encWordSwitchGate) (by fun_prop)
  have ha2len : ComputableInPolyTime
      (fun a : SwitchOracleCtx × List (List Bool) => a.2.length) encIn encUnary :=
    ComputableInPolyTime.length_list' (encA := encBits) (by fun_prop)
  have hb : ComputableInPolyTime (fun a : SwitchOracleCtx × List (List Bool) => a.1.b)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun a : SwitchOracleCtx × List (List Bool) => a.1.d)
      encIn encUnary := by fun_prop
  have ha2 : ComputableInPolyTime (fun a : SwitchOracleCtx × List (List Bool) => a.2)
      encIn (encList encBits) := by fun_prop
  have hsize : PolyBounded (fun a => (encIn a).length)
      fun a : SwitchOracleCtx × List (List Bool) =>
        2 * (a.2.length * (2 * ((encList encBits a.2).length + (a.1.d + 1) * (a.1.b + 1)) + 1) +
          a.1.gates.length * (2 * ((a.1.d + 1) * (a.1.b + 1) + 4) + 1)) + 12 := by
    growth_poly [hcount, ha2len, hb, hd, ha2]
  exact (IsOraclePPTOn.iterateWith_spec (input := encIn) (stateEncoding := encGateState)
    hcount (encGateState_mk_polyTime ha2 (ComputableInPolyTime.const []))
    ((wordGateStep_isOraclePPT hhash).preprocess (by fun_prop :
      ComputableInPolyTime (fun p : (SwitchOracleCtx × List (List Bool)) × GateState =>
        (p.1.1, p.2)) (encProd encIn encGateState) (encProd encSwitchOracleCtx encGateState)))
    gateStateInv (fun a => ⟨rfl, fun _ h => .inl h, rfl, fun _ h => by cases h⟩)
    (gateStateInv_preserve hash) hsize gateStateInv_bound).1

/-- `switchReduction` is uniform strict oracle PPT whenever `ringBits`, `labelDims`, `hash`, and
the two-stage adversary `B` are PPT. -/
theorem isOraclePPT_switchReduction {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool} {σ : Type} {encσ : σ ↪ List Bool}
    (hring : ComputableInPolyTime ringBits encUnary encUnary)
    (hdim : ComputableInPolyTime labelDims encUnary encUnary)
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {B : ℕ → SwitchAdversary σ}
    (hB : TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
      encBool encσ B) :
    IsOraclePPT encBool (switchReduction ringBits labelDims hash B) := by
  have := switchReductionLoop_isOraclePPT hhash
  have := hB.choose
  have := hB.guess
  ppt [switchReduction, switchReductionThen]

private def LabelStateRel (b d n N : ℕ)
    (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (labels : List (List Bool)) : Prop :=
  labels.length = n + N ∧
    ∀ w w', toWire? n N w = some w' → labelGet n labels w = switchLabelBits b d (A w')

private theorem listRow_toX_switchLabelBits (b d n : ℕ) (coins : List Bool) :
    BitString.listRows n ((d + 1) * (b + 1)) coins =
      List.ofFn fun i : Fin n =>
        switchLabelBits b d
          (switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [BitString.listRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact (switchLabelBits_switchLabelOfWord b d (BitString.length_listRow _ _ _)).symm

private theorem labelStateRel_init (b d n N : ℕ) (coins : List Bool) :
    LabelStateRel b d n N
      (Sum.elim (fun i : Fin n =>
          switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) 0)
      (BitString.listRows n ((d + 1) * (b + 1)) coins ++
        List.replicate N (labelZeroWord b d)) := by
  refine ⟨by simp, fun w w' hw => ?_⟩
  cases w with
  | inl i =>
    simp only [toWire?] at hw
    split_ifs at hw with hi
    obtain rfl := Option.some.inj hw
    simp only [labelGet, Sum.elim_inl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi])]
    simp only [BitString.listRows, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, Option.getD_some]
    exact (switchLabelBits_switchLabelOfWord b d (BitString.length_listRow _ _ _)).symm
  | inr j =>
    simp only [toWire?] at hw
    split_ifs at hw with hj
    obtain rfl := Option.some.inj hw
    simp only [labelGet, Sum.elim_inr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      BitString.length_listRows, Nat.add_sub_cancel_left]
    simp [hj, labelZeroWord_eq_switchLabelBits]

private theorem labelStateRel_setLabel {b d n N : ℕ}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))} {labels : List (List Bool)}
    (hrel : LabelStateRel b d n N A labels) (y : Fin N)
    (lbl' : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    LabelStateRel b d n N (Function.update A (.inr y) lbl')
      (setLabel n labels y.val (switchLabelBits b d lbl')) := by
  refine ⟨by simp [setLabel, hrel.1], fun w w' hw => ?_⟩
  have hlen : labels.length = n + N := hrel.1
  cases w with
  | inl i =>
    simp only [toWire?] at hw
    split_ifs at hw with hi
    obtain rfl := Option.some.inj hw
    simp only [labelGet, Sum.elim_inl, setLabel, List.getD_eq_getElem?_getD,
      Function.update_of_ne (show (Sum.inl ⟨i, hi⟩ : Fin n ⊕ Fin N) ≠ .inr y by simp)]
    rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hrel.2 (.inl i) (.inl ⟨i, hi⟩) (by simp [toWire?, hi])
  | inr j =>
    simp only [toWire?] at hw
    split_ifs at hw with hj
    obtain rfl := Option.some.inj hw
    simp only [labelGet, Sum.elim_inr, setLabel, List.getD_eq_getElem?_getD]
    by_cases hji : j = y.val
    · subst hji
      have hlt : n + y.val < labels.length := by omega
      simp [List.getElem?_set_self hlt, Function.update]
    · have hne' : (Sum.inr ⟨j, hj⟩ : Fin n ⊕ Fin N) ≠ .inr y := fun h =>
        hji (congrArg Fin.val (Sum.inr.inj h))
      rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
        Function.update_of_ne hne']
      exact hrel.2 (.inr j) (.inr ⟨j, hj⟩) (by simp [toWire?, hj])

private theorem toSystem_eq_some_gates {b : ℕ} {ch : SwitchChallenge}
    {S : SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    (hs : toSystem b ch = some S) :
    ch.gates.mapM (toGate? b ch.numInputs ch.numInternal) = some S.gates := by
  unfold toSystem at hs
  cases hgs : ch.gates.mapM (toGate? b ch.numInputs ch.numInternal) with
  | none => simp [hgs] at hs
  | some typedGs =>
    cases houts : ch.outputs.mapM (toWire? ch.numInputs ch.numInternal) with
    | none => simp [hgs, houts] at hs
    | some outs =>
      rw [hgs, houts] at hs
      dsimp only [Bind.bind, Option.bind] at hs
      split_ifs at hs
      cases hs
      rfl

private theorem wordGateStepSwitch_req_eq {b d idx : ℕ} {ch : SwitchChallenge}
    {labels : List (List Bool)} {A : Fin ch.numInputs ⊕ Fin ch.numInternal →
      Fin (d + 1) → ZMod (2 ^ (b + 1))}
    {g : WordSwitchGate} {src' ctrl' : Fin ch.numInputs ⊕ Fin ch.numInternal}
    {y : Fin ch.numInternal}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hsrc : toWire? ch.numInputs ch.numInternal g.src = some src')
    (hctrl : toWire? ch.numInputs ch.numInternal g.ctrl = some ctrl') (hy : g.out = y.val) :
    padWord ((d + 1) * (b + 1)) (labelGet ch.numInputs labels g.ctrl) ++
        ringSubWord b (BitString.lowBits (b + 1) (ch.internal.getD g.out 0))
          (BitString.lowBits (b + 1) (wireValNat ch.input ch.internal g.src)) ++ encNat idx =
      ((codec b d).encodeQuery ⟨A ctrl', idx,
        ch.toAssignment b (.inr y) - ch.toAssignment b src'⟩).2 := by
  have hclbl := hrel.2 g.ctrl ctrl' hctrl
  have hpad : padWord ((d + 1) * (b + 1)) (labelGet ch.numInputs labels g.ctrl) =
      switchLabelBits b d (A ctrl') := by
    rw [hclbl, padWord_eq_self (length_switchLabelBits _ _ _)]
  have hout : BitString.lowBits (b + 1) (ch.internal.getD g.out 0) =
      ringWord b (ch.toAssignment b (.inr y)) := by
    apply lowBits_eq_ringWord_of_cast_eq
    simp [SwitchChallenge.toAssignment, hy]
  have hsrcW : BitString.lowBits (b + 1) (wireValNat ch.input ch.internal g.src) =
      ringWord b (ch.toAssignment b src') := by
    apply lowBits_eq_ringWord_of_cast_eq
    exact wireValNat_cast_of_toWire? hsrc
  rw [hpad, hout, hsrcW, ringSubWord_ringWord]
  rfl

private theorem eval_wordGateStep_aff {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {g' : SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hk : g.kind = 0) (hg : toGate? b ch.numInputs ch.numInternal g = some g')
    (hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    {cont : GateState → PMF (List WordMaterial)}
    {cont' : Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
      (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      PMF (List WordMaterial)}
    (hcont : ∀ m A' labels', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont ⟨labels', matsPrefix ++ [wordMaterialOf b d m]⟩ = cont' (m, A')) :
    (ProbComp.eval ((wordGateStep hash (ch.toOracleCtx b d) ⟨labels, matsPrefix⟩).run
        ((codec b d).functionOracle O))).bind cont =
      (ProbComp.eval ((reduceGate (hashAt b d hash) (colOf b d)
          (ch.toAssignment b) matsPrefix.length A g').run O)).bind cont' := by
  simp only [toGate?, hk, beq_self_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hg
  rcases hg with ⟨typedTerms, hterms, hg⟩
  split_ifs at hg with ho
  obtain rfl := Option.some.inj hg
  have hrel' : LabelStateRel b d ch.numInputs ch.numInternal
      (Function.update A (.inr ⟨g.out, ho⟩) (SwitchGate.termSum A typedTerms))
      (setLabel ch.numInputs labels g.out (labelTermSumWord b d ch.numInputs labels g.terms)) := by
    rw [labelTermSumWord_switchLabelBits hrel.2 hterms]
    exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
  simp only [wordGateStep, SwitchChallenge.toOracleCtx, hget, hk, decide_true, ↓reduceIte,
    ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind, reduceGate]
  exact hcont .none _ _ hrel'

private theorem eval_wordGateStep_switch_closed {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {src' ctrl' : Fin ch.numInputs ⊕ Fin ch.numInternal} {y : Fin ch.numInternal}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hk : g.kind = 1) (hsrc : toWire? ch.numInputs ch.numInternal g.src = some src')
    (hctrl : toWire? ch.numInputs ch.numInternal g.ctrl = some ctrl') (hy : g.out = y.val)
    (hopen : isOpenWord b ch.input ch.internal g = false)
    (hctrl0 : ch.toAssignment b ctrl' = 0)
    (hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    {cont : GateState → PMF (List WordMaterial)}
    {cont' : Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
      (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      PMF (List WordMaterial)}
    (hcont : ∀ m A' labels', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont ⟨labels', matsPrefix ++ [wordMaterialOf b d m]⟩ = cont' (m, A')) :
    (ProbComp.eval ((wordGateStep hash (ch.toOracleCtx b d) ⟨labels, matsPrefix⟩).run
        ((codec b d).functionOracle O))).bind cont =
      (ProbComp.eval ((reduceGate (hashAt b d hash) (colOf b d) (ch.toAssignment b)
          matsPrefix.length A (.switch src' y ctrl')).run O)).bind cont' := by
  have hrel' : LabelStateRel b d ch.numInputs ch.numInternal
      (Function.update A (.inr y) (A src' + hashAt b d hash (A ctrl') matsPrefix.length))
      (setLabel ch.numInputs labels g.out
        (labelAddWord b d (labelGet ch.numInputs labels g.src)
          (hash (labelGet ch.numInputs labels g.ctrl) (encNat matsPrefix.length)))) := by
    rw [hrel.2 _ _ hsrc, hrel.2 _ _ hctrl, labelAddWord_switchLabelBits, hy]
    exact labelStateRel_setLabel hrel y _
  have hmat : some (.inl ((labelGet ch.numInputs labels g.ctrl).getD 0 false)) =
      wordMaterialOf b d (.colour (colOf b d (A ctrl'))) := by
    rw [hrel.2 _ _ hctrl, ← colOf_eq_one_iff]
    rfl
  simp only [wordGateStep, wordGateStepSwitch, SwitchChallenge.toOracleCtx, hget, hk,
    show decide (1 = 0) = false from rfl, decide_true, Bool.false_eq_true, ↓reduceIte, hopen,
    ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind, reduceGate, hctrl0, hmat]
  exact hcont _ _ _ hrel'

private theorem eval_wordGateStep_switch_open {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {src' ctrl' : Fin ch.numInputs ⊕ Fin ch.numInternal} {y : Fin ch.numInternal}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hk : g.kind = 1) (hsrc : toWire? ch.numInputs ch.numInternal g.src = some src')
    (hctrl : toWire? ch.numInputs ch.numInternal g.ctrl = some ctrl') (hy : g.out = y.val)
    (hopen : isOpenWord b ch.input ch.internal g = true)
    (hctrl0 : ch.toAssignment b ctrl' ≠ 0)
    (hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    {cont : GateState → PMF (List WordMaterial)}
    {cont' : Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
      (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      PMF (List WordMaterial)}
    (hcont : ∀ m A' labels', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont ⟨labels', matsPrefix ++ [wordMaterialOf b d m]⟩ = cont' (m, A')) :
    (ProbComp.eval ((wordGateStep hash (ch.toOracleCtx b d) ⟨labels, matsPrefix⟩).run
        ((codec b d).functionOracle O))).bind cont =
      (ProbComp.eval ((reduceGate (hashAt b d hash) (colOf b d) (ch.toAssignment b)
          matsPrefix.length A (.switch src' y ctrl')).run O)).bind cont' := by
  have hreq := wordGateStepSwitch_req_eq (idx := matsPrefix.length) hrel hsrc hctrl hy
  have hmat : some (.inl (!((labelGet ch.numInputs labels g.ctrl).getD 0 false))) =
      wordMaterialOf b d (.colour (colOf b d (A ctrl') + 1)) := by
    rw [hrel.2 _ _ hctrl, ← colOf_add_one_eq_not]
    rfl
  simp only [wordGateStep, wordGateStepSwitch, SwitchChallenge.toOracleCtx, hget, hk,
    show decide (1 = 0) = false from rfl, decide_true, Bool.false_eq_true, ↓reduceIte, hopen,
    ProbOracleComp.run_map, ProbOracleComp.run_query, reduceGate, hctrl0, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map]
  have hpair : ((), padWord ((d + 1) * (b + 1)) (labelGet ch.numInputs labels g.ctrl) ++
        ringSubWord b (BitString.lowBits (b + 1) (ch.internal.getD g.out 0))
          (BitString.lowBits (b + 1) (wireValNat ch.input ch.internal g.src)) ++
        encNat matsPrefix.length) =
      (codec b d).encodeQuery ⟨A ctrl', matsPrefix.length,
        ch.toAssignment b (.inr y) - ch.toAssignment b src'⟩ :=
    Prod.ext rfl hreq
  rw [hpair, functionOracle_codec_encodeQuery, ProbComp.eval_map, PMF.bind_map, PMF.bind_bind]
  simp only [PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have htake : (switchLabelBits b d r).take ((d + 1) * (b + 1)) = switchLabelBits b d r :=
    List.take_of_length_le (length_switchLabelBits b d r).le
  have hrel' : LabelStateRel b d ch.numInputs ch.numInternal
      (Function.update A (.inr y) (A src' + r))
      (setLabel ch.numInputs labels g.out
        (labelAddWord b d (labelGet ch.numInputs labels g.src) (switchLabelBits b d r))) := by
    rw [hrel.2 _ _ hsrc, labelAddWord_switchLabelBits, switchLabelOfWord_switchLabelBits, hy]
    exact labelStateRel_setLabel hrel y _
  simp only [Function.comp_def, htake, hmat]
  exact hcont (.colour (colOf b d (A ctrl') + 1)) _ _ hrel'

private theorem eval_wordGateStep_switch {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {g' : SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hk : g.kind = 1) (hg : toGate? b ch.numInputs ch.numInternal g = some g')
    (hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    {cont : GateState → PMF (List WordMaterial)}
    {cont' : Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
      (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      PMF (List WordMaterial)}
    (hcont : ∀ m A' labels', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont ⟨labels', matsPrefix ++ [wordMaterialOf b d m]⟩ = cont' (m, A')) :
    (ProbComp.eval ((wordGateStep hash (ch.toOracleCtx b d) ⟨labels, matsPrefix⟩).run
        ((codec b d).functionOracle O))).bind cont =
      (ProbComp.eval ((reduceGate (hashAt b d hash) (colOf b d)
          (ch.toAssignment b) matsPrefix.length A g').run O)).bind cont' := by
  have hisOpen := isOpen_of_toGate? (inp := ch.input) (int_ := ch.internal) hg
  simp only [toGate?, hk, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Option.bind_eq_some_iff] at hg
  rcases hg with ⟨src', hsrc, ctrl', hctrl, hg⟩
  split_ifs at hg with ho
  obtain rfl := Option.some.inj hg
  have hassign : rawAssign b ch.numInputs ch.numInternal ch.input ch.internal =
      ch.toAssignment b := rfl
  rw [hassign] at hisOpen
  by_cases hctrl0 : ch.toAssignment b ctrl' = 0
  · have hopen : isOpenWord b ch.input ch.internal g = false := by
      simpa [SwitchGate.isOpen, hctrl0] using hisOpen.symm
    exact eval_wordGateStep_switch_closed hash hrel hk hsrc hctrl rfl hopen hctrl0 hget hcont
  · have hopen : isOpenWord b ch.input ch.internal g = true := by
      simpa [SwitchGate.isOpen, hctrl0] using hisOpen.symm
    exact eval_wordGateStep_switch_open hash hrel hk hsrc hctrl rfl hopen hctrl0 hget hcont

private theorem eval_wordGateStep_join {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {g' : SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hk : g.kind = 2) (hg : toGate? b ch.numInputs ch.numInternal g = some g')
    (hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    {cont : GateState → PMF (List WordMaterial)}
    {cont' : Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
      (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      PMF (List WordMaterial)}
    (hcont : ∀ m A' labels', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont ⟨labels', matsPrefix ++ [wordMaterialOf b d m]⟩ = cont' (m, A')) :
    (ProbComp.eval ((wordGateStep hash (ch.toOracleCtx b d) ⟨labels, matsPrefix⟩).run
        ((codec b d).functionOracle O))).bind cont =
      (ProbComp.eval ((reduceGate (hashAt b d hash) (colOf b d)
          (ch.toAssignment b) matsPrefix.length A g').run O)).bind cont' := by
  simp only [toGate?, hk, show (2 == 0) = false from rfl,
    show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
  rcases hg with ⟨lhs', hlhs, rhs', hrhs, rfl⟩
  simp only [wordGateStep, SwitchChallenge.toOracleCtx, hget, hk,
    show decide (2 = 0) = false from rfl, show decide (2 = 1) = false from rfl, decide_true,
    Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind,
    hrel.2 _ _ hlhs, reduceGate]
  rw [hrel.2 _ _ hrhs, labelSubWord_switchLabelBits]
  simpa [wordMaterialOf] using hcont (.shift (A rhs' - A lhs')) A labels hrel

private theorem eval_wordGateStep {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {g' : SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hg : toGate? b ch.numInputs ch.numInternal g = some g')
    (hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    {cont : GateState → PMF (List WordMaterial)}
    {cont' : Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
      (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      PMF (List WordMaterial)}
    (hcont : ∀ m A' labels', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont ⟨labels', matsPrefix ++ [wordMaterialOf b d m]⟩ = cont' (m, A')) :
    (ProbComp.eval ((wordGateStep hash (ch.toOracleCtx b d) ⟨labels, matsPrefix⟩).run
        ((codec b d).functionOracle O))).bind cont =
      (ProbComp.eval ((reduceGate (hashAt b d hash) (colOf b d)
          (ch.toAssignment b) matsPrefix.length A g').run O)).bind cont' := by
  by_cases hk0 : g.kind = 0
  · exact eval_wordGateStep_aff hash hrel hk0 hg hget hcont
  · by_cases hk1 : g.kind = 1
    · exact eval_wordGateStep_switch hash hrel hk1 hg hget hcont
    · by_cases hk2 : g.kind = 2
      · exact eval_wordGateStep_join hash hrel hk2 hg hget hcont
      · have h0 : (g.kind == 0) = false := beq_false_of_ne hk0
        have h1 : (g.kind == 1) = false := beq_false_of_ne hk1
        have h2 : (g.kind == 2) = false := beq_false_of_ne hk2
        simp [toGate?, h0, h1, h2] at hg

private theorem eval_switchReductionLoop {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool)
    (remaining : List WordSwitchGate)
    {typedRemaining : List (SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1))))}
    {matsPrefix : List WordMaterial} {labels : List (List Bool)}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hdrop : ch.gates.drop matsPrefix.length = remaining)
    (hmap : remaining.mapM (toGate? b ch.numInputs ch.numInternal) = some typedRemaining)
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels) :
    (ProbComp.eval (ProbOracleComp.run (OracleComp.iterate remaining.length
        (wordGateStep hash (ch.toOracleCtx b d)) ⟨labels, matsPrefix⟩)
        ((codec b d).functionOracle O))).map GateState.mats =
      (ProbComp.eval ((reduceGates (hashAt b d hash) (colOf b d) (ch.toAssignment b)
          matsPrefix.length typedRemaining A).run O)).map
        (fun rest => matsPrefix ++ rest.map (wordMaterialOf b d)) := by
  induction remaining generalizing typedRemaining matsPrefix labels A with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
    subst hmap
    simp [reduceGates, List.length_nil, OracleComp.iterate_zero, ProbOracleComp.run_pure,
      ProbComp.eval_pure, PMF.map, PMF.pure_bind]
  | cons g gs ih =>
    rcases List.forall₂_cons_left_iff.mp (List.mapM_eq_some_iff_forall₂.mp hmap) with
      ⟨g', typedGs, hg, hgs, rfl⟩
    have hgsM := List.mapM_eq_some_iff_forall₂.mpr hgs
    have hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g := by
      have h0 := congrArg (fun xs => xs[0]?) hdrop
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
      simp [List.getD_eq_getElem?_getD, h0]
    simp only [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.run_bind,
      ProbComp.eval_bind, PMF.map_bind, reduceGates]
    refine eval_wordGateStep hash hrel hg hget fun m A' labels' hrel' => ?_
    have hdrop' : ch.gates.drop (matsPrefix ++ [wordMaterialOf b d m]).length = gs := by
      rw [List.length_append, List.length_singleton, ← List.drop_drop, hdrop]
      rfl
    have hrec := ih hdrop' hgsM hrel'
    simp only [List.length_append, List.length_singleton] at hrec
    simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
      Function.comp_def, List.map_cons, List.append_assoc, List.singleton_append] at hrec ⊢
    exact hrec

/-- Running the `codec`-adapted word reduction `switchReduction` against any arithmetic oracle `O`
has the exact distribution of sampling `(ch, state)` from `(B k).choose ()` and, on admissible
challenges (`toSystem (ringBits k) ch = some S`), running the concrete typed `Switch.reduction`
against `O` with distinguisher `V ↦ (B k).guess state (some (wordViewOf b d V))`. -/
theorem eval_run_switchReduction (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ)
    (O : CCR.Arithmetic.Query (Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))
        (ZMod (2 ^ (ringBits k + 1))) →
      ProbComp (Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))) :
    ProbComp.eval (((codec (ringBits k) (labelDims k)).adapt
        (switchReduction ringBits labelDims hash B k [])).run O) =
      ProbComp.eval (do
        let (ch, state) ← (B k).choose ()
        if admissibleSwitch (ringBits k) ch then
          match toSystem (ringBits k) ch with
          | some S =>
            (Switch.reduction S (hashAt (ringBits k) (labelDims k) hash)
              (colOf (ringBits k) (labelDims k)) (ch.toAssignment (ringBits k))
              (fun V => (B k).guess state
                (some (wordViewOf (ringBits k) (labelDims k) V)))).run O
          | none => (B k).guess state none
        else (B k).guess state none) := by
  rw [OracleCodec.run_adapt]
  simp only [switchReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleSwitch (ringBits k) ch = true
  · obtain ⟨S, hsys, _, _, _⟩ := toSystem_of_admissible hadm
    have hmap := toSystem_eq_some_gates hsys
    have hloop (coins : List Bool) :=
      eval_switchReductionLoop (O := O) hash ch.gates (matsPrefix := [])
        (by rfl) hmap (labelStateRel_init (ringBits k) (labelDims k) ch.numInputs
          ch.numInternal coins)
    simp only [hadm, ↓reduceIte, hsys, switchReductionThen, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, BitString.eval_sampleList,
      switchReductionLoop, SwitchChallenge.toOracleCtx, Switch.reduction, ProbComp.eval_uniform]
    conv_rhs =>
      rw [← uniformList_map_switchLabelOfWord (ringBits k) (labelDims k) ch.numInputs,
        PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    have hrows :=
      (listRow_toX_switchLabelBits (ringBits k) (labelDims k) ch.numInputs coins).symm
    have hev : (ProbComp.eval (ProbOracleComp.run (OracleComp.iterate ch.gates.length
          (wordGateStep hash ⟨ringBits k, labelDims k, ch.numInputs, ch.gates, ch.input,
            ch.internal⟩)
          ⟨BitString.listRows ch.numInputs ((labelDims k + 1) * (ringBits k + 1)) coins ++
            List.replicate ch.numInternal (labelZeroWord (ringBits k) (labelDims k)), []⟩)
          ((codec (ringBits k) (labelDims k)).functionOracle O))).bind
        (fun st => ProbComp.eval ((B k).guess state (some ⟨st.mats,
          BitString.listRows ch.numInputs ((labelDims k + 1) * (ringBits k + 1)) coins⟩))) =
        ((ProbComp.eval (ProbOracleComp.run (OracleComp.iterate ch.gates.length
          (wordGateStep hash (ch.toOracleCtx (ringBits k) (labelDims k)))
          ⟨BitString.listRows ch.numInputs ((labelDims k + 1) * (ringBits k + 1)) coins ++
            List.replicate ch.numInternal (labelZeroWord (ringBits k) (labelDims k)), []⟩)
          ((codec (ringBits k) (labelDims k)).functionOracle O))).map GateState.mats).bind
        (fun ms => ProbComp.eval ((B k).guess state (some ⟨ms,
          BitString.listRows ch.numInputs
            ((labelDims k + 1) * (ringBits k + 1)) coins⟩))) := by
      rw [PMF.bind_map]; rfl
    rw [hev, hloop, PMF.bind_map]
    simp [Function.comp_def, wordViewOf, hrows]
  · simp [hadm]

private def simGateDet {n N b d : ℕ}
    (H : (Fin (d + 1) → ZMod (2 ^ (b + 1))) → ℕ → (Fin (d + 1) → ZMod (2 ^ (b + 1))))
    (col : (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2) (i : ℕ)
    (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (r : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    SwitchGate n N (ZMod (2 ^ (b + 1))) → Bool →
      Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
        (Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
  | .affine terms _ y, _ => (.none, Function.update A (.inr y) (SwitchGate.termSum A terms))
  | .switch x y c, false =>
    (.colour (col (A c)), Function.update A (.inr y) (A x + H (A c) i))
  | .switch x y c, true => (.colour (col (A c) + 1), Function.update A (.inr y) (A x + r))
  | .join x y, _ => (.shift (A y - A x), A)

private theorem eval_simGate {n N b d : ℕ}
    (H : (Fin (d + 1) → ZMod (2 ^ (b + 1))) → ℕ → (Fin (d + 1) → ZMod (2 ^ (b + 1))))
    (col : (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2) (i : ℕ)
    (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (g : SwitchGate n N (ZMod (2 ^ (b + 1)))) (b0 : Bool) :
    ProbComp.eval (Switch.simGate H col i A g b0) =
      (PMF.uniformOfFintype (Fin (d + 1) → ZMod (2 ^ (b + 1)))).map
        (fun r => simGateDet H col i A r g b0) := by
  cases g with
  | affine _ _ _ =>
    simp only [Switch.simGate, simGateDet, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm
  | switch _ _ _ =>
    cases b0
    · simp only [Switch.simGate, simGateDet, ProbComp.eval_pure]
      exact (PMF.map_const _ _).symm
    · simp [Switch.simGate, simGateDet, ProbComp.eval_uniform]
  | join _ _ =>
    simp only [Switch.simGate, simGateDet, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm

private def simGatesDet {n N b d : ℕ}
    (H : (Fin (d + 1) → ZMod (2 ^ (b + 1))) → ℕ → (Fin (d + 1) → ZMod (2 ^ (b + 1))))
    (col : (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2) :
    (i : ℕ) → (gs : List (SwitchGate n N (ZMod (2 ^ (b + 1))))) → List Bool →
      (Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      (Fin gs.length → Fin (d + 1) → ZMod (2 ^ (b + 1))) →
      List (Material (Fin (d + 1) → ZMod (2 ^ (b + 1))))
  | _, [], _, _, _ => []
  | i, g :: gs, b0 :: bs, A, seeds =>
    let p := simGateDet H col i A (seeds 0) g b0
    p.1 :: simGatesDet H col (i + 1) gs bs p.2 (fun j => seeds j.succ)
  | _, _ :: _, [], _, _ => []

private theorem eval_simGates {n N b d : ℕ}
    (H : (Fin (d + 1) → ZMod (2 ^ (b + 1))) → ℕ → (Fin (d + 1) → ZMod (2 ^ (b + 1))))
    (col : (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2) :
    ∀ (i : ℕ) (gs : List (SwitchGate n N (ZMod (2 ^ (b + 1))))) (bs : List Bool)
      (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))),
      bs.length = gs.length →
      ProbComp.eval (Switch.simGates H col i gs bs A) =
        (PMF.uniformOfFintype (Fin gs.length → Fin (d + 1) → ZMod (2 ^ (b + 1)))).map
          (fun seeds => simGatesDet H col i gs bs A seeds)
  | i, [], bs, A, hbs => by
    cases bs with
    | nil =>
      simp only [Switch.simGates, ProbComp.eval_pure]
      exact (PMF.map_const _ _).symm
    | cons _ _ => simp at hbs
  | i, g :: gs, bs, A, hbs => by
    cases bs with
    | nil => simp at hbs
    | cons b0 bs =>
      have hbs' : bs.length = gs.length := by simpa using hbs
      have ih := eval_simGates H col (i + 1) gs bs
      simp only [Switch.simGates, ProbComp.eval_bind, eval_simGate, ProbComp.eval_pure,
        List.length_cons, ih _ hbs', PMF.bind_map]
      relabel_uniform Fin.consEquiv
        (fun _ : Fin (gs.length + 1) => Fin (d + 1) → ZMod (2 ^ (b + 1))) with r

private theorem simGateWord_step {b d n N : ℕ} (hash : List Bool → List Bool → List Bool)
    (coins : List Bool) {g : WordSwitchGate}
    {g' : SwitchGate n N (ZMod (2 ^ (b + 1)))} {b0 : Bool}
    {labels : List (List Bool)} {matsPrefix : List WordMaterial}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    {r : Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d n N A labels) (hg : toGate? b n N g = some g')
    (hr : BitString.listRow ((d + 1) * (b + 1)) (n + matsPrefix.length) coins =
      switchLabelBits b d r) :
    let next := simGateWord b d n hash coins (labels, matsPrefix) (g, b0)
    let p := simGateDet (hashAt b d hash) (colOf b d) matsPrefix.length A r g' b0
    next.2 = matsPrefix ++ [wordMaterialOf b d p.1] ∧ LabelStateRel b d n N p.2 next.1 := by
  by_cases hk0 : g.kind = 0
  · simp only [toGate?, hk0, beq_self_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hg
    rcases hg with ⟨typedTerms, hterms, hg⟩
    split_ifs at hg with ho
    obtain rfl := Option.some.inj hg
    simp only [simGateWord, hk0, decide_true, ↓reduceIte, simGateDet, wordMaterialOf, true_and]
    rw [labelTermSumWord_switchLabelBits hrel.2 hterms]
    exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
  · by_cases hk1 : g.kind = 1
    · simp only [toGate?, hk1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Option.bind_eq_some_iff] at hg
      rcases hg with ⟨src', hsrc, ctrl', hctrl, hg⟩
      split_ifs at hg with ho
      obtain rfl := Option.some.inj hg
      cases b0 with
      | false =>
        have hcol : some (.inl ((labelGet n labels g.ctrl).getD 0 false)) =
            wordMaterialOf b d (.colour (colOf b d (A ctrl'))) := by
          rw [hrel.2 _ _ hctrl, ← colOf_eq_one_iff]; rfl
        have hrel' : LabelStateRel b d n N
            (Function.update A (.inr ⟨g.out, ho⟩)
              (A src' + hashAt b d hash (A ctrl') matsPrefix.length))
            (setLabel n labels g.out (labelAddWord b d (labelGet n labels g.src)
              (hash (labelGet n labels g.ctrl) (encNat matsPrefix.length)))) := by
          rw [hrel.2 _ _ hsrc, hrel.2 _ _ hctrl, labelAddWord_switchLabelBits]
          exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
        simp only [simGateWord, hk1, show decide (1 = 0) = false from rfl, decide_true,
          Bool.false_eq_true, ↓reduceIte, simGateDet, hcol, wordMaterialOf, true_and]
        exact hrel'
      | true =>
        have hcol : some (.inl (!((labelGet n labels g.ctrl).getD 0 false))) =
            wordMaterialOf b d (.colour (colOf b d (A ctrl') + 1)) := by
          rw [hrel.2 _ _ hctrl, ← colOf_add_one_eq_not]; rfl
        have hrel' : LabelStateRel b d n N (Function.update A (.inr ⟨g.out, ho⟩) (A src' + r))
            (setLabel n labels g.out (labelAddWord b d (labelGet n labels g.src)
              (BitString.listRow ((d + 1) * (b + 1)) (n + matsPrefix.length) coins))) := by
          rw [hrel.2 _ _ hsrc, hr, labelAddWord_switchLabelBits, switchLabelOfWord_switchLabelBits]
          exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
        simp only [simGateWord, hk1, show decide (1 = 0) = false from rfl, decide_true,
          Bool.false_eq_true, ↓reduceIte, simGateDet, hcol, wordMaterialOf, true_and]
        exact hrel'
    · by_cases hk2 : g.kind = 2
      · simp only [toGate?, hk2, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
        rcases hg with ⟨lhs', hlhs, rhs', hrhs, rfl⟩
        simpa [simGateWord, hk2, simGateDet, wordMaterialOf, hrel.2 _ _ hlhs,
          hrel.2 _ _ hrhs, labelSubWord_switchLabelBits] using hrel
      · have h0 : (g.kind == 0) = false := beq_false_of_ne hk0
        have h1 : (g.kind == 1) = false := beq_false_of_ne hk1
        have h2 : (g.kind == 2) = false := beq_false_of_ne hk2
        simp [toGate?, h0, h1, h2] at hg

private theorem simLoop_eq_simGatesDet {b d n N : ℕ} (hash : List Bool → List Bool → List Bool)
    (coins : List Bool) :
    ∀ (gs : List WordSwitchGate) (typedGs : List (SwitchGate n N (ZMod (2 ^ (b + 1)))))
      (bs : List Bool) (labels : List (List Bool)) (matsPrefix : List WordMaterial)
      (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
      (seeds : Fin typedGs.length → Fin (d + 1) → ZMod (2 ^ (b + 1))),
      gs.mapM (toGate? b n N) = some typedGs →
      bs.length = gs.length →
      LabelStateRel b d n N A labels →
      (∀ j : Fin typedGs.length,
        BitString.listRow ((d + 1) * (b + 1)) (n + matsPrefix.length + j.val) coins =
          switchLabelBits b d (seeds j)) →
      ((gs.zip bs).foldl (simGateWord b d n hash coins) (labels, matsPrefix)).2 =
        matsPrefix ++
          (simGatesDet (hashAt b d hash) (colOf b d) matsPrefix.length typedGs bs A seeds).map
            (wordMaterialOf b d)
  | [], typedGs, bs, labels, matsPrefix, A, seeds, hmap, hbs, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
    subst hmap
    simp [simGatesDet]
  | g :: gs, typedGs, bs, labels, matsPrefix, A, seeds, hmap, hbs, hrel, hseeds => by
    rcases List.forall₂_cons_left_iff.mp (List.mapM_eq_some_iff_forall₂.mp hmap) with
      ⟨g', typedGs', hg, hgs, rfl⟩
    have hgsM := List.mapM_eq_some_iff_forall₂.mpr hgs
    cases bs with
    | nil => simp at hbs
    | cons b0 bs =>
      have hbs' : bs.length = gs.length := by simpa using hbs
      have h0 : BitString.listRow ((d + 1) * (b + 1)) (n + matsPrefix.length) coins =
          switchLabelBits b d (seeds 0) := by
        simpa using hseeds 0
      obtain ⟨hmats, hrel'⟩ := simGateWord_step hash coins (b0 := b0) hrel hg h0
      have ih := simLoop_eq_simGatesDet hash coins gs typedGs' bs
        (simGateWord b d n hash coins (labels, matsPrefix) (g, b0)).1
        (matsPrefix ++ [wordMaterialOf b d (simGateDet (hashAt b d hash) (colOf b d)
          matsPrefix.length A (seeds 0) g' b0).1])
        (simGateDet (hashAt b d hash) (colOf b d) matsPrefix.length A (seeds 0) g' b0).2
        (fun j => seeds j.succ) hgsM hbs' hrel' fun j => by
          have hj := hseeds j.succ
          simpa [Nat.add_assoc, Nat.add_comm 1 j.val] using hj
      have hstep : simGateWord b d n hash coins (labels, matsPrefix) (g, b0) =
          ((simGateWord b d n hash coins (labels, matsPrefix) (g, b0)).1,
            matsPrefix ++ [wordMaterialOf b d (simGateDet (hashAt b d hash) (colOf b d)
              matsPrefix.length A (seeds 0) g' b0).1]) :=
        Prod.ext rfl hmats
      rw [List.zip_cons_cons, List.foldl_cons, hstep, ih]
      simp [simGatesDet, List.append_assoc]

private def splitSimCoinsEquiv (b d n m : ℕ) :
    (Fin (n + m) → Fin (d + 1) → ZMod (2 ^ (b + 1))) ≃
      (Fin n → Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
        (Fin m → Fin (d + 1) → ZMod (2 ^ (b + 1))) where
  toFun Z := (fun i => Z (Fin.castAdd m i), fun j => Z (Fin.natAdd n j))
  invFun p := Fin.addCases p.1 p.2
  left_inv Z := by
    funext i
    refine Fin.addCases (fun a => by simp) (fun b => by simp) i
  right_inv p := by
    ext x <;> simp

private theorem simViewWord_toSimInput_eq (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (ch : SwitchChallenge)
    {S : SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    (hs : toSystem b ch = some S) (heq_len : S.gates.length = ch.gates.length)
    (coins : List Bool) :
    simViewWord b d hash (ch.toSimInput b) coins =
      ⟨(simGatesDet (hashAt b d hash) (colOf b d) 0 S.gates (ch.controls b)
          (Sum.elim (fun i => switchLabelOfWord b d
            (BitString.listRow ((d + 1) * (b + 1)) (Fin.castAdd ch.gates.length i).val coins))
            0)
          (fun j => switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1))
            (Fin.natAdd ch.numInputs (j.cast heq_len)).val coins))).map (wordMaterialOf b d),
        List.ofFn fun i : Fin ch.numInputs => switchLabelBits b d (switchLabelOfWord b d
          (BitString.listRow ((d + 1) * (b + 1))
            (Fin.castAdd ch.gates.length i).val coins))⟩ := by
  have hgs := toSystem_eq_some_gates hs
  have hctrls' : (ch.controls b).length = ch.gates.length := by simp [SwitchChallenge.controls]
  have hfold := simLoop_eq_simGatesDet hash coins ch.gates S.gates (ch.controls b)
    (BitString.listRows ch.numInputs ((d + 1) * (b + 1)) coins ++
      List.replicate ch.numInternal (labelZeroWord b d)) []
    (Sum.elim (fun i => switchLabelOfWord b d
      (BitString.listRow ((d + 1) * (b + 1)) (Fin.castAdd ch.gates.length i).val coins)) 0)
    (fun j => switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1))
      (Fin.natAdd ch.numInputs (j.cast heq_len)).val coins))
    hgs hctrls' (labelStateRel_init b d ch.numInputs ch.numInternal coins) fun j => by
      simp only [List.length_nil, Nat.add_zero, Fin.val_natAdd, Fin.val_cast]
      exact (switchLabelBits_switchLabelOfWord b d (BitString.length_listRow _ _ _)).symm
  have hrows : BitString.listRows ch.numInputs ((d + 1) * (b + 1)) coins =
      List.ofFn fun i : Fin ch.numInputs => switchLabelBits b d (switchLabelOfWord b d
        (BitString.listRow ((d + 1) * (b + 1)) (Fin.castAdd ch.gates.length i).val coins)) :=
    listRow_toX_switchLabelBits b d ch.numInputs coins
  simp only [simViewWord, simLoop, SwitchChallenge.toSimInput]
  rw [hfold, hrows]
  rfl

private theorem eval_switchSimWord (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) {ch : SwitchChallenge}
    {S : SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (ringBits k + 1)))}
    (hs : toSystem (ringBits k) ch = some S) :
    ProbComp.eval (switchSimWord ringBits labelDims hash k (ch.toSimInput (ringBits k))) =
      (ProbComp.eval (Switch.simulate S (hashAt (ringBits k) (labelDims k) hash)
        (colOf (ringBits k) (labelDims k)) (ch.controls (ringBits k)))).map
        (wordViewOf (ringBits k) (labelDims k)) := by
  have hgs := toSystem_eq_some_gates hs
  have heq_len : S.gates.length = ch.gates.length :=
    (List.mapM_eq_some_iff_forall₂.mp hgs).length_eq.symm
  have hctrls : (ch.controls (ringBits k)).length = S.gates.length := by
    simp [SwitchChallenge.controls, heq_len]
  have hsim : (ProbComp.eval (Switch.simulate S (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k)) (ch.controls (ringBits k)))).map
      (wordViewOf (ringBits k) (labelDims k)) =
      (PMF.uniformOfFintype
        ((Fin ch.numInputs → Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))) ×
        (Fin S.gates.length → Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))))).map
        (fun p =>
          ⟨(simGatesDet (hashAt (ringBits k) (labelDims k) hash)
              (colOf (ringBits k) (labelDims k)) 0 S.gates (ch.controls (ringBits k))
              (Sum.elim p.1 0) p.2).map (wordMaterialOf (ringBits k) (labelDims k)),
            List.ofFn fun i => switchLabelBits (ringBits k) (labelDims k) (p.1 i)⟩) := by
    simp only [Switch.simulate, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      eval_simGates _ _ _ _ _ _ hctrls]
    have hbind_map : ∀ {α β γ : Type} (m : PMF α) (f : α → β) (g : β → γ),
        (m.bind fun b => PMF.pure (f b)).map g = m.map (fun b => g (f b)) := fun m f g => by
      rw [PMF.map_bind]
      simp only [PMF.map, PMF.pure_bind, Function.comp_def]
    rw [PMF.map_bind]
    simp_rw [hbind_map, PMF.map_comp, Function.comp_def]
    rw [Probability.PMF.uniformOfFintype_bind_map]
    rfl
  rw [hsim]
  simp only [switchSimWord, ProbComp.eval_map, BitString.eval_sampleList]
  conv_lhs =>
    rw [show simViewWord (ringBits k) (labelDims k) hash (ch.toSimInput (ringBits k)) =
      (fun p : (Fin ch.numInputs → Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))) ×
          (Fin ch.gates.length → Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))) =>
        ⟨(simGatesDet (hashAt (ringBits k) (labelDims k) hash)
            (colOf (ringBits k) (labelDims k)) 0 S.gates (ch.controls (ringBits k))
            (Sum.elim p.1 0) (fun j => p.2 (j.cast heq_len))).map
            (wordMaterialOf (ringBits k) (labelDims k)),
          List.ofFn fun i => switchLabelBits (ringBits k) (labelDims k) (p.1 i)⟩) ∘
        (splitSimCoinsEquiv (ringBits k) (labelDims k) ch.numInputs ch.gates.length) ∘
        (fun coins (i : Fin (ch.numInputs + ch.gates.length)) =>
          switchLabelOfWord (ringBits k) (labelDims k)
            (BitString.listRow ((labelDims k + 1) * (ringBits k + 1)) i.val coins)) from
      funext (simViewWord_toSimInput_eq (ringBits k) (labelDims k) hash ch hs heq_len)]
    simp only [SwitchChallenge.toSimInput]
    rw [← PMF.map_comp, ← PMF.map_comp, uniformList_map_switchLabelOfWord]
  relabel_uniform ((splitSimCoinsEquiv (ringBits k) (labelDims k) ch.numInputs
    ch.gates.length).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.piCongrLeft' (fun _ => Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))
        (finCongr heq_len.symm))))

private theorem switchRealExperiment_eq_realGame (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    CCR.Arithmetic.realGame (hashAt (ringBits k) (labelDims k) hash)
        (colOf (ringBits k) (labelDims k))
        ((codec (ringBits k) (labelDims k)).adapt
          (switchReduction ringBits labelDims hash B k [])) =
      switchRealExperiment ringBits labelDims hash B k := by
  simp only [CCR.Arithmetic.realGame, PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [eval_run_switchReduction, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  simp only [switchRealExperiment, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleSwitch (ringBits k) ch = true
  · obtain ⟨S, hsys, hwf, hsat, _⟩ := toSystem_of_admissible hadm
    have hred := Switch.realGame_reduction hwf hsat (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k))
      (fun V => (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V)))
    simp only [CCR.Arithmetic.realGame, PRF.realExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform] at hred
    simp only [hadm, ↓reduceIte, hsys]
    rw [hred]
    simp [Switch.realGame, ProbComp.eval_bind]
  · simp [hadm, PMF.bind_const]

private theorem switchSimExperiment_eq_idealGame (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    CCR.Arithmetic.idealGame ((codec (ringBits k) (labelDims k)).adapt
        (switchReduction ringBits labelDims hash B k [])) =
      switchSimExperiment ringBits (switchSimWord ringBits labelDims hash) B k := by
  simp only [CCR.Arithmetic.idealGame, eval_run_switchReduction, ProbComp.eval_bind,
    switchSimExperiment]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, state⟩ _ => ?_
  by_cases hadm : admissibleSwitch (ringBits k) ch = true
  · obtain ⟨S, hsys, _, _, hctrl⟩ := toSystem_of_admissible hadm
    have hid := Switch.idealGame_reduction S (hashAt (ringBits k) (labelDims k) hash)
      (colOf (ringBits k) (labelDims k)) (ch.toAssignment (ringBits k))
      (fun V => (B k).guess state (some (wordViewOf (ringBits k) (labelDims k) V)))
    have hsim := eval_switchSimWord ringBits labelDims hash k hsys
    simp only [CCR.Arithmetic.idealGame] at hid
    simp only [hadm, ↓reduceIte, hsys, hid, Switch.simGame, ProbComp.eval_bind, hctrl, hsim,
      PMF.bind_map, Function.comp_def]
  · simp [hadm]

/-- **Per-instance advantage equality for asymptotic control-bit simulation.** The distinguishing
advantage of any two-stage adversary `B` between `switchRealExperiment` and `switchSimWord`
at security parameter `k` equals `CCR.Arithmetic.advantage` of the `codec`-adapted word
reduction `switchReduction`. -/
theorem switchControlSimAdvantage_eq (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) {σ : Type}
    (B : ℕ → SwitchAdversary σ) (k : ℕ) :
    switchControlSimAdvantage ringBits labelDims hash
        (switchSimWord ringBits labelDims hash) B k =
      CCR.Arithmetic.advantage (hashAt (ringBits k) (labelDims k) hash)
        (colOf (ringBits k) (labelDims k))
        ((codec (ringBits k) (labelDims k)).adapt
          (switchReduction ringBits labelDims hash B k [])) := by
  rw [switchControlSimAdvantage, CCR.Arithmetic.advantage,
    switchRealExperiment_eq_realGame, switchSimExperiment_eq_idealGame]

/-- Step toward asymptotic oblivious switch-garbling privacy under ArithmeticCCR: for any
two-stage PPT adversary `B`, the control-bit-conditioned distinguishing advantage against
`switchSimWord` is negligible under `ArithmeticCCR ringBits labelDims hash`. -/
theorem ArithmeticCCR.negligible_switchControlSimAdvantage {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool} (h : ArithmeticCCR ringBits labelDims hash)
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → SwitchAdversary σ}
    (hB : TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
      encBool encσ B) :
    Negligible fun k =>
      switchControlSimAdvantage ringBits labelDims hash
        (switchSimWord ringBits labelDims hash) B k := by
  have hneg := h.secure _
    ⟨isOraclePPT_switchReduction h.ringBits_polyTime h.labelDims_polyTime h.polyTime hB,
      fun k => isTweakUnique_switchReduction ringBits labelDims hash B k⟩
  simpa only [switchControlSimAdvantage_eq] using hneg

/-- Step toward asymptotic oblivious switch-garbling privacy under ArithmeticCCR: `switchSimWord`
is a uniform strict PPT simulator witnessing `SwitchControlSimSecure ringBits labelDims hash`
whenever `ArithmeticCCR ringBits labelDims hash` holds. -/
theorem ArithmeticCCR.switchControlSimSecure {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool} (h : ArithmeticCCR ringBits labelDims hash) :
    SwitchControlSimSecure ringBits labelDims hash :=
  ⟨switchSimWord ringBits labelDims hash,
    isPPTOn_switchSimWord h.ringBits_polyTime h.labelDims_polyTime h.polyTime,
    fun _ hB => h.negligible_switchControlSimAdvantage hB⟩

end Cslib.Crypto.Garbling.Switch
