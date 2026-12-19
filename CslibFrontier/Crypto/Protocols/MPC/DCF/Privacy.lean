/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.DCF

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Fixed-depth, fixed-width single-key PRG privacy for DCF and DIF

This module proves asymptotic computational single-key privacy (in the seed length `lam`, at fixed
domain depth `d` and fixed output width `m`) for the `ZMod (2 ^ m)` tree-based distributed
comparison function (`CslibFrontier.Crypto.Protocols.MPC.DCF`) and derived two-key distributed
interval function (`difGenZMod`), from a uniform strict-PPT pseudorandom generator
`G : {0,1}^lam → {0,1}^{2 * lam + 2 * m + 2}` (after [BoyleGilboaIshai2016] and
[BoyleChandranGilboaGuptaIshaiKumarRathee2021]).

## Scope

This module is an intermediate security step (not a source-registered formalization; no primary
source PDF was inspected locally, so no internal theorem/page locators are asserted):
- The domain depth `d`, output bit-width `m`, party bit `b`, and target function parameters
  `(α, β_lt, β_eq)` (or interval `(a, b, β)`) are fixed outside the security parameter `lam`.
- Every PRG hybrid hop reduction `dcfHopReduction` is certified uniform strict PPT
  (`isPPT_dcfHopReduction`), and the two DIF hybrid post-processors are likewise certified PPT
  inside `dif_singleKey_indistinguishable`.
- Polynomial-growth `d(lam)` / `m(lam)` families and adaptive target selection remain open
  (`#5293`).

## Proof outline

A 6-field affine bijection maps the hidden party's ideal `(2 * lam + 2 * m + 2)`-bit expansion
`(s_L, v_L, t_L, s_R, v_R, t_R)` to `(seedCW, ctrlL, ctrlR, valCW, s_other', V_α')` for both party
indices `b ∈ {false, true}`. Thus each ideal hybrid hop emits a uniform `(lam + m + 2)`-bit
correction word and refreshes both the hidden seed and the running accumulator `V_α'`
independently. At the final hybrid `j = d`, `cwOut` is one-time-padded (by `V_α^{(d)}` for all
`lam` when `1 ≤ d`, and by the hidden root seed once `m ≤ lam` when `d = 0`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DCF.uniformDCFKeyWord`: ideal single-party DCF key word (uniform
  `lam`-bit seed, fixed party control bit `b`, and `d * (lam + m + 2) + m` uniform tail bits).
* `Cslib.Crypto.Protocols.MPC.DCF.dcfHopReduction`: uniform strict-PPT PRG reduction for hop `j`.
* `Cslib.Crypto.Protocols.MPC.DCF.uniformDIFKeyWord`: ideal single-party DIF key word (two
  independent `uniformDCFKeyWord` samples concatenated).
* `Cslib.Crypto.Protocols.MPC.DCF.difRealPost`, `.difIdealPost`: uniform strict-PPT DIF
  hybrid post-processors appending or prepending the companion DCF key.

## Main results

* `Cslib.Crypto.Protocols.MPC.DCF.isPPT_dcfHopReduction`: each hop reduction is uniform strict PPT.
* `Cslib.Crypto.Protocols.MPC.DCF.isPPT_difRealPost`, `.isPPT_difIdealPost`: both DIF hybrid
  post-processors are uniform strict PPT.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_advantage_le`: fixed-`(d, m)` concrete PRG-hybrid
  advantage bound for single-key DCF privacy.
* `Cslib.Crypto.Protocols.MPC.DCF.dcf_singleKey_indistinguishable`,
  `.dcf_keys_indistinguishable`: fixed-`(d, m)` single-key PRG privacy of `dcfGenAuxZMod` and
  `dcfGenZMod` (intermediate steps; `#5293`).
* `Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_advantage_le`: fixed-`(d, m)` concrete PRG-hybrid
  advantage bound for single-key DIF privacy.
* `Cslib.Crypto.Protocols.MPC.DCF.dif_singleKey_indistinguishable`,
  `.dif_keys_indistinguishable`: fixed-`(d, m)` single-key PRG privacy of `difGenZMod`
  (intermediate steps; `#5293`).
* `Cslib.Crypto.Protocols.MPC.DCF.length_of_mem_support_uniformDCFKeyWord`,
  `.length_of_mem_support_uniformDIFKeyWord`: exact wire lengths of ideal DCF and DIF key words.

## References

* [E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing: Improvements and
  Extensions*][BoyleGilboaIshai2016], CCS 2016.
* [E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, and M. Rathee, *Function Secret
  Sharing for Mixed-Mode and Fixed-Point Secure
  Computation*][BoyleChandranGilboaGuptaIshaiKumarRathee2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DCF

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Private list-slicing bridges for polytime certification -/

private def padSlice (w : List Bool) (off n : ℕ) : List Bool :=
  (List.range n).map fun i => w.getD (off + i) false

private def xorPad (n : ℕ) (u v : List Bool) : List Bool :=
  (List.range n).map fun i => u.getD i false ^^ v.getD i false

private theorem padSlice_eq_ofFn_ofList (w : List Bool) (off n : ℕ) :
    padSlice w off n = List.ofFn (ofList n (w.drop off)) := by
  apply List.ext_getElem (by simp [padSlice])
  intro i hi _
  simp [padSlice, ofList, List.getD_eq_getElem?_getD]

private theorem xorPad_eq_ofFn_add (n : ℕ) (u v : List Bool) :
    xorPad n u v = List.ofFn (ofList n u + ofList n v) := by
  apply List.ext_getElem (by simp [xorPad])
  intro i hi _
  simp [xorPad, ofList, Bool.add_eq_xor]

private def encZModPow2 (m : ℕ) : ZMod (2 ^ m) ↪ List Bool :=
  ⟨fun x => lowBits m x.val, Function.LeftInverse.injective (wordToZModPow2_lowBits m)⟩

private structure DCFCWWord (m : ℕ) where
  seedCW : List Bool
  ctrlL : Bool
  ctrlR : Bool
  valCW : ZMod (2 ^ m)

private enc_structure encDCFCWWord (m : ℕ) : DCFCWWord m where
  seedCW : encBits, ctrlL : encBool, ctrlR : encBool, valCW : (encZModPow2 m)

private def dcfCWWordEncode {m : ℕ} (cw : DCFCWWord m) : List Bool :=
  cw.seedCW ++ cw.ctrlL :: cw.ctrlR :: lowBits m cw.valCW.val

private def dcfCWWordDecode (lam m : ℕ) (w : List Bool) : DCFCWWord m where
  seedCW := padSlice w 0 lam
  ctrlL := w.getD lam false
  ctrlR := w.getD (lam + 1) false
  valCW := wordToZModPow2 m (padSlice w (lam + 2) m)

private def dcfCWToWord {lam m : ℕ} (cw : DCFCW lam (ZMod (2 ^ m))) : DCFCWWord m where
  seedCW := List.ofFn cw.dpf.seedCW
  ctrlL := cw.dpf.ctrlL
  ctrlR := cw.dpf.ctrlR
  valCW := cw.valCW

private theorem dcfCWWordEncode_toWord {lam m : ℕ} (cw : DCFCW lam (ZMod (2 ^ m))) :
    dcfCWWordEncode (dcfCWToWord cw) = encodeDCFCW m cw := by
  simp [dcfCWWordEncode, dcfCWToWord, encodeDCFCW, encodeDPFCW]

private theorem dcfCWWordDecode_eq_toWord (lam m : ℕ) (w : List Bool) :
    dcfCWWordDecode lam m w = dcfCWToWord (decodeDCFCW lam m w) := by
  simp only [dcfCWWordDecode, dcfCWToWord, decodeDCFCW, padSlice_eq_ofFn_ofList, List.drop_zero,
    wordToZModPow2, ofList_ofFn]

private def dcfLevelCWWord (lam m : ℕ) (b a : Bool) (β_lt : ZMod (2 ^ m)) (t : Bool)
    (wb wOther : List Bool) (vAcc : ZMod (2 ^ m)) : DCFCWWord m :=
  let w₀ := if b then wOther else wb
  let w₁ := if b then wb else wOther
  let t₁ := if b then t else !t
  let offS := if !a then lam + m + 1 else 0
  let offV := if !a then 2 * lam + m + 1 else lam
  { seedCW := xorPad lam (padSlice w₀ offS lam) (padSlice w₁ offS lam)
    ctrlL := w₀.getD (lam + m) false ^^ w₁.getD (lam + m) false ^^ !a
    ctrlR := w₀.getD (2 * lam + 2 * m + 1) false ^^ w₁.getD (2 * lam + 2 * m + 1) false ^^ a
    valCW := signed t₁ (wordToZModPow2 m (padSlice w₁ offV m) -
      wordToZModPow2 m (padSlice w₀ offV m) - vAcc + if a then β_lt else 0) }

private def dcfNextAccWord (lam m : ℕ) (b a : Bool) (t : Bool) (wb wOther : List Bool)
    (vAcc valCW : ZMod (2 ^ m)) : ZMod (2 ^ m) :=
  let w₀ := if b then wOther else wb
  let w₁ := if b then wb else wOther
  let t₁ := if b then t else !t
  let offV := if a then 2 * lam + m + 1 else lam
  vAcc + (wordToZModPow2 m (padSlice w₀ offV m) - wordToZModPow2 m (padSlice w₁ offV m)) +
    signed t₁ valCW

private def dcfStepWord (lam m : ℕ) (w : List Bool) (ctrl : Bool) (cw : DCFCWWord m)
    (dir : Bool) : List Bool × Bool :=
  let s := padSlice w (if dir then lam + m + 1 else 0) lam
  let tBit := w.getD (if dir then 2 * lam + 2 * m + 1 else lam + m) false
  let cBit := if dir then cw.ctrlR else cw.ctrlL
  (if ctrl then xorPad lam s cw.seedCW else s, tBit ^^ (ctrl && cBit))

private theorem dcfLevelCWWord_eq (lam m : ℕ) (b a : Bool) (β_lt : ZMod (2 ^ m)) (t : Bool)
    (wb wOther : List Bool) (vAcc : ZMod (2 ^ m)) :
    dcfLevelCWWord lam m b a β_lt t wb wOther vAcc =
      dcfCWToWord (dcfLevelCW lam m (fun s => wordToZModPow2 m (List.ofFn s)) a β_lt
        (if b then t else !t) (if b then wOther else wb) (if b then wb else wOther) vAcc) := by
  simp only [dcfLevelCWWord, dcfCWToWord, dcfLevelCW, dpfCWFromOut, dcfExpDPF, dcfExpVal,
    padSlice_eq_ofFn_ofList, xorPad_eq_ofFn_add, ofList_ofFn]
  cases a <;> simp

private theorem dcfNextAccWord_eq (lam m : ℕ) (b a : Bool) (t : Bool) (wb wOther : List Bool)
    (vAcc valCW : ZMod (2 ^ m)) :
    dcfNextAccWord lam m b a t wb wOther vAcc valCW =
      dcfNextAcc lam m (fun s => wordToZModPow2 m (List.ofFn s)) a (if b then t else !t)
        (if b then wOther else wb) (if b then wb else wOther) vAcc valCW := by
  simp only [dcfNextAccWord, dcfNextAcc, dcfExpVal, padSlice_eq_ofFn_ofList]

private theorem dcfStepWord_eq {lam m : ℕ} (w : List Bool) (ctrl : Bool)
    (cw : DCFCW lam (ZMod (2 ^ m))) (dir : Bool) :
    let st := dcfStepOut lam m w ctrl cw dir
    dcfStepWord lam m w ctrl (dcfCWToWord cw) dir = (List.ofFn st.seed, st.ctrl) := by
  simp only [dcfStepWord, dcfCWToWord, dcfStepOut, dpfStepOut, dcfExpDPF, padSlice_eq_ofFn_ofList,
    xorPad_eq_ofFn_add, ofList_ofFn]
  cases dir <;> cases ctrl <;> simp

/-! ### Uniformity of one ideal DCF level via a 6-field affine bijection -/

private structure DCFExpFields (lam m : ℕ) where
  sL : BitString lam
  vL : ZMod (2 ^ m)
  tL : Bool
  sR : BitString lam
  vR : ZMod (2 ^ m)
  tR : Bool

private structure DCFLevelOut (lam m : ℕ) where
  seedCW : BitString lam
  ctrlL : Bool
  ctrlR : Bool
  valCW : ZMod (2 ^ m)
  sOther : BitString lam
  vAcc : ZMod (2 ^ m)

private def dcfExpFieldsEquiv (lam m : ℕ) :
    DCFExpFields lam m ≃
      (BitString lam × ZMod (2 ^ m) × Bool) × (BitString lam × ZMod (2 ^ m) × Bool) where
  toFun x := ((x.sL, x.vL, x.tL), (x.sR, x.vR, x.tR))
  invFun | ((sL, vL, tL), (sR, vR, tR)) => ⟨sL, vL, tL, sR, vR, tR⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def dcfLevelOutEquiv (lam m : ℕ) :
    DCFLevelOut lam m ≃
      (BitString lam × Bool × Bool × ZMod (2 ^ m)) × ZMod (2 ^ m) × BitString lam where
  toFun y := ((y.seedCW, y.ctrlL, y.ctrlR, y.valCW), y.vAcc, y.sOther)
  invFun
    | ((seedCW, ctrlL, ctrlR, valCW), vAcc, sOther) =>
      ⟨seedCW, ctrlL, ctrlR, valCW, sOther, vAcc⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (lam m : ℕ) : Fintype (DCFExpFields lam m) :=
  Fintype.ofEquiv _ (dcfExpFieldsEquiv lam m).symm

private instance (lam m : ℕ) : Nonempty (DCFExpFields lam m) :=
  ⟨⟨0, 0, false, 0, 0, false⟩⟩

private instance (lam m : ℕ) : Fintype (DCFLevelOut lam m) :=
  Fintype.ofEquiv _ (dcfLevelOutEquiv lam m).symm

private instance (lam m : ℕ) : Nonempty (DCFLevelOut lam m) :=
  ⟨⟨0, false, false, 0, 0, 0⟩⟩

private def assembleDCFExp {lam m : ℕ} (x : DCFExpFields lam m) : List Bool :=
  (List.ofFn x.sL ++ lowBits m x.vL.val ++ [x.tL]) ++
    (List.ofFn x.sR ++ lowBits m x.vR.val ++ [x.tR])

private theorem getD_append_cons {α : Type*} (l₁ l₂ : List α) (a d : α) {n : ℕ}
    (hn : n = l₁.length) : (l₁ ++ a :: l₂).getD n d = a := by
  subst hn
  simp [List.getD_eq_getElem?_getD]

private theorem dcfExpDPF_assemble {lam m : ℕ} (x : DCFExpFields lam m) :
    dcfExpDPF lam m (assembleDCFExp x) = ((x.sL, x.tL), (x.sR, x.tR)) := by
  rcases x with ⟨sL, vL, tL, sR, vR, tR⟩
  have hdrop : (assembleDCFExp ⟨sL, vL, tL, sR, vR, tR⟩).drop (lam + m + 1) =
      List.ofFn sR ++ lowBits m vR.val ++ [tR] := by
    simp only [assembleDCFExp]
    exact List.drop_left' (by simp; omega)
  have hL : (assembleDCFExp ⟨sL, vL, tL, sR, vR, tR⟩).getD (lam + m) false = tL := by
    simp [assembleDCFExp, List.append_assoc]
  have hR : (assembleDCFExp ⟨sL, vL, tL, sR, vR, tR⟩).getD (2 * lam + 2 * m + 1) false = tR := by
    simpa [assembleDCFExp, List.append_assoc] using
      getD_append_cons ((List.ofFn sL ++ lowBits m vL.val ++ [tL]) ++
        (List.ofFn sR ++ lowBits m vR.val)) [] tR false (by simp; omega)
  refine Prod.ext (Prod.ext ?_ hL) (Prod.ext ?_ hR)
  · simpa [dcfExpDPF, assembleDCFExp, List.append_assoc] using ofList_ofFn_append sL _
  · simpa [dcfExpDPF, hdrop, List.append_assoc] using ofList_ofFn_append sR _

private theorem dcfExpVal_assemble {lam m : ℕ} (x : DCFExpFields lam m) (bit : Bool) :
    wordToZModPow2 m (List.ofFn (dcfExpVal lam m (assembleDCFExp x) bit)) =
      if bit then x.vR else x.vL := by
  rcases x with ⟨sL, vL, tL, sR, vR, tR⟩
  simp only [dcfExpVal, assembleDCFExp, wordToZModPow2, ofList_ofFn]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.append_assoc, List.append_assoc, List.drop_left' (by simp)]
    exact (wordToZModPow2_append m (by simp) _).trans (wordToZModPow2_lowBits m vL)
  · simp only [↓reduceIte]
    rw [show 2 * lam + m + 1 = (lam + m + 1) + lam by omega, ← List.drop_drop,
      List.drop_left' (by simp; omega), List.append_assoc, List.drop_left' (by simp)]
    exact (wordToZModPow2_append m (by simp) _).trans (wordToZModPow2_lowBits m vR)

private def swapHalvesIf {lam m : ℕ} (a : Bool) (x : DCFExpFields lam m) : DCFExpFields lam m :=
  if a then x else ⟨x.sR, x.vR, x.tL, x.sL, x.vL, x.tR⟩

private theorem swapHalvesIf_involutive {lam m : ℕ} (a : Bool) :
    Function.Involutive (swapHalvesIf (lam := lam) (m := m) a) := by
  intro x
  cases a <;> rfl

private def dcfLevelPermCore {lam m : ℕ} (b a t : Bool) (ms : BitString lam)
    (vbLose vbKeep vAcc β_lt : ZMod (2 ^ m)) (cL cR : Bool)
    (x : DCFExpFields lam m) : DCFLevelOut lam m :=
  let t₁ := if b then t else !t
  let seedCW := ms + x.sL
  let valCW := signed t₁ (signed b (x.vL - vbLose) - vAcc + if a then β_lt else 0)
  { seedCW
    ctrlL := cL ^^ x.tL
    ctrlR := cR ^^ x.tR
    valCW
    sOther := if !t then x.sR + seedCW else x.sR
    vAcc := vAcc + signed (!b) (x.vR - vbKeep) + signed t₁ valCW }

private theorem dcfLevelPerm_bijective {lam m : ℕ} (b a t : Bool) (ms : BitString lam)
    (vbLose vbKeep vAcc β_lt : ZMod (2 ^ m)) (cL cR : Bool) :
    Function.Bijective
      (dcfLevelPermCore b a t ms vbLose vbKeep vAcc β_lt cL cR ∘ swapHalvesIf a) := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩).comp
    (swapHalvesIf_involutive a).bijective
  · rintro ⟨sL, vL, tL, sR, vR, tR⟩ ⟨sL', vL', tL', sR', vR', tR'⟩ h
    obtain ⟨hsL, htL, htR, hvL, hsR, hvR⟩ := DCFLevelOut.mk.inj h
    have hsL' : sL = sL' := add_left_cancel hsL
    subst hsL'
    have htL' : tL = tL' := by cases cL <;> simpa using htL
    have htR' : tR = tR' := by cases cR <;> simpa using htR
    have hsR' : sR = sR' := by cases t <;> simpa using hsR
    have hvL' : vL = vL' := sub_left_inj.mp (Function.Involutive.injective (signed_involutive b)
      (sub_left_inj.mp (add_right_cancel
        (Function.Involutive.injective (signed_involutive (if b then t else !t)) hvL))))
    subst hvL'
    have hvR' : vR = vR' := sub_left_inj.mp (Function.Involutive.injective (signed_involutive (!b))
      (add_left_cancel (add_right_cancel hvR)))
    rw [htL', htR', hsR', hvR']
  · rw [Fintype.card_congr (dcfExpFieldsEquiv lam m), Fintype.card_congr (dcfLevelOutEquiv lam m)]
    simp only [Fintype.card_prod]
    ring

private theorem dcfLevelOut_assemble {lam m : ℕ} (b a t : Bool) (β_lt vAcc : ZMod (2 ^ m))
    (wb : List Bool) (x : DCFExpFields lam m) :
    let cw := dcfLevelCWWord lam m b a β_lt t wb (assembleDCFExp x) vAcc
    (dcfCWWordEncode cw, (dcfStepWord lam m (assembleDCFExp x) (!t) cw a).1,
        dcfNextAccWord lam m b a t wb (assembleDCFExp x) vAcc cw.valCW) =
      (fun y : DCFLevelOut lam m =>
        (List.ofFn y.seedCW ++ y.ctrlL :: y.ctrlR :: lowBits m y.valCW.val,
          List.ofFn y.sOther, y.vAcc))
        ((dcfLevelPermCore b a t
          (if !a then (dcfExpDPF lam m wb).2.1 else (dcfExpDPF lam m wb).1.1)
          (wordToZModPow2 m (List.ofFn (dcfExpVal lam m wb (!a))))
          (wordToZModPow2 m (List.ofFn (dcfExpVal lam m wb a)))
          vAcc β_lt ((dcfExpDPF lam m wb).1.2 ^^ !a) ((dcfExpDPF lam m wb).2.2 ^^ a))
          (swapHalvesIf a x)) := by
  dsimp only
  rw [dcfLevelCWWord_eq, dcfCWWordEncode_toWord, dcfStepWord_eq, dcfNextAccWord_eq]
  rcases hwb : dcfExpDPF lam m wb with ⟨⟨sbL, tbL⟩, ⟨sbR, tbR⟩⟩
  cases b <;> cases a <;>
    simp only [dcfLevelCW, dcfNextAcc, dcfStepOut, dpfCWFromOut, dpfStepOut, encodeDCFCW,
      encodeDPFCW, dcfCWToWord, dcfExpDPF_assemble, dcfExpVal_assemble, hwb, dcfLevelPermCore,
      swapHalvesIf, signed, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append, Prod.mk.injEq]
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | refine congrArg₂ (· ++ ·) (congrArg List.ofFn (by simp [add_comm]))
        (congrArg₂ List.cons (by cases tbL <;> cases x.tL <;> simp)
          (congrArg₂ List.cons (by cases tbR <;> cases x.tR <;> simp)
            (congrArg (fun v : ZMod (2 ^ m) => lowBits m v.val) (by cases t <;> simp))))
    | cases t <;> simp [add_comm]

private theorem uniformList_half (lam m : ℕ) :
    uniformList (lam + m + 1) =
      (PMF.uniformOfFintype (BitString lam × ZMod (2 ^ m) × Bool)).map
        (fun (s, v, b) => List.ofFn s ++ lowBits m v.val ++ [b]) := by
  rw [uniformList_snoc, uniformList_add lam m, ← uniformOfFintype_map_lowBits m]
  simp only [← PMF.uniformOfFintype_prod, uniformList, pmf_norm, Function.comp_def]

private theorem uniformList_dcfExp (lam m : ℕ) :
    uniformList (2 * lam + 2 * m + 2) =
      (PMF.uniformOfFintype (DCFExpFields lam m)).map assembleDCFExp := by
  rw [show 2 * lam + 2 * m + 2 = (lam + m + 1) + (lam + m + 1) by ring, uniformList_add,
    uniformList_half]
  simp only [← PMF.uniformOfFintype_prod, pmf_norm]
  relabel_uniform (dcfExpFieldsEquiv lam m).symm with x

private theorem dcf_uniform_level (lam m : ℕ) (b a t : Bool) (β_lt vAcc : ZMod (2 ^ m))
    (wb : List Bool) :
    (uniformList (2 * lam + 2 * m + 2)).map (fun w =>
        let cw := dcfLevelCWWord lam m b a β_lt t wb w vAcc
        (dcfCWWordEncode cw, (dcfStepWord lam m w (!t) cw a).1,
          dcfNextAccWord lam m b a t wb w vAcc cw.valCW)) =
      (uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (uniformList lam).map fun s' => (c, s', vAcc') := by
  have hcw : uniformList (lam + m + 2) =
      (PMF.uniformOfFintype (BitString lam × Bool × Bool × ZMod (2 ^ m))).map
        (fun (s, tL, tR, v) => List.ofFn s ++ tL :: tR :: lowBits m v.val) := by
    rw [show lam + m + 2 = (lam + 1 + 1) + m by ring, uniformList_add, uniformList_snoc,
      uniformList_snoc, ← uniformOfFintype_map_lowBits m]
    simp only [← PMF.uniformOfFintype_prod, uniformList, pmf_norm, Function.comp_def,
      List.append_assoc, List.cons_append, List.nil_append]
  let g : DCFLevelOut lam m → List Bool × List Bool × ZMod (2 ^ m) := fun y =>
    (List.ofFn y.seedCW ++ y.ctrlL :: y.ctrlR :: lowBits m y.valCW.val, List.ofFn y.sOther, y.vAcc)
  have hR : ((uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (uniformList lam).map fun s' => (c, s', vAcc')) =
      (PMF.uniformOfFintype (DCFLevelOut lam m)).map g := by
    rw [hcw]
    simp only [← PMF.uniformOfFintype_prod, uniformList, pmf_norm]
    relabel_uniform (dcfLevelOutEquiv lam m).symm with y
  rw [hR, uniformList_dcfExp, PMF.map_comp]
  relabel_uniform (Equiv.ofBijective _ (dcfLevelPerm_bijective b a t
    (if !a then (dcfExpDPF lam m wb).2.1 else (dcfExpDPF lam m wb).1.1)
    (wordToZModPow2 m (List.ofFn (dcfExpVal lam m wb (!a))))
    (wordToZModPow2 m (List.ofFn (dcfExpVal lam m wb a)))
    vAcc β_lt ((dcfExpDPF lam m wb).1.2 ^^ !a) ((dcfExpDPF lam m wb).2.2 ^^ a))) with x
  exact dcfLevelOut_assemble b a t β_lt vAcc wb x

/-! ### Hybrid distributions and hop reductions -/

private def dcfTailWordB (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    (d : ℕ) → BitString d → List Bool × Bool → List Bool → ZMod (2 ^ m) → List Bool
  | 0, _, (s, ctrl), sOther, vAcc =>
    let t₁ := if b then ctrl else !ctrl
    let s₀ := if b then sOther else s
    let s₁ := if b then s else sOther
    lowBits m (signed t₁ (wordToZModPow2 m s₁ - wordToZModPow2 m s₀ - vAcc + β_eq)).val
  | d + 1, α, (s, ctrl), sOther, vAcc =>
    let cw := dcfLevelCWWord lam m b (α 0) β_lt ctrl (G s) (G sOther) vAcc
    let vAcc' := dcfNextAccWord lam m b (α 0) ctrl (G s) (G sOther) vAcc cw.valCW
    dcfCWWordEncode cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
      (dcfStepWord lam m (G s) ctrl cw (α 0))
      (dcfStepWord lam m (G sOther) (!ctrl) cw (α 0)).1 vAcc'

private theorem dcfTailWordB_eq_genCWs (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (d : ℕ) (α : BitString d) (st : DPFNode lam) (sOther : BitString lam) (vAcc : ZMod (2 ^ m)),
      let st₀ : DPFNode lam := if b then ⟨sOther, !st.ctrl⟩ else st
      let st₁ : DPFNode lam := if b then st else ⟨sOther, !st.ctrl⟩
      let gen := dcfGenCWs G lam m (fun s => wordToZModPow2 m (List.ofFn s))
        (fun s => wordToZModPow2 m (List.ofFn s)) β_lt β_eq d α st₀ st₁ vAcc
      dcfTailWordB G lam m b β_lt β_eq d α (List.ofFn st.seed, st.ctrl) (List.ofFn sOther) vAcc =
        (List.ofFn fun i => encodeDCFCW m (gen.1 i)).flatten ++ lowBits m gen.2.val
  | 0, _, st, sOther, vAcc => by
    cases b <;>
      simp only [dcfTailWordB, dcfGenCWs_zero, dpfCWOut, signed, List.ofFn_zero, List.flatten_nil,
        List.nil_append, Bool.false_eq_true, ↓reduceIte]
    all_goals congr 2; cases st.ctrl <;> simp <;> abel
  | d + 1, α, st, sOther, vAcc => by
    let conv := fun s : BitString m => wordToZModPow2 m (List.ofFn s)
    let w₀ := G (List.ofFn (if b then sOther else st.seed))
    let w₁ := G (List.ofFn (if b then st.seed else sOther))
    let t₁ := if b then st.ctrl else !st.ctrl
    let cw := dcfLevelCW lam m conv (α 0) β_lt t₁ w₀ w₁ vAcc
    let st' := dcfStepOut lam m (G (List.ofFn st.seed)) st.ctrl cw (α 0)
    let stO' := dcfStepOut lam m (G (List.ofFn sOther)) (!st.ctrl) cw (α 0)
    let vAcc' := dcfNextAcc lam m conv (α 0) t₁ w₀ w₁ vAcc cw.valCW
    have hctrl : stO'.ctrl = !st'.ctrl := by
      cases b
      · have h := dcfStepOut_ctrl_on_path lam m conv (α 0) β_lt w₀ w₁ vAcc
          (t₀ := st.ctrl) (t₁ := !st.ctrl) (by cases st.ctrl <;> rfl)
        cases h1 : st'.ctrl <;> cases h2 : stO'.ctrl <;> simp_all [st', stO', cw, w₀, w₁, t₁]
      · have h := dcfStepOut_ctrl_on_path lam m conv (α 0) β_lt w₀ w₁ vAcc
          (t₀ := !st.ctrl) (t₁ := st.ctrl) (by cases st.ctrl <;> rfl)
        cases h1 : st'.ctrl <;> cases h2 : stO'.ctrl <;> simp_all [st', stO', cw, w₀, w₁, t₁]
    have hnode : (⟨stO'.seed, !st'.ctrl⟩ : DPFNode lam) = stO' := DPFNode.ext rfl hctrl.symm
    have ih := dcfTailWordB_eq_genCWs G lam m b β_lt β_eq d (Fin.tail α) st' stO'.seed vAcc'
    dsimp only [dcfTailWordB]
    have hcwEq : dcfLevelCWWord lam m b (α 0) β_lt st.ctrl (G (List.ofFn st.seed))
        (G (List.ofFn sOther)) vAcc = dcfCWToWord cw := by
      cases b <;> exact dcfLevelCWWord_eq ..
    have haccEq : dcfNextAccWord lam m b (α 0) st.ctrl (G (List.ofFn st.seed))
        (G (List.ofFn sOther)) vAcc cw.valCW = vAcc' := by
      cases b <;> exact dcfNextAccWord_eq ..
    rw [hcwEq, dcfCWWordEncode_toWord, dcfStepWord_eq, dcfStepWord_eq]
    change encodeDCFCW m cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
      (List.ofFn st'.seed, st'.ctrl) (List.ofFn stO'.seed)
      (dcfNextAccWord lam m b (α 0) st.ctrl _ _ vAcc cw.valCW) = _
    rw [haccEq, ih, hnode]
    cases b <;>
      simp only [dcfGenCWs_succ, List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ,
        List.append_assoc, Bool.false_eq_true, ↓reduceIte, st', stO', cw, vAcc', w₀, w₁, t₁, conv]

private theorem map_eval_dcfGenAuxZMod (G : List Bool → List Bool) (lam m d : ℕ)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) (b : Bool) :
    (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey lam d m (if b then p.2 else p.1)) =
      (uniformList lam).bind fun s =>
        (uniformList lam).map fun s' =>
          s ++ b :: dcfTailWordB G lam m b β_lt β_eq d α (s, b) s' 0 := by
  rw [dcfGenAuxZMod_eq, eval_dcfGenAux]
  simp only [uniformList, pmf_norm, Function.comp_def, encDCFKey, Function.Embedding.coeFn_mk]
  cases b
  · congr 1
    funext s₀
    congr 1
    funext s₁
    simpa [encodeDCFKey] using
      (dcfTailWordB_eq_genCWs G lam m false β_lt β_eq d α ⟨s₀, false⟩ s₁ 0).symm
  · simp only [encodeDCFKey]
    have htail (s₁ s₀ : BitString lam) :=
      dcfTailWordB_eq_genCWs G lam m true β_lt β_eq d α ⟨s₁, true⟩ s₀ 0
    simp_rw [htail]
    pmf_swap

private noncomputable def dcfHybTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    (j d : ℕ) → BitString d → List Bool × Bool → ZMod (2 ^ m) → PMF (List Bool)
  | 0, d, α, σ, vAcc =>
    (uniformList lam).map fun s' => dcfTailWordB G lam m b β_lt β_eq d α σ s' vAcc
  | _ + 1, 0, α, σ, vAcc =>
    (uniformList lam).map fun s' => dcfTailWordB G lam m b β_lt β_eq 0 α σ s' vAcc
  | j + 1, d + 1, α, (s, ctrl), _ =>
    (uniformList (lam + m + 2)).bind fun c =>
      (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
        (dcfHybTail G lam m b β_lt β_eq j d (Fin.tail α)
          (dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0)) vAcc').map (c ++ ·)

private noncomputable def dcfHybrid (G : List Bool → List Bool) (m : ℕ)
    (β_lt β_eq : ZMod (2 ^ m)) (d : ℕ) (α : BitString d) (b : Bool) (j lam : ℕ) :
    PMF (List Bool) :=
  (uniformList lam).bind fun s =>
    (dcfHybTail G lam m b β_lt β_eq j d α (s, b) 0).map (s ++ b :: ·)

/-- Ideal DCF key word for party `b`: uniform `lam`-bit seed, fixed party control bit `b`, `d`
uniform `(lam + m + 2)`-bit correction words, and a uniform `m`-bit leaf correction word. -/
noncomputable def uniformDCFKeyWord (d m lam : ℕ) (b : Bool) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let r ← BitString.sampleList (d * (lam + m + 2) + m)
  pure (s ++ b :: r)

/-- PMF evaluation law for `uniformDCFKeyWord`. -/
theorem eval_uniformDCFKeyWord (d m lam : ℕ) (b : Bool) :
    ProbComp.eval (uniformDCFKeyWord d m lam b) =
      (uniformList lam).bind fun s =>
        (uniformList (d * (lam + m + 2) + m)).map fun r => s ++ b :: r := by
  simp only [uniformDCFKeyWord, pmf_norm, BitString.eval_sampleList]
  rfl

/-- Every word in the support of `uniformDCFKeyWord d m lam b` has exact DCF wire length
`(d + 1) * lam + (d + 1) * m + 2 * d + 1`. -/
theorem length_of_mem_support_uniformDCFKeyWord {d m lam : ℕ} {b : Bool} {w : List Bool}
    (hw : w ∈ (ProbComp.eval (uniformDCFKeyWord d m lam b)).support) :
    w.length = (d + 1) * lam + (d + 1) * m + 2 * d + 1 := by
  rw [eval_uniformDCFKeyWord] at hw
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
    exists_prop] at hw
  rcases hw with ⟨s, hs, r, hr, rfl⟩
  have hls := length_of_mem_support_uniformList hs
  have hlr := length_of_mem_support_uniformList hr
  simp only [List.length_append, List.length_cons, hls, hlr]
  ring

private theorem zmod_affine_bijective {m : ℕ} (s₁ s₂ : Bool) (c : ZMod (2 ^ m)) :
    Function.Bijective (fun x : ZMod (2 ^ m) => signed s₁ (signed s₂ x + c)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h => ?_, rfl⟩
  have h1 := congrArg (signed s₁) h
  simp only [signed_involutive, add_left_inj] at h1
  simpa only [signed_involutive] using congrArg (signed s₂) h1

private theorem uniform_zmod_affine_lowBits {m : ℕ} (s₁ s₂ : Bool) (c : ZMod (2 ^ m)) :
    (PMF.uniformOfFintype (ZMod (2 ^ m))).map
        (fun x => lowBits m (signed s₁ (signed s₂ x + c)).val) =
      uniformList m := by
  have h : (PMF.uniformOfFintype (ZMod (2 ^ m))).map
      (fun x => lowBits m (signed s₁ (signed s₂ x + c)).val) =
      ((PMF.uniformOfFintype (ZMod (2 ^ m))).map
        (Equiv.ofBijective _ (zmod_affine_bijective s₁ s₂ c))).map (fun x => lowBits m x.val) := by
    simp [PMF.map_comp, Function.comp_def]
  rw [h, PMF.uniformOfFintype_map_equiv, uniformOfFintype_map_lowBits]

private theorem dcfHybTail_diag (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (d : ℕ) (α : BitString d) (σ : List Bool × Bool) (vAcc : ZMod (2 ^ m)),
      (1 ≤ d ∨ m ≤ lam) →
      dcfHybTail G lam m b β_lt β_eq d d α σ vAcc = uniformList (d * (lam + m + 2) + m)
  | 0, α, (s, ctrl), vAcc, h => by
    have hm : m ≤ lam := h.resolve_left (by omega)
    let t₁ := if b then ctrl else !ctrl
    let c : ZMod (2 ^ m) := -signed b (wordToZModPow2 m s) - vAcc + β_eq
    have hpt : ∀ s', dcfTailWordB G lam m b β_lt β_eq 0 α (s, ctrl) s' vAcc =
        lowBits m (signed t₁ (signed b (wordToZModPow2 m s') + c)).val := fun s' => by
      cases b <;> simp [dcfTailWordB, t₁, c, signed] <;> abel_nf
    simp only [Nat.zero_mul, Nat.zero_add, dcfHybTail, hpt]
    rw [show (fun s' => lowBits m (signed t₁ (signed b (wordToZModPow2 m s') + c)).val) =
        (fun x => lowBits m (signed t₁ (signed b x + c)).val) ∘ wordToZModPow2 m from rfl,
      ← PMF.map_comp, uniformList_map_wordToZModPow2 hm, uniform_zmod_affine_lowBits]
  | 1, α, (s, ctrl), _, _ => by
    rw [Nat.one_mul, uniformList_add]
    simp only [dcfHybTail]
    congr 1
    funext c
    rcases hst : dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0) with ⟨s', ctrl'⟩
    have hconst (so : List Bool) :
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind (fun vAcc' =>
          PMF.pure (c ++ dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) (s', ctrl') so vAcc')) =
        (uniformList m).map (c ++ ·) := by
      let t₁ := if b then ctrl' else !ctrl'
      let k : ZMod (2 ^ m) :=
        wordToZModPow2 m (if b then s' else so) - wordToZModPow2 m (if b then so else s') + β_eq
      have hpt (vAcc' : ZMod (2 ^ m)) :
          dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) (s', ctrl') so vAcc' =
            lowBits m (signed t₁ (signed true vAcc' + k)).val := by
        simp only [dcfTailWordB, t₁, k, signed, ↓reduceIte]
        congr 2
        abel_nf
      simp only [hpt]
      rw [← uniform_zmod_affine_lowBits t₁ true k, PMF.map_comp]
      rfl
    have hswap : ((PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
        ((uniformList lam).map fun so =>
          dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) (s', ctrl') so vAcc').map (c ++ ·)) =
        (uniformList lam).bind fun so =>
          (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
            PMF.pure
              (c ++ dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) (s', ctrl') so vAcc') := by
      pmf_swap
    rw [hswap]
    simp only [hconst, PMF.bind_const]
  | d + 2, α, (s, ctrl), _, _ => by
    rw [show (d + 2) * (lam + m + 2) + m = (lam + m + 2) + ((d + 1) * (lam + m + 2) + m) by ring,
      uniformList_add]
    conv_lhs => rw [dcfHybTail]
    congr 1
    funext c
    have ih (vAcc' : ZMod (2 ^ m)) :=
      dcfHybTail_diag G lam m b β_lt β_eq (d + 1) (Fin.tail α)
        (dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0)) vAcc' (Or.inl (by omega))
    simp only [ih, PMF.bind_const]

private noncomputable def dcfHopTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    (j d : ℕ) → BitString d → List Bool × Bool → ZMod (2 ^ m) → List Bool → ProbComp (List Bool)
  | 0, 0, α, σ, vAcc, _ => pure (dcfTailWordB G lam m b β_lt β_eq 0 α σ [] vAcc)
  | 0, d + 1, α, (s, ctrl), vAcc, w =>
    let cw := dcfLevelCWWord lam m b (α 0) β_lt ctrl (G s) w vAcc
    let vAcc' := dcfNextAccWord lam m b (α 0) ctrl (G s) w vAcc cw.valCW
    pure (dcfCWWordEncode cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
      (dcfStepWord lam m (G s) ctrl cw (α 0))
      (dcfStepWord lam m w (!ctrl) cw (α 0)).1 vAcc')
  | _ + 1, 0, α, σ, vAcc, _ => pure (dcfTailWordB G lam m b β_lt β_eq 0 α σ [] vAcc)
  | j + 1, d + 1, α, (s, ctrl), _, w => do
    let c ← BitString.sampleList (lam + m + 2)
    let vBits ← BitString.sampleList m
    let rest ← dcfHopTail G lam m b β_lt β_eq j d (Fin.tail α)
      (dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0))
      (wordToZModPow2 m vBits) w
    pure (c ++ rest)

/-- Uniform strict-PPT PRG reduction for hop `j` of fixed-`(d, m)` DCF single-key privacy. -/
noncomputable def dcfHopReduction (G : List Bool → List Bool) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : BitString d) (b : Bool) (j lam : ℕ) (w : List Bool) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let rest ← dcfHopTail G lam m b β_lt β_eq j d α (s, b) 0 w
  pure (s ++ b :: rest)

private theorem bind_dcfHopTail_succ (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) (j d : ℕ) (α : BitString (d + 1)) (s : List Bool) (ctrl : Bool)
    (vAcc : ZMod (2 ^ m)) (p : PMF (List Bool)) :
    p.bind (fun w =>
        ProbComp.eval (dcfHopTail G lam m b β_lt β_eq (j + 1) (d + 1) α (s, ctrl) vAcc w)) =
      (uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (p.bind fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d (Fin.tail α)
            (dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0)) vAcc' w)).map (c ++ ·) :=
  by
  have heval (w : List Bool) :
      ProbComp.eval (dcfHopTail G lam m b β_lt β_eq (j + 1) (d + 1) α (s, ctrl) vAcc w) =
        (uniformList (lam + m + 2)).bind fun c =>
          (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
            (ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d (Fin.tail α)
              (dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0)) vAcc' w)).map
              (c ++ ·) := by
    simp only [dcfHopTail, pmf_norm, BitString.eval_sampleList]
    congr 1
    funext c
    rw [← uniformList_map_wordToZModPow2 (le_refl m), PMF.bind_map]
    rfl
  simp only [heval]
  pmf_swap with c vAcc'
  simp only [PMF.map_bind]

private theorem bind_generator_dcfHopTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (j d : ℕ) (α : BitString d) (σ : List Bool × Bool) (vAcc : ZMod (2 ^ m)), j < d →
      (generatorEnsemble G lam).bind
          (fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d α σ vAcc w)) =
        dcfHybTail G lam m b β_lt β_eq j d α σ vAcc
  | _, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, d + 1, α, (s, ctrl), vAcc, _ => by
    simp only [generatorEnsemble, dcfHopTail, dcfHybTail, dcfTailWordB, pmf_norm,
      Function.comp_def]
    rfl
  | j + 1, d + 1, α, (s, ctrl), vAcc, h => by
    rw [bind_dcfHopTail_succ]
    simp only [dcfHybTail]
    congr 1
    funext c
    congr 1
    funext vAcc'
    rw [bind_generator_dcfHopTail G lam m b β_lt β_eq j d _ _ vAcc' (by omega)]

private theorem bind_uniform_dcfHopTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (j d : ℕ) (α : BitString d) (σ : List Bool × Bool) (vAcc : ZMod (2 ^ m)), j < d →
      (uniformList (2 * lam + 2 * m + 2)).bind
          (fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d α σ vAcc w)) =
        dcfHybTail G lam m b β_lt β_eq (j + 1) d α σ vAcc
  | _, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, d + 1, α, (s, ctrl), vAcc, _ => by
    let F : List Bool × List Bool × ZMod (2 ^ m) → List Bool := fun (c, so, v) =>
      c ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
        (dcfStepWord lam m (G s) ctrl (dcfCWWordDecode lam m c) (α 0)) so v
    have hpt (w : List Bool) :
        let cw := dcfLevelCWWord lam m b (α 0) β_lt ctrl (G s) w vAcc
        let vAcc' := dcfNextAccWord lam m b (α 0) ctrl (G s) w vAcc cw.valCW
        dcfCWWordEncode cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
          (dcfStepWord lam m (G s) ctrl cw (α 0))
          (dcfStepWord lam m w (!ctrl) cw (α 0)).1 vAcc' =
        F (dcfCWWordEncode cw, (dcfStepWord lam m w (!ctrl) cw (α 0)).1, vAcc') := by
      dsimp only [F]
      rw [dcfLevelCWWord_eq, dcfCWWordEncode_toWord, dcfCWWordDecode_eq_toWord,
        ← List.append_nil (encodeDCFCW m _), decodeDCFCW_encodeDCFCW_append]
    have hmap := congrArg (PMF.map F) (dcf_uniform_level lam m b (α 0) ctrl β_lt vAcc (G s))
    rw [PMF.map_comp] at hmap
    simp only [dcfHopTail, ProbComp.eval_pure, hpt, dcfHybTail, pmf_norm, Function.comp_def, F]
      at hmap ⊢
    exact hmap
  | j + 1, d + 1, α, (s, ctrl), vAcc, h => by
    rw [bind_dcfHopTail_succ]
    simp only [dcfHybTail]
    congr 1
    funext c
    congr 1
    funext vAcc'
    rw [bind_uniform_dcfHopTail G lam m b β_lt β_eq j d _ _ vAcc' (by omega)]

/-! ### Uniform strict-PPT certification of reductions -/

section DCFPolyTime

variable {γ : Type} {input : γ ↪ List Bool}

private theorem polyTime_padSlice {W : γ → List Bool} {Off N : γ → ℕ}
    (hW : ComputableInPolyTime W input encBits)
    (hOff : ComputableInPolyTime Off input encUnary)
    (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun x => padSlice (W x) (Off x) (N x)) input encBits := by
  simp only [padSlice]
  fun_prop

private theorem polyTime_xorPad {N : γ → ℕ} {U V : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary)
    (hU : ComputableInPolyTime U input encBits)
    (hV : ComputableInPolyTime V input encBits) :
    ComputableInPolyTime (fun x => xorPad (N x) (U x) (V x)) input encBits := by
  simp only [xorPad]
  fun_prop

private theorem polyTime_wordToZModPow2 (m : ℕ) {W : γ → List Bool}
    (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => wordToZModPow2 m (W x)) input (encZModPow2 m) :=
  (polyTime_padSlice hW (Off := fun _ => 0) (N := fun _ => m)
      (by fun_prop) (by fun_prop)).of_enc_eq fun x => by
    simp [encZModPow2, lowBits_wordToZModPow2, padSlice_eq_ofFn_ofList]

private theorem polyTime_lowBitsZMod (m : ℕ) {V : γ → ZMod (2 ^ m)}
    (hV : ComputableInPolyTime V input (encZModPow2 m)) :
    ComputableInPolyTime (fun x => lowBits m (V x).val) input encBits :=
  hV.encoding_comp

attribute [local fun_prop] polyTime_padSlice polyTime_xorPad polyTime_wordToZModPow2
  polyTime_lowBitsZMod

private theorem polyTime_dcfLevelCWWord (m : ℕ) (b a : Bool) (β_lt : ZMod (2 ^ m))
    {N : γ → ℕ} {T : γ → Bool} {Wb Wo : γ → List Bool} {V : γ → ZMod (2 ^ m)}
    (hN : ComputableInPolyTime N input encUnary) (hT : ComputableInPolyTime T input encBool)
    (hWb : ComputableInPolyTime Wb input encBits) (hWo : ComputableInPolyTime Wo input encBits)
    (hV : ComputableInPolyTime V input (encZModPow2 m)) :
    ComputableInPolyTime
      (fun x => dcfLevelCWWord (N x) m b a β_lt (T x) (Wb x) (Wo x) (V x))
      input (encDCFCWWord m) := by
  simp only [dcfLevelCWWord]
  cases b <;> cases a <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    realize_ppt

private theorem polyTime_dcfNextAccWord (m : ℕ) (b a : Bool)
    {N : γ → ℕ} {T : γ → Bool} {Wb Wo : γ → List Bool} {V VCW : γ → ZMod (2 ^ m)}
    (hN : ComputableInPolyTime N input encUnary) (hT : ComputableInPolyTime T input encBool)
    (hWb : ComputableInPolyTime Wb input encBits) (hWo : ComputableInPolyTime Wo input encBits)
    (hV : ComputableInPolyTime V input (encZModPow2 m))
    (hVCW : ComputableInPolyTime VCW input (encZModPow2 m)) :
    ComputableInPolyTime
      (fun x => dcfNextAccWord (N x) m b a (T x) (Wb x) (Wo x) (V x) (VCW x))
      input (encZModPow2 m) := by
  simp only [dcfNextAccWord]
  cases b <;> cases a <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    realize_ppt

private theorem polyTime_dcfStepWord (m : ℕ) (dir : Bool) {N : γ → ℕ} {W : γ → List Bool}
    {T : γ → Bool} {C : γ → DCFCWWord m}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits)
    (hT : ComputableInPolyTime T input encBool)
    (hC : ComputableInPolyTime C input (encDCFCWWord m)) :
    ComputableInPolyTime (fun x => dcfStepWord (N x) m (W x) (T x) (C x) dir)
      input (encProd encBits encBool) := by
  simp only [dcfStepWord]
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> realize_ppt

private theorem polyTime_dcfCWWordEncode (m : ℕ) {C : γ → DCFCWWord m}
    (hC : ComputableInPolyTime C input (encDCFCWWord m)) :
    ComputableInPolyTime (fun x => dcfCWWordEncode (C x)) input encBits := by
  simp only [dcfCWWordEncode]
  realize_ppt

private theorem polyTime_dcfCWWordDecode (m : ℕ) {N : γ → ℕ} {C : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary) (hC : ComputableInPolyTime C input encBits) :
    ComputableInPolyTime (fun x => dcfCWWordDecode (N x) m (C x)) input (encDCFCWWord m) := by
  simp only [dcfCWWordDecode]
  realize_ppt

attribute [local fun_prop] polyTime_dcfLevelCWWord polyTime_dcfNextAccWord polyTime_dcfStepWord
  polyTime_dcfCWWordEncode polyTime_dcfCWWordDecode

private theorem polyTime_dcfTailWordB {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m : ℕ) (b : Bool) (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (d : ℕ) (α : BitString d) {γ : Type} {input : γ ↪ List Bool}
      {N : γ → ℕ} {S : γ → List Bool × Bool} {So : γ → List Bool} {V : γ → ZMod (2 ^ m)},
      ComputableInPolyTime N input encUnary →
      ComputableInPolyTime S input (encProd encBits encBool) →
      ComputableInPolyTime So input encBits →
      ComputableInPolyTime V input (encZModPow2 m) →
      ComputableInPolyTime
        (fun x => dcfTailWordB G (N x) m b β_lt β_eq d α (S x) (So x) (V x)) input encBits
  | 0, _, _, _, _, _, _, _, _, hS, hSo, hV => by
    simp only [dcfTailWordB]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> realize_ppt
  | d + 1, α, γ, input, N, S, So, V, hN, hS, hSo, hV => by
    simp only [dcfTailWordB]
    have htail := polyTime_dcfTailWordB hG m b β_lt β_eq d (Fin.tail α) hN
      (S := fun x => dcfStepWord (N x) m (G (S x).1) (S x).2
        (dcfLevelCWWord (N x) m b (α 0) β_lt (S x).2 (G (S x).1) (G (So x)) (V x)) (α 0))
      (So := fun x => (dcfStepWord (N x) m (G (So x)) (!(S x).2)
        (dcfLevelCWWord (N x) m b (α 0) β_lt (S x).2 (G (S x).1) (G (So x)) (V x)) (α 0)).1)
      (V := fun x => dcfNextAccWord (N x) m b (α 0) (S x).2 (G (S x).1) (G (So x)) (V x)
        (dcfLevelCWWord (N x) m b (α 0) β_lt (S x).2 (G (S x).1) (G (So x)) (V x)).valCW)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
    realize_ppt

attribute [local fun_prop] polyTime_dcfTailWordB

private theorem isPPTOn_dcfHopTail {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m : ℕ) (b : Bool) (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (j d : ℕ) (α : BitString d) {γ : Type} {input : γ ↪ List Bool}
      {N : γ → ℕ} {S : γ → List Bool × Bool} {V : γ → ZMod (2 ^ m)} {W : γ → List Bool},
      ComputableInPolyTime N input encUnary →
      ComputableInPolyTime S input (encProd encBits encBool) →
      ComputableInPolyTime V input (encZModPow2 m) →
      ComputableInPolyTime W input encBits →
      IsPPTOn input encBits
        (fun x => dcfHopTail G (N x) m b β_lt β_eq j d α (S x) (V x) (W x))
  | 0, 0, _, _, _, _, _, _, _, hN, hS, hV, _ => by
    simp only [dcfHopTail]
    realize_ppt
  | _ + 1, 0, _, _, _, _, _, _, _, hN, hS, hV, _ => by
    simp only [dcfHopTail]
    realize_ppt
  | 0, d + 1, _, _, _, _, _, _, _, hN, hS, hV, hW => by
    simp only [dcfHopTail]
    realize_ppt
  | j + 1, d + 1, α, _, input, N, S, _, W, hN, hS, _, hW => by
    simp only [dcfHopTail]
    have hrec := isPPTOn_dcfHopTail hG m b β_lt β_eq j d (Fin.tail α)
      (input := encProd (encProd input encBits) encBits)
      (N := fun ((x, _), _) => N x)
      (S := fun ((x, c), _) =>
        dcfStepWord (N x) m (G (S x).1) (S x).2 (dcfCWWordDecode (N x) m c) (α 0))
      (V := fun (_, vBits) => wordToZModPow2 m vBits)
      (W := fun ((x, _), _) => W x)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    realize_ppt

/-- Every DCF hop reduction is uniform strict PPT whenever `G` is polynomial time. -/
theorem isPPT_dcfHopReduction {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : BitString d) (b : Bool) (j : ℕ) :
    IsPPT encBits (dcfHopReduction G m β_lt β_eq d α b j) := by
  have htail := isPPTOn_dcfHopTail hG m b β_lt β_eq j d α
    (input := encProd (encProd encUnary encBits) encBits)
    (N := fun ((lam, _), _) => lam) (S := fun (_, s) => (s, b))
    (V := fun _ => (0 : ZMod (2 ^ m))) (W := fun ((_, w), _) => w)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  unfold IsPPT dcfHopReduction
  realize_ppt

end DCFPolyTime

/-! ### Fixed-depth, fixed-width single-key DCF privacy -/

private theorem ci_congr {X X' Y Y' : ℕ → PMF (List Bool)} (hX : ∀ n, X n = X' n)
    (hY : ∀ n, Y n = Y' n) (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable X' Y' := by
  rwa [← funext hX, ← funext hY]

private theorem ci_of_eventually_eq {X Y : ℕ → PMF (List Bool)} (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → X n = Y n) :
    ComputationallyIndistinguishable X Y := by
  intro adversary _
  refine negligible_zero.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  simp [h n hn]

private theorem dcfHybrid_hop_real (G : List Bool → List Bool) {m d : ℕ}
    (β_lt β_eq : ZMod (2 ^ m)) (b : Bool) (α : BitString d) {j : ℕ} (hj : j < d) (lam : ℕ) :
    (generatorEnsemble G lam).bind
        (fun w => ProbComp.eval (dcfHopReduction G m β_lt β_eq d α b j lam w)) =
      dcfHybrid G m β_lt β_eq d α b j lam := by
  simp only [dcfHopReduction, pmf_norm, BitString.eval_sampleList]
  rw [PMF.bind_comm]
  simp only [dcfHybrid, ← bind_generator_dcfHopTail G lam m b β_lt β_eq j d α _ 0 hj, pmf_norm]
  rfl

private theorem dcfHybrid_hop_ideal (G : List Bool → List Bool) {m d : ℕ}
    (β_lt β_eq : ZMod (2 ^ m)) (b : Bool) (α : BitString d) {j : ℕ} (hj : j < d) (lam : ℕ) :
    (uniformList (2 * lam + 2 * m + 2)).bind
        (fun w => ProbComp.eval (dcfHopReduction G m β_lt β_eq d α b j lam w)) =
      dcfHybrid G m β_lt β_eq d α b (j + 1) lam := by
  simp only [dcfHopReduction, pmf_norm, BitString.eval_sampleList]
  rw [PMF.bind_comm]
  simp only [dcfHybrid, ← bind_uniform_dcfHopTail G lam m b β_lt β_eq j d α _ 0 hj, pmf_norm]
  rfl

/-- Concrete PRG-hybrid bound for fixed-`(d, m)` single-key DCF privacy: for every distinguisher
`D` at security parameter `lam`, distinguishing `dcfGenAuxZMod` from `uniformDCFKeyWord` is
bounded by the `d`-hop sum of PRG advantages of `dcfHopReduction` (plus `1` only in the corner
`d = 0 ∧ lam < m`). -/
theorem dcf_singleKey_advantage_le (G : List Bool → List Bool) {m d : ℕ}
    (b : Bool) (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) (lam : ℕ)
    (D : Distinguisher) :
    Game.advantage
      (distinguishingGame ((ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey lam d m (if b then p.2 else p.1))) (D lam))
      (distinguishingGame (ProbComp.eval (uniformDCFKeyWord d m lam b)) (D lam)) ≤
    (∑ j ∈ Finset.range d, Game.advantage
      (distinguishingGame (generatorEnsemble G lam)
        (fun w => dcfHopReduction G m β_lt β_eq d α b j lam w >>= D lam))
      (distinguishingGame (BitString.uniformList (2 * lam + 2 * m + 2))
        (fun w => dcfHopReduction G m β_lt β_eq d α b j lam w >>= D lam))) +
    (if d = 0 ∧ lam < m then 1 else 0) := by
  by_cases htail : 1 ≤ d ∨ m ≤ lam
  · have hzero : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 0 := ite_eq_right (by omega)
    rw [hzero, add_zero]
    have h0 : dcfHybrid G m β_lt β_eq d α b 0 lam =
        (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
          (fun p => encDCFKey lam d m (if b then p.2 else p.1)) := by
      rw [map_eval_dcfGenAuxZMod]
      simp only [dcfHybrid, dcfHybTail, pmf_norm, Function.comp_def]
    have hd : dcfHybrid G m β_lt β_eq d α b d lam =
        ProbComp.eval (uniformDCFKeyWord d m lam b) := by
      simp only [dcfHybrid, dcfHybTail_diag G lam m b β_lt β_eq d α _ 0 htail,
        eval_uniformDCFKeyWord]
    rw [← h0, ← hd]
    hybrid_step
    intro j hjd
    simp only [← dcfHybrid_hop_real G β_lt β_eq b α hjd lam,
      ← dcfHybrid_hop_ideal G β_lt β_eq b α hjd lam,
      distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind, PMF.bind_bind,
      le_rfl]
  · have hone : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 1 := ite_eq_left (by omega)
    rw [hone]
    exact (Game.advantage_le_one _ _).trans (le_add_of_nonneg_left zero_le)

/-- Fixed-`(d, m)` intermediate step toward BGI16/BCG+21 DCF privacy (not the full
polynomial-domain/adaptive theorem; `#5293` tracks polynomial-growth `d(lam)` / `m(lam)` and
adaptive targets, after [BoyleGilboaIshai2016] and
[BoyleChandranGilboaGuptaIshaiKumarRathee2021]): under a uniform strict-PPT PRG
`G : {0,1}^lam → {0,1}^{2 * lam + 2 * m + 2}`, party `b`'s encoded key from `dcfGenAuxZMod` is
computationally indistinguishable (asymptotic in `lam`) from `uniformDCFKeyWord d m lam b`. -/
theorem dcf_singleKey_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (b : Bool)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey lam d m (if b then p.2 else p.1)))
      (fun lam => ProbComp.eval (uniformDCFKeyWord d m lam b)) := by
  have hop (j : ℕ) (hj : j < d) :
      ComputationallyIndistinguishable (dcfHybrid G m β_lt β_eq d α b j)
        (dcfHybrid G m β_lt β_eq d α b (j + 1)) :=
    ci_congr (dcfHybrid_hop_real G β_lt β_eq b α hj) (dcfHybrid_hop_ideal G β_lt β_eq b α hj)
      (hG.indistinguishable.bind (isPPT_dcfHopReduction hG.polyTime m β_lt β_eq d α b j))
  have hchain : ∀ j ≤ d,
      ComputationallyIndistinguishable (dcfHybrid G m β_lt β_eq d α b 0)
        (dcfHybrid G m β_lt β_eq d α b j) := by
    intro j
    induction j with
    | zero => exact fun _ => .refl _
    | succ j ih => exact fun hj => (ih (by omega)).trans (hop j (by omega))
  refine ci_congr (fun lam => by
      rw [map_eval_dcfGenAuxZMod]
      simp only [dcfHybrid, dcfHybTail, pmf_norm, Function.comp_def])
    (fun _ => rfl) ((hchain d le_rfl).trans (ci_of_eventually_eq m fun lam hlam => ?_))
  simp only [dcfHybrid, dcfHybTail_diag G lam m b β_lt β_eq d α _ 0 (Or.inr hlam),
    eval_uniformDCFKeyWord]

/-- Fixed-`(d, m)` intermediate step (`#5293`): any two fixed-`(d, m)` strict comparison
functions `(α₀, β₀)` and `(α₁, β₁)` over `ZMod (2 ^ m)` produce computationally
indistinguishable single-party DCF keys (asymptotic in `lam`). -/
theorem dcf_keys_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (b : Bool)
    (α₀ α₁ : BitString d) (β₀ β₁ : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenZMod G lam m d α₀ β₀)).map
        (fun p => encDCFKey lam d m (if b then p.2 else p.1)))
      (fun lam => (ProbComp.eval (dcfGenZMod G lam m d α₁ β₁)).map
        (fun p => encDCFKey lam d m (if b then p.2 else p.1))) := by
  simp only [dcfGenZMod_eq_aux]
  exact (dcf_singleKey_indistinguishable hG d b α₀ β₀ 0).trans
    (dcf_singleKey_indistinguishable hG d b α₁ β₁ 0).symm

/-! ### Fixed-depth, fixed-width single-key DIF privacy -/

/-- Ideal DIF key word for `party`: concatenation of two independent `uniformDCFKeyWord` samples.
-/
noncomputable def uniformDIFKeyWord (d m lam : ℕ) (party : Bool) : ProbComp (List Bool) := do
  let wHi ← uniformDCFKeyWord d m lam party
  let wLo ← uniformDCFKeyWord d m lam party
  pure (wHi ++ wLo)

/-- PMF evaluation law for `uniformDIFKeyWord`. -/
theorem eval_uniformDIFKeyWord (d m lam : ℕ) (party : Bool) :
    ProbComp.eval (uniformDIFKeyWord d m lam party) =
      (ProbComp.eval (uniformDCFKeyWord d m lam party)).bind fun wHi =>
        (ProbComp.eval (uniformDCFKeyWord d m lam party)).map fun wLo => wHi ++ wLo := by
  simp only [uniformDIFKeyWord, pmf_norm]
  rfl

/-- Every word in the support of `uniformDIFKeyWord d m lam party` has exact DIF wire length
`2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1)`. -/
theorem length_of_mem_support_uniformDIFKeyWord {d m lam : ℕ} {party : Bool} {w : List Bool}
    (hw : w ∈ (ProbComp.eval (uniformDIFKeyWord d m lam party)).support) :
    w.length = 2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1) := by
  supp_cases hw [uniformDIFKeyWord] with ⟨wHi, hHi, wLo, hLo, rfl⟩
  rw [List.length_append, length_of_mem_support_uniformDCFKeyWord hHi,
    length_of_mem_support_uniformDCFKeyWord hLo]
  ring

private noncomputable def sampleRealDCFKeyWord (G : List Bool → List Bool) (m d : ℕ)
    (α : BitString d) (β_lt β_eq : ZMod (2 ^ m)) (party : Bool) (lam : ℕ) :
    ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let s' ← BitString.sampleList lam
  pure (s ++ party :: dcfTailWordB G lam m party β_lt β_eq d α (s, party) s' 0)

private theorem isPPTOn_sampleRealDCFKeyWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m d : ℕ) (α : BitString d)
    (β_lt β_eq : ZMod (2 ^ m)) (party : Bool) :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun (lam, _) => sampleRealDCFKeyWord G m d α β_lt β_eq party lam) := by
  have htail := polyTime_dcfTailWordB hG m party β_lt β_eq d α
    (input := encProd (encProd (encProd encUnary encBits) encBits) encBits)
    (N := fun (((lam, _), _), _) => lam) (S := fun ((_, s), _) => (s, party))
    (So := fun (_, s') => s') (V := fun _ => (0 : ZMod (2 ^ m)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  simp only [sampleRealDCFKeyWord]
  realize_ppt

private theorem isPPTOn_uniformDCFKeyWord (d m : ℕ) (party : Bool) :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun (lam, _) => uniformDCFKeyWord d m lam party) := by
  simp only [uniformDCFKeyWord]
  realize_ppt

/-- DIF real-tail post-processor: appends a fresh real DCF key word to `wHi`. -/
noncomputable def difRealPost (G : List Bool → List Bool) (m d : ℕ) (a : BitString d)
    (β' : ZMod (2 ^ m)) (party : Bool) (lam : ℕ) (wHi : List Bool) : ProbComp (List Bool) := do
  let wLo ← sampleRealDCFKeyWord G m d a β' 0 party lam
  pure (wHi ++ wLo)

/-- DIF ideal-head post-processor: prepends a fresh uniform DCF key word to `wLo`. -/
noncomputable def difIdealPost (d m : ℕ) (party : Bool) (lam : ℕ) (wLo : List Bool) :
    ProbComp (List Bool) := do
  let wHi ← uniformDCFKeyWord d m lam party
  pure (wHi ++ wLo)

/-- `difRealPost` is uniform strict PPT whenever `G` is polynomial time. -/
theorem isPPT_difRealPost {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m d : ℕ) (a : BitString d)
    (β' : ZMod (2 ^ m)) (party : Bool) :
    IsPPT encBits (difRealPost G m d a β' party) := by
  have hReal := isPPTOn_sampleRealDCFKeyWord hG m d a β' 0 party
  simp only [difRealPost, IsPPT]
  realize_ppt

/-- `difIdealPost` is uniform strict PPT. -/
theorem isPPT_difIdealPost (d m : ℕ) (party : Bool) :
    IsPPT encBits (difIdealPost d m party) := by
  have hUnif := isPPTOn_uniformDCFKeyWord d m party
  simp only [difIdealPost, IsPPT]
  realize_ppt

private theorem difRealPost_eq_map_eval (G : List Bool → List Bool) (m d : ℕ)
    (a : BitString d) (β' : ZMod (2 ^ m)) (party : Bool) (lam : ℕ) :
    ProbComp.eval (sampleRealDCFKeyWord G m d a β' 0 party lam) =
      (ProbComp.eval (dcfGenAuxZMod G lam m d a β' 0)).map
        (fun p => encDCFKey lam d m (if party then p.2 else p.1)) := by
  rw [map_eval_dcfGenAuxZMod]
  simp only [sampleRealDCFKeyWord, pmf_norm, BitString.eval_sampleList]
  rfl

private theorem dif_hybrid_mid (G : List Bool → List Bool) (m d : ℕ)
    (a : BitString d) (β' : ZMod (2 ^ m)) (party : Bool) (lam : ℕ) :
    (ProbComp.eval (uniformDCFKeyWord d m lam party)).bind
        (fun wHi => ProbComp.eval (difRealPost G m d a β' party lam wHi)) =
      ((ProbComp.eval (dcfGenAuxZMod G lam m d a β' 0)).map
          (fun p => encDCFKey lam d m (if party then p.2 else p.1))).bind
          (fun wLo => ProbComp.eval (difIdealPost d m party lam wLo)) := by
  simp only [difRealPost, difIdealPost, pmf_norm, difRealPost_eq_map_eval]
  exact PMF.bind_comm _ _ _

/-- Concrete `2 * d`-hop PRG bound for fixed-`(d, m)` single-key DIF privacy: splits `difGenZMod`
through the two companion DCF reductions via `difRealPost` and `difIdealPost` (with `+ 1` only in
the corner `d = 0 ∧ lam < m`). -/
theorem dif_singleKey_advantage_le (G : List Bool → List Bool) {m d : ℕ}
    (party : Bool) (a b : BitString d) (β : ZMod (2 ^ m)) (lam : ℕ)
    (D : Distinguisher) :
    let β' : ZMod (2 ^ m) := if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b) then β else 0
    Game.advantage
      (distinguishingGame ((ProbComp.eval (difGenZMod G lam m d a b β)).map
        (fun p => encDIFKey lam d m (if party then p.2 else p.1))) (D lam))
      (distinguishingGame (ProbComp.eval (uniformDIFKeyWord d m lam party)) (D lam)) ≤
    (∑ j ∈ Finset.range d, Game.advantage
      (distinguishingGame (generatorEnsemble G lam)
        (fun w => dcfHopReduction G m β' β' d b party j lam w >>=
          fun wHi => difRealPost G m d a β' party lam wHi >>= D lam))
      (distinguishingGame (BitString.uniformList (2 * lam + 2 * m + 2))
        (fun w => dcfHopReduction G m β' β' d b party j lam w >>=
          fun wHi => difRealPost G m d a β' party lam wHi >>= D lam))) +
    (∑ j ∈ Finset.range d, Game.advantage
      (distinguishingGame (generatorEnsemble G lam)
        (fun w => dcfHopReduction G m β' 0 d a party j lam w >>=
          fun wLo => difIdealPost d m party lam wLo >>= D lam))
      (distinguishingGame (BitString.uniformList (2 * lam + 2 * m + 2))
        (fun w => dcfHopReduction G m β' 0 d a party j lam w >>=
          fun wLo => difIdealPost d m party lam wLo >>= D lam))) +
    (if d = 0 ∧ lam < m then 1 else 0) := by
  intro β'
  by_cases htail : 1 ≤ d ∨ m ≤ lam
  · have hzero : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 0 := ite_eq_right (by omega)
    rw [hzero, add_zero]
    have hL :
        ((ProbComp.eval (dcfGenAuxZMod G lam m d b β' β')).map
          (fun p => encDCFKey lam d m (if party then p.2 else p.1))).bind
            (fun wHi => ProbComp.eval (difRealPost G m d a β' party lam wHi)) =
          (ProbComp.eval (difGenZMod G lam m d a b β)).map
            (fun p => encDIFKey lam d m (if party then p.2 else p.1)) := by
      rw [map_eval_difGenZMod]
      simp only [difRealPost, pmf_norm, difRealPost_eq_map_eval, β']
      rfl
    have hR :
        (ProbComp.eval (uniformDCFKeyWord d m lam party)).bind
          (fun wLo => ProbComp.eval (difIdealPost d m party lam wLo)) =
          ProbComp.eval (uniformDIFKeyWord d m lam party) := by
      simp only [difIdealPost, uniformDIFKeyWord, pmf_norm]
      exact PMF.bind_comm _ _ _
    let D₁ : Distinguisher := fun lam' wHi => difRealPost G m d a β' party lam' wHi >>= D lam'
    let D₂ : Distinguisher := fun lam' wLo => difIdealPost d m party lam' wLo >>= D lam'
    have h1 := dcf_singleKey_advantage_le G party b β' β' lam D₁
    have h2 := dcf_singleKey_advantage_le G party a β' 0 lam D₂
    simp only [hzero, add_zero] at h1 h2
    have htri := Game.advantage_triangle
      (distinguishingGame ((ProbComp.eval (difGenZMod G lam m d a b β)).map
        (fun p => encDIFKey lam d m (if party then p.2 else p.1))) (D lam))
      (distinguishingGame ((ProbComp.eval (uniformDCFKeyWord d m lam party)).bind
        (fun wHi => ProbComp.eval (difRealPost G m d a β' party lam wHi))) (D lam))
      (distinguishingGame (ProbComp.eval (uniformDIFKeyWord d m lam party)) (D lam))
    refine htri.trans (add_le_add ?_ ?_)
    · simpa only [← hL, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
        PMF.bind_bind, D₁] using h1
    · simpa only [dif_hybrid_mid G m d a β' party lam, ← hR, distinguishingGame_eq_bind,
        PMF.monad_bind_eq_bind, ProbComp.eval_bind, PMF.bind_bind, D₂] using h2
  · have hone : (if d = 0 ∧ lam < m then (1 : ℝ≥0) else 0) = 1 := ite_eq_left (by omega)
    rw [hone]
    exact (Game.advantage_le_one _ _).trans (le_add_of_nonneg_left (add_nonneg zero_le zero_le))

/-- Fixed-`(d, m)` intermediate step toward BGI16/BCG+21 DIF privacy (not the full
polynomial-domain/adaptive theorem; `#5293` tracks polynomial-growth `d(lam)` / `m(lam)` and
adaptive targets, after [BoyleGilboaIshai2016] and
[BoyleChandranGilboaGuptaIshaiKumarRathee2021]): under a uniform strict-PPT PRG
`G : {0,1}^lam → {0,1}^{2 * lam + 2 * m + 2}`, party `party`'s encoded DIF key from `difGenZMod`
is computationally indistinguishable (asymptotic in `lam`) from
`uniformDIFKeyWord d m lam party`. -/
theorem dif_singleKey_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (party : Bool)
    (a b : BitString d) (β : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a b β)).map
        (fun p => encDIFKey lam d m (if party then p.2 else p.1)))
      (fun lam => ProbComp.eval (uniformDIFKeyWord d m lam party)) := by
  set β' : ZMod (2 ^ m) := if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b) then β else 0
  have h1 := (dcf_singleKey_indistinguishable hG d party b β' β').bind
    (isPPT_difRealPost hG.polyTime m d a β' party)
  have h2 := (dcf_singleKey_indistinguishable hG d party a β' 0).bind
    (isPPT_difIdealPost d m party)
  refine (ci_congr (fun lam => (map_eval_difGenZMod G lam m d a b β party).symm)
    (fun lam => dif_hybrid_mid G m d a β' party lam) ?_).trans
    (ci_congr (fun _ => rfl) (fun lam => ?_) h2)
  · exact ci_congr (fun lam => by
      simp only [difRealPost, pmf_norm, difRealPost_eq_map_eval, β']
      rfl) (fun _ => rfl) h1
  · simp only [difIdealPost, uniformDIFKeyWord, pmf_norm]
    exact PMF.bind_comm _ _ _

/-- Fixed-`(d, m)` intermediate step (`#5293`): any two fixed-`(d, m)` closed intervals
`(a₀, b₀, β₀)` and `(a₁, b₁, β₁)` over `ZMod (2 ^ m)` produce computationally indistinguishable
single-party DIF keys (asymptotic in `lam`). -/
theorem dif_keys_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (party : Bool)
    (a₀ b₀ a₁ b₁ : BitString d) (β₀ β₁ : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a₀ b₀ β₀)).map
        (fun p => encDIFKey lam d m (if party then p.2 else p.1)))
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a₁ b₁ β₁)).map
        (fun p => encDIFKey lam d m (if party then p.2 else p.1))) :=
  (dif_singleKey_indistinguishable hG d party a₀ b₀ β₀).trans
    (dif_singleKey_indistinguishable hG d party a₁ b₁ β₁).symm

end Cslib.Crypto.Protocols.MPC.DCF
