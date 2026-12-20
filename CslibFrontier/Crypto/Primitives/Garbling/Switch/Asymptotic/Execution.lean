/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic.Challenge
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared word-level gate execution, PPT simulator, and oracle gate loop

Unifies the gate-by-gate word transition shared by the uniform strict PPT control-bit-conditioned
simulator `switchSimWord` and the word-level oracle gate loop `runWordSwitchGates` used by
`switchReduction`:

* Private shared engine (`GateState`, `stepGateState`, `gateStateInv`, `LabelStateRel`,
  `simGateDet`, `stepGateState_rel`) capturing both state-size invariants and exact correspondence
  with typed transitions.
* `switchSimWord`, `isPPTOn_switchSimWord`, and `eval_switchSimWord`: PPT control-bit-conditioned
  word simulator matching `wordViewOf` applied to typed `Switch.simulate`.
* `runWordSwitchGates`, `isCostBounded_runWordSwitchGates`, `isOraclePPT_runWordSwitchGates`,
  `runWith_runWordSwitchGates`, and `eval_runWordSwitchGates`: tweak-bounded, oracle-PPT gate loop
  matching typed `Switch.reduceGates` against both stateful and fixed oracles.

## Main definitions

* `Cslib.Crypto.Garbling.Switch.switchSimWord`: uniform strict PPT control-bit-conditioned word
  simulator.
* `Cslib.Crypto.Garbling.Switch.runWordSwitchGates`: certified oracle-PPT word-level gate loop for
  the arithmetic CCR reduction.

## Main results

* `Cslib.Crypto.Garbling.Switch.isPPTOn_switchSimWord`,
  `Cslib.Crypto.Garbling.Switch.eval_switchSimWord`: PPT contract and exact law of `switchSimWord`.
* `Cslib.Crypto.Garbling.Switch.isCostBounded_runWordSwitchGates`,
  `Cslib.Crypto.Garbling.Switch.isOraclePPT_runWordSwitchGates`,
  `Cslib.Crypto.Garbling.Switch.runWith_runWordSwitchGates`,
  `Cslib.Crypto.Garbling.Switch.eval_runWordSwitchGates`: tweak bound, oracle-PPT contract, and
  stateful/fixed-oracle laws of `runWordSwitchGates`.
-/

public section

namespace Cslib.Crypto.Garbling.Switch

open Probability Turing.MultiTapeTM

/-! ### Shared word-level gate transition engine -/

private structure GateState where
  labels : List (List Bool)
  mats : List WordMaterial
  deriving DecidableEq

private enc_structure encGateState : GateState where
  labels : (encList encBits),
  mats : (encList encWordMaterial)

private def initGateLabels (b d n N : ℕ) (coins : List Bool) : List (List Bool) :=
  BitString.listRows n ((d + 1) * (b + 1)) coins ++ List.replicate N (labelZeroWord b d)

private def stepGateState (b d n : ℕ) (hash : List Bool → List Bool → List Bool)
    (st : GateState) (g : WordSwitchGate) (isOpen : Bool) (rLbl : List Bool) : GateState :=
  let idx := st.mats.length
  if decide (g.kind = 0) then
    ⟨setLabel n st.labels g.out (labelTermSumWord b d n st.labels g.terms), st.mats ++ [none]⟩
  else if decide (g.kind = 1) then
    let srcLbl := labelGet n st.labels g.src
    let ctrlLbl := labelGet n st.labels g.ctrl
    let ctrlBit := ctrlLbl.getD 0 false
    if isOpen then
      ⟨setLabel n st.labels g.out (labelAddWord b d srcLbl rLbl),
        st.mats ++ [some (.inl (!ctrlBit))]⟩
    else
      ⟨setLabel n st.labels g.out (labelAddWord b d srcLbl (hash ctrlLbl (encNat idx))),
        st.mats ++ [some (.inl ctrlBit)]⟩
  else if decide (g.kind = 2) then
    ⟨st.labels,
      st.mats ++ [some (.inr (labelSubWord b d (labelGet n st.labels g.rhs)
        (labelGet n st.labels g.src)))]⟩
  else ⟨st.labels, st.mats ++ [none]⟩

@[local simp, local grind =]
private theorem mats_length_stepGateState (b d n : ℕ) (hash : List Bool → List Bool → List Bool)
    (st : GateState) (g : WordSwitchGate) (isOpen : Bool) (rLbl : List Bool) :
    (stepGateState b d n hash st g isOpen rLbl).mats.length = st.mats.length + 1 := by
  unfold stepGateState
  split_ifs <;> simp

private def gateStateInv (b d : ℕ) (orig : List (List Bool)) (i : ℕ) (st : GateState) : Prop :=
  let w := (d + 1) * (b + 1)
  st.labels.length = orig.length ∧
    (∀ l ∈ st.labels, l ∈ orig ∨ l.length = w) ∧
    st.mats.length = i ∧
    ∀ m ∈ st.mats, ∀ diff, m = some (.inr diff) → diff.length = w

private theorem gateStateInv_init (b d : ℕ) (orig : List (List Bool)) :
    gateStateInv b d orig 0 ⟨orig, []⟩ :=
  ⟨rfl, fun _ h => .inl h, rfl, fun _ h => nomatch h⟩

private theorem mem_append_wordMaterial_length {w : ℕ} {ms : List WordMaterial}
    (hms : ∀ m ∈ ms, ∀ diff, m = some (.inr diff) → diff.length = w)
    {m₀ : WordMaterial} (hm₀ : ∀ diff, m₀ = some (.inr diff) → diff.length = w) :
    ∀ m ∈ ms ++ [m₀], ∀ diff, m = some (.inr diff) → diff.length = w := fun m hm diff hd =>
  (List.mem_append.mp hm).elim (fun h => hms m h diff hd)
    (fun h => hm₀ diff (List.mem_singleton.mp h ▸ hd))

private theorem setLabel_mem_inv {n w : ℕ} {orig ls : List (List Bool)} {idx : ℕ}
    {v : List Bool} (hmem : ∀ l ∈ ls, l ∈ orig ∨ l.length = w) (hv : v.length = w) :
    ∀ l ∈ setLabel n ls idx v, l ∈ orig ∨ l.length = w := fun l hl =>
  (List.mem_or_eq_of_mem_set (by simpa [setLabel] using hl)).elim (hmem l) (fun e => .inr (e ▸ hv))

private theorem gateStateInv_stepGateState {b d n : ℕ} (hash : List Bool → List Bool → List Bool)
    {orig : List (List Bool)} {i : ℕ} {st : GateState}
    (hinv : gateStateInv b d orig i st) (g : WordSwitchGate) (isOpen : Bool) (rLbl : List Bool) :
    gateStateInv b d orig (i + 1) (stepGateState b d n hash st g isOpen rLbl) := by
  rcases hinv with ⟨hlenL, hmemL, hlenM, hmemM⟩
  have hset (v : List Bool) (hv : v.length = (d + 1) * (b + 1)) (m : WordMaterial)
      (hm : ∀ diff, m = some (.inr diff) → diff.length = (d + 1) * (b + 1)) :
      gateStateInv b d orig (i + 1) ⟨setLabel n st.labels g.out v, st.mats ++ [m]⟩ :=
    ⟨by grind, setLabel_mem_inv hmemL hv, by simp [hlenM],
      mem_append_wordMaterial_length hmemM hm⟩
  unfold stepGateState
  split_ifs
  · exact hset _ (by grind) _ (fun _ h => nomatch h)
  · exact hset _ (by grind) _ (fun _ h => nomatch h)
  · exact hset _ (by grind) _ (fun _ h => nomatch h)
  · refine ⟨hlenL, hmemL, by simp [hlenM],
      mem_append_wordMaterial_length hmemM fun diff hd => ?_⟩
    cases hd
    grind
  · exact ⟨hlenL, hmemL, by simp [hlenM],
      mem_append_wordMaterial_length hmemM fun _ h => nomatch h⟩

private theorem length_encWordMaterial_le {w : ℕ} :
    ∀ {m : WordMaterial}, (∀ diff, m = some (.inr diff) → diff.length = w) →
      (encWordMaterial m).length ≤ w + 4
  | none, _ => by simp [encWordMaterial]
  | some (.inl _), _ => by simp [encWordMaterial]
  | some (.inr diff), hd => by simp [encWordMaterial, hd diff rfl]

private theorem gateStateInv_enc_bound {b d maxGates : ℕ} {orig : List (List Bool)} {i : ℕ}
    {st : GateState} (hi : i ≤ maxGates) (hinv : gateStateInv b d orig i st) :
    (encGateState st).length ≤
      2 * (orig.length * (2 * ((encList encBits orig).length + (d + 1) * (b + 1)) + 1) +
        maxGates * (2 * ((d + 1) * (b + 1) + 4) + 1)) + 12 := by
  rcases hinv with ⟨hlenL, hmemL, hlenM, hmemM⟩
  have hlabels : (encList encBits st.labels).length ≤
      orig.length * (2 * ((encList encBits orig).length + (d + 1) * (b + 1)) + 1) := by
    rw [← hlenL]
    refine length_encList_le_mul encBits le_rfl fun l hl => ?_
    rcases hmemL l hl with h | h
    · have := length_le_encList_of_mem encBits h
      simp only [encBits_apply] at this ⊢
      omega
    · simp only [encBits_apply]
      omega
  have hmats : (encList encWordMaterial st.mats).length ≤
      maxGates * (2 * ((d + 1) * (b + 1) + 4) + 1) :=
    length_encList_le_mul encWordMaterial (hlenM ▸ hi) fun m hm =>
      length_encWordMaterial_le (hmemM m hm)
  enc_len [encGateState_apply, hlabels, hmats]

@[local fun_prop]
private theorem wordMaterial_colour_polyTime :
    ComputableInPolyTime (fun b : Bool => (some (.inl b) : WordMaterial)) encBool encWordMaterial :=
  by polytime

@[local fun_prop]
private theorem wordMaterial_shift_polyTime :
    ComputableInPolyTime (fun diff : List Bool => (some (.inr diff) : WordMaterial))
      encBits encWordMaterial :=
  by polytime

private theorem stepGateState_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {b d n : γ → ℕ} {st : γ → GateState} {g : γ → WordSwitchGate}
    {isOpen : γ → Bool} {rLbl : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hst : ComputableInPolyTime st encIn encGateState)
    (hg : ComputableInPolyTime g encIn encWordSwitchGate)
    (hisOpen : ComputableInPolyTime isOpen encIn encBool)
    (hrLbl : ComputableInPolyTime rLbl encIn encBits) :
    ComputableInPolyTime
      (fun a => stepGateState (b a) (d a) (n a) hash (st a) (g a) (isOpen a) (rLbl a))
      encIn encGateState := by
  have hh : ComputableInPolyTime
      (fun a => hash (labelGet (n a) (st a).labels (g a).ctrl) (encNat (st a).mats.length))
      encIn encBits :=
    hhash.comp ((by polytime : ComputableInPolyTime
      (fun a => labelGet (n a) (st a).labels (g a).ctrl) encIn encBits).prod
      (ComputableInPolyTime.encoding_comp
        (ComputableInPolyTime.length_list_binary' (enc := encWordMaterial) (by fun_prop))))
  unfold stepGateState
  refine ComputableInPolyTime.ite (encC := encBool) (by polytime) (by polytime) ?_
  refine ComputableInPolyTime.ite (encC := encBool) (by polytime) ?_ ?_
  · exact ComputableInPolyTime.ite (encC := encBool) hisOpen
      (encGateState_mk_polyTime (by fun_prop) (by polytime))
      (encGateState_mk_polyTime (by fun_prop) (by polytime))
  · exact ComputableInPolyTime.ite (encC := encBool) (by polytime) (by polytime) (by polytime)

private def LabelStateRel (b d n N : ℕ)
    (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (labels : List (List Bool)) : Prop :=
  labels.length = n + N ∧
    ∀ w w', toWire? n N w = some w' → labelGet n labels w = switchLabelBits b d (A w')

private theorem labelStateRel_init (b d n N : ℕ) (coins : List Bool) :
    LabelStateRel b d n N
      (Sum.elim (fun i : Fin n =>
          switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) 0)
      (initGateLabels b d n N coins) := by
  refine ⟨by simp [initGateLabels], fun w w' hw => ?_⟩
  rcases toWire?_eq_some_iff.mp hw with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · simp only [labelGet, initGateLabels, Sum.elim_inl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi])]
    simp only [BitString.listRows, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, Option.getD_some]
    exact (switchLabelBits_switchLabelOfWord b d (BitString.length_listRow _ _ _)).symm
  · simp only [labelGet, initGateLabels, Sum.elim_inr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      BitString.length_listRows, Nat.add_sub_cancel_left]
    simp [hj, labelZeroWord_eq_switchLabelBits]

private theorem labelStateRel_setLabel {b d n N : ℕ}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))} {labels : List (List Bool)}
    (hrel : LabelStateRel b d n N A labels) (y : Fin N)
    (lbl' : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
    LabelStateRel b d n N (Function.update A (.inr y) lbl')
      (setLabel n labels y.val (switchLabelBits b d lbl')) := by
  refine ⟨by grind [LabelStateRel], fun w w' hw => ?_⟩
  have hlen : labels.length = n + N := hrel.1
  rcases toWire?_eq_some_iff.mp hw with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · simp only [labelGet, Sum.elim_inl, setLabel, List.getD_eq_getElem?_getD,
      Function.update_of_ne (show (Sum.inl ⟨i, hi⟩ : Fin n ⊕ Fin N) ≠ .inr y by simp)]
    rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hrel.2 (.inl i) (.inl ⟨i, hi⟩) (by simp [toWire?, hi])
  · simp only [labelGet, Sum.elim_inr, setLabel, List.getD_eq_getElem?_getD]
    by_cases hji : j = y.val
    · subst hji
      simp [List.getElem?_set_self (by omega : n + y.val < labels.length), Function.update]
    · have hne' : (Sum.inr ⟨j, hj⟩ : Fin n ⊕ Fin N) ≠ .inr y := fun h =>
        hji (congrArg Fin.val (Sum.inr.inj h))
      rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
        Function.update_of_ne hne']
      exact hrel.2 (.inr j) (.inr ⟨j, hj⟩) (by simp [toWire?, hj])

private theorem labelTermSumWord_fold_switchLabelBits {b d n N : ℕ} {labels : List (List Bool)}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hlabels : ∀ w w', toWire? n N w = some w' →
      labelGet n labels w = switchLabelBits b d (A w'))
    (initLbl : Fin (d + 1) → ZMod (2 ^ (b + 1)))
    {ts : List ((ℕ ⊕ ℕ) × ℕ)} {typedTs : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1)))}
    (hfa : List.Forall₂ (fun p q => (toWire? n N p.1).map (fun w' =>
        (w', (p.2 : ZMod (2 ^ (b + 1))))) = some q) ts typedTs) :
    ts.foldl (fun acc p => labelAddWord b d acc (labelSmulWord b d p.2 (labelGet n labels p.1)))
        (switchLabelBits b d initLbl) =
      switchLabelBits b d (initLbl + SwitchGate.termSum A typedTs) := by
  induction hfa generalizing initLbl with
  | nil => simp [SwitchGate.termSum]
  | cons hp _ ih =>
    rcases Option.map_eq_some_iff.mp hp with ⟨w', hw', rfl⟩
    simp only [List.foldl_cons, hlabels _ _ hw', labelSmulWord_switchLabelBits,
      labelAddWord_switchLabelBits, switchLabelOfWord_switchLabelBits]
    rw [ih]
    simp [SwitchGate.termSum, add_assoc]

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

private theorem stepGateState_rel {b d n N : ℕ} (hash : List Bool → List Bool → List Bool)
    {g : WordSwitchGate} {g' : SwitchGate n N (ZMod (2 ^ (b + 1)))}
    {isOpen : Bool} {st : GateState}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    {r : Fin (d + 1) → ZMod (2 ^ (b + 1))} {rLbl : List Bool}
    (hrel : LabelStateRel b d n N A st.labels) (hg : toGate? b n N g = some g')
    (hr : isOpen = true → switchLabelOfWord b d rLbl = r) :
    let next := stepGateState b d n hash st g isOpen rLbl
    let p := simGateDet (hashAt b d hash) (colOf b d) st.mats.length A r g' isOpen
    next.mats = st.mats ++ [wordMaterialOf b d p.1] ∧
      LabelStateRel b d n N p.2 next.labels := by
  rcases toGate?_eq_some_cases hg with
    ⟨hk0, typedTerms, ho, hterms, rfl⟩ |
    ⟨hk1, src', ctrl', ho, hsrc, hctrl, rfl⟩ |
    ⟨hk2, lhs', rhs', hlhs, hrhs, rfl⟩
  · simp only [stepGateState, hk0, decide_true, ↓reduceIte, simGateDet, wordMaterialOf, true_and,
      labelTermSumWord, labelZeroWord_eq_switchLabelBits,
      labelTermSumWord_fold_switchLabelBits hrel.2 0 (List.mapM_eq_some_iff_forall₂.mp hterms),
      zero_add]
    exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
  · cases isOpen with
    | false =>
      simp only [stepGateState, hk1, show decide (1 = 0) = false from rfl, decide_true,
        Bool.false_eq_true, ↓reduceIte, simGateDet, wordMaterialOf, hrel.2 _ _ hsrc,
        hrel.2 _ _ hctrl, ← colOf_eq_one_iff, labelAddWord_switchLabelBits, true_and]
      exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
    | true =>
      simp only [stepGateState, hk1, show decide (1 = 0) = false from rfl, decide_true,
        Bool.false_eq_true, ↓reduceIte, simGateDet, wordMaterialOf, hrel.2 _ _ hsrc,
        hrel.2 _ _ hctrl, ← colOf_add_one_eq_not, labelAddWord_switchLabelBits, hr rfl, true_and]
      exact labelStateRel_setLabel hrel ⟨g.out, ho⟩ _
  · simpa [stepGateState, hk2, simGateDet, wordMaterialOf, hrel.2 _ _ hlhs,
      hrel.2 _ _ hrhs, labelSubWord_switchLabelBits] using hrel

/-! ### Control-bit-conditioned PPT word simulator -/

private def simLoop (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (inp : SwitchSimInput) (coins : List Bool) : GateState :=
  let w := (d + 1) * (b + 1)
  (inp.gates.zip inp.controls).foldl
    (fun st gc =>
      stepGateState b d inp.numInputs hash st gc.1 gc.2
        (BitString.listRow w (inp.numInputs + st.mats.length) coins))
    ⟨initGateLabels b d inp.numInputs inp.numInternal coins, []⟩

private def simViewWord (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (inp : SwitchSimInput) (coins : List Bool) : WordSwitchView :=
  ⟨(simLoop b d hash inp coins).mats, BitString.listRows inp.numInputs ((d + 1) * (b + 1)) coins⟩

/-- Uniform control-bit-conditioned PPT word simulator for garbled switch systems. -/
noncomputable def switchSimWord (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (inp : SwitchSimInput) :
    ProbComp WordSwitchView :=
  (simViewWord (ringBits k) (labelDims k) hash inp) <$>
    BitString.sampleList
      ((inp.numInputs + inp.gates.length) * ((labelDims k + 1) * (ringBits k + 1)))

private structure SimLoopCtx where
  b : ℕ
  d : ℕ
  numInputs : ℕ
  coins : List Bool

private enc_structure encSimLoopCtx : SimLoopCtx where
  b : encUnary,
  d : encUnary,
  numInputs : encUnary,
  coins : encBits

private abbrev SimArg := ((ℕ × ℕ) × SwitchSimInput) × List Bool

private abbrev encSimArg : SimArg ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encSwitchSimInput) encBits

private theorem simLoop_polyTime {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun a : SimArg => simLoop a.1.1.1 a.1.1.2 hash a.1.2 a.2)
      encSimArg encGateState := by
  let initL (a : SimArg) :=
    initGateLabels a.1.1.1 a.1.1.2 a.1.2.numInputs a.1.2.numInternal a.2
  have hb : ComputableInPolyTime (fun a : SimArg => a.1.1.1) encSimArg encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun a : SimArg => a.1.1.2) encSimArg encUnary := by fun_prop
  have hgates : ComputableInPolyTime (fun a : SimArg => a.1.2.gates)
      encSimArg (encList encWordSwitchGate) := by fun_prop
  have hglen := ComputableInPolyTime.length_list' hgates
  have hinitL : ComputableInPolyTime initL encSimArg (encList encBits) := by
    unfold initL initGateLabels
    polytime
  have hinitLen := ComputableInPolyTime.length_list' hinitL
  unfold simLoop
  exact (ComputableInPolyTime.foldlWith_spec (encIn := encSimArg) (encP := encSimLoopCtx)
    (encA := encProd encWordSwitchGate encBool) (encB := encGateState)
    (par := fun a => ⟨a.1.1.1, a.1.1.2, a.1.2.numInputs, a.2⟩)
    (list := fun a => a.1.2.gates.zip a.1.2.controls)
    (init := fun a => ⟨initL a, []⟩)
    (step := fun ctx st gc =>
      stepGateState ctx.b ctx.d ctx.numInputs hash st gc.1 gc.2
        (BitString.listRow ((ctx.d + 1) * (ctx.b + 1)) (ctx.numInputs + st.mats.length) ctx.coins))
    (by polytime)
    ((ComputableInPolyTime.zip encWordSwitchGate encBool).comp (hgates.prod
      (ComputableInPolyTime.bitsToList.comp (by fun_prop))))
    (encGateState_mk_polyTime hinitL (ComputableInPolyTime.const []))
    (stepGateState_polyTime hhash (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by polytime))
    (fun a consumed st => gateStateInv a.1.1.1 a.1.1.2 (initL a) consumed.length st)
    (fun a => gateStateInv_init a.1.1.1 a.1.1.2 _)
    (fun _ _ _ gc _ hinv => by
      simpa only [List.length_append, List.length_singleton] using
        gateStateInv_stepGateState hash hinv gc.1 gc.2 _)
    (size := fun a =>
      2 * ((initL a).length *
          (2 * ((encList encBits (initL a)).length + (a.1.1.2 + 1) * (a.1.1.1 + 1)) + 1) +
        a.1.2.gates.length * (2 * ((a.1.1.2 + 1) * (a.1.1.1 + 1) + 4) + 1)) + 12)
    (by growth_poly [hb, hd, hglen, hinitL, hinitLen])
    (fun a _ _ hpre hinv =>
      gateStateInv_enc_bound (maxGates := a.1.2.gates.length)
        (hpre.length_le.trans (by simp)) hinv)).1

/-- `switchSimWord` is uniform strict PPT whenever `ringBits`, `labelDims`, and `hash` are. -/
theorem isPPTOn_switchSimWord {ringBits labelDims : ℕ → ℕ}
    {hash : List Bool → List Bool → List Bool}
    (hring : ComputableInPolyTime ringBits encUnary encUnary)
    (hdim : ComputableInPolyTime labelDims encUnary encUnary)
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encUnary encSwitchSimInput) encWordSwitchView
      (fun p => switchSimWord ringBits labelDims hash p.1 p.2) := by
  have hview : ComputableInPolyTime
      (fun q : (ℕ × SwitchSimInput) × List Bool =>
        simViewWord (ringBits q.1.1) (labelDims q.1.1) hash q.1.2 q.2)
      (encProd (encProd encUnary encSwitchSimInput) encBits) encWordSwitchView := by
    have hloop := (simLoop_polyTime hhash).comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (ℕ × SwitchSimInput) × List Bool =>
          (((ringBits q.1.1, labelDims q.1.1), q.1.2), q.2))
        (encProd (encProd encUnary encSwitchSimInput) encBits) encSimArg)
    unfold simViewWord
    exact encWordSwitchView_mk_polyTime (encGateState_mats_polyTime hloop) (by polytime)
  have := hring
  have := hdim
  ppt [switchSimWord]

private theorem eval_simGate {n N b d : ℕ}
    (H : (Fin (d + 1) → ZMod (2 ^ (b + 1))) → ℕ → (Fin (d + 1) → ZMod (2 ^ (b + 1))))
    (col : (Fin (d + 1) → ZMod (2 ^ (b + 1))) →+ ZMod 2) (i : ℕ)
    (A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1)))
    (g : SwitchGate n N (ZMod (2 ^ (b + 1)))) (b0 : Bool) :
    ProbComp.eval (Switch.simGate H col i A g b0) =
      (PMF.uniformOfFintype (Fin (d + 1) → ZMod (2 ^ (b + 1)))).map
        (fun r => simGateDet H col i A r g b0) := by
  cases g with
  | switch _ _ _ =>
    cases b0
    · simp only [Switch.simGate, simGateDet, ProbComp.eval_pure]
      exact (PMF.map_const _ _).symm
    · simp [Switch.simGate, simGateDet, ProbComp.eval_uniform]
  | _ =>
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
  | _, [], [], _, _ => by
    simp only [Switch.simGates, simGatesDet, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm
  | _, [], _ :: _, _, hbs => by simp at hbs
  | _, _ :: _, [], _, hbs => by simp at hbs
  | i, g :: gs, b0 :: bs, A, hbs => by
    have ih := eval_simGates H col (i + 1) gs bs
    simp only [Switch.simGates, ProbComp.eval_bind, eval_simGate, ProbComp.eval_pure,
      List.length_cons, ih _ (by simpa using hbs), PMF.bind_map]
    relabel_uniform Fin.consEquiv
      (fun _ : Fin (gs.length + 1) => Fin (d + 1) → ZMod (2 ^ (b + 1))) with r

private theorem simLoop_eq_simGatesDet {b d n N : ℕ} (hash : List Bool → List Bool → List Bool)
    (coins : List Bool)
    {gs : List WordSwitchGate} {typedGs : List (SwitchGate n N (ZMod (2 ^ (b + 1))))}
    {bs : List Bool} {st : GateState}
    {A : Fin n ⊕ Fin N → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    {seeds : Fin typedGs.length → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hmap : gs.mapM (toGate? b n N) = some typedGs) (hbs : bs.length = gs.length)
    (hrel : LabelStateRel b d n N A st.labels)
    (hseeds : ∀ j : Fin typedGs.length,
      BitString.listRow ((d + 1) * (b + 1)) (n + st.mats.length + j.val) coins =
        switchLabelBits b d (seeds j)) :
    ((gs.zip bs).foldl
      (fun cur gc => stepGateState b d n hash cur gc.1 gc.2
        (BitString.listRow ((d + 1) * (b + 1)) (n + cur.mats.length) coins))
      st).mats =
      st.mats ++
        (simGatesDet (hashAt b d hash) (colOf b d) st.mats.length typedGs bs A seeds).map
          (wordMaterialOf b d) := by
  have hfa := List.mapM_eq_some_iff_forall₂.mp hmap
  clear hmap
  induction hfa generalizing bs st A with
  | nil => simp [simGatesDet]
  | cons hg _ ih =>
    cases bs with
    | nil => simp at hbs
    | cons b0 bs =>
      obtain ⟨hmats, hrel'⟩ :=
        stepGateState_rel hash hrel hg (r := seeds 0)
          (rLbl := BitString.listRow ((d + 1) * (b + 1)) (n + st.mats.length) coins)
          (fun _ => by
            rw [show BitString.listRow ((d + 1) * (b + 1)) (n + st.mats.length) coins =
                switchLabelBits b d (seeds 0) by simpa using hseeds 0,
              switchLabelOfWord_switchLabelBits])
      rw [List.zip_cons_cons, List.foldl_cons,
        ih (by simpa using hbs) hrel' (seeds := fun j => seeds j.succ) fun j => by
          simpa only [show (stepGateState b d n hash st _ b0 _).mats.length = st.mats.length + 1
            by grind, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val] using hseeds j.succ,
        hmats]
      simp [simGatesDet, List.append_assoc]

private def splitSimCoinsEquiv (b d n m : ℕ) :
    (Fin (n + m) → Fin (d + 1) → ZMod (2 ^ (b + 1))) ≃
      (Fin n → Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
        (Fin m → Fin (d + 1) → ZMod (2 ^ (b + 1))) where
  toFun Z := (fun i => Z (Fin.castAdd m i), fun j => Z (Fin.natAdd n j))
  invFun p := Fin.addCases p.1 p.2
  left_inv Z := funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  right_inv _ := by ext x <;> simp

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
  have hfold := simLoop_eq_simGatesDet hash coins (bs := ch.controls b)
    (st := ⟨initGateLabels b d ch.numInputs ch.numInternal coins, []⟩)
    (A := Sum.elim (fun i => switchLabelOfWord b d
      (BitString.listRow ((d + 1) * (b + 1)) (Fin.castAdd ch.gates.length i).val coins)) 0)
    (seeds := fun j => switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1))
      (Fin.natAdd ch.numInputs (j.cast heq_len)).val coins))
    (toSystem_eq_some_gates hs) (by simp only [SwitchChallenge.controls, List.length_map])
    (labelStateRel_init b d ch.numInputs ch.numInternal coins) fun j => by
      simp only [List.length_nil, Nat.add_zero, Fin.val_natAdd, Fin.val_cast]
      exact (switchLabelBits_switchLabelOfWord b d (BitString.length_listRow _ _ _)).symm
  simp only [simViewWord, simLoop, SwitchChallenge.toSimInput]
  rw [hfold, listRow_toX_switchLabelBits]
  rfl

/-- Running `switchSimWord` on `ch.toSimInput` has the exact law of `wordViewOf` applied to
typed `Switch.simulate`. -/
theorem eval_switchSimWord (ringBits labelDims : ℕ → ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) {ch : SwitchChallenge}
    {S : SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (ringBits k + 1)))}
    (hs : toSystem (ringBits k) ch = some S) :
    ProbComp.eval (switchSimWord ringBits labelDims hash k (ch.toSimInput (ringBits k))) =
      (ProbComp.eval (Switch.simulate S (hashAt (ringBits k) (labelDims k) hash)
        (colOf (ringBits k) (labelDims k)) (ch.controls (ringBits k)))).map
        (wordViewOf (ringBits k) (labelDims k)) := by
  let b := ringBits k
  let d := labelDims k
  have heq_len : S.gates.length = ch.gates.length :=
    (List.mapM_eq_some_iff_forall₂.mp (toSystem_eq_some_gates hs)).length_eq.symm
  have hctrls : (ch.controls b).length = S.gates.length := by
    simp [SwitchChallenge.controls, heq_len]
  have hsim : (ProbComp.eval (Switch.simulate S (hashAt b d hash) (colOf b d)
      (ch.controls b))).map (wordViewOf b d) =
      (PMF.uniformOfFintype
        ((Fin ch.numInputs → Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
        (Fin S.gates.length → Fin (d + 1) → ZMod (2 ^ (b + 1))))).map fun p =>
        ⟨(simGatesDet (hashAt b d hash) (colOf b d) 0 S.gates (ch.controls b)
            (Sum.elim p.1 0) p.2).map (wordMaterialOf b d),
          List.ofFn fun i => switchLabelBits b d (p.1 i)⟩ := by
    simp only [Switch.simulate, ProbComp.eval_uniform, eval_simGates _ _ _ _ _ _ hctrls, pmf_norm]
    exact Probability.PMF.uniformOfFintype_bind_map
      (fun a a_1 => wordViewOf b d
        ⟨simGatesDet (hashAt b d hash) (colOf b d) 0 S.gates (ch.controls b) (Sum.elim a 0) a_1,
          a⟩)
  rw [hsim]
  simp only [switchSimWord, ProbComp.eval_map, BitString.eval_sampleList]
  conv_lhs =>
    rw [show simViewWord b d hash (ch.toSimInput b) =
      (fun p : (Fin ch.numInputs → Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
          (Fin ch.gates.length → Fin (d + 1) → ZMod (2 ^ (b + 1))) =>
        ⟨(simGatesDet (hashAt b d hash) (colOf b d) 0 S.gates (ch.controls b)
            (Sum.elim p.1 0) (fun j => p.2 (j.cast heq_len))).map (wordMaterialOf b d),
          List.ofFn fun i => switchLabelBits b d (p.1 i)⟩) ∘
        (splitSimCoinsEquiv b d ch.numInputs ch.gates.length) ∘
        (fun coins (i : Fin (ch.numInputs + ch.gates.length)) =>
          switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) from
      funext (simViewWord_toSimInput_eq b d hash ch hs heq_len)]
    simp only [SwitchChallenge.toSimInput]
    rw [← PMF.map_comp, ← PMF.map_comp, uniformList_map_switchLabelOfWord]
  relabel_uniform ((splitSimCoinsEquiv b d ch.numInputs ch.gates.length).trans
    (Equiv.prodCongr (Equiv.refl _)
      (Equiv.piCongrLeft' (fun _ => Fin (d + 1) → ZMod (2 ^ (b + 1))) (finCongr heq_len.symm))))

/-! ### Certified word-level oracle gate loop -/

private def wordGateStep (hash : List Bool → List Bool → List Bool)
    (b d : ℕ) (ch : SwitchChallenge) (st : GateState) : FunctionOracleComp Unit GateState :=
  let idx := st.mats.length
  let g := ch.gates.getD idx (WordSwitchGate.join (.inl 0) (.inl 0))
  if decide (g.kind = 1) && isOpenWord b ch.input ch.internal g then
    let w := (d + 1) * (b + 1)
    let ctrlLbl := labelGet ch.numInputs st.labels g.ctrl
    let outWord := BitString.lowBits (b + 1) (ch.internal.getD g.out 0)
    let srcWord := BitString.lowBits (b + 1) (wireValNat ch.input ch.internal g.src)
    let req := padWord w ctrlLbl ++ ringSubWord b outWord srcWord ++ encNat idx
    (fun reply => stepGateState b d ch.numInputs hash st g true reply) <$>
      (List.take w <$> ProbOracleComp.query ((), req))
  else
    pure (stepGateState b d ch.numInputs hash st g false [])

/-- Run the word-level gate reduction loop on challenge `ch` with coin tape `coins`, returning
the emitted list of garbled gate materials. -/
def runWordSwitchGates (b d : ℕ) (hash : List Bool → List Bool → List Bool)
    (ch : SwitchChallenge) (coins : List Bool) : FunctionOracleComp Unit (List WordMaterial) :=
  GateState.mats <$>
    OracleComp.iterate ch.gates.length (wordGateStep hash b d ch)
      ⟨initGateLabels b d ch.numInputs ch.numInternal coins, []⟩

private theorem mats_length_mem_wordGateStep (hash : List Bool → List Bool → List Bool)
    (b d : ℕ) (ch : SwitchChallenge) (st next : GateState)
    (hnext : next ∈ OracleComp.support (wordGateStep hash b d ch st)) :
    next.mats.length = st.mats.length + 1 := by
  simp only [wordGateStep] at hnext
  split_ifs at hnext <;> supp_cases hnext <;> simp

private theorem isCostBounded_wordGateStep (hash : List Bool → List Bool → List Bool)
    (b d : ℕ) (ch : SwitchChallenge) (st : GateState) (t : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (tweakCost b d t))
      (wordGateStep hash b d ch st) (if st.mats.length = t then 1 else 0) := by
  unfold wordGateStep
  dsimp only
  split_ifs
  all_goals try exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  all_goals
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query _ _))).mono ?_
    grind

private theorem isCostBounded_iterate_wordGateStep
    (hash : List Bool → List Bool → List Bool) (b d : ℕ) (ch : SwitchChallenge) (t : ℕ) :
    ∀ (kRem : ℕ) (st : GateState),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (tweakCost b d t))
        (OracleComp.iterate kRem (wordGateStep hash b d ch) st)
        (if st.mats.length ≤ t then 1 else 0)
  | 0, st => .pure st _
  | kRem + 1, st => by
    rw [OracleComp.iterate_succ_bind]
    refine ((isCostBounded_wordGateStep hash b d ch st t).bind_on_support
      (m := if st.mats.length + 1 ≤ t then 1 else 0) fun next hnext => ?_).mono ?_
    · rw [← mats_length_mem_wordGateStep hash b d ch st next hnext]
      exact isCostBounded_iterate_wordGateStep hash b d ch t kRem next
    · split_ifs <;> omega

/-- `runWordSwitchGates` queries each tweak `t` at most once on the word channel. -/
theorem isCostBounded_runWordSwitchGates (b d t : ℕ) (hash : List Bool → List Bool → List Bool)
    (ch : SwitchChallenge) (coins : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (tweakCost b d t))
      (runWordSwitchGates b d hash ch coins) 1 := by
  unfold runWordSwitchGates
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isCostBounded_iterate_wordGateStep hash b d ch t ch.gates.length _)).mono ?_
  simp

private abbrev OracleCtx := (ℕ × ℕ) × SwitchChallenge

private abbrev encOracleCtx : OracleCtx ↪ List Bool :=
  encProd (encProd encUnary encUnary) encSwitchChallenge

private def ctxGate (p : OracleCtx × GateState) : WordSwitchGate :=
  p.1.2.gates.getD p.2.mats.length (WordSwitchGate.join (.inl 0) (.inl 0))

@[local fun_prop]
private theorem ctxGate_polyTime :
    ComputableInPolyTime ctxGate (encProd encOracleCtx encGateState) encWordSwitchGate := by
  unfold ctxGate
  exact ComputableInPolyTime.listGetDWithInput (by fun_prop)
    (ComputableInPolyTime.length_list' (encA := encWordMaterial) (by fun_prop)) _

private theorem wordGateStep_isOraclePPT {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (encProd encOracleCtx encGateState) encGateState
      (fun pair => wordGateStep hash pair.1.1.1 pair.1.1.2 pair.1.2 pair.2) := by
  have := stepGateState_polyTime hhash
    (encIn := encProd (encProd encOracleCtx encGateState) encBits)
    (b := fun q => q.1.1.1.1) (d := fun q => q.1.1.1.2) (n := fun q => q.1.1.2.numInputs)
    (st := fun q => q.1.2) (g := fun q => ctxGate q.1) (isOpen := fun _ => true)
    (rLbl := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  have := stepGateState_polyTime hhash
    (encIn := encProd encOracleCtx encGateState)
    (b := fun p => p.1.1.1) (d := fun p => p.1.1.2) (n := fun p => p.1.2.numInputs)
    (st := fun p => p.2) (g := ctxGate) (isOpen := fun _ => false) (rLbl := fun _ => [])
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  ppt [wordGateStep]

/-- `runWordSwitchGates` is uniform strict oracle PPT whenever `hash` is polynomial-time. -/
theorem isOraclePPT_runWordSwitchGates {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encUnary) (encProd encSwitchChallenge encBits))
      (encList encWordMaterial)
      (fun p => runWordSwitchGates p.1.1 p.1.2 hash p.2.1 p.2.2) := by
  let encIn := encProd encOracleCtx (encList encBits)
  have hcount : ComputableInPolyTime
      (fun a : OracleCtx × List (List Bool) => a.1.2.gates.length) encIn encUnary :=
    ComputableInPolyTime.length_list' (encA := encWordSwitchGate) (by fun_prop)
  have ha2len : ComputableInPolyTime
      (fun a : OracleCtx × List (List Bool) => a.2.length) encIn encUnary :=
    ComputableInPolyTime.length_list' (encA := encBits) (by fun_prop)
  have hb : ComputableInPolyTime (fun a : OracleCtx × List (List Bool) => a.1.1.1)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun a : OracleCtx × List (List Bool) => a.1.1.2)
      encIn encUnary := by fun_prop
  have ha2 : ComputableInPolyTime (fun a : OracleCtx × List (List Bool) => a.2)
      encIn (encList encBits) := by fun_prop
  have hloop : IsOraclePPTOn (Operation := Unit) encIn encGateState
      (fun a => OracleComp.iterate a.1.2.gates.length
        (wordGateStep hash a.1.1.1 a.1.1.2 a.1.2) ⟨a.2, []⟩) :=
    (IsOraclePPTOn.iterateWith_spec (input := encIn) (stateEncoding := encGateState)
      hcount (encGateState_mk_polyTime ha2 (ComputableInPolyTime.const []))
      ((wordGateStep_isOraclePPT hhash).preprocess (by fun_prop :
        ComputableInPolyTime (fun p : (OracleCtx × List (List Bool)) × GateState =>
          (p.1.1, p.2)) (encProd encIn encGateState) (encProd encOracleCtx encGateState)))
      (fun a i st => gateStateInv a.1.1.1 a.1.1.2 a.2 i st)
      (fun a => gateStateInv_init a.1.1.1 a.1.1.2 a.2)
      (fun _ _ _ _ hinv _ hnext => by
        simp only [wordGateStep] at hnext
        split_ifs at hnext <;> supp_cases hnext <;>
          exact gateStateInv_stepGateState hash hinv _ _ _)
      (by growth_poly [hcount, ha2len, hb, hd, ha2])
      (fun _ _ _ hi hinv => gateStateInv_enc_bound hi hinv)).1
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (SwitchChallenge × List Bool) =>
        ((p.1, p.2.1), initGateLabels p.1.1 p.1.2 p.2.1.numInputs p.2.1.numInternal p.2.2))
      (encProd (encProd encUnary encUnary) (encProd encSwitchChallenge encBits)) encIn := by
    unfold initGateLabels
    polytime
  exact (hloop.preprocess hprep).map (encGateState_mats_polyTime (by fun_prop))

private theorem wordGateStepSwitch_req_eq {b d idx : ℕ} {ch : SwitchChallenge}
    {labels : List (List Bool)} {A : Fin ch.numInputs ⊕ Fin ch.numInternal →
      Fin (d + 1) → ZMod (2 ^ (b + 1))}
    {g : WordSwitchGate} {src' ctrl' : Fin ch.numInputs ⊕ Fin ch.numInternal}
    {y : Fin ch.numInternal}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels)
    (hsrc : toWire? ch.numInputs ch.numInternal g.src = some src')
    (hctrl : toWire? ch.numInputs ch.numInternal g.ctrl = some ctrl') (hy : g.out = y.val) :
    ((), padWord ((d + 1) * (b + 1)) (labelGet ch.numInputs labels g.ctrl) ++
        ringSubWord b (BitString.lowBits (b + 1) (ch.internal.getD g.out 0))
          (BitString.lowBits (b + 1) (wireValNat ch.input ch.internal g.src)) ++ encNat idx) =
      (codec b d).encodeQuery ⟨A ctrl', idx,
        ch.toAssignment b (.inr y) - ch.toAssignment b src'⟩ := by
  have hpad : padWord ((d + 1) * (b + 1)) (labelGet ch.numInputs labels g.ctrl) =
      switchLabelBits b d (A ctrl') := by
    rw [hrel.2 g.ctrl ctrl' hctrl, padWord_eq_self (length_switchLabelBits _ _ _)]
  have hout : BitString.lowBits (b + 1) (ch.internal.getD g.out 0) =
      ringWord b (ch.toAssignment b (.inr y)) :=
    lowBits_eq_ringWord_of_cast_eq (by simp [SwitchChallenge.toAssignment, hy])
  have hsrcW : BitString.lowBits (b + 1) (wireValNat ch.input ch.internal g.src) =
      ringWord b (ch.toAssignment b src') :=
    lowBits_eq_ringWord_of_cast_eq (wireValNat_cast_of_toWire? hsrc)
  rw [hpad, hout, hsrcW, ringSubWord_ringWord, codec_encodeQuery]
  rfl

private theorem gateState_eq_of_mats {st : GateState} {ms : List WordMaterial}
    (h : st.mats = ms) : st = ⟨st.labels, ms⟩ := by
  cases st
  cases h
  rfl

private theorem switchLabelOfWord_take (b d : ℕ) (raw : List Bool) :
    switchLabelOfWord b d (raw.take ((d + 1) * (b + 1))) = switchLabelOfWord b d raw := by
  funext i
  refine congrArg (BitString.equivZModPow2 (b + 1)) (funext fun j => ?_)
  have hij : i.val * (b + 1) + j.val < (d + 1) * (b + 1) := by
    calc i.val * (b + 1) + j.val < i.val * (b + 1) + (b + 1) := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * (b + 1) := by ring
      _ ≤ (d + 1) * (b + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  simp only [BitString.ofList, BitString.getD_listRow j.isLt, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hij]

private theorem runWith_wordGateStep {State : Type} {b d : ℕ} {ch : SwitchChallenge}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (hash : List Bool → List Bool → List Bool) {g : WordSwitchGate}
    {g' : SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    {st : GateState}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A st.labels)
    (hg : toGate? b ch.numInputs ch.numInternal g = some g')
    (hget : ch.gates.getD st.mats.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g)
    (s : State)
    {cont : GateState × State → PMF (List WordMaterial × State)}
    {cont' : (Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) ×
        (Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1)))) × State →
      PMF (List WordMaterial × State)}
    (hcont : ∀ m A' labels' s', LabelStateRel b d ch.numInputs ch.numInternal A' labels' →
      cont (⟨labels', st.mats ++ [wordMaterialOf b d m]⟩, s') = cont' ((m, A'), s')) :
    (ProbOracleComp.runWith oracle (wordGateStep hash b d ch st) s).bind cont =
      (ProbOracleComp.runWith
        (fun q s' => (oracle ((codec b d).encodeQuery q) s').map fun p =>
          (switchLabelOfWord b d p.1, p.2))
        (reduceGate (hashAt b d hash) (colOf b d) (ch.toAssignment b) st.mats.length A g') s).bind
        cont' := by
  have hpure (hcond : (decide (g.kind = 1) && isOpenWord b ch.input ch.internal g) = false)
      (hred : reduceGate (hashAt b d hash) (colOf b d) (ch.toAssignment b) st.mats.length A g' =
        pure (simGateDet (hashAt b d hash) (colOf b d) st.mats.length A 0 g' false)) :
      (ProbOracleComp.runWith oracle (wordGateStep hash b d ch st) s).bind cont =
        (ProbOracleComp.runWith
          (fun q s' => (oracle ((codec b d).encodeQuery q) s').map fun p =>
            (switchLabelOfWord b d p.1, p.2))
          (reduceGate (hashAt b d hash) (colOf b d) (ch.toAssignment b) st.mats.length A g') s).bind
          cont' := by
    obtain ⟨hmats, hrel'⟩ :=
      stepGateState_rel hash hrel hg (isOpen := false) (r := 0) (rLbl := []) (fun h => nomatch h)
    simp only [wordGateStep, hget, hcond, Bool.false_eq_true, ↓reduceIte, hred,
      ProbOracleComp.runWith_pure, pmf_norm]
    rw [gateState_eq_of_mats hmats]
    exact hcont _ _ _ s hrel'
  rcases toGate?_eq_some_cases hg with
    ⟨hk0, _, _, _, rfl⟩ | ⟨hk1, src', ctrl', ho, hsrc, hctrl, rfl⟩ | ⟨hk2, _, _, _, _, rfl⟩
  · exact hpure (by simp [hk0]) rfl
  · have hisOpen : SwitchGate.isOpen (ch.toAssignment b) (.switch src' ⟨g.out, ho⟩ ctrl') =
        isOpenWord b ch.input ch.internal g := isOpen_of_toGate? hg
    by_cases hctrl0 : ch.toAssignment b ctrl' = 0
    · exact hpure (by simp [hk1, show isOpenWord b ch.input ch.internal g = false by
          simpa [SwitchGate.isOpen, hctrl0] using hisOpen.symm])
        (by simp [reduceGate, hctrl0, simGateDet])
    · have hopen : isOpenWord b ch.input ch.internal g = true := by
        simpa [SwitchGate.isOpen, hctrl0] using hisOpen.symm
      have hreq := wordGateStepSwitch_req_eq (idx := st.mats.length) hrel hsrc hctrl
        (y := ⟨g.out, ho⟩) rfl
      simp only [wordGateStep, hget, hk1, decide_true, hopen, Bool.and_self, ↓reduceIte,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, reduceGate, hctrl0,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, hreq, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨raw, s'⟩ _ => ?_
      simp only [Prod.map_apply, id_eq]
      obtain ⟨hmats, hrel'⟩ := stepGateState_rel hash hrel hg (isOpen := true)
        (r := switchLabelOfWord b d raw) (rLbl := raw.take ((d + 1) * (b + 1)))
        (fun _ => switchLabelOfWord_take b d raw)
      dsimp only [simGateDet] at hmats
      rw [gateState_eq_of_mats hmats]
      exact hcont (.colour (colOf b d (A ctrl') + 1)) _ _ s' hrel'
  · exact hpure (by simp [hk2]) rfl

private theorem runWith_switchReductionLoop {State : Type} {b d : ℕ} {ch : SwitchChallenge}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (hash : List Bool → List Bool → List Bool)
    {remaining : List WordSwitchGate}
    {typedRemaining : List (SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1))))}
    {matsPrefix : List WordMaterial} {labels : List (List Bool)}
    {A : Fin ch.numInputs ⊕ Fin ch.numInternal → Fin (d + 1) → ZMod (2 ^ (b + 1))}
    (hdrop : ch.gates.drop matsPrefix.length = remaining)
    (hmap : remaining.mapM (toGate? b ch.numInputs ch.numInternal) = some typedRemaining)
    (hrel : LabelStateRel b d ch.numInputs ch.numInternal A labels) (s : State) :
    (ProbOracleComp.runWith oracle (OracleComp.iterate remaining.length
        (wordGateStep hash b d ch) ⟨labels, matsPrefix⟩) s).map (Prod.map GateState.mats id) =
      (ProbOracleComp.runWith
        (fun q s' => (oracle ((codec b d).encodeQuery q) s').map fun p =>
          (switchLabelOfWord b d p.1, p.2))
        (reduceGates (hashAt b d hash) (colOf b d) (ch.toAssignment b)
          matsPrefix.length typedRemaining A) s).map
        (fun p => (matsPrefix ++ p.1.map (wordMaterialOf b d), p.2)) := by
  have hfa := List.mapM_eq_some_iff_forall₂.mp hmap
  clear hmap
  induction hfa generalizing matsPrefix labels A s with
  | nil => simp [reduceGates, OracleComp.iterate_zero, ProbOracleComp.runWith_pure, pmf_norm]
  | @cons g _ gs _ hg _ ih =>
    have hget : ch.gates.getD matsPrefix.length (WordSwitchGate.join (.inl 0) (.inl 0)) = g := by
      have h0 := congrArg (fun xs => xs[0]?) hdrop
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
      simp [List.getD_eq_getElem?_getD, h0]
    simp only [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind,
      reduceGates, pmf_norm]
    refine runWith_wordGateStep (st := ⟨labels, matsPrefix⟩) oracle hash hrel hg hget s
      fun m A' labels' s' hrel' => ?_
    have hdrop' : ch.gates.drop (matsPrefix ++ [wordMaterialOf b d m]).length = gs := by
      rw [List.length_append, List.length_singleton, ← List.drop_drop, hdrop]
      rfl
    have hrec := ih hdrop' hrel' s'
    simp only [List.length_append, List.length_singleton] at hrec
    simpa only [ProbOracleComp.runWith_pure, List.map_cons, List.append_assoc,
      List.singleton_append, PMF.map, pmf_norm] using hrec

/-- Running `runWordSwitchGates` against any stateful word oracle `oracle` matches running typed
`Switch.reduceGates` against `oracle` queried through `(codec b d).encodeQuery` with replies decoded
by `switchLabelOfWord b d`, mapping the emitted gate materials by `wordMaterialOf b d`. -/
theorem runWith_runWordSwitchGates {State : Type} {b d : ℕ} {ch : SwitchChallenge}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (hash : List Bool → List Bool → List Bool)
    {typedGs : List (SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1))))}
    (hmap : ch.gates.mapM (toGate? b ch.numInputs ch.numInternal) = some typedGs)
    (coins : List Bool) (s : State) :
    ProbOracleComp.runWith oracle (runWordSwitchGates b d hash ch coins) s =
      (ProbOracleComp.runWith
        (fun q s' => (oracle ((codec b d).encodeQuery q) s').map fun p =>
          (switchLabelOfWord b d p.1, p.2))
        (reduceGates (hashAt b d hash) (colOf b d) (ch.toAssignment b)
          0 typedGs (Sum.elim (fun i : Fin ch.numInputs =>
            switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) 0)) s).map
        (fun p => (p.1.map (wordMaterialOf b d), p.2)) := by
  simpa [runWordSwitchGates, ProbOracleComp.runWith_map] using
    runWith_switchReductionLoop oracle hash (matsPrefix := []) rfl hmap
      (labelStateRel_init b d ch.numInputs ch.numInternal coins) s

/-- Evaluating `runWordSwitchGates` against `(codec b d).functionOracle O` matches typed
`Switch.reduceGates` mapped by `wordMaterialOf b d`. -/
theorem eval_runWordSwitchGates {b d : ℕ} {ch : SwitchChallenge}
    {O : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1))) (ZMod (2 ^ (b + 1))) →
      ProbComp (Fin (d + 1) → ZMod (2 ^ (b + 1)))}
    (hash : List Bool → List Bool → List Bool)
    {typedGs : List (SwitchGate ch.numInputs ch.numInternal (ZMod (2 ^ (b + 1))))}
    (hmap : ch.gates.mapM (toGate? b ch.numInputs ch.numInternal) = some typedGs)
    (coins : List Bool) :
    ProbComp.eval ((runWordSwitchGates b d hash ch coins).run ((codec b d).functionOracle O)) =
      (ProbComp.eval ((reduceGates (hashAt b d hash) (colOf b d) (ch.toAssignment b)
          0 typedGs (Sum.elim (fun i : Fin ch.numInputs =>
            switchLabelOfWord b d (BitString.listRow ((d + 1) * (b + 1)) i.val coins)) 0)).run
        O)).map (List.map (wordMaterialOf b d)) := by
  let wordO : Unit × List Bool → StateT Unit PMF (List Bool) :=
    fun r u => (ProbComp.eval ((codec b d).functionOracle O r)).map (·, u)
  have hdec : (fun q u => (wordO ((codec b d).encodeQuery q) u).map fun p =>
      (switchLabelOfWord b d p.1, p.2)) = fun q u => (ProbComp.eval (O q)).map (·, u) := by
    funext q u
    simp only [wordO, functionOracle_codec_encodeQuery, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def, switchLabelOfWord_switchLabelBits]
  have h := congrArg (PMF.map Prod.fst)
    (runWith_runWordSwitchGates (d := d) wordO hash hmap coins ())
  rw [hdec, ProbOracleComp.runWith_memoryless, ProbOracleComp.runWith_memoryless,
    PMF.map_comp, PMF.map_comp, PMF.map_comp] at h
  have h1 : (Prod.fst ∘ fun x : List WordMaterial => (x, ())) = id := rfl
  have h2 : ((Prod.fst ∘ fun p : List (Material (Fin (d + 1) → ZMod (2 ^ (b + 1)))) × Unit =>
      (p.1.map (wordMaterialOf b d), p.2)) ∘ fun x => (x, ())) =
      List.map (wordMaterialOf b d) := rfl
  rw [h1, h2, PMF.map_id] at h
  simpa only [ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret] using h

end Cslib.Crypto.Garbling.Switch
