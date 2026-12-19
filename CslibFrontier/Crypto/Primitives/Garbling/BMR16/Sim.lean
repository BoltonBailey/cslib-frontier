/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.BMR16.CCR
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Strict-PPT simulator and dyadic sampling bounds for BMR16

This module defines the uniform strict PPT word-level BMR16 simulator (`simWord`,
`isPPTOn_simWord`), certifies strict PPT input-label sampling (`isPPTOn_sampleInputLabels`), and
establishes `CloseTo` statistical-distance bounds connecting the dyadic word samplers
(`garbleWord`, `simWord`, `sampleInputLabels`) to the exact uniform typed experiments
(`BMR16.garble`, `BMR16.simulate`).

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.BMRSimInput`, `Cslib.Crypto.Garbling.BMR16.encBMRSimInput`:
  word-level simulator input `(shape, output)`.
* `Cslib.Crypto.Garbling.BMR16.simWord`: uniform strict PPT word-level BMR16 simulator.
* `Cslib.Crypto.Garbling.BMR16.sampleTypedInputLabels`: typed wrapper for dyadic input-label
  sampling.
* `Cslib.Crypto.Garbling.BMR16.inputLabelSampleCount`,
  `Cslib.Crypto.Garbling.BMR16.offsetSampleCount`,
  `Cslib.Crypto.Garbling.BMR16.simTablesSampleCount`: exact modular-sample counts.

## Main results

* `Cslib.Crypto.Garbling.BMR16.isPPTOn_sampleInputLabels`,
  `Cslib.Crypto.Garbling.BMR16.isPPTOn_simWord`: uniform strict PPT certificates.
* `Cslib.Crypto.Garbling.BMR16.eval_map_envLabelsToWord_sampleTypedInputLabels`: exact law
  correspondence between typed and word input-label sampling.
* `Cslib.Crypto.Garbling.BMR16.closeTo_sampleTypedInputLabels`,
  `Cslib.Crypto.Garbling.BMR16.closeTo_garbleWord_garble`,
  `Cslib.Crypto.Garbling.BMR16.closeTo_simWord_simulate`: statistical-distance bounds.
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Garbling.MixedModulus
open _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word-level PPT simulator (`simWord`) and sampling certificates -/

/-- Simulator input `(shape, output)` for word-level BMR16 simulation-based privacy. -/
structure BMRSimInput where
  /-- Circuit shape with projection truth tables erased. -/
  shape : WordBMRShape
  /-- Output residues of the circuit on the challenge input. -/
  output : List ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BMRSimInput`. -/
enc_structure encBMRSimInput : BMRSimInput where
  shape : encWordBMRShape,
  output : (encList encUnary)

private structure SimTablesState where
  remGates : List WordBMRShapeGate
  sorts : List ℕ
  tablesRev : List (List (List ℕ))

private enc_structure encSimTablesState : SimTablesState where
  remGates : (encList encWordBMRShapeGate),
  sorts : (encList encUnary),
  tablesRev : (encList (encList (encList encUnary)))

private noncomputable def simTablesStep (k : ℕ) (ms ks : List ℕ) (st : SimTablesState) :
    ProbComp SimTablesState :=
  if st.remGates.isEmpty then
    pure st
  else
    let g := st.remGates.headD ⟨0, 0, [], 0, 0⟩
    if 2 ≤ g.kind then do
      let mᵢ := sortModAt ms (st.sorts.getD g.arg 0)
      let mⱼ := sortModAt ms g.targetSort
      let lenⱼ := sortKeyLenAt ks g.targetSort
      let tbl ← OracleComp.replicate (mᵢ - 1) (sampleLabelWord k mⱼ lenⱼ)
      return ⟨st.remGates.tail, stepShapeSorts st.sorts g, tbl :: st.tablesRev⟩
    else
      pure ⟨st.remGates.tail, stepShapeSorts st.sorts g, st.tablesRev⟩

private noncomputable def sampleSimTables (k : ℕ) (ms ks : List ℕ) (shape : WordBMRShape) :
    ProbComp (List (List (List ℕ))) := do
  let st ← OracleComp.iterate shape.gates.length (simTablesStep k ms ks)
    ⟨shape.gates, shape.inputSorts, []⟩
  return st.tablesRev.reverse

/-- Uniform strict PPT word-level simulator for BMR16 garbling privacy: samples active input
labels and projection tables independently of the projection truth tables and input, evaluates
the shape, and sets decoding residues so the simulated view decodes to `inp.output`. -/
noncomputable def simWord (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (inp : BMRSimInput) : ProbComp BMRView := do
  let A ← sampleInputLabels k (ms k) (ks k) inp.shape.inputSorts
  let tables ← sampleSimTables k (ms k) (ks k) inp.shape
  let out := evalShapeState hash k (ms k) (ks k) inp.shape tables A
  return ⟨tables, A, decodeWord (ms k) (ks k) out.1 out.2 inp.output⟩

private theorem mem_support_sampleLabelWord {k m len : ℕ} (hm : 0 < m) {w : List ℕ}
    (hw : w ∈ (ProbComp.eval (sampleLabelWord k m len)).support) :
    w.length = len + 1 ∧ ∀ x ∈ w, x < m := by
  dsimp only [sampleLabelWord] at hw
  supp_cases hw
  rename_i key hkey col hcol
  obtain ⟨hkeyLen, hkeySupp⟩ := (ProbComp.mem_support_replicate_iff ..).mp hkey
  refine ⟨by simp [hkeyLen], fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · have hx' := hkeySupp x hx
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx'
    obtain ⟨_, -, rfl⟩ := hx'
    exact Nat.mod_lt _ hm
  · rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hcol
    obtain ⟨_, -, rfl⟩ := hcol
    exact Nat.mod_lt _ hm

private theorem isPPTOn_sampleModNat_unary {α : Type} {input : α ↪ List Bool}
    {width modulus : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hmodulus : ComputableInPolyTime modulus input encUnary)
    (hpos : ∀ a, 0 < modulus a) :
    IsPPTOn input encUnary (fun a => ProbComp.sampleModNat (width a) (modulus a)) := by
  have hbin : IsPPTOn input encNat (fun a => ProbComp.sampleModNat (width a) (modulus a)) :=
    isPPTOn_sampleModNat hwidth (by realize_ppt)
  have hmin : ComputableInPolyTime (fun p : α × ℕ => min (modulus p.1) p.2)
      (encProd input encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' (hmodulus.comp (by fun_prop)) (by fun_prop)
  refine (hbin.map_with (f := fun a b => min (modulus a) b) hmin).congr fun a => ?_
  rw [ProbComp.eval_map]
  conv_rhs => rw [← PMF.map_id (ProbComp.eval _)]
  refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, rfl⟩ := hr
  exact Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt x.val (hpos a)))

@[local fun_prop]
private theorem isPPTOn_sampleLabelWord {α : Type} {input : α ↪ List Bool} {k m len : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hlen : ComputableInPolyTime len input encUnary) (hm_pos : ∀ a, 0 < m a) :
    IsPPTOn input (encList encUnary) (fun a => sampleLabelWord (k a) (m a) (len a)) := by
  have hmod : IsPPTOn input encUnary (fun a => ProbComp.sampleModNat (k a + m a) (m a)) :=
    isPPTOn_sampleModNat_unary (by realize_ppt) hm hm_pos
  realize_ppt [sampleLabelWord]

/-- `sampleInputLabels` is uniform strict PPT. -/
theorem isPPTOn_sampleInputLabels {α : Type} {input : α ↪ List Bool}
    {k : α → ℕ} {ms ks sorts : α → List ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hms : ComputableInPolyTime ms input (encList encUnary))
    (hks : ComputableInPolyTime ks input (encList encUnary))
    (hsorts : ComputableInPolyTime sorts input (encList encUnary)) :
    IsPPTOn input (encList (encList encUnary))
      (fun a => sampleInputLabels (k a) (ms a) (ks a) (sorts a)) := by
  have hlbl : IsPPTOn (encProd input encUnary) (encList encUnary)
      (fun p => sampleLabelWord (k p.1) (sortModAt (ms p.1) p.2) (sortKeyLenAt (ks p.1) p.2)) :=
    isPPTOn_sampleLabelWord (hk.comp (by fun_prop))
      (by realize_ppt [sortModAt]) (by realize_ppt [sortKeyLenAt]) fun _ => sortModAt_pos _ _
  exact hlbl.mapMWith hsorts

private theorem isPPTOn_sampleSimTables {α : Type} {input : α ↪ List Bool}
    {k : α → ℕ} {ms ks : α → List ℕ} {shape : α → WordBMRShape}
    (hk : ComputableInPolyTime k input encUnary)
    (hms : ComputableInPolyTime ms input (encList encUnary))
    (hks : ComputableInPolyTime ks input (encList encUnary))
    (hshape : ComputableInPolyTime shape input encWordBMRShape) :
    IsPPTOn input (encList (encList (encList encUnary)))
      (fun a => sampleSimTables (k a) (ms a) (ks a) (shape a)) := by
  have hstep : IsPPTOn (encProd input encSimTablesState) encSimTablesState
      (fun p => simTablesStep (k p.1) (ms p.1) (ks p.1) p.2) := by
    have _ : IsPPTOn (encProd input encSimTablesState) (encList encUnary)
        (fun p => sampleLabelWord (k p.1)
          (sortModAt (ms p.1) (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).targetSort)
          (sortKeyLenAt (ks p.1) (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).targetSort)) :=
      isPPTOn_sampleLabelWord (hk.comp (by fun_prop))
        (by realize_ppt [sortModAt]) (by realize_ppt [sortKeyLenAt]) fun _ => sortModAt_pos _ _
    realize_ppt [simTablesStep, stepShapeSorts, shapeGateOutSort, sortModAt, sortKeyLenAt]
  let sortMax (a : α) : ℕ := (encWordBMRShape (shape a)).length
  let modMax (a : α) : ℕ := 2 + (encList encUnary (ms a)).length
  let lblMax (a : α) : ℕ := ((encList encUnary (ks a)).length + 1) * (2 * modMax a + 1)
  let tblMax (a : α) : ℕ := modMax a * (2 * lblMax a + 1)
  let sBound (a : α) : ℕ :=
    2 * (encList encWordBMRShapeGate (shape a).gates).length +
      2 * (((shape a).inputSorts.length + (shape a).gates.length) * (2 * sortMax a + 1)) +
      2 * ((shape a).gates.length * (2 * tblMax a + 1)) + 16
  have hiter : IsPPTOn input encSimTablesState
      (fun a => OracleComp.iterate (shape a).gates.length (simTablesStep (k a) (ms a) (ks a))
        ⟨(shape a).gates, (shape a).inputSorts, []⟩) := by
    refine (IsPPTOn.iterateWith_spec
      (count := fun a => (shape a).gates.length)
      (initial := fun a => ⟨(shape a).gates, (shape a).inputSorts, []⟩)
      (by realize_ppt) (by realize_ppt) hstep
      (fun a i (st : SimTablesState) =>
        (encList encWordBMRShapeGate st.remGates).length ≤
          (encList encWordBMRShapeGate (shape a).gates).length ∧
        (∀ g ∈ st.remGates, g.targetSort ≤ sortMax a) ∧
        st.sorts.length ≤ (shape a).inputSorts.length + i ∧
        (∀ s ∈ st.sorts, s ≤ sortMax a) ∧ st.tablesRev.length ≤ i ∧
        ∀ tbl ∈ st.tablesRev, (encList (encList encUnary) tbl).length ≤ tblMax a)
      (fun a => ⟨le_rfl, (fun g hg => by
          have h1 := SizedListEncoding.length_elem_le (encA := encWordBMRShapeGate)
            (encL := encList encWordBMRShapeGate) (shape a).gates g hg
          enc_len [sortMax, encWordBMRShape_apply, encWordBMRShapeGate_apply] at h1 ⊢),
        (by simp), (fun s hs => by
          have h1 := SizedListEncoding.length_elem_le (encA := encUnary)
            (encL := encList encUnary) (shape a).inputSorts s hs
          enc_len [sortMax, encWordBMRShape_apply] at h1 ⊢),
        le_rfl, (fun _ h => by simp at h)⟩) ?_ (size := sBound)
      (by
        simpa only [encUnary_apply, List.length_replicate] using
          (show ComputableInPolyTime sBound input encUnary by
            realize_ppt [sBound, tblMax, lblMax, modMax, sortMax]).polyBounded_length)
      fun a i st hi ⟨hrem, _, hsLen, hsMem, htLen, htMem⟩ => by
        have hsEnc := length_encList_unary_le
          (hsLen.trans (Nat.add_le_add_left hi (shape a).inputSorts.length)) hsMem
        have htEnc := length_encList_le_mul (encList (encList encUnary)) (htLen.trans hi) htMem
        enc_len [sBound, encSimTablesState_apply]).1
    intro a i st _ ⟨hrem, hgMem, hsLen, hsMem, htLen, htMem⟩ next hnext
    cases hr : st.remGates with
    | nil =>
        simp only [simTablesStep, hr, List.isEmpty_nil, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hnext
        subst hnext
        exact ⟨hrem, hgMem, hsLen.trans (Nat.le_succ _), hsMem, htLen.trans (Nat.le_succ _), htMem⟩
    | cons g gs =>
        have htail : (encList encWordBMRShapeGate gs).length ≤
            (encList encWordBMRShapeGate (shape a).gates).length :=
          (length_encList_sublist encWordBMRShapeGate
            (hr ▸ List.sublist_cons_self g gs)).trans hrem
        have hgsMem : ∀ g' ∈ gs, g'.targetSort ≤ sortMax a := fun g' hg' =>
          hgMem g' (hr ▸ List.mem_cons_of_mem g hg')
        have hsMem' : ∀ s ∈ stepShapeSorts st.sorts g, s ≤ sortMax a := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs
          · unfold shapeGateOutSort
            split_ifs
            · exact List.getD_le_of_forall_le hsMem g.arg
            · exact hgMem g (hr ▸ List.mem_cons_self ..)
          · exact hsMem s hs
        simp only [simTablesStep, hr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons] at hnext
        split_ifs at hnext with hk2
        · supp_cases hnext
          rename_i tbl htbl
          obtain ⟨htblLenEq, htblSupp⟩ := (ProbComp.mem_support_replicate_iff ..).mp htbl
          have htblEnc : (encList (encList encUnary) tbl).length ≤ tblMax a :=
            length_encList_le_mul (encList encUnary)
              (htblLenEq ▸ (Nat.sub_le _ _).trans (sortModAt_le_length_encList (ms a) _))
              fun lbl hlbl => by
                obtain ⟨hL, hM⟩ := mem_support_sampleLabelWord (sortModAt_pos _ _)
                  (htblSupp lbl hlbl)
                exact length_encList_unary_le
                  (hL ▸ Nat.add_le_add_right (sortKeyLenAt_le_length_encList (ks a) _) 1)
                  fun x hx => (hM x hx).le.trans (sortModAt_le_length_encList (ms a) _)
          exact ⟨htail, hgsMem, by simp [stepShapeSorts]; omega, hsMem', by simp; omega,
            fun t ht => (List.mem_cons.mp ht).elim (· ▸ htblEnc) (htMem t)⟩
        · supp_cases hnext
          exact ⟨htail, hgsMem, by simp [stepShapeSorts]; omega, hsMem',
            htLen.trans (Nat.le_succ _), htMem⟩
  realize_ppt [sampleSimTables]

/-- **`simWord` is uniform strict PPT** for every polynomial-time schedule `(ms, ks)` and word
hash `hash`. -/
theorem isPPTOn_simWord {ms ks : ℕ → List ℕ} {hash : List Bool → List Bool → List Bool}
    (hms : ComputableInPolyTime ms encUnary (encList encUnary))
    (hks : ComputableInPolyTime ks encUnary (encList encUnary))
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encUnary encBMRSimInput) encBMRView
      (fun p => simWord ms ks hash p.1 p.2) := by
  have _ : IsPPTOn (encProd encUnary encBMRSimInput) (encList (encList encUnary))
      (fun p => sampleInputLabels p.1 (ms p.1) (ks p.1) p.2.shape.inputSorts) :=
    isPPTOn_sampleInputLabels (by realize_ppt) (hms.comp (by realize_ppt))
      (hks.comp (by realize_ppt)) (by realize_ppt)
  have _ : IsPPTOn (encProd (encProd encUnary encBMRSimInput) (encList (encList encUnary)))
      (encList (encList (encList encUnary)))
      (fun p => sampleSimTables p.1.1 (ms p.1.1) (ks p.1.1) p.1.2.shape) :=
    isPPTOn_sampleSimTables (by realize_ppt) (hms.comp (by realize_ppt))
      (hks.comp (by realize_ppt)) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : ((ℕ × BMRSimInput) × List (List ℕ)) × List (List (List ℕ)) =>
        evalGarbledWord hash p.1.1.1 (ms p.1.1.1) (ks p.1.1.1) p.1.1.2.shape
          ⟨p.2, p.1.2, p.1.1.2.output⟩)
      (encProd (encProd (encProd encUnary encBMRSimInput) (encList (encList encUnary)))
        (encList (encList (encList encUnary))))
      (encList encUnary) :=
    computableInPolyTime_evalGarbledWord hhash (by realize_ppt)
      (hms.comp (by realize_ppt)) (hks.comp (by realize_ppt)) (by realize_ppt) (by realize_ppt)
  have hEq : (fun p : ℕ × BMRSimInput => simWord ms ks hash p.1 p.2) = fun p => do
      let A ← sampleInputLabels p.1 (ms p.1) (ks p.1) p.2.shape.inputSorts
      let tables ← sampleSimTables p.1 (ms p.1) (ks p.1) p.2.shape
      return ⟨tables, A,
        evalGarbledWord hash p.1 (ms p.1) (ks p.1) p.2.shape ⟨tables, A, p.2.output⟩⟩ := rfl
  rw [hEq]
  realize_ppt

/-! ### Statistical-distance (`CloseTo`) bounds for dyadic residue samplers -/

private theorem closeTo_uniform_sampleModNat_add (k m : ℕ) [NeZero m] :
    CloseTo (PMF.uniformOfFintype (ZMod m))
      ((ProbComp.eval (ProbComp.sampleModNat (k + m) m)).map (Nat.cast : ℕ → ZMod m))
      ((1 : ℝ≥0∞) / 2 ^ k) :=
  (closeTo_uniform_sampleModNat (k + m) m).mono <|
    calc (m : ℝ≥0∞) / 2 ^ (k + m)
        = (m : ℝ≥0∞) / (2 ^ k * 2 ^ m) := by rw [pow_add]
      _ ≤ (2 ^ m : ℝ≥0∞) / (2 ^ k * 2 ^ m) :=
          ENNReal.div_le_div_right (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) _
      _ = 1 / 2 ^ k := by
          rw [show (2 : ℝ≥0∞) ^ m / (2 ^ k * 2 ^ m) = (1 * 2 ^ m) / (2 ^ k * 2 ^ m) by rw [one_mul],
            ENNReal.mul_div_mul_right 1 (2 ^ k) (by positivity) (by finiteness)]

private theorem closeTo_replicate_sampleModNat_fin (k m n : ℕ) [NeZero m] :
    CloseTo (PMF.uniformOfFintype (Fin n → ZMod m))
      ((ProbComp.eval (OracleComp.replicate n (ProbComp.sampleModNat (k + m) m))).map
        fun l (r : Fin n) => (l.getD r.val 0 : ZMod m))
      ((n : ℝ≥0∞) / 2 ^ k) := by
  rw [← PMF.iid_uniformOfFintype, ProbComp.eval_replicate_iid, PMF.map_comp]
  have hmap : ((fun (l : List ℕ) (r : Fin n) => (l.getD r.val 0 : ZMod m)) ∘ List.ofFn) =
      fun (f : Fin n → ℕ) (r : Fin n) => (f r : ZMod m) := by
    funext f r
    simp [List.getD_eq_getElem?_getD, r.isLt]
  rw [hmap, ← PMF.iid_map]
  simpa only [mul_div_assoc', mul_one] using (closeTo_uniform_sampleModNat_add k m).iid n

private noncomputable def sampleTypedLabel (k : ℕ) (ms ks : List ℕ) (i : Fin ms.length) :
    ProbComp (Label (sortMod ms) (sortKeyLen ks) i) :=
  wordToLabel ms ks i <$> sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)

private theorem eval_map_labelToWord_sampleTypedLabel (k : ℕ) (ms ks : List ℕ) (i : Fin ms.length) :
    (ProbComp.eval (sampleTypedLabel k ms ks i)).map (labelToWord ms ks) =
      ProbComp.eval (sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)) := by
  simp only [sampleTypedLabel, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [← PMF.map_id (ProbComp.eval (sampleLabelWord _ _ _))]
  refine PMF.map_congr_on_support _ _ _ fun w hw => ?_
  obtain ⟨hL, hM⟩ := mem_support_sampleLabelWord (sortModAt_pos _ _) hw
  exact labelToWord_wordToLabel ms ks i hL hM

private theorem closeTo_sampleTypedLabel (k : ℕ) (ms ks : List ℕ) (i : Fin ms.length) :
    CloseTo (PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) i))
      (ProbComp.eval (sampleTypedLabel k ms ks i))
      (((sortKeyLenAt ks i.val + 1 : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  have hunif : PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) i) =
      (PMF.uniformOfFintype (Fin (sortKeyLenAt ks i.val) → ZMod (sortMod ms i))).bind fun key =>
        (PMF.uniformOfFintype (ZMod (sortMod ms i))).map fun col => (key, col) :=
    (PMF.uniformOfFintype_prod (α := Fin (sortKeyLenAt ks i.val) → ZMod (sortMod ms i))
      (β := ZMod (sortMod ms i))).symm
  have hsmp : ProbComp.eval (sampleTypedLabel k ms ks i) =
      ((ProbComp.eval (OracleComp.replicate (sortKeyLenAt ks i.val)
          (ProbComp.sampleModNat (k + sortModAt ms i.val) (sortModAt ms i.val)))).map
          fun l (r : Fin (sortKeyLenAt ks i.val)) => (l.getD r.val 0 : ZMod (sortMod ms i))).bind
        fun key =>
          ((ProbComp.eval (ProbComp.sampleModNat (k + sortModAt ms i.val) (sortModAt ms i.val))).map
            (Nat.cast : ℕ → ZMod (sortMod ms i))).map fun col => (key, col) := by
    simp only [sampleTypedLabel, sampleLabelWord, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun key hkey =>
      PMF.bind_congr_on_support _ _ _ fun col _ => congrArg PMF.pure ?_
    have hlen : key.length = sortKeyLenAt ks i.val :=
      ((ProbComp.mem_support_replicate_iff ..).mp hkey).1
    ext r
    · simp only [wordToLabel, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlen]; exact r.isLt)]
    · simp only [wordToLabel, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
  rw [hunif, hsmp]
  refine ((closeTo_replicate_sampleModNat_fin k (sortModAt ms i.val) (sortKeyLenAt ks i.val)).bind
    fun key _ => (closeTo_uniform_sampleModNat_add k (sortModAt ms i.val)).map
      fun col => (key, col)).mono ?_
  rw [Nat.cast_succ, ENNReal.add_div]

/-- Typed version of `sampleInputLabels` over a typed sort context `Γ : List (Fin ms.length)`. -/
@[expose] noncomputable def sampleTypedInputLabels (k : ℕ) (ms ks : List ℕ) :
    (Γ : List (Fin ms.length)) → ProbComp (Env (Label (sortMod ms) (sortKeyLen ks)) Γ)
  | [] => pure PUnit.unit
  | i :: Γ => do
      let L ← wordToLabel ms ks i <$> sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)
      let E ← sampleTypedInputLabels k ms ks Γ
      return (L, E)

/-- `sampleTypedInputLabels` encoded by `envLabelsToWord` has the exact law of
`sampleInputLabels`. -/
theorem eval_map_envLabelsToWord_sampleTypedInputLabels (k : ℕ) (ms ks : List ℕ) :
    ∀ (Γ : List (Fin ms.length)),
      (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map (envLabelsToWord ms ks) =
        ProbComp.eval (sampleInputLabels k ms ks (sortsOf Γ))
  | [] => by
      have h0 : ProbComp.eval (sampleTypedInputLabels k ms ks []) =
          PMF.pure (PUnit.unit : Env (Label (sortMod ms) (sortKeyLen ks)) []) :=
        ProbComp.eval_pure _
      rw [h0]
      simp only [sampleInputLabels, sortsOf, List.map_nil, List.mapM_nil, ProbComp.eval_pure,
        PMF.map, Function.comp_def, envLabelsToWord]
      exact PMF.pure_bind _ _
  | i :: Γ => by
      have h1 : ProbComp.eval (sampleTypedInputLabels k ms ks (i :: Γ)) =
          (ProbComp.eval (sampleTypedLabel k ms ks i)).bind fun L =>
            (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map fun E => Env.cons L E := by
        change ProbComp.eval (do
            let L ← sampleTypedLabel k ms ks i
            let E ← sampleTypedInputLabels k ms ks Γ
            return Env.cons L E) = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
      rw [h1, PMF.map_bind]
      simp only [sampleInputLabels, sortsOf, List.map_cons, List.mapM_cons, ProbComp.eval_bind,
        ProbComp.eval_pure]
      rw [← eval_map_labelToWord_sampleTypedLabel k ms ks i, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun L => ?_)
      rw [PMF.map_comp]
      change (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map
          (fun E => labelToWord ms ks L :: envLabelsToWord ms ks E) =
        (ProbComp.eval (sampleInputLabels k ms ks (sortsOf Γ))).bind
          fun ws => PMF.pure (labelToWord ms ks L :: ws)
      rw [← eval_map_envLabelsToWord_sampleTypedInputLabels k ms ks Γ, PMF.bind_map]
      simp only [PMF.map, Function.comp_def]

/-- Total number of modular residue samples drawn by `sampleTypedInputLabels`. -/
@[expose] def inputLabelSampleCount (ks : List ℕ) {n : ℕ} (Γ : List (Fin n)) : ℕ :=
  (Γ.map fun i => sortKeyLenAt ks i.val + 1).sum

/-- `sampleTypedInputLabels` is `(inputLabelSampleCount ks Γ / 2 ^ k)`-close to exact uniform. -/
theorem closeTo_sampleTypedInputLabels (k : ℕ) (ms ks : List ℕ) :
    ∀ (Γ : List (Fin ms.length)),
      CloseTo (PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) Γ))
        (ProbComp.eval (sampleTypedInputLabels k ms ks Γ))
        ((inputLabelSampleCount ks Γ : ℝ≥0∞) / 2 ^ k)
  | [] => by
      have heq : ProbComp.eval (sampleTypedInputLabels k ms ks []) =
          PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) []) := by
        have h0 : ProbComp.eval (sampleTypedInputLabels k ms ks []) =
            PMF.pure (PUnit.unit : Env (Label (sortMod ms) (sortKeyLen ks)) []) :=
          ProbComp.eval_pure _
        rw [h0]
        ext x
        change (PMF.pure PUnit.unit) x = (PMF.uniformOfFintype PUnit) x
        cases x
        simp [PMF.uniformOfFintype_apply]
      rw [heq, inputLabelSampleCount]
      simp [CloseTo.refl]
  | i :: Γ => by
      have hunif : PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) (i :: Γ)) =
          (PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) i)).bind fun L =>
            (PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) Γ)).map
              fun E => (L, E) :=
        (PMF.uniformOfFintype_prod (α := Label (sortMod ms) (sortKeyLen ks) i)
          (β := Env (Label (sortMod ms) (sortKeyLen ks)) Γ)).symm
      have hsmp : ProbComp.eval (sampleTypedInputLabels k ms ks (i :: Γ)) =
          (ProbComp.eval (sampleTypedLabel k ms ks i)).bind fun L =>
            (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map fun E => (L, E) := by
        change ProbComp.eval (do
            let L ← sampleTypedLabel k ms ks i
            let E ← sampleTypedInputLabels k ms ks Γ
            return (L, E)) = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
      rw [hunif, hsmp]
      refine ((closeTo_sampleTypedLabel k ms ks i).bind fun L _ =>
        (closeTo_sampleTypedInputLabels k ms ks Γ).map fun E => (L, E)).mono ?_
      simp only [inputLabelSampleCount, List.map_cons, List.sum_cons, Nat.cast_add,
        ENNReal.add_div, le_rfl]

/-- Total number of modular residue samples drawn by `sampleOffsets`. -/
@[expose] def offsetSampleCount (ms ks : List ℕ) : ℕ :=
  ((List.range ms.length).map fun i => sortKeyLenAt ks i).sum

private theorem closeTo_sampleOffsets_prefix (k : ℕ) (ms ks : List ℕ) :
    ∀ (n : ℕ), n ≤ ms.length →
      CloseTo (PMF.uniformOfFintype (∀ i : Fin n, Fin (sortKeyLenAt ks i.val) →
          ZMod (sortModAt ms i.val)))
        ((ProbComp.eval ((List.range n).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
          fun δs (i : Fin n) (r : Fin (sortKeyLenAt ks i.val)) =>
            ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val)))
        ((((List.range n).map fun i => sortKeyLenAt ks i).sum : ℕ) / 2 ^ k)
  | 0, _ => by
      have heq : ((ProbComp.eval ((List.range 0).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
          fun δs (i : Fin 0) (r : Fin (sortKeyLenAt ks i.val)) =>
            ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val))) =
          PMF.uniformOfFintype (∀ i : Fin 0, Fin (sortKeyLenAt ks i.val) →
            ZMod (sortModAt ms i.val)) := by
        simp only [List.range_zero, List.mapM_nil, ProbComp.eval_pure, PMF.pure_map]
        ext f
        have hf : f = fun (i : Fin 0) (r : Fin (sortKeyLenAt ks i.val)) =>
            ((([].getD i.val []).getD r.val 0 : ℕ) : ZMod (sortModAt ms i.val)) :=
          Subsingleton.elim _ _
        subst hf
        simp
      rw [heq]
      simp [CloseTo.refl]
  | n + 1, hn => by
      let T (i : ℕ) := Fin (sortKeyLenAt ks i) → ZMod (sortModAt ms i)
      let e : (∀ i : Fin n, T i.val) × T n ≃ (∀ i : Fin (n + 1), T i.val) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last n))
          left_inv := fun ⟨_, _⟩ => by ext i r <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun f => by
            funext i
            refine Fin.lastCases (by simp [Fin.snoc_last])
              (fun _ => by simp [Fin.snoc_castSucc]) i }
      have hunif : PMF.uniformOfFintype (∀ i : Fin (n + 1), T i.val) =
          (PMF.uniformOfFintype (∀ i : Fin n, T i.val)).bind fun g =>
            (PMF.uniformOfFintype (T n)).map fun x => e (g, x) := by
        relabel_uniform ← e with gx
      have hmapM : ((List.range (n + 1)).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i))) = do
          let pref ← (List.range n).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i))
          let last ← OracleComp.replicate (sortKeyLenAt ks n)
            (ProbComp.sampleModNat (k + sortModAt ms n) (sortModAt ms n))
          return pref ++ [last] := by
        rw [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil]
        simp
      have hsmp : (ProbComp.eval ((List.range (n + 1)).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
            (fun δs (i : Fin (n + 1)) (r : Fin (sortKeyLenAt ks i.val)) =>
              ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val))) =
          ((ProbComp.eval ((List.range n).mapM fun i =>
              OracleComp.replicate (sortKeyLenAt ks i)
                (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
            fun δs (i : Fin n) (r : Fin (sortKeyLenAt ks i.val)) =>
              ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val))).bind fun g =>
            ((ProbComp.eval (OracleComp.replicate (sortKeyLenAt ks n)
                (ProbComp.sampleModNat (k + sortModAt ms n) (sortModAt ms n)))).map
              fun l (r : Fin (sortKeyLenAt ks n)) => (l.getD r.val 0 : ZMod (sortModAt ms n))).map
              fun x => e (g, x) := by
        rw [hmapM]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun pref hpref =>
          PMF.bind_congr_on_support _ _ _ fun last _ => congrArg PMF.pure ?_
        have hlen : pref.length = n := by
          simpa using ((ProbComp.mem_support_mapM_iff ..).mp hpref).length_eq.symm
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · funext r
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.val_last, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hlen.le, hlen, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
        · funext r
          have hlt : j.val < pref.length := hlen ▸ j.isLt
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.val_castSucc,
            List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hunif, hsmp]
      have hih := closeTo_sampleOffsets_prefix k ms ks n (Nat.le_of_succ_le hn)
      have hlast := closeTo_replicate_sampleModNat_fin k (sortModAt ms n) (sortKeyLenAt ks n)
      refine (hih.bind fun g _ => hlast.map fun x => e (g, x)).mono ?_
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.cast_add, ENNReal.add_div]

private theorem closeTo_sampleTypedOffsets (k : ℕ) (ms ks : List ℕ) :
    CloseTo
      (PMF.uniformOfFintype (∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i)))
      ((ProbComp.eval (sampleOffsets k ms ks)).map (wordToOffsets ms ks))
      ((offsetSampleCount ms ks : ℝ≥0∞) / 2 ^ k) :=
  closeTo_sampleOffsets_prefix k ms ks ms.length le_rfl

/-- `garbleWord` is `((offsetSampleCount ms ks + inputLabelSampleCount ks Γ) / 2 ^ k)`-close
to the word-encoded real view `viewToWord` of `BMR16.garble`. -/
theorem closeTo_garbleWord_garble (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) (hadm : admissibleBMR k ms ch = true) :
    let T := toTypedChallenge k ms ch hadm
    CloseTo
      ((ProbComp.eval (BMR16.garble (hashAt hash k ms ks) (tweakAt k) T.circuit)).map
        fun G => viewToWord ms ks (G.view T.input))
      (ProbComp.eval (garbleWord hash k ms ks ch))
      (((offsetSampleCount ms ks + inputLabelSampleCount ks T.inSorts : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  intro T
  have hreal :
      (ProbComp.eval (BMR16.garble (hashAt hash k ms ks) (tweakAt k) T.circuit)).map
        (fun G => viewToWord ms ks (G.view T.input)) =
      (PMF.uniformOfFintype (∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i))).bind
        fun δ =>
          (PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) T.inSorts)).map
            fun E => garbleViewFromCoins hash k ms ks ch
              (offsetsToWord ms ks δ) (envLabelsToWord ms ks E) := by
    simp only [BMR16.garble, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun δ =>
      congrArg (PMF.bind _) (funext fun E => congrArg PMF.pure ?_))
    exact (garbleViewFromCoins_eq_viewToWord hash k ms ks ch hadm δ E).symm
  have hword :
      ProbComp.eval (garbleWord hash k ms ks ch) =
      ((ProbComp.eval (sampleOffsets k ms ks)).map (wordToOffsets ms ks)).bind fun δ =>
        (ProbComp.eval (sampleTypedInputLabels k ms ks T.inSorts)).map fun E =>
          garbleViewFromCoins hash k ms ks ch
            (offsetsToWord ms ks δ) (envLabelsToWord ms ks E) := by
    dsimp only [garbleWord]
    rw [← sortsOf_toTypedChallenge_inSorts k ms ch hadm]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun δs hδs => ?_
    rw [← eval_map_envLabelsToWord_sampleTypedInputLabels k ms ks T.inSorts]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun E _ => congrArg PMF.pure ?_
    have hlen : δs.length = ms.length := by
      simpa using ((ProbComp.mem_support_mapM_iff ..).mp hδs).length_eq.symm
    have hrow : ∀ i (hi : i < ms.length),
        (δs.getD i []).length = sortKeyLenAt ks i ∧ ∀ x ∈ δs.getD i [], x < sortModAt ms i := by
      have aux : ∀ (l : List ℕ) (xs : List (List ℕ)),
          xs ∈ (ProbComp.eval (l.mapM fun j => OracleComp.replicate (sortKeyLenAt ks j)
            (ProbComp.sampleModNat (k + sortModAt ms j) (sortModAt ms j)))).support →
          ∀ r (hr : r < l.length), (xs.getD r []).length = sortKeyLenAt ks l[r] ∧
            ∀ x ∈ xs.getD r [], x < sortModAt ms l[r] := by
        intro l
        induction l with
        | nil => intro _ _ r hr; simp at hr
        | cons a as ih =>
            intro xs hx r hr
            simp only [List.mapM_cons] at hx
            supp_cases hx
            rename_i y hy ys hys
            cases r with
            | zero =>
                obtain ⟨hyLen, hySupp⟩ := (ProbComp.mem_support_replicate_iff ..).mp hy
                refine ⟨hyLen, fun x hxy => ?_⟩
                have hx' := hySupp x hxy
                rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx'
                obtain ⟨_, -, rfl⟩ := hx'
                exact Nat.mod_lt _ (sortModAt_pos _ _)
            | succ r' => exact ih ys hys r' (Nat.lt_of_succ_lt_succ hr)
      intro i hi
      have h := aux (List.range ms.length) δs hδs i (by simpa using hi)
      simpa only [List.getElem_range] using h
    have hδEq : offsetsToWord ms ks (wordToOffsets ms ks δs) = δs := by
      refine List.ext_getElem (by simp [offsetsToWord, hlen]) fun i hi1 hi2 => ?_
      have hi : i < ms.length := by simpa [offsetsToWord] using hi1
      simp only [offsetsToWord, wordToOffsets, List.getElem_map, List.getElem_finRange]
      refine List.ext_getElem (by
          rw [List.length_ofFn, ← List.getD_eq_getElem _ [] hi2]
          exact (hrow i hi).1.symm) fun r hr1 hr2 => ?_
      simp only [List.length_ofFn] at hr1
      simp only [List.getElem_ofFn, Fin.val_cast]
      rw [List.getD_eq_getElem δs [] hi2, List.getD_eq_getElem _ 0 hr2]
      exact ZMod.val_natCast_of_lt (by
        simpa only [sortMod, List.getElem_finRange, Fin.val_cast] using (hrow i hi).2 _ (by
          rw [List.getD_eq_getElem _ [] hi2]; exact List.getElem_mem hr2))
    rw [hδEq]
  rw [hreal, hword]
  refine ((closeTo_sampleTypedOffsets k ms ks).bind fun δ _ =>
    (closeTo_sampleTypedInputLabels k ms ks T.inSorts).map
      fun E => garbleViewFromCoins hash k ms ks ch
        (offsetsToWord ms ks δ) (envLabelsToWord ms ks E)).mono ?_
  rw [Nat.cast_add, ENNReal.add_div]

/-- Total number of modular residue samples drawn by `sampleSimTables` on a typed circuit `C`. -/
@[expose] def simTablesSampleCount (ms ks : List ℕ) {P : Fin ms.length → Fin ms.length → Type} :
    {Γ Θ : List (Fin ms.length)} → MixedModulusCircuit (sortMod ms) P Γ Θ → ℕ
  | _, _, .output _ => 0
  | _, _, .add _ next => simTablesSampleCount ms ks next
  | _, _, .mul _ _ next => simTablesSampleCount ms ks next
  | _, _, @MixedModulusCircuit.proj _ _ _ _ _ i j _ _ next =>
      (sortModAt ms i.val - 1) * (sortKeyLenAt ks j.val + 1) + simTablesSampleCount ms ks next

private theorem closeTo_sampleProjTable (k : ℕ) (ms ks : List ℕ) (i j : Fin ms.length) :
    CloseTo
      ((PMF.uniformOfFintype ({c : ZMod (sortMod ms i) // c ≠ 0} →
          Label (sortMod ms) (sortKeyLen ks) j)).map (projTableToWord ms ks))
      (ProbComp.eval (OracleComp.replicate (sortModAt ms i.val - 1)
        (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val))))
      ((((sortModAt ms i.val - 1) * (sortKeyLenAt ks j.val + 1) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  let m := sortModAt ms i.val
  have hmEq : sortMod ms i = m := rfl
  let e : Fin (m - 1) ≃ {c : ZMod (sortMod ms i) // c ≠ 0} :=
    { toFun := fun r =>
        ⟨((r.val + 1 : ℕ) : ZMod (sortMod ms i)), fun h0 => by
          have hv := congrArg ZMod.val h0
          have hlt : r.val + 1 < sortMod ms i := by have := r.isLt; omega
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
          omega⟩
      invFun := fun c => ⟨c.val.val - 1, by
        have hpos : c.val.val ≠ 0 := fun h =>
          c.property (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
        have hlt : c.val.val < m := hmEq ▸ c.val.val_lt
        omega⟩
      left_inv := fun r => Fin.ext (by
        have hlt : r.val + 1 < sortMod ms i := by have := r.isLt; omega
        change (((r.val + 1 : ℕ) : ZMod (sortMod ms i)).val - 1) = r.val
        rw [ZMod.val_natCast_of_lt hlt]
        omega)
      right_inv := fun c => Subtype.ext (by
        have hpos : 0 < c.val.val := Nat.pos_of_ne_zero fun h =>
          c.property (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
        simp [Nat.sub_add_cancel hpos]) }
  have hunif :
      (PMF.uniformOfFintype ({c : ZMod (sortMod ms i) // c ≠ 0} →
          Label (sortMod ms) (sortKeyLen ks) j)).map (projTableToWord ms ks) =
      (PMF.iid ((PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) j)).map
          (labelToWord ms ks)) (m - 1)).map List.ofFn := by
    rw [PMF.iid_map, PMF.iid_uniformOfFintype, PMF.map_comp]
    relabel_uniform (Equiv.arrowCongr e.symm (Equiv.refl _)) with R
    refine List.ext_getElem (by simp [projTableToWord, m]) fun r hr1 _ => ?_
    simp only [projTableToWord, List.length_map, List.length_range] at hr1
    simp only [projTableToWord, Function.comp_apply, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, hr1, ↓reduceDIte, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_symm, e, Equiv.coe_fn_mk]
  have hhead : CloseTo
      ((PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) j)).map (labelToWord ms ks))
      (ProbComp.eval (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val)))
      (((sortKeyLenAt ks j.val + 1 : ℕ) : ℝ≥0∞) / 2 ^ k) := by
    rw [← eval_map_labelToWord_sampleTypedLabel k ms ks j]
    exact (closeTo_sampleTypedLabel k ms ks j).map (labelToWord ms ks)
  rw [hunif, ProbComp.eval_replicate_iid]
  refine ((hhead.iid (m - 1)).map List.ofFn).mono (le_of_eq ?_)
  rw [mul_div_assoc', ← Nat.cast_mul]

private theorem closeTo_sampleSimTables_buildGates (k : ℕ) (ms ks : List ℕ) :
    ∀ (gs : List WordBMRGate) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true)
      (acc : List (List (List ℕ))),
      CloseTo
        ((PMF.uniformOfFintype (Tables (sortKeyLen ks)
            (buildGates ms gs Γ outs hadm houts).2)).map
          fun R => acc.reverse ++ tablesToWord ms ks _ R)
        ((ProbComp.eval (OracleComp.iterate gs.length (simTablesStep k ms ks)
            ⟨gs.map WordBMRGate.toShape, sortsOf Γ, acc⟩)).map fun st => st.tablesRev.reverse)
        ((simTablesSampleCount ms ks (buildGates ms gs Γ outs hadm houts).2 : ℝ≥0∞) / 2 ^ k)
  | [], _, _, _, _, _ => by
      simp only [buildGates, tablesToWord, simTablesSampleCount, List.append_nil, List.length_nil,
        OracleComp.iterate_zero, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_const,
        PMF.pure_bind, Nat.cast_zero, ENNReal.zero_div]
      exact CloseTo.refl _
  | g :: gs, Γ, outs, hadm, houts, acc => by
      rw [buildGates]
      have hg := admissibleGate_of_foldl_cons ms Γ g gs hadm
      by_cases h0 : g.kind = 0
      · have hgi := admissibleGate_add_parts ms Γ g hg h0
        rw [dite_eq_left h0]
        have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape =
            sortsOf (⟨g.targetSort, hgi.1⟩ :: Γ) := by
          simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h0, sortsOf]
        have hnot2 : ¬ (2 ≤ g.toShape.kind) := by simp [WordBMRGate.toShape, h0]
        simp only [tablesToWord, simTablesSampleCount, List.length_cons, List.map_cons,
          OracleComp.iterate_succ_bind, simTablesStep, List.isEmpty_cons, Bool.false_eq_true,
          List.headD_cons, List.tail_cons, hnot2, ↓reduceIte, pure_bind, hstepSorts]
        exact closeTo_sampleSimTables_buildGates k ms ks gs _ outs _ _ acc
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · obtain ⟨harg, _⟩ := admissibleGate_mul_parts ms Γ g hg h1
          rw [dite_eq_left h1]
          have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape = sortsOf (Γ[g.arg] :: Γ) := by
            simp only [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h1, ↓reduceIte,
              sortsOf_getD Γ g.arg harg]
            rfl
          have hnot2 : ¬ (2 ≤ g.toShape.kind) := by simp [WordBMRGate.toShape, h1]
          simp only [tablesToWord, simTablesSampleCount, List.length_cons, List.map_cons,
            OracleComp.iterate_succ_bind, simTablesStep, List.isEmpty_cons, Bool.false_eq_true,
            List.headD_cons, List.tail_cons, hnot2, ↓reduceIte, pure_bind, hstepSorts]
          exact closeTo_sampleSimTables_buildGates k ms ks gs _ outs _ _ acc
        · have h2 := admissibleGate_proj_parts ms Γ g hg h0 h1
          rw [dite_eq_right h1]
          let i : Fin ms.length := Γ[g.arg]
          let j : Fin ms.length := ⟨g.targetSort, h2.2.2⟩
          have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape = sortsOf (j :: Γ) := by
            simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h1, sortsOf, j]
          have hfold := foldl_admissibleGateStep_cons_of_eq ms Γ (j :: Γ) g gs hg
            (by simp [stepGateSorts, gateOutSort, h1, sortsOf, j])
          have hUnif :
              (PMF.uniformOfFintype (Tables (sortKeyLen ks)
                  (MixedModulusCircuit.proj (refOfNat Γ g.arg h2.2.1)
                    (fun x => (g.projTable.getD x.val 0 : ZMod (sortMod ms j)))
                    (buildGates ms gs (j :: Γ) outs (hfold ▸ hadm) (hfold ▸ houts)).2))).map
                (fun R => acc.reverse ++ tablesToWord ms ks _ R) =
              ((PMF.uniformOfFintype ({c : ZMod (sortMod ms i) // c ≠ 0} →
                  Label (sortMod ms) (sortKeyLen ks) j)).map (projTableToWord ms ks)).bind
                fun tbl =>
                (PMF.uniformOfFintype (Tables (sortKeyLen ks)
                    (buildGates ms gs (j :: Γ) outs (hfold ▸ hadm) (hfold ▸ houts)).2)).map
                  fun R₂ => (tbl :: acc).reverse ++ tablesToWord ms ks _ R₂ := by
            change (PMF.uniformOfFintype (({c : ZMod (sortMod ms i) // c ≠ 0} →
                Label (sortMod ms) (sortKeyLen ks) j) ×
                Tables (sortKeyLen ks)
                  (buildGates ms gs (j :: Γ) outs (hfold ▸ hadm) (hfold ▸ houts)).2)).map
              (fun R => acc.reverse ++ (projTableToWord ms ks R.1 :: tablesToWord ms ks _ R.2)) = _
            rw [← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
            simp only [PMF.map_comp, Function.comp_def, List.reverse_cons, List.append_assoc,
              List.singleton_append]
          have hSmp :
              (ProbComp.eval (OracleComp.iterate (g :: gs).length (simTablesStep k ms ks)
                ⟨(g :: gs).map WordBMRGate.toShape, sortsOf Γ, acc⟩)).map
                (fun st => st.tablesRev.reverse) =
              (ProbComp.eval (OracleComp.replicate (sortModAt ms i.val - 1)
                  (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val)))).bind fun tbl =>
                (ProbComp.eval (OracleComp.iterate gs.length (simTablesStep k ms ks)
                  ⟨gs.map WordBMRGate.toShape, sortsOf (j :: Γ), tbl :: acc⟩)).map
                  fun st => st.tablesRev.reverse := by
            simp only [List.length_cons, List.map_cons, OracleComp.iterate_succ_bind, simTablesStep,
              List.isEmpty_cons, Bool.false_eq_true, List.headD_cons, List.tail_cons, hstepSorts,
              ProbComp.eval_bind, PMF.map_bind]
            simp only [WordBMRGate.toShape, h2.1, le_refl, ↓reduceIte,
              sortsOf_getD Γ g.arg h2.2.1, i, j, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind]
          rw [hUnif, hSmp]
          refine ((closeTo_sampleProjTable k ms ks i j).bind fun tbl _ =>
            closeTo_sampleSimTables_buildGates k ms ks gs (j :: Γ) outs
              (hfold ▸ hadm) (hfold ▸ houts) (tbl :: acc)).mono ?_
          simp only [simTablesSampleCount, Nat.cast_add, ENNReal.add_div, i, j, le_rfl]

/-- `simWord` on `(ch.circuit.shape, evalOutputsWord ms ch)` is
`((inputLabelSampleCount ks T.inSorts + simTablesSampleCount ms ks T.circuit) / 2 ^ k)`-close to
the word-encoded typed simulator `BMR16.simulate`. -/
theorem closeTo_simWord_simulate (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k (ms k) ch = true) :
    let T := toTypedChallenge k (ms k) ch hadm
    CloseTo
      ((ProbComp.eval (BMR16.simulate (hashAt hash k (ms k) (ks k)) (tweakAt k)
          T.circuit (T.circuit.eval T.input))).map (viewToWord (ms k) (ks k)))
      (ProbComp.eval (simWord ms ks hash k ⟨ch.circuit.shape, evalOutputsWord (ms k) ch⟩))
      (((inputLabelSampleCount (ks k) T.inSorts +
          simTablesSampleCount (ms k) (ks k) T.circuit : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  intro T
  let f (A : List (List ℕ)) (tables : List (List (List ℕ))) : BMRView :=
    let out := evalShapeState hash k (ms k) (ks k) ch.circuit.shape tables A
    ⟨tables, A, decodeWord (ms k) (ks k) out.1 out.2 (evalOutputsWord (ms k) ch)⟩
  have htyped :
      (ProbComp.eval (BMR16.simulate (hashAt hash k (ms k) (ks k)) (tweakAt k)
          T.circuit (T.circuit.eval T.input))).map (viewToWord (ms k) (ks k)) =
      ((PMF.uniformOfFintype (Env (Label (sortMod (ms k)) (sortKeyLen (ks k))) T.inSorts)).map
          (envLabelsToWord (ms k) (ks k))).bind fun A =>
        ((PMF.uniformOfFintype (Tables (sortKeyLen (ks k)) T.circuit)).map
            (tablesToWord (ms k) (ks k) T.circuit)).map fun tables => f A tables := by
    simp only [BMR16.simulate, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun A =>
      congrArg (PMF.bind _) (funext fun R => congrArg PMF.pure ?_))
    rw [viewToWord_simulateWith, ← evalOutputsWord_eq_envResiduesToWord k (ms k) ch hadm]
  have hword :
      ProbComp.eval (simWord ms ks hash k ⟨ch.circuit.shape, evalOutputsWord (ms k) ch⟩) =
      (ProbComp.eval (sampleInputLabels k (ms k) (ks k) (sortsOf T.inSorts))).bind fun A =>
        (ProbComp.eval (sampleSimTables k (ms k) (ks k) ch.circuit.shape)).map
          fun tables => f A tables := by
    dsimp only [simWord]
    rw [sortsOf_toTypedChallenge_inSorts]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, f,
      WordBMRCircuit.shape]
  rw [htyped, hword]
  have hA : CloseTo
      ((PMF.uniformOfFintype (Env (Label (sortMod (ms k)) (sortKeyLen (ks k))) T.inSorts)).map
        (envLabelsToWord (ms k) (ks k)))
      (ProbComp.eval (sampleInputLabels k (ms k) (ks k) (sortsOf T.inSorts)))
      ((inputLabelSampleCount (ks k) T.inSorts : ℝ≥0∞) / 2 ^ k) := by
    rw [← eval_map_envLabelsToWord_sampleTypedInputLabels k (ms k) (ks k) T.inSorts]
    exact (closeTo_sampleTypedInputLabels k (ms k) (ks k) T.inSorts).map _
  have hT : CloseTo
      ((PMF.uniformOfFintype (Tables (sortKeyLen (ks k)) T.circuit)).map
        (tablesToWord (ms k) (ks k) T.circuit))
      (ProbComp.eval (sampleSimTables k (ms k) (ks k) ch.circuit.shape))
      ((simTablesSampleCount (ms k) (ks k) T.circuit : ℝ≥0∞) / 2 ^ k) := by
    obtain ⟨hadmG, houtsG⟩ := admissibleGates_of_admissibleBMR k (ms k) ch hadm
    have h0 := closeTo_sampleSimTables_buildGates k (ms k) (ks k) ch.circuit.gates
      T.inSorts ch.circuit.outputs hadmG houtsG []
    simp only [List.reverse_nil, List.nil_append] at h0
    have hiterEq :
        (ProbComp.eval (OracleComp.iterate ch.circuit.gates.length (simTablesStep k (ms k) (ks k))
          ⟨ch.circuit.gates.map WordBMRGate.toShape, sortsOf T.inSorts, []⟩)).map
          (fun st => st.tablesRev.reverse) =
        ProbComp.eval (sampleSimTables k (ms k) (ks k) ch.circuit.shape) := by
      rw [sortsOf_toTypedChallenge_inSorts]
      simp only [sampleSimTables, WordBMRCircuit.shape, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def, List.length_map]
    rw [hiterEq] at h0
    exact h0
  refine (hA.bind fun A _ => hT.map fun tables => f A tables).mono ?_
  rw [Nat.cast_add, ENNReal.add_div]

end Cslib.Crypto.Garbling.BMR16
