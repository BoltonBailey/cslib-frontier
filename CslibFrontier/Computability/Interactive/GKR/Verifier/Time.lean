/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Defs
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Interactive.GKR.LinePoly
import CslibFrontier.Computability.Interactive.GKR.Verifier.Soundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Oracle-PPT certificates, native verifier clocks, specializations, and `IP` membership

Establishes budget certificates (`layerCost_pt_of_padded`), oracle-PPT realization
(`exists_isOraclePPTOn_verifierWithLineCheck`), separated control/input-table clocks
(`exists_time_verifierWithLineCheck`), padded/succinct verifier-time specializations
(`exists_time_prefixedVerifier_of_padded`, `exists_time_uniformVerifier_of_paddedWiring`,
`exists_time_uniformVerifier_of_succinct`), and `IP` membership (`mem_IP_uniform`).
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity Turing.MultiTapeTM Spec
  Cslib.Interactive.GKR.Verifier
open Turing.MultiTapePTM.Internal.Oracle
open Sumcheck (WordState encWordState encWordState_mk_polyTime)
open Polynomial (evalCoeffListMod)
open ComputableInPolyTime
open scoped ENNReal Cslib.Interactive.GKR.Verifier

/-! ### Private encodings, local `grind` bounds, and input-table claim factoring -/

@[local grind =]
private theorem length_encInstance_strip_eq {I : Type} (encI : I ↪ List Bool) (a : Instance I) :
    (encInstance I encI { a with input := [] }).length = a.controlLength encI := by
  enc_len [encInstance_apply, encInstanceFields, Instance.controlLength]

@[local grind =]
private theorem length_encInstance_eq_controlLength {I : Type} (encI : I ↪ List Bool)
    (a : Instance I) :
    (encInstance I encI a).length = a.controlLength encI + 2 * (encNatList a.input).length := by
  enc_len [encInstance_apply, encInstanceFields, Instance.controlLength]

private theorem evalTableMLEMod_size_le {p k : ℕ} {vals r : List ℕ} :
    (encNat (evalTableMLEMod p k vals r)).length ≤ (encNat p).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [evalTableMLEMod]
  · exact (Nat.size_le_size (evalTableMLEMod_lt hp k vals r).le).trans (Nat.le_succ _)

local grind_pattern evalTableMLEMod_size_le => (encNat (evalTableMLEMod p k vals r)).length

private theorem log2_le_length_encNat (n : ℕ) : n.log2 ≤ (encNat n).length := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size n

local grind_pattern log2_le_length_encNat => n.log2

private theorem length_encNatList_map_boolToNat (w : List Bool) :
    (encNatList (w.map Bool.toNat)).length ≤ 3 * w.length := by
  simpa [Nat.mul_comm] using length_encList_le encNat (w.map Bool.toNat) (b := 1) fun v hv => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    cases b <;> decide

local grind_pattern length_encNatList_map_boolToNat => (encNatList (w.map Bool.toNat)).length

private enc_structure encLayerState (digits : ℕ ↪ List Bool) : LayerState where
  remaining : digits, point : encNatList, value : encNat, ok : encBool

private structure InputTableClaim where
  evaluation : TablePoint
  ok : Bool
  value : ℕ

private enc_structure encInputTableClaim : InputTableClaim where
  evaluation : encTablePoint, ok : encBool, value : encNat

private def InputTableClaim.accepts (q : InputTableClaim) (xs : List ℕ) : Bool :=
  q.ok && decide (evalTableMLEMod q.evaluation.modulus q.evaluation.width xs q.evaluation.point =
    q.value)

private noncomputable def finalInputClaim {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) : FunctionOracleComp Unit InputTableClaim :=
  let C := circuit inst.index
  let cw := coinBits inst.modulus (challengeCount C)
  if decide (minModulus C ≤ inst.modulus) then do
    let init ← outputPrefix C inst.modulus cw inst.claimedOutput
    (fun final => ⟨⟨inst.modulus, C.width 0, final.point⟩, final.ok,
      final.value % inst.modulus⟩) <$>
      OracleComp.iterate C.depth (layerExecWith circuit check inst cw) init
  else
    pure ⟨⟨0, 0, []⟩, false, 0⟩

private theorem layerExecWith_with_input {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I) (xs : List ℕ) :
    layerExecWith C check { inst with input := xs } = layerExecWith C check inst := by
  funext cw st
  simp only [layerExecWith, lineStepExecWith]

private theorem verifierWithLineCheck_eq_map_finalInputClaim {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (f : ℕ → List ℕ) (inst : Instance I) :
    verifierWithLineCheck C check { inst with input := f inst.modulus } =
      (fun q => q.accepts (f q.evaluation.modulus)) <$> finalInputClaim C check inst := by
  by_cases hmin : minModulus (C inst.index) ≤ inst.modulus
  · rw [verifierWithLineCheck_of_le_minModulus C check
      (inst := { inst with input := f inst.modulus }) hmin]
    simp only [finalInputClaim, decide_eq_true hmin, ↓reduceIte, layerExecWith_with_input,
      map_bind, Functor.map_map, InputTableClaim.accepts]
  · rw [verifierWithLineCheck_of_lt_minModulus C check
      (inst := { inst with input := f inst.modulus }) (not_le.mp hmin)]
    simp [finalInputClaim, hmin, InputTableClaim.accepts]

private theorem finalInputClaim_parameters {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (q : InputTableClaim) (hq : q ∈ OracleComp.support (finalInputClaim C check inst)) :
    q.evaluation.width ≤ (C inst.index).width 0 ∧ q.evaluation.modulus ≤ inst.modulus := by
  dsimp only [finalInputClaim] at hq
  split at hq
  · supp_cases hq with ⟨_, -, _, -, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hq
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ### Polynomial-time budgets and oracle-PPT layer certificates -/

private lemma width_sum_pt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) (scale bias : ℕ) :
    ComputableInPolyTime (fun ι => ((List.range (C ι).depth).map fun i =>
      scale * (C ι).width i + bias).sum) encI encUnary := by
  have hd := uniform.depth_polyTime
  have hw := uniform.width_polyTime
  exact unary_sum.comp (mapWith (f := fun q : I × ℕ => scale * (C q.1).width q.2 + bias)
    (by polytime) id' (range.comp hd))

private lemma layerCost_pt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun ι => layerCost (C ι)) encI encUnary := by
  have htop := uniform.width_polyTime.comp (id'.prod uniform.depth_polyTime)
  simpa only [layerCost, Nat.add_zero, Function.comp_apply] using
    ((const 1).unary_add' htop).unary_add' (width_sum_pt uniform 5 0)

private theorem padded_width_sum_pt {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hpad : ∀ i j, j + 1 < (C i).depth → (C i).width (j + 1) = (C i).width 1)
    (scale bias : ℕ) :
    ComputableInPolyTime (fun i =>
      ((List.range (C i).depth).map fun j => scale * (C i).width j + bias).sum) encI encNat := by
  have weight (j : ℕ) := binary_add' (binary_mul' (const scale)
    (unary_to_binary.comp (hw.comp (id'.prod (const j))))) (const bias)
  have ht := ite_decide (decide_eq' hd (const 0)) (const 0)
    (binary_add' (weight 0) (binary_mul' (binary_sub' hd (const 1)) (weight 1)))
  convert ht using 2 with i
  cases hdi : (C i).depth with
  | zero => simp
  | succ n =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
      List.map_congr_left (g := fun _ => scale * (C i).width 1 + bias) fun j hj => by
        have := List.mem_range.mp hj
        rw [Function.comp_apply, hpad i j (by omega)]]
    simp [List.sum_replicate]

/-- For a padded layered circuit family with poly-time binary depth and unary layer widths,
`layerCost (C i)` is computable in polynomial time in binary. -/
theorem layerCost_pt_of_padded {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hpad : ∀ i j, j + 1 < (C i).depth → (C i).width (j + 1) = (C i).width 1) :
    ComputableInPolyTime (fun i => layerCost (C i)) encI encNat := by
  have hsum := padded_width_sum_pt hd hw hpad 5 0
  have hcost : ComputableInPolyTime (fun i =>
      1 + (C i).width (C i).depth +
        ((List.range (C i).depth).map fun j => 5 * (C i).width j + 0).sum) encI encNat := by
    polytime
  simpa only [layerCost, Nat.add_zero] using hcost

private lemma evalTableMLEMod_uncurry_pt :
    ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ × List ℕ => evalTableMLEMod q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encUnary (encProd encNatList encNatList))) encNat :=
  evalTableMLEMod_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private lemma sampleModNat_ppt :
    IsPPTOn (encProd encUnary encNat) encNat (fun q => sampleModNat q.1 q.2) :=
  isPPTOn_sampleModNat (by fun_prop) (by fun_prop)

private structure LayerAccess {I : Type} (encI : I ↪ List Bool) (digits : ℕ ↪ List Bool)
    (C : I → LayeredCircuit) : Prop where
  width : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2) (encProd encI digits) encUnary
  pred : ComputableInPolyTime (fun i : ℕ => i - 1) digits digits
  binary : ComputableInPolyTime id digits encNat

private lemma layerExec_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {digits : ℕ ↪ List Bool} (access : LayerAccess encI digits C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    IsOraclePPTOn (encProd (encProd (encInstance I encI) encUnary) (encLayerState digits))
      (encLayerState digits)
      (fun pair => layerExecWith C check pair.1.1 pair.1.2 pair.2) := by
  let encOuter := encProd (encProd (encInstance I encI) encUnary) (encLayerState digits)
  let encStep := encProd encOuter encWordState
  have hline : IsOraclePPTOn encStep (encLayerState digits)
      (fun u => lineStepExecWith C check u.1.1.1 u.1.1.2 u.1.2 u.2) := by
    have hInst : ComputableInPolyTime (fun u => u.1.1.1) encStep (encInstance I encI) := by fun_prop
    have hSt : ComputableInPolyTime (fun u => u.1.2) encStep (encLayerState digits) := by fun_prop
    let encAll := encProd (encProd (encProd encStep encBits) encNat) encBits
    have hInst' : ComputableInPolyTime (fun q => q.1.1.1.1.1.1) encAll (encInstance I encI) := by
      fun_prop
    have hSt' : ComputableInPolyTime (fun q => q.1.1.1.1.2) encAll (encLayerState digits) := by
      fun_prop
    have hSc' : ComputableInPolyTime (fun q => q.1.1.1.2) encAll encWordState := by fun_prop
    have hp' := encInstance_modulus_polyTime I encI hInst'
    have hIdx' := encInstance_index_polyTime I encI hInst'
    have hi' := access.pred.comp (encLayerState_remaining_polyTime digits hSt')
    have hkIn' := access.width.comp (hIdx'.prod hi')
    have hCh := Sumcheck.encWordState_challenges_polyTime hSc'
    have hy := listTakeWithInput hCh hkIn'
    have hw := listTakeWithInput (listDropWithInput hCh hkIn') hkIn'
    have hraw : ComputableInPolyTime (fun q => q.1.1.2) encAll encBits := by fun_prop
    have ht : ComputableInPolyTime (fun q => q.1.2) encAll encNat := by fun_prop
    have hrs := decodeResidues_pt hp' hkIn' hraw
    have hlineEq := encLineEquation_mk_polyTime I encI hIdx' (access.binary.comp hi') hp'
      (encLayerState_point_polyTime digits hSt') hy hw (Sumcheck.encWordState_claim_polyTime hSc')
      (ComputableInPolyTime.evalCoeffListMod hp' (const 0) hrs)
      (ComputableInPolyTime.evalCoeffListMod hp' (const 1) hrs)
    have hpre := fst encAll encBool
    exact polyChallengeRound_ppt (encInstance_modulus_polyTime I encI hInst)
      (access.width.comp ((encInstance_index_polyTime I encI hInst).prod
        (access.pred.comp (encLayerState_remaining_polyTime digits hSt))))
      (by fun_prop : ComputableInPolyTime (fun u => u.1.1.2) encStep encUnary)
      ((hcheck.preprocess hlineEq).map_with
        (f := fun (q : (((((Instance I × ℕ) × LayerState) × WordState) ×
            List Bool) × ℕ) × List Bool) (lineOk : Bool) =>
          let u := q.1.1.1
          let kIn := (C u.1.1.1.index).width (u.1.2.remaining - 1)
          (⟨u.1.2.remaining - 1, lineMod u.1.1.1.modulus kIn (u.2.challenges.take kIn)
            ((u.2.challenges.drop kIn).take kIn) q.1.2,
            evalCoeffListMod u.1.1.1.modulus q.1.2 (decodeResidues u.1.1.1.modulus kIn q.1.1.2),
            u.2.ok && lineOk⟩ : LayerState))
        (encLayerState_mk_polyTime digits (hi'.comp hpre)
          ((lineMod_pt hp' hkIn' hy hw ht).comp hpre)
          ((ComputableInPolyTime.evalCoeffListMod hp' ht hrs).comp hpre)
          (((Sumcheck.encWordState_ok_polyTime hSc').comp hpre).bool_and' (snd encAll encBool))))
  have hsc : IsOraclePPTOn encOuter encWordState
      (fun pair => OracleComp.iterate (2 * (C pair.1.1.index).width (pair.2.remaining - 1))
        (sumcheckStep pair.1.1.modulus pair.1.2) ⟨[], pair.2.value, pair.2.ok⟩) := by
    have hInst : ComputableInPolyTime (fun p => p.1.1) encOuter (encInstance I encI) := by fun_prop
    have hSt : ComputableInPolyTime (fun p => p.2) encOuter (encLayerState digits) := by fun_prop
    exact iterate_sumcheckStep_ppt (encInstance_modulus_polyTime I encI hInst) (by fun_prop)
      ((const 2).unary_mul' (access.width.comp ((encInstance_index_polyTime I encI hInst).prod
        (access.pred.comp (encLayerState_remaining_polyTime digits hSt)))))
      (encWordState_mk_polyTime (const []) (encLayerState_value_polyTime digits hSt)
        (encLayerState_ok_polyTime digits hSt)) fun _ => rfl
  exact (hsc.bind_with (second := fun a sc => lineStepExecWith C check a.1.1 a.1.2 a.2 sc)
    hline).congr fun _ _ oracle s =>
      congrArg (fun p => ProbOracleComp.runWith oracle p s) (by dsimp only [layerExecWith])

private theorem length_encLayerState_le (digits : ℕ ↪ List Bool) (st : LayerState)
    {rCap wCap mCap vCap : ℕ}
    (hr : (digits st.remaining).length ≤ rCap) (hw : st.point.length ≤ wCap)
    (hpt : ∀ v ∈ st.point, (encNat v).length ≤ mCap) (hv : (encNat st.value).length ≤ vCap) :
    (encLayerState digits st).length ≤ 2 * rCap + 2 * (wCap * (2 * mCap + 1)) + 2 * vCap + 8 := by
  have hptLen : (encNatList st.point).length ≤ wCap * (2 * mCap + 1) :=
    length_encList_le_mul encNat hw hpt
  enc_len [encLayerState_apply, encLayerStateFields]

private lemma finalInputClaim_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    IsOraclePPTOn (encInstance I encI) encInputTableClaim (finalInputClaim C check) := by
  have hd := uniform.depth_polyTime
  have hw := uniform.width_polyTime
  have hM : ComputableInPolyTime (fun ι => challengeCount (C ι)) encI encUnary :=
    (hw.comp (id'.prod hd)).unary_add' (width_sum_pt uniform 2 1)
  have hMin : ComputableInPolyTime (fun ι => minModulus (C ι)) encI encUnary :=
    (const 3).unary_mul' (layerCost_pt uniform)
  have hcw : ComputableInPolyTime (fun q : ℕ × ℕ => coinBits q.1 q.2)
      (encProd encNat encUnary) encUnary :=
    coinBits_pt (by fun_prop) (unary_to_binary.comp (by fun_prop))
  have hmod := sampleModNat_ppt
  let encA := encProd (encProd (encInstance I encI) encNatList) encBits
  have h1 : ComputableInPolyTime (fun p => p.1.1) encA (encInstance I encI) := by fun_prop
  have hr : ComputableInPolyTime (fun p => p.1.2) encA encNatList := by fun_prop
  have hIdx := encInstance_index_polyTime I encI h1
  have hP := encInstance_modulus_polyTime I encI h1
  have hd' := hd.comp hIdx
  have hStep := (layerExec_ppt ⟨hw, unary_sub.comp (id'.prod (const 1)),
    unary_to_binary⟩ hcheck).preprocess (((h1.comp (fst encA _)).prod
      ((coinBits_pt hP (unary_to_binary.comp (hM.comp hIdx))).comp (fst encA _))).prod
        (snd encA _))
  obtain ⟨cW, dW, hWle⟩ := hw.polyBounded.exists_le
  have hList (a : _) : (encNatList a.1.2).length ≤ (encA a).length := by enc_len [encA]
  have hMod (a : _) : (encNat a.1.1.modulus).length ≤ (encA a).length := by
    enc_len [encA, encInstance_apply, encInstanceFields]
  have hloop := (IsOraclePPTOn.iterateWith_spec
    (step := fun p => layerExecWith C check p.1.1
      (coinBits p.1.1.modulus (challengeCount (C p.1.1.index)))) hd'
    (encLayerState_mk_polyTime encUnary hd' hr
      (evalTableMLEMod_pt hP (hw.comp (hIdx.prod hd'))
        (encInstance_claimedOutput_polyTime I encI h1) hr) (const true)) hStep
    (fun a _ st => st.remaining ≤ (C a.1.1.index).depth ∧
      st.point.length ≤ (C a.1.1.index).width st.remaining + a.1.2.length ∧
      (∀ v ∈ st.point, (encNat v).length ≤ (encA a).length + 1) ∧
      (encNat st.value).length ≤ (encA a).length + 1)
    (fun a => ⟨le_rfl, Nat.le_add_left _ _,
      fun v hv => ((length_le_encList_of_mem encNat hv).trans (hList a)).trans (Nat.le_succ _),
      by grind [hMod a]⟩)
    (fun a _ st _ hst next hnext => by
      obtain ⟨hr', hl, hv, hval'⟩ := layerExecWith_support_bounds C check _ _ st next hnext
      exact ⟨hr' ▸ (Nat.sub_le _ _).trans hst.1, hl ▸ Nat.le_add_right _ _,
        fun v h => ((hv v h).trans (hMod a)).trans (Nat.le_succ _),
        hval'.trans (Nat.add_le_add_right (hMod a) 1)⟩)
    (size := fun a => 2 * (C a.1.1.index).depth +
      2 * ((cW * (2 * (encA a).length + (C a.1.1.index).depth + 2) ^ dW + (encA a).length) *
        (2 * ((encA a).length + 1) + 1)) + 2 * ((encA a).length + 1) + 8)
    (by growth_poly [hd.polyBounded])
    (fun a _ st _ hst => by
      have hIdxL : (encProd encI encUnary (a.1.1.index, st.remaining)).length ≤
          2 * (encA a).length + (C a.1.1.index).depth + 1 := by
        have := hst.1
        enc_len [encA, encInstance_apply, encInstanceFields]
      have hW' := (hWle (a.1.1.index, st.remaining)).trans
        (Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (Nat.add_le_add_right hIdxL 1) dW))
      have hrLen := (length_le_length_encList encNat a.1.2).trans (hList a)
      exact length_encLayerState_le encUnary st (by simpa [encUnary_apply] using hst.1)
        (by grind [hst.2.1]) hst.2.2.1 hst.2.2.2)).1
  unfold finalInputClaim
  simp only [outputPrefix, bind_assoc, pure_bind]
  realize_ppt

private theorem verifierWithLineCheck_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    IsOraclePPTOn (encInstance I encI) encBool (verifierWithLineCheck C check) := by
  have hfin := finalInputClaim_ppt uniform hcheck
  have heval := evalTableMLEMod_uncurry_pt
  rw [show verifierWithLineCheck C check = _ from funext fun inst =>
    verifierWithLineCheck_eq_map_finalInputClaim C check (fun _ => inst.input)
      { inst with input := [] }]
  realize_ppt [InputTableClaim.accepts]

/-- A uniform Boolean wiring family admits a per-line checker for which the entire GKR
word verifier, including all layer iterations and both table evaluations, has a strict
polynomial clock in the encoded instance. A false line check has depth-dependent error. -/
theorem exists_isOraclePPTOn_verifierWithLineCheck {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ check : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encInstance I encI) encBool (verifierWithLineCheck C check) ∧
      IsOraclePPTOn (encLineEquation I encI) encBool check ∧
      (∀ q, q.Correct C → ∃ P, acceptProb (check q) P = 1) ∧
      ∀ q, ¬ q.Correct C → ∀ P, acceptProb (check q) P ≤
        (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹ := by
  obtain ⟨check, hcheck, hcomplete, hsound⟩ := exists_delegatedLineVerifier uniform
  exact ⟨check, verifierWithLineCheck_ppt uniform hcheck, hcheck, hcomplete, hsound⟩

/-! ### Private tidy-clock composition and streaming input-table scan -/

private def inputTableBudget (e d : ℕ) (x : List ℕ × InputTableClaim) : ℕ :=
  ((encInputTableClaim x.2).length + 1) ^ e +
    ((encNatList x.1).length + 1) * (x.2.evaluation.width + x.2.evaluation.modulus.log2 + 8) ^ d

private theorem claim_mod_len_le (q : InputTableClaim) :
    (encNat q.evaluation.modulus).length ≤ (encInputTableClaim q).length :=
  (encTablePoint_modulus_length_le q.evaluation).trans (encInputTableClaim_evaluation_length_le q)

private theorem inputTableClaim_inO :
    ∃ e d, ComputableInOWithOutput (fun x : List ℕ × InputTableClaim => x.2.accepts x.1)
      (encProd encNatList encInputTableClaim) encBool (inputTableBudget e d)
        (inputTableBudget e d) := by
  open ComputableInOWithOutput in
  obtain ⟨e, d, hev⟩ := exists_computableInO_evalTableMLEMod
  have hq := ComputableInOWithOutput.snd encNatList encInputTableClaim
  have hval := hev.comp ((encInputTableClaim_evaluation_inO.comp_linear hq).prod
    (ComputableInOWithOutput.fst encNatList encInputTableClaim))
  have hcmp := ComputableInOWithOutput.and' (encInputTableClaim_ok_inO.comp_linear hq)
    (ComputableInOWithOutput.eq' hval (encInputTableClaim_value_inO.comp_linear hq))
  refine ⟨e + 2, d, hcmp.mono 24 ?_ ?_⟩ <;> rintro ⟨xs, q⟩
  all_goals
    let n := (encNatList xs).length
    let w := (encInputTableClaim q).length
    let s := (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d
    let big := (w + 1) ^ (e + 2)
    set mv := evalTableMLEMod q.evaluation.modulus q.evaluation.width xs q.evaluation.point
    have he : ((encTablePoint q.evaluation).length + 1) ^ e ≤ big :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right (encInputTableClaim_evaluation_length_le q) 1)
        e).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
    have hn : n + 1 ≤ (n + 1) * s := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    have hs' : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    have hsq : (w + 1) ^ 2 ≤ big := Nat.pow_le_pow_right (by omega) (by omega)
    have hw : w + 1 ≤ big := Nat.le_self_pow (by omega) _
    have hv := encInputTableClaim_value_length_le q
    have hp := claim_mod_len_le q
    have hv' : (encNat mv).length ≤ w + 1 := by grind
    have heqlen : ((encNat mv).length + 1) * ((encNat mv).length + (encNat q.value).length + 1) ≤
        4 * big :=
      (Nat.mul_le_mul (show (encNat mv).length + 1 ≤ w + 2 by omega) (by omega)).trans
        (by nlinarith : (w + 2) * (2 * w + 2) ≤ 4 * big)
    enc_len [Function.comp_apply, inputTableBudget, big, w, n, s, mv] at *

private noncomputable def binaryPrefix {I : Type} (C : I → LayeredCircuit) (a : Instance I) :
    FunctionOracleComp Unit ((Instance I × ℕ) × LayerState) :=
  if decide (minModulus (C a.index) ≤ a.modulus) then do
    let cw := coinBits a.modulus (challengeCount (C a.index))
    let init ← outputPrefix (C a.index) a.modulus cw a.claimedOutput
    pure ((a, cw), init)
  else pure ((a, 0), ⟨0, [], 0, false⟩)

private def binaryFinish {I : Type} (C : I → LayeredCircuit)
    (z : (Instance I × ℕ) × LayerState) : InputTableClaim :=
  if decide (minModulus (C z.1.1.index) ≤ z.1.1.modulus) then
    ⟨⟨z.1.1.modulus, (C z.1.1.index).width 0, z.2.point⟩, z.2.ok, z.2.value % z.1.1.modulus⟩
  else ⟨⟨0, 0, []⟩, false, 0⟩

private theorem exists_tidy_bind {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {first : α → FunctionOracleComp Unit β}
    {second : β → FunctionOracleComp Unit γ} {rA : α → ℕ} {rB : β → ℕ} {P₁ B₁ P₂ B₂ : ℕ → ℕ}
    (hP₁ : Cslib.PolynomiallyBounded P₁) (hB₁ : Cslib.PolynomiallyBounded B₁)
    (hP₂ : Cslib.PolynomiallyBounded P₂) (hB₂ : Cslib.PolynomiallyBounded B₂)
    (hfirst : ComputesTidilyInTimeOn encA encB (fun a => (rA a + 1) * P₁ (encA a).length) first)
    (hfirstL : ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (first a) s).support →
        (encB z.1).length ≤ B₁ (encA a).length)
    (hsecond : ComputesTidilyInTimeOn encB encC (fun b => (rB b + 1) * P₂ (encB b).length) second)
    (hsecondL : ∀ b (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (second b) s).support →
        (encC z.1).length ≤ B₂ (encB b).length)
    (hr : ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (first a) s).support → rB z.1 ≤ rA a) :
    ∃ P' B' : ℕ → ℕ, Cslib.PolynomiallyBounded P' ∧ Cslib.PolynomiallyBounded B' ∧
      ComputesTidilyInTimeOn encA encC (fun a => (rA a + 1) * P' (encA a).length)
        (fun a => first a >>= second) ∧
      ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
        z ∈ (ProbOracleComp.runWith oracle (first a >>= second) s).support →
          (encC z.1).length ≤ B' (encA a).length := by
  obtain ⟨cL, dL, hB₁Le⟩ := (PolyBounded.of_polynomiallyBounded id hB₁).exists_le
  obtain ⟨cP, dP, hP₂Le⟩ := (PolyBounded.of_polynomiallyBounded id hP₂).exists_le
  obtain ⟨cB, dB, hB₂Le⟩ := (PolyBounded.of_polynomiallyBounded id hB₂).exists_le
  let L (m : ℕ) := cL * (m + 1) ^ dL
  have hcomp {c d : ℕ} {f : ℕ → ℕ} (hf : ∀ m, f m ≤ c * (m + 1) ^ d) {a} {State : Type}
      {oracle : Unit × List Bool → StateT State PMF (List Bool)} {s z}
      (hz : z ∈ (ProbOracleComp.runWith oracle (first a) s).support) :
      f (encB z.1).length ≤ c * (L (encA a).length + 1) ^ d :=
    (hf _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.add_le_add_right ((hfirstL a State oracle s z hz).trans (hB₁Le _)) 1) d))
  have hbind := hfirst.bind hsecond
    (u := fun a => (rA a + 1) * (cP * (L (encA a).length + 1) ^ dP))
    fun a State oracle s z hz =>
      Nat.mul_le_mul (Nat.add_le_add_right (hr a State oracle s z hz) 1) (hcomp hP₂Le hz)
  refine ⟨fun m => 5 * P₁ m + cP * (L m + 1) ^ dP + 9, fun m => cB * (L m + 1) ^ dB,
    by fun_prop, by fun_prop,
    hbind.mono fun a => by nlinarith [Nat.zero_le (rA a * 9)],
    fun a State oracle s z hz => ?_⟩
  rw [ProbOracleComp.runWith_bind] at hz
  supp_cases hz with ⟨mid, hmid, hz⟩
  exact (hsecondL mid.1 State oracle mid.2 z hz).trans (hcomp hB₂Le hmid)

private theorem exists_tidy_of_ppt {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → FunctionOracleComp Unit β} (rA : α → ℕ) (hf : IsOraclePPTOn encA encB f) :
    ∃ P B : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Cslib.PolynomiallyBounded B ∧
      ComputesTidilyInTimeOn encA encB (fun a => (rA a + 1) * P (encA a).length) f ∧
      ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
        z ∈ (ProbOracleComp.runWith oracle (f a) s).support →
          (encB z.1).length ≤ B (encA a).length := by
  obtain ⟨cF, dF, hFT⟩ := hf.oraclePhase.exists_tidy_clock
  obtain ⟨cL, dL, hFL⟩ := hf.length_le
  exact ⟨fun m => cF * (m + 1) ^ dF, fun m => cL * (m + 1) ^ dL, by fun_prop, by fun_prop,
    hFT.mono fun a => Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    fun a State oracle s z hz => hFL a State oracle s z.2 z.1 hz⟩

private theorem computesOracleInTimeOn_of_map_with_retained {α α' β γ δ : Type}
    {encA : α ↪ List Bool} {encA' : α' ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {t : α' → ℕ} {comp : α' → FunctionOracleComp Unit β}
    {keep : α → γ} {strip : α → α'} {post : γ × β → δ} {tP sP : γ × β → ℕ}
    (hp : ComputesTidilyInTimeOn encA' encB t comp)
    (hs : ComputableInOWithOutput strip encA encA'
      (fun a => (encA a).length) (fun a => (encA a).length))
    (hk : ComputableInOWithOutput (fun a => Encoding.delimit (encC (keep a))) encA encBits
      (fun a => (encA a).length) (fun a => (encA a).length))
    (hpost : ComputableInOWithOutput post (encProd encC encB) encD tP sP)
    (finish : α → ℕ)
    (hfinish : ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (comp (strip a)) s).support →
        tP (keep a, z.1) ≤ finish a) :
    ∃ c : ℕ, ComputesOracleInTimeOn encA encD
      (fun a => c * ((encA a).length + t (strip a) + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> comp (strip a)) := by
  obtain ⟨c, hops, k, Q, hq, M, hM⟩ := hp.map_with_retained (keep := keep) (frame := encC)
    (post := post) hs hk hpost (finish := finish) hfinish
  exact ⟨c, hops, k, Q, hq, M, fun a State oracle s =>
    ⟨((hM a).runOracle oracle s).symm, ((hM a) []).halted oracle s (M.initialConfig (encA a))
      (Turing.Cfg.init_eq_wordsCfg M.initial (encA a)) (fun _ => rfl)⟩⟩

private theorem exists_time_binary_layerLoop {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2) (encProd encI encNat) encUnary)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    let E := encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat)
    let run := fun a : (Instance I × ℕ) × LayerState => (fun st => (a.1, st)) <$>
      OracleComp.iterate a.2.remaining (layerExecWith C check a.1.1 a.1.2) a.2
    ∃ P B : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Cslib.PolynomiallyBounded B ∧
      ComputesTidilyInTimeOn E E (fun a => (a.2.remaining + 1) * P (E a).length) run ∧
      ∀ a b, b ∈ OracleComp.support (run a) → (E b).length ≤ B (E a).length := by
  let E := encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat)
  let step (a : (Instance I × ℕ) × LayerState) :=
    (fun st => (a.1, st)) <$> layerExecWith C check a.1.1 a.1.2 a.2
  have hp : IsOraclePPTOn E E step :=
    (layerExec_ppt ⟨hw, binary_sub' id' (const 1), id'⟩ hcheck).pair' (fst _ _)
  obtain ⟨c, d, hwidth⟩ := hw.polyBounded.exists_le
  let bound (n : ℕ) := 10 * (n + 1) + 2 * (c * (3 * n + 2) ^ d * (2 * n + 1)) + 12
  obtain ⟨Q, hQ, machine, hsize⟩ := hp.oraclePhase.exists_time_iterate_to_zero
    (remaining := fun a => a.2.remaining) (size := fun a => bound (E a).length)
    (fun a h => by simpa [E] using congrArg List.length h)
    (decide_eq' (encLayerState_remaining_polyTime encNat (snd _ _)) (const 0) :
      ComputableInPolyTime (fun a => decide (a.2.remaining = 0)) E encBool) (by
      intro a ha b hb
      supp_cases hb [step] with ⟨st, hst, rfl⟩
      have hrem := (layerExecWith_support_bounds C check _ _ _ _ hst).1
      dsimp only
      omega)
    (fun a _ b => b.1 = a.1 ∧ b.2.remaining ≤ a.2.remaining ∧ (b = a ∨
      (b.2.point.length = (C a.1.1.index).width b.2.remaining ∧
        (∀ v ∈ b.2.point, (encNat v).length ≤ (encNat a.1.1.modulus).length) ∧
        (encNat b.2.value).length ≤ (encNat a.1.1.modulus).length + 1)))
    (fun a => ⟨rfl, le_rfl, Or.inl rfl⟩) (by
      intro a n b hn ⟨hcap, hrem, _⟩ z hz
      supp_cases hz [step] with ⟨st, hst, rfl⟩
      obtain ⟨hrem', hl, hv, hval⟩ := layerExecWith_support_bounds C check _ _ _ _ hst
      exact ⟨hcap, hrem' ▸ (Nat.sub_le _ _).trans hrem,
        Or.inr (by simpa only [← hcap] using And.intro hl (And.intro hv hval))⟩) (by
      intro a n b hn ⟨hcap, hrem, hcase⟩
      rcases hcase with rfl | ⟨hlen, hvals, hval⟩
      · dsimp only [bound]
        omega
      let L := (E a).length
      have harg : (encProd (encInstance I encI) encUnary b.1).length ≤ L :=
        hcap ▸ (by enc_len [E, L])
      have hidx : (encI a.1.1.index).length ≤ L := by
        enc_len [E, L, encInstance_apply, encInstanceFields]
      have hmod : (encNat a.1.1.modulus).length ≤ L := by
        enc_len [E, L, encInstance_apply, encInstanceFields]
      have hr : (encNat b.2.remaining).length ≤ L :=
        (length_encNat_mono hrem).trans
          (by enc_len [E, L, encLayerState_apply, encLayerStateFields])
      have hst := length_encLayerState_le encNat b.2 hr
        (hlen ▸ (hwidth (a.1.1.index, b.2.remaining)).trans
          (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
            (show (encProd encI encNat (a.1.1.index, b.2.remaining)).length + 1 ≤ 3 * L + 2 by
              enc_len) d)))
        (fun v hv => (hvals v hv).trans hmod) (hval.trans (Nat.add_le_add_right hmod 1))
      change (E b).length ≤ bound L
      enc_len [E, bound] at harg hst ⊢)
  have boundPoly : Cslib.PolynomiallyBounded bound := by fun_prop
  simp_rw [show ∀ a : (Instance I × ℕ) × LayerState, OracleComp.iterate a.2.remaining step a =
      (fun st => (a.1, st)) <$>
        OracleComp.iterate a.2.remaining (layerExecWith C check a.1.1 a.1.2) a.2 from fun a =>
    OracleComp.iterate_map a.2.remaining _ step (fun st => (a.1, st)) (fun _ => rfl) a.2]
    at machine hsize
  exact ⟨fun n => Q (bound n), bound, hQ.comp boundPoly, boundPoly, machine, hsize⟩

private theorem exists_time_binary_finalInputClaim {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hpad : ∀ i j, j + 1 < (C i).depth → (C i).width (j + 1) = (C i).width 1)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    ∃ P B : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Cslib.PolynomiallyBounded B ∧
      ComputesTidilyInTimeOn (encInstance I encI) encInputTableClaim
        (fun a => ((C a.index).depth + 1) * P ((encInstance I encI a).length))
        (finalInputClaim C check) ∧
      ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
        ∀ z ∈ (ProbOracleComp.runWith oracle (finalInputClaim C check a) s).support,
          (encInputTableClaim z.1).length ≤ B ((encInstance I encI a).length) := by
  have hcount : ComputableInPolyTime (fun i => challengeCount (C i)) encI encNat := by
    have hsum := padded_width_sum_pt hd hw hpad 2 1
    unfold challengeCount
    polytime
  have hmin : ComputableInPolyTime (fun i => minModulus (C i)) encI encNat := by
    have hlc := layerCost_pt_of_padded hd hw hpad
    unfold minModulus
    polytime
  have hpref : IsOraclePPTOn (encInstance I encI)
      (encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat))
      (binaryPrefix C) := by
    have hcw : ComputableInPolyTime (fun q : ℕ × ℕ => coinBits q.1 q.2)
        (encProd encNat encNat) encUnary := coinBits_pt (by fun_prop) (by fun_prop)
    have hmod := sampleModNat_ppt
    have heval := evalTableMLEMod_uncurry_pt
    unfold binaryPrefix
    simp only [outputPrefix, bind_assoc, pure_bind]
    realize_ppt
  obtain ⟨Pp, Bp, hPp, hBp, hprefT, hprefL⟩ :=
    exists_tidy_of_ppt (fun a : Instance I => (C a.index).depth) hpref
  obtain ⟨P0, B0, hP0, hB0, hloop, hloopL⟩ := exists_time_binary_layerLoop hw hcheck
  obtain ⟨P1, B1, hP1, hB1, hfirst, hlast⟩ := exists_tidy_bind hPp hBp hP0 hB0 hprefT hprefL hloop
    (fun b _ oracle _ z hz => hloopL b z.1 (ProbOracleComp.mem_support_of_mem oracle hz))
    (fun a _ oracle _ z hz => by
      have hsup := ProbOracleComp.mem_support_of_mem oracle hz
      dsimp only [binaryPrefix] at hsup
      split at hsup
      · supp_cases hsup with ⟨init, hinit, heq⟩
        rw [heq]
        exact (remaining_of_mem_outputPrefix (C a.index) a.modulus _ a.claimedOutput init hinit).le
      · rw [OracleComp.eq_of_mem_supportWith_pure hsup]
        exact Nat.zero_le _)
  have hpost : ComputableInPolyTime (binaryFinish C)
      (encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat))
      encInputTableClaim := by
    let E := encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat)
    have hInst : ComputableInPolyTime (fun z => z.1.1) E (encInstance I encI) := by fun_prop
    have hSt : ComputableInPolyTime (fun z => z.2) E (encLayerState encNat) := by fun_prop
    have hIdx := encInstance_index_polyTime I encI hInst
    have hP := encInstance_modulus_polyTime I encI hInst
    exact ite_decide (binary_le' (hmin.comp hIdx) hP)
      (encInputTableClaim_mk_polyTime
        (encTablePoint_mk_polyTime hP (hw.comp (hIdx.prod (const 0)))
          (encLayerState_point_polyTime encNat hSt))
        (encLayerState_ok_polyTime encNat hSt)
        (binary_mod' (encLayerState_value_polyTime encNat hSt) hP))
      (const (⟨⟨0, 0, []⟩, false, 0⟩ : InputTableClaim))
  obtain ⟨P2, B2, hP2, hB2, hpostT, hpostL⟩ :=
    exists_tidy_of_ppt (fun _ => 0) (hpost.isOraclePPTOn (Operation := Unit))
  have heq : finalInputClaim C check = fun a =>
      (binaryPrefix C a >>= fun b => (fun st => (b.1, st)) <$>
        OracleComp.iterate b.2.remaining (layerExecWith C check b.1.1 b.1.2) b.2) >>=
      fun z => pure (binaryFinish C z) := funext fun a => by
    dsimp only [finalInputClaim, binaryPrefix, binaryFinish]
    split_ifs with h
    · simp only [h, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind]
      refine OracleComp.bind_congr_on_support fun init hinit => ?_
      rw [remaining_of_mem_outputPrefix (C a.index) a.modulus _ a.claimedOutput init hinit]
    · simp_all
  rw [heq]
  exact exists_tidy_bind hP1 hB1 hP2 hB2 hfirst hlast hpostT hpostL fun _ _ _ _ _ _ => Nat.zero_le _

private theorem exists_time_with_inputTable {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {check : LineEquation I → FunctionOracleComp Unit Bool}
    (rounds : I → ℕ) {per size : ℕ → ℕ} (hper : Cslib.PolynomiallyBounded per)
    (hsize : Cslib.PolynomiallyBounded size)
    (hp : ComputesTidilyInTimeOn (encInstance I encI) encInputTableClaim
      (fun a => (rounds a.index + 1) * per ((encInstance I encI a).length))
      (finalInputClaim C check))
    (hlen : ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
      ∀ z ∈ (ProbOracleComp.runWith oracle (finalInputClaim C check a) s).support,
        (encInputTableClaim z.1).length ≤ size ((encInstance I encI a).length)) :
    ∃ (P : ℕ → ℕ) (c d : ℕ), Cslib.PolynomiallyBounded P ∧
      ComputesOracleInTimeOn (encInstance I encI) encBool
        (fun a => (rounds a.index + 1) * P (a.controlLength encI) +
          c * ((encNatList a.input).length + 1) * ((C a.index).width 0 + a.modulus.log2 + 8) ^ d)
        (verifierWithLineCheck C check) := by
  let input := encInstance I encI
  let strip (a : Instance I) := { a with input := [] }
  let K (a : Instance I) := a.controlLength encI
  let N (a : Instance I) := (encNatList a.input).length
  let F (a : Instance I) := (C a.index).width 0 + a.modulus.log2 + 8
  obtain ⟨e, d, hpost⟩ := inputTableClaim_inO
  let upper (m : ℕ) := (size m + 1) ^ e
  obtain ⟨c, hm⟩ := computesOracleInTimeOn_of_map_with_retained (keep := Instance.input)
    (post := fun x : List ℕ × InputTableClaim => x.2.accepts x.1) hp
    ((encInstance_mk_inO I encI (encInstance_index_inO I encI) (encInstance_modulus_inO I encI)
      (ComputableInOWithOutput.constZero ([] : List ℕ))
      (encInstance_claimedOutput_inO I encI)).mono 4 (fun _ => by omega) (fun _ => by omega))
    (ComputableInOWithOutput.delimit' ((encInstance_input_inO I encI).of_enc_eq
      (g := fun a => encNatList a.input) fun _ => rfl))
    hpost (fun a => upper (K a) + (N a + 1) * F a ^ d) fun a State oracle s z hz => by
      have hlen' : (encInputTableClaim z.1).length ≤ size (K a) := by
        simpa only [K, strip, length_encInstance_strip_eq] using hlen (strip a) State oracle s z hz
      have ⟨hw', hp'⟩ := finalInputClaim_parameters C check (strip a) z.1
        (ProbOracleComp.mem_support_of_mem oracle hz)
      have hlog : z.1.evaluation.modulus.log2 ≤ a.modulus.log2 := by
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hp'
      dsimp only [inputTableBudget, F, strip] at hw' ⊢
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hlen' 1) e)
        (Nat.mul_le_mul_left (N a + 1) (Nat.pow_le_pow_left (by omega) d))
  refine ⟨fun m => c * (m + per m + upper m + 1), 3 * c, d, by fun_prop,
    (hm.mono fun a => ?_).congr fun a _ _ _ => by
      rw [verifierWithLineCheck_eq_map_finalInputClaim C check (fun _ => a.input)
        { a with input := [] }]⟩
  have hn := Nat.le_mul_of_pos_right (N a + 1) (Nat.one_le_pow d (F a) (by dsimp [F]; omega))
  have hS : (input (strip a)).length = K a := by grind
  have hFull : (input a).length = K a + 2 * N a := by grind
  rw [hS, hFull, Nat.mul_assoc (3 * c)]
  dsimp only [K, N, F, strip] at hn ⊢
  nlinarith [Nat.mul_le_mul_left c hn,
    Nat.zero_le (rounds a.index * c * (a.controlLength encI + upper (a.controlLength encI) + 1))]

/-- A strict word machine runs the full GKR verifier in time polynomial in the encoded family
index, modulus and claimed output, plus a cost linear in the input-table bit length. The
per-bit factor is polynomial in the gate-address width and binary modulus length. Arbitrary
natural representatives are charged by their actual encoded lengths. -/
theorem exists_time_verifierWithLineCheck {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    ∃ (P : ℕ → ℕ) (c d : ℕ), Cslib.PolynomiallyBounded P ∧
      ComputesOracleInTimeOn (encInstance I encI) encBool
        (fun a => P (a.controlLength encI) +
          c * ((encNatList a.input).length + 1) * ((C a.index).width 0 + a.modulus.log2 + 8) ^ d)
        (verifierWithLineCheck C check) := by
  obtain ⟨P0, B0, hP0, hB0, hc, hl⟩ :=
    exists_tidy_of_ppt (fun _ => 0) (finalInputClaim_ppt hu hcheck)
  simpa only [Nat.zero_add, one_mul] using exists_time_with_inputTable (fun _ => 0) hP0 hB0 hc hl

/-! ### Prefixed, padded, and succinct verifier clocks, and `IP` membership -/

private theorem width0_polyBounded_of_pow_le {J : Type} {w S : J → ℕ} (h : ∀ j, 2 ^ w j ≤ S j) :
    PolyBounded (fun j => (S j).log2) w :=
  PolyBounded.self.mono fun j => by
    simpa only [Nat.log2_eq_log_two] using Nat.le_log_of_pow_le Nat.one_lt_two (h j)

private theorem prefixedInputTable_inO {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList) :
    ∃ e d, ComputableInOWithOutput
      (fun x : List Bool × InputTableClaim =>
        x.2.accepts (prefixInput x.2.evaluation.modulus ++ x.1.map Bool.toNat))
      (encProd encBits encInputTableClaim) encBool
      (fun x => ((encInputTableClaim x.2).length + 1) ^ e +
        (x.1.length + 1) * (x.2.evaluation.width + x.2.evaluation.modulus.log2 + 8) ^ d)
      (fun x => ((encInputTableClaim x.2).length + 1) ^ e +
        (x.1.length + 1) * (x.2.evaluation.width + x.2.evaluation.modulus.log2 + 8) ^ d) := by
  open ComputableInOWithOutput in
  obtain ⟨e0, d, hacc⟩ := inputTableClaim_inO
  obtain ⟨dp, _, hpDeg⟩ := hpref.exists_degree
  obtain ⟨cl, dl, hlO⟩ := hpref.polyBounded_length.exists_le
  have happ : ComputableInOWithOutput
      (fun x : List Bool × InputTableClaim =>
        prefixInput x.2.evaluation.modulus ++ x.1.map Bool.toNat)
      (encProd encBits encInputTableClaim) encNatList
      (fun x => (x.1.length + 1) + ((encInputTableClaim x.2).length + 1) ^ (dp + 1))
      (fun x => (x.1.length + 1) + ((encInputTableClaim x.2).length + 1) ^ (dp + 1)) := by
    refine (append (encOut := encNatList)
      (hpDeg.inO.comp (encTablePoint_modulus_inO.comp_linear
        (encInputTableClaim_evaluation_inO.comp_linear (snd encBits encInputTableClaim))))
      (bitsToNats.comp_linear (fst encBits encInputTableClaim))
      (fun x => by simp [encNatList, encList_append])).mono 6 (fun x => ?_) (fun x => ?_)
    all_goals
      have hm := claim_mod_len_le x.2
      have hpow : ((encNat x.2.evaluation.modulus).length + 1) ^ dp ≤
          ((encInputTableClaim x.2).length + 1) ^ (dp + 1) :=
        (Nat.pow_le_pow_left (by omega) dp).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hlin : (encInputTableClaim x.2).length ≤
          ((encInputTableClaim x.2).length + 1) ^ (dp + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
      enc_len [Function.comp_apply]
  set E := max e0 (max (dp + 1) dl) + d + 2
  refine ⟨E, d, (hacc.comp (happ.prod (snd encBits encInputTableClaim))).mono (cl * 8 ^ d + 10)
    ?_ ?_⟩ <;> rintro ⟨w, q⟩
  all_goals
    dsimp only [Function.comp_apply, inputTableBudget]
    set W := (encInputTableClaim q).length + 1
    set F := q.evaluation.width + q.evaluation.modulus.log2 + 8
    have hpowE {k : ℕ} (hk : k ≤ E) : W ^ k ≤ W ^ E := Nat.pow_le_pow_right (by omega) hk
    have hm := claim_mod_len_le q
    have hpf_len : (encNatList (prefixInput q.evaluation.modulus)).length ≤ cl * W ^ dl :=
      (hlO q.evaluation.modulus).trans (Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) dl))
    have hFd_le : F ^ d ≤ 8 ^ d * W ^ d := by
      have hwq := (encTablePoint_width_length_le q.evaluation).trans
        (encInputTableClaim_evaluation_length_le q)
      rw [encUnary_apply, List.length_replicate] at hwq
      simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (show F ≤ 8 * W by grind) d
    have hxs : (encNatList (prefixInput q.evaluation.modulus ++ w.map Bool.toNat)).length + 1 ≤
        cl * W ^ dl + 3 * (w.length + 1) := by
      simp only [encNatList, encList_append, List.length_append] at hpf_len ⊢
      grind
    have hdl : cl * 8 ^ d * (W ^ dl * W ^ d) ≤ cl * 8 ^ d * W ^ E := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _ (hpowE (by omega))
    have henc : (encProd encBits encInputTableClaim (w, q)).length =
      2 * w.length + 1 + (encInputTableClaim q).length := by enc_len
    nlinarith [Nat.mul_le_mul_right (F ^ d) hxs, Nat.mul_le_mul_left (cl * W ^ dl) hFd_le,
      hpowE (show e0 ≤ E by omega), hpowE (show dp + 1 ≤ E by omega),
      (Nat.le_succ (encInputTableClaim q).length).trans (Nat.le_self_pow (show E ≠ 0 by omega) W),
      Nat.le_mul_of_pos_right (w.length + 1) (Nat.one_le_pow d F (by omega)),
      Nat.zero_le (cl * 8 ^ d * ((w.length + 1) * F ^ d))]

/-- Given an oracle-PPT opening phase `openInst` producing `Instance ℕ` from `n = w.length` and a
poly-time `p`-dependent input prefix `prefixInput`, running `verifierWithLineCheck` on
`prefixInput inst.modulus ++ w.map Bool.toNat` has a single halting oracle clock
`(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`. -/
theorem exists_time_prefixedVerifier_of_padded (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {check : LineEquation ℕ → FunctionOracleComp Unit Bool}
    (hc : IsOraclePPTOn (encLineEquation ℕ encNat) encBool check)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    {openInst : ℕ → FunctionOracleComp Unit (Instance ℕ)}
    (hopen : IsOraclePPTOn encNat (encInstance ℕ encNat) openInst)
    (hopen_idx : ∀ n (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (openInst n) s).support → z.1.index = n)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) :
    ∃ (time : List Bool → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool time
        (fun w => do
          let inst ← openInst w.length
          verifierWithLineCheck C check
            { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }) ∧
      Cslib.PolynomiallyBounded Q ∧
      ∀ w : List Bool,
        time w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2 := by
  obtain ⟨Po, Bo, hPo, hBo, hopenT, hopenL⟩ := exists_tidy_of_ppt (fun n => (C n).depth) hopen
  obtain ⟨t0, b0, ht0, hb0, core0, hlen0⟩ := exists_time_binary_finalInputClaim hd hw hpad hc
  obtain ⟨P, B, hP, hB, hcore, hlen⟩ := exists_tidy_bind hPo hBo ht0 hb0 hopenT hopenL core0 hlen0
    fun n State oracle s z hz =>
      (congrArg (fun k => (C k).depth) (hopen_idx n State oracle s z hz)).le
  obtain ⟨e, d, hpost⟩ := prefixedInputTable_inO hpref
  let finish (w : List Bool) := (B (encNat w.length).length + 1) ^ e +
    (w.length + 1) * ((C w.length).width 0 + B (encNat w.length).length + 8) ^ d
  obtain ⟨c, hm⟩ := computesOracleInTimeOn_of_map_with_retained (keep := id)
    hcore ComputableInOWithOutput.lengthNat
    (ComputableInOWithOutput.delimit' (ComputableInOWithOutput.id' (encMid := encBits))) hpost
    finish fun w State oracle s z hz => by
      have hbl := hlen w.length State oracle s z hz
      rw [ProbOracleComp.runWith_bind] at hz
      supp_cases hz with ⟨mid, hmid, hz⟩
      have ⟨hw', _⟩ := finalInputClaim_parameters C check mid.1 z.1
        (ProbOracleComp.mem_support_of_mem oracle hz)
      rw [hopen_idx w.length State oracle s mid hmid] at hw'
      dsimp only [id, finish]
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hbl 1) e)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by grind [claim_mod_len_le z.1]) d))
  have hidxBits : PolyBounded (fun n => (S n).log2) (fun n => (encNat n).length) :=
    (PolyBounded.self.add (.const 1)).mono fun n => length_encNat_le_log2 (hn n)
  have hw0 : PolyBounded (fun n => (S n).log2) (fun n => (C n).width 0) :=
    ((hw.comp (id'.prod (.const 0))).polyBounded_length.comp hidxBits).mono fun n => by
      simp [encUnary_apply]
  obtain ⟨Q, hQ, hQle⟩ : PolyBounded (fun n => (S n).log2) (fun n =>
      c * (1 + P (encNat n).length + (B (encNat n).length + 1) ^ e +
        ((C n).width 0 + B (encNat n).length + 8) ^ d + 1)) := by
    growth_poly [(PolyBounded.of_polynomiallyBounded id hP).comp hidxBits,
      (PolyBounded.of_polynomiallyBounded id hB).comp hidxBits, hw0]
  refine ⟨_, Q, hm.congr fun w _ oracle s => by
      simp only [map_bind, ProbOracleComp.runWith_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨inst, _⟩ _ => ?_
      simp only [verifierWithLineCheck_eq_map_finalInputClaim C check
          (fun p => prefixInput p ++ w.map Bool.toNat) inst,
        ProbOracleComp.runWith_map, id_eq],
    hQ, fun w => ?_⟩
  dsimp only [finish]
  set P0 := P (encNat w.length).length
  set B0 := (B (encNat w.length).length + 1) ^ e
  set F0 := ((C w.length).width 0 + B (encNat w.length).length + 8) ^ d
  exact (Nat.mul_le_mul_left c (by nlinarith :
    w.length + ((C w.length).depth + 1) * P0 + (B0 + (w.length + 1) * F0) + 1 ≤
      (w.length + (C w.length).depth + 1) * (1 + P0 + B0 + F0 + 1))).trans
    (mul_left_comm c _ _ ▸ Nat.mul_le_mul_left _ (hQle w.length))

/-- Verifier time for the represented padded arithmetic families of GKR §3.1 and §4.2.
A unary-length machine recognizes actual wiring, and the depth and widths are accessible on
binary indices. One stateful native checker runs in `(n + depth + 1) * polylog S` on the
Boolean table of length `n` with target output `[1]`, including the input-table lookup.
Completeness and soundness apply to that same checker. This step toward STOC Theorem 1 assumes
the already-layered family and its compact depth and width programs. -/
theorem exists_time_uniformVerifier_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    (S p : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hwidth : ∀ n, 2 ^ (C n).width 0 ≤ S n)
    (hfield : PolyBounded S p) :
    ∃ (check : LineEquation ℕ → FunctionOracleComp Unit Bool) (time : Instance ℕ → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn (encInstance ℕ encNat) encBool time (verifierWithLineCheck C check) ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w : List Bool, time (Instance.ofBooleanWord (p w.length) w) ≤
        (w.length + (C w.length).depth + 1) * Q (S w.length).log2) ∧
      (∀ a : Instance ℕ, a.modulus.Prime → minModulus (C a.index) ≤ a.modulus →
        a.CorrectOutputFor C → ∃ P, acceptProb (verifierWithLineCheck C check a) P = 1) ∧
      ∀ a : Instance ℕ, a.modulus.Prime → ¬ a.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check a) P ≤
          (layerCost (C a.index) : ℝ≥0∞) / a.modulus + 1 / 100 := by
  obtain ⟨check, hc, htrue, hfalse⟩ := exists_complete_sound_of_lineLanguage hd
    (lineEquation_mem_PSPACE_of_unaryWiring hd hw hlookup hcorrect)
  obtain ⟨t, b, ht, hb, core, hlen⟩ := exists_time_binary_finalInputClaim hd hw hpad hc
  obtain ⟨P, c, d, hP, machine⟩ := exists_time_with_inputTable (fun n => (C n).depth)
    ht hb core hlen
  obtain ⟨cf, df, hpf⟩ := hfield.exists_le
  have hbits : PolyBounded (fun n => (S n).log2) (fun n => (encNat (p n)).length) :=
    ((PolyBounded.const (cf.size + 2 * df + 1)).mul (PolyBounded.self.add (.const 1))).mono
      fun n => length_encNat_le_of_le_mul_pow (hpf n)
  have hcontrol : PolyBounded (fun n => (S n).log2)
      (fun n => 2 * ((encNat n).length + (encNat (p n)).length) +
        (encNatList [1]).length + 3) := by
    growth_poly [(PolyBounded.self.add (.const 1)).mono fun n => length_encNat_le_log2 (hn n),
      hbits]
  obtain ⟨Q, hQ, hQle⟩ : PolyBounded (fun n => (S n).log2) (fun n =>
      P (2 * ((encNat n).length + (encNat (p n)).length) + (encNatList [1]).length + 3) +
        3 * c * ((C n).width 0 + (p n).log2 + 8) ^ d) := by
    growth_poly [(PolyBounded.of_polynomiallyBounded id hP).comp hcontrol,
      width0_polyBounded_of_pow_le hwidth, hbits.mono fun n => log2_le_length_encNat (p n)]
  refine ⟨check, _, Q, machine, hQ, fun word => ?_, htrue, hfalse⟩
  dsimp only [Instance.ofBooleanWord, Instance.controlLength]
  have hwlen := length_encNatList_map_boolToNat word
  have ht' : c * ((encNatList (word.map Bool.toNat)).length + 1) *
        ((C word.length).width 0 + (p word.length).log2 + 8) ^ d ≤
      (word.length + (C word.length).depth + 1) *
        (3 * c * ((C word.length).width 0 + (p word.length).log2 + 8) ^ d) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (show _ ≤ 3 * (word.length +
      (C word.length).depth + 1) by omega))).trans_eq (by ring)
  refine (Nat.add_le_add (Nat.mul_le_mul_right _
    (show (C word.length).depth + 1 ≤ word.length + (C word.length).depth + 1 by omega)) ht').trans
    ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (hQle word.length)

/-- Verifier-time specialization of the delegated GKR construction
[Goldwasser, Kalai, Rothblum, §4.2][GoldwasserKalaiRothblum2015]. For any collection of
instances whose input layer has at most `S` represented gates and whose encoded control data
has polylogarithmic length in `S`, this single native verifier takes at most
`(inputBits + 1) * polylog S` steps. The native clock, perfect completeness and soundness
refer to the same interactive program. The size condition charges the family index, modulus
and claimed output. It can be checked on any subcollection of the full instance type. -/
theorem exists_time_uniformVerifier_of_succinct {I J : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    (inputs : J → Instance I) (size : J → ℕ)
    (hwidth : ∀ j, 2 ^ (C (inputs j).index).width 0 ≤ size j)
    (hcontrol : PolyBounded (fun j => (size j).log2) (fun j => (inputs j).controlLength encI)) :
    ∃ (check : LineEquation I → FunctionOracleComp Unit Bool) (time : Instance I → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn (encInstance I encI) encBool time (verifierWithLineCheck C check) ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ j, time (inputs j) ≤ ((encNatList (inputs j).input).length + 1) * Q (size j).log2) ∧
      (∀ inst : Instance I, inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
        inst.CorrectOutputFor C → ∃ P, acceptProb (verifierWithLineCheck C check inst) P = 1) ∧
      ∀ inst : Instance I, inst.modulus.Prime → ¬ inst.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check inst) P ≤
          (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  obtain ⟨check, hcheck, hc, hs⟩ := exists_complete_sound_uniformVerifier hu
  obtain ⟨P, c, d, hP, machine⟩ := exists_time_verifierWithLineCheck hu hcheck
  have hw := width0_polyBounded_of_pow_le hwidth
  have hf : PolyBounded (fun j => (size j).log2) (fun j => (inputs j).modulus.log2) :=
    hcontrol.mono fun j => by
      dsimp only [Instance.controlLength]
      grind
  obtain ⟨Q, hQ, hle⟩ : PolyBounded (fun j => (size j).log2) (fun j =>
      P ((inputs j).controlLength encI) +
        c * ((C (inputs j).index).width 0 + (inputs j).modulus.log2 + 8) ^ d) := by
    growth_poly [(PolyBounded.of_polynomiallyBounded id hP).comp hcontrol, hw, hf]
  refine ⟨check, _, Q, machine, hQ, fun j => ?_, hc, hs⟩
  nlinarith [Nat.mul_le_mul_left ((encNatList (inputs j).input).length + 1) (hle j)]

/-- Interactive proof on general `Instance I` inputs for the language of prime-modulus instances
with `4 * layerCost ≤ modulus` and correct circuit outputs. Deterministic binary-input primality
testing (`Cslib.Complexity.primes_mem_P`, AKS) checks `a.modulus.Prime` in polynomial time before
running the delegated GKR word verifier; the modulus threshold accounts for delegated line checks
and achieves soundness error at most `1 / 3` with perfect completeness `1`. -/
theorem exists_isInteractiveProof_uniform {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ V : Instance I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encInstance I encI) encBool V ∧
      IsInteractiveProof V {a : Instance I | a.modulus.Prime ∧
        4 * layerCost (C a.index) ≤ a.modulus ∧ a.CorrectOutputFor C} 1 (1 / 3) := by
  obtain ⟨isPrime, hisPrime, hprime⟩ := mem_P.mp primes_mem_P
  obtain ⟨check, hcheck, hc, hs⟩ := exists_complete_sound_uniformVerifier hu
  have hclock := verifierWithLineCheck_ppt hu hcheck
  let V (a : Instance I) : FunctionOracleComp Unit Bool :=
    if isPrime a.modulus && decide (4 * layerCost (C a.index) ≤ a.modulus) then
      verifierWithLineCheck C check a
    else pure false
  have hV : IsOraclePPTOn (encInstance I encI) encBool V := by
    have hcost := layerCost_pt hu
    have hPrimeInst : ComputableInPolyTime (fun a : Instance I => isPrime a.modulus)
        (encInstance I encI) encBool :=
      hisPrime.comp (encInstance_modulus_polyTime I encI .id')
    realize_ppt [V]
  refine ⟨V, hV, fun inst ⟨hp, hm, hgood⟩ => ?_, fun inst hbad P => ?_⟩
  · obtain ⟨P, h⟩ := hc inst hp (by grind) hgood
    exact ⟨P, by simpa [V, (hprime inst.modulus).mp hp, hm] using h.ge⟩
  · by_cases hguard : isPrime inst.modulus = true ∧ 4 * layerCost (C inst.index) ≤ inst.modulus
    · have hp : inst.modulus.Prime := (hprime inst.modulus).mpr hguard.1
      have hq : (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus ≤ 1 / 4 :=
        ENNReal.div_le_of_le_mul <| by
          rw [mul_comm, mul_one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
          exact_mod_cast hguard.2
      have hconst : (1 / 4 : ℝ≥0∞) + 1 / 100 ≤ 1 / 3 :=
        (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
          (by norm_num [ENNReal.toReal_add])
      simpa [V, hguard.1, hguard.2] using
        (hs inst hp (fun h => hbad ⟨hp, hguard.2, h⟩) P).trans ((add_le_add_left hq _).trans hconst)
    · simp [V, hguard, acceptProb, Prover.run_pure]

/-- `Cslib.Complexity.IP` membership on the general `Instance I` encoding (`encInstance I encI`)
for any `IsLogSpaceUniform` layered circuit family, combining delegated wiring checks with
deterministic polynomial-time primality testing (`Cslib.Complexity.primes_mem_P`). -/
theorem mem_IP_uniform {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    {a : Instance I | a.modulus.Prime ∧ 4 * layerCost (C a.index) ≤ a.modulus ∧
      a.CorrectOutputFor C} ∈ IP (encInstance I encI) := by
  obtain ⟨V, hV, hIP⟩ := exists_isInteractiveProof_uniform hu
  exact mem_IP_of hV hIP (ENNReal.div_le_of_le_mul (by norm_num)) le_rfl

end Cslib.Interactive.GKR
