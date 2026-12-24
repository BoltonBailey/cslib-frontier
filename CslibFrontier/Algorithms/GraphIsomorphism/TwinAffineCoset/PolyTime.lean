/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Solver
public import CslibFrontier.Computability.Complexity.Classes.P.WordRAM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time `MultiTapeTM` and `WordRAM` certificates for `twinAffineGIDecide`

Certifies that `twinAffineGIDecide` is computable in deterministic polynomial time on canonical
`MultiTapeTM` over `encGraphIsomorphism` (`computableInPolyTime_twinAffineGIDecide`,
`mem_P_twinAffineGIDecide`) and lifts this bound to `WordRAM` (`Basis.standard`)
(`uniformPolynomialTime_twinAffineGIDecide`).
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open Cslib.Complexity
open Cslib.Complexity.XORSAT.Dense
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private enc_structure encWL1PairState : WL1PairState where
  colorsG : (encList encUnary),
  colorsH : (encList encUnary)

@[local fun_prop]
private theorem computableInPolyTime_xorsatDecide {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → Input} (hf : ComputableInPolyTime f enc encInput) :
    ComputableInPolyTime (fun a => XORSAT.Dense.decide (f a)) enc encBool :=
  XORSAT.Dense.computableInPolyTime_decide.comp hf

@[local fun_prop]
private theorem computableInPolyTime_solveBits {γ : Type} {enc : γ ↪ List Bool}
    {fq : γ → Input} (hq : ComputableInPolyTime fq enc encInput) :
    ComputableInPolyTime (fun a => solveBits (fq a)) enc encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (Input × List Bool) × ℕ => solveBitsStep p.1.1 p.1.2 p.2)
      (encProd (encProd encInput encBits) encUnary) encBits := by
    polytime [solveBitsStep, withPrefix, prefixUnitRow]
  have hbase : ComputableInPolyTime solveBits encInput encBits :=
    foldlWith_of_bounded_growth (by polytime) (by polytime) (by polytime) hstep
      (growth := fun _ => 1) (PolyBounded.const 1) fun _ _ _ _ => by
        unfold solveBitsStep
        split <;> simp
  exact hbase.comp hq

private theorem jointWL1_iter_bounds (x : GraphIsomorphismInstance) (r : ℕ) :
    let nG := x.first.distinctVertices.length
    let nH := x.second.distinctVertices.length
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    st.colorsG.length = nG ∧ st.colorsH.length = nH ∧
      (∀ c ∈ st.colorsG, c ≤ nG + nH) ∧ (∀ c ∈ st.colorsH, c ≤ nG + nH) := by
  induction r with
  | zero =>
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    refine ⟨List.length_replicate, List.length_replicate,
      fun c hc => (List.eq_of_mem_replicate hc).symm ▸ Nat.zero_le _,
      fun c hc => (List.eq_of_mem_replicate hc).symm ▸ Nat.zero_le _⟩
  | succ r _ =>
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [jointWL1Step]
    refine ⟨by simp, by simp, fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      exact List.idxOf_le_length.trans (by simp)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      exact List.idxOf_le_length.trans (by simp)

private theorem computableInPolyTime_wl1Sigs
    (fG : GraphIsomorphismInstance × WL1PairState → Graph)
    (fn : GraphIsomorphismInstance × WL1PairState → ℕ)
    (fc : GraphIsomorphismInstance × WL1PairState → List ℕ)
    (hG : ComputableInPolyTime fG (encProd encGraphIsomorphism encWL1PairState) encGraph)
    (hn : ComputableInPolyTime fn (encProd encGraphIsomorphism encWL1PairState) encUnary)
    (hc : ComputableInPolyTime fc (encProd encGraphIsomorphism encWL1PairState)
      (encList encUnary)) :
    ComputableInPolyTime
      (fun p => (List.range (fn p)).map
        (wl1Sig (fG p) (fn p)
          (p.1.first.distinctVertices.length + p.1.second.distinctVertices.length) (fc p)))
      (encProd encGraphIsomorphism encWL1PairState) (encList (encList encUnary)) := by
  polytime [wl1Sig]

private theorem computableInPolyTime_jointWL1Step :
    ComputableInPolyTime (fun p : GraphIsomorphismInstance × WL1PairState => jointWL1Step p.1 p.2)
      (encProd encGraphIsomorphism encWL1PairState) encWL1PairState := by
  unfold jointWL1Step
  have hsigsG := computableInPolyTime_wl1Sigs (·.1.first) (·.1.first.distinctVertices.length)
    (·.2.colorsG) (by polytime) (by polytime) (by polytime)
  have hsigsH := computableInPolyTime_wl1Sigs (·.1.second) (·.1.second.distinctVertices.length)
    (·.2.colorsH) (by polytime) (by polytime) (by polytime)
  have hpal := listAppend' hsigsG hsigsH
  have hidx : ComputableInPolyTime
      (fun q : (GraphIsomorphismInstance × WL1PairState) × List ℕ =>
        (let nG := q.1.1.first.distinctVertices.length
         let nH := q.1.1.second.distinctVertices.length
         let P := nG + nH
         (List.range nG).map (wl1Sig q.1.1.first nG P q.1.2.colorsG) ++
           (List.range nH).map (wl1Sig q.1.1.second nH P q.1.2.colorsH)).idxOf q.2)
      (encProd (encProd encGraphIsomorphism encWL1PairState) (encList encUnary)) encUnary := by
    have h0 := idxOfWithInput (hpal.comp (fst _ _)) (snd _ _)
    convert h0 using 1
    funext q
    exact List.idxOf_beq_congr inferInstance instBEqOfDecidableEq q.2 _
  exact encWL1PairState_mk_polyTime (mapWithInput hsigsG hidx) (mapWithInput hsigsH hidx)

@[local fun_prop]
private theorem computableInPolyTime_jointWL1Final {γ : Type} {enc : γ ↪ List Bool}
    {fx : γ → GraphIsomorphismInstance}
    (hx : ComputableInPolyTime fx enc encGraphIsomorphism) :
    ComputableInPolyTime (fun a => jointWL1Final (fx a)) enc encWL1PairState := by
  have hbase : ComputableInPolyTime jointWL1Final encGraphIsomorphism encWL1PairState := by
    refine iterateWith (by polytime) (by polytime) (by polytime [jointWL1Init])
      computableInPolyTime_jointWL1Step
      (bound := fun x => 16 * ((encGraphIsomorphism x).length + 1) ^ 2)
      (PolyBounded.of_forall_le 16 2 fun _ => le_rfl) fun x i _ => ?_
    obtain ⟨hlenG, hlenH, hbG, hbH⟩ := jointWL1_iter_bounds x i
    have hn_le : x.first.distinctVertices.length + x.second.distinctVertices.length ≤
        (encGraphIsomorphism x).length := by
      have hlen1 := x.first.length_distinctVertices_le
      have hlen2 := x.second.length_distinctVertices_le
      enc_len [encGraphIsomorphism_apply]
    have h1 := length_encList_unary_le hlenG.le hbG
    have h2 := length_encList_unary_le hlenH.le hbH
    simp only [encWL1PairState_apply, encWL1PairStateFields, length_encProd]
    nlinarith
  exact hbase.comp hx

@[local fun_prop]
private theorem computableInPolyTime_classVerts {γ : Type} {enc : γ ↪ List Bool}
    {fn fk : γ → ℕ} {fc : γ → List ℕ}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hc : ComputableInPolyTime fc enc (encList encUnary))
    (hk : ComputableInPolyTime fk enc encUnary) :
    ComputableInPolyTime (fun a => classVerts (fn a) (fc a) (fk a)) enc (encList encUnary) := by
  polytime [classVerts]

@[local fun_prop]
private theorem computableInPolyTime_isTwinColor {γ : Type} {enc : γ ↪ List Bool}
    {fG : γ → Graph} {fn fk : γ → ℕ} {fc : γ → List ℕ}
    (hG : ComputableInPolyTime fG enc encGraph)
    (hn : ComputableInPolyTime fn enc encUnary)
    (hc : ComputableInPolyTime fc enc (encList encUnary))
    (hk : ComputableInPolyTime fk enc encUnary) :
    ComputableInPolyTime (fun a => isTwinColor (fG a) (fn a) (fc a) (fk a)) enc encBool := by
  polytime [isTwinColor]

@[local fun_prop]
private theorem computableInPolyTime_twinColors {γ : Type} {enc : γ ↪ List Bool}
    {fG : γ → Graph} {fn : γ → ℕ} {fc : γ → List ℕ}
    (hG : ComputableInPolyTime fG enc encGraph)
    (hn : ComputableInPolyTime fn enc encUnary)
    (hc : ComputableInPolyTime fc enc (encList encUnary)) :
    ComputableInPolyTime (fun a => twinColors (fG a) (fn a) (fc a)) enc (encList encUnary) := by
  polytime [twinColors]

@[local fun_prop]
private theorem computableInPolyTime_twinAffineSystem {γ : Type} {enc : γ ↪ List Bool}
    {fx : γ → GraphIsomorphismInstance}
    (hx : ComputableInPolyTime fx enc encGraphIsomorphism) :
    ComputableInPolyTime (fun a => twinAffineSystem (fx a)) enc encInput := by
  polytime [twinAffineSystem, gadgetColors, isGadgetColor, twinAffineEqRow]

@[local fun_prop]
private theorem computableInPolyTime_twinAffineCandidatePerm {γ : Type} {enc : γ ↪ List Bool}
    {fx : γ → GraphIsomorphismInstance} {fa : γ → List Bool}
    (hx : ComputableInPolyTime fx enc encGraphIsomorphism)
    (ha : ComputableInPolyTime fa enc encBits) :
    ComputableInPolyTime (fun p => twinAffineCandidatePerm (fx p) (fa p))
      enc (encList encUnary) := by
  polytime [twinAffineCandidatePerm]

/-- **`twinAffineGIDecide` is computable in polynomial time on multi-tape Turing machines** with
respect to the canonical `encGraphIsomorphism` encoding (`0 TimeM`). -/
theorem computableInPolyTime_twinAffineGIDecide :
    ComputableInPolyTime twinAffineGIDecide encGraphIsomorphism encBool := by
  polytime [twinAffineGIDecide, verifyPermIdx]

/-- **`twinAffineGIDecide` lies in canonical `MultiTapeTM` polynomial time `P`** over
`encGraphIsomorphism` (`0 TimeM`). -/
theorem mem_P_twinAffineGIDecide :
    {x : Cslib.Complexity.GraphIsomorphismInstance | twinAffineGIDecide x = true} ∈
      Cslib.Complexity.P Cslib.Complexity.encGraphIsomorphism :=
  ⟨twinAffineGIDecide, computableInPolyTime_twinAffineGIDecide, fun _ => Iff.rfl⟩

/-- **Uniform polynomial-time `WordRAM` (`Basis.standard`) decision of `twinAffineGIDecide`**
on bit-per-word input `(encGraphIsomorphism x).map Bool.toNat`, obtained from
`mem_P_twinAffineGIDecide` via `Cslib.WordRAM.mem_P_iff_uniformPolynomialTime_standard`
(`OfTuring.simProgram` multi-tape Turing machine simulation lifted to `Basis.standard`;
`0 TimeM`). -/
theorem uniformPolynomialTime_twinAffineGIDecide :
    Cslib.WordRAM.UniformPolynomialTime .standard
      {x : Cslib.Complexity.GraphIsomorphismInstance | twinAffineGIDecide x = true}
      (fun _ x => (Cslib.Complexity.encGraphIsomorphism x).map Bool.toNat)
      (fun x => (Cslib.Complexity.encGraphIsomorphism x).length) :=
  Cslib.WordRAM.mem_P_iff_uniformPolynomialTime_standard.1 mem_P_twinAffineGIDecide

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
