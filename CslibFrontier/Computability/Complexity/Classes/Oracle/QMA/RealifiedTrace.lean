/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
public import CslibFrontier.Computability.Probabilistic.Oracle
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Trace
import CslibFrontier.Computability.Circuit.Quantum.AcceptOperator
import CslibFrontier.Computability.Complexity.Classes.Oracle.QuantumPathSum
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Shared realification, trace-of-powers, and `A₀PP^A` engine for unitary-oracle `QMA`

For any real-valued unitary oracle `U : UnitaryOracle` whose well-formed queries act as signed
computational-basis monomials (`|z⟩ ↦ (±1) |z'⟩`) determined by a length-preserving action
`qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool`, every `QMA^U` verifier is
simulated on one extra qubit by Aharonov's real translation
(`Cslib.Quantum.PhaseGateCode.realCodes`, [Aharonov][Aharonov2003]) while oracle queries remain
real and leave the encoding qubit untouched.

This module provides an **intermediate oracle-independent step** (not a standalone cited endpoint;
instantiated for concrete phase and permutation oracles in `A0PPContainment.lean` and
`Collapse.lean`), factoring the shared machinery for coherent permutation oracles
(`Cslib.Quantum.languageUnitaryOracle A`) and diagonal phase oracles
(`Cslib.Quantum.languagePhaseOracle A`):

1. Realification of unitary-oracle circuits (`toRealUCodes`, `realHadamardCount`,
   `realSimulates_toRealUCodes`) and signed Feynman path-sum expansion.
2. The positive realified acceptance operator `Cslib.Quantum.realAcceptOp` on `m + 1` witness
   qubits, preserving completeness on `realEncode ψ` and soundness on all complex unit witnesses.
3. The closed-path integer trace gap `Cslib.Quantum.realTraceGap` satisfying
   `Re Tr(Q_x^d) = realTraceGap / 2^{hd}` and `c^d ≤ Re Tr(Q_x^d) ≤ 2^{m + 1} s^d`.
4. `FP^A` path-loop certification, `GapPWithOracle A` membership of `realTraceGap`, and the
   conditional containment step `QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial`
   (after [Vyalyi][Vyalyi2003], [Marriott and Watrous][MarriottWatrous2005], and
   [Aaronson and Kuperberg][AaronsonKuperberg2007]).

## Main definitions

* `Cslib.Quantum.realHadamardCount`: Hadamard count of a realified unitary-oracle circuit.
* `Cslib.Quantum.realAcceptOp`: positive realified acceptance operator on `m + 1` witness qubits.
* `Cslib.Quantum.realTraceGap`: closed-path integer trace gap `2^{hd} Re Tr(Q_x^d)`.

## Main results

* `Cslib.Quantum.isPositive_realAcceptOp`, `Cslib.Quantum.re_inner_realAcceptOp_realEncode`,
  `Cslib.Quantum.re_inner_realAcceptOp_le`: positivity, completeness, and soundness of
  `realAcceptOp`.
* `Cslib.Quantum.re_trace_realAcceptOp_pow`, `Cslib.Quantum.pow_mul_le_realTraceGap`,
  `Cslib.Quantum.realTraceGap_le`, `Cslib.Quantum.realTraceGap_nonneg`,
  `Cslib.Quantum.re_trace_realAcceptOp_pow_bounds`: trace-of-powers eigenvalue gap bounds.
* `Cslib.Complexity.realTraceGap_mem_GapPWithOracle`: `realTraceGap ∈ GapPWithOracle A`.
* `Cslib.Complexity.QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial`:
  `QMA^U ⊆ A₀PP^A` for any `FP^A`-simulable real monomial unitary oracle `U`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
* [M. Vyalyi, *QMA = PP implies that PP contains PH*][Vyalyi2003], ECCC TR03-021
-/

public section

namespace Cslib.Quantum

open Finset Matrix Module Turing.MultiTapeTM

/-! ### Realification of unitary-oracle circuits against real-valued oracles -/

/-- Number of Hadamard gates in the realified circuit obtained from `codes`: each controlled phase
gate expands to two Hadamards, each elementary Hadamard contributes one, and classical gates and
oracle queries contribute none. -/
@[expose] def realHadamardCount : UnitaryOracleCircuit → ℕ
  | [] => 0
  | .gate ⟨true, _⟩ :: gs => realHadamardCount gs + 2
  | .gate ⟨false, ⟨true, _, _⟩⟩ :: gs => realHadamardCount gs + 1
  | .gate ⟨false, ⟨false, _, _⟩⟩ :: gs => realHadamardCount gs
  | .query _ :: gs => realHadamardCount gs

private abbrev RealUInst := GateCode ⊕ UnitaryOracleQueryCode

private abbrev encRealUInst : RealUInst ↪ List Bool :=
  encSum encGateCode encUnitaryOracleQueryCode

private def realUInstToGate : RealUInst → UnitaryOracleGateCode
  | .inl g => .gate ⟨false, g⟩
  | .inr q => .query q

private def toRealUCodes (r : ℕ) (codes : UnitaryOracleCircuit) : List RealUInst :=
  codes.flatMap fun
    | .gate c => (PhaseGateCode.realCodes r c).map Sum.inl
    | .query q => [Sum.inr q]

private theorem instHadamardCount_toRealUCodes (r : ℕ) (codes : UnitaryOracleCircuit) :
    instHadamardCount Sum.getLeft? (toRealUCodes r codes) = realHadamardCount codes := by
  induction codes with
  | nil => rfl
  | cons inst rest ih =>
    cases inst with
    | gate c =>
      rw [toRealUCodes, List.flatMap_cons, instHadamardCount, List.countP_append]
      change instHadamardCount Sum.getLeft? ((PhaseGateCode.realCodes r c).map Sum.inl) +
          instHadamardCount Sum.getLeft? (toRealUCodes r rest) = _
      rw [ih]
      rcases c with ⟨_ | _, g⟩
      · rcases g with ⟨_ | _, t, cs⟩ <;>
          simp [instHadamardCount, PhaseGateCode.realCodes, realHadamardCount, Nat.add_comm]
      · rcases g with ⟨_ | _, t, cs⟩ <;>
          simp [instHadamardCount, PhaseGateCode.realCodes, PhaseGateCode.phaseCodes,
            realHadamardCount, List.countP_cons, Nat.add_comm]
    | query q =>
      rw [toRealUCodes, List.flatMap_cons, instHadamardCount, List.countP_append]
      change instHadamardCount Sum.getLeft? [Sum.inr q] +
          instHadamardCount Sum.getLeft? (toRealUCodes r rest) = _
      rw [ih]
      simp [instHadamardCount, realHadamardCount]

private theorem wellFormed_toRealUCodes {m : ℕ} {codes : UnitaryOracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed m) :
    ∀ inst ∈ toRealUCodes m codes,
      Sum.elim (GateCode.WellFormed (m + 1)) (UnitaryOracleQueryCode.WellFormed (m + 1)) inst := by
  intro inst hinst
  obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp hinst
  have hwf := hcodes c hc
  cases c with
  | gate pc =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
    have hreal := PhaseGateCode.wellFormed_toRealCodes (m := m) (gs := [pc])
      (fun c' hc' => (List.mem_singleton.mp hc') ▸ hwf)
    exact hreal g (by simpa only [PhaseGateCode.toRealCodes, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] using hg)
  | query q =>
    rw [List.mem_singleton.mp hmem]
    exact ⟨hwf.1, fun w hw => Nat.lt_succ_of_lt (hwf.2.1 w hw),
      fun c' hc' => ⟨Nat.lt_succ_of_lt (hwf.2.2 c' hc').1, (hwf.2.2 c' hc').2⟩⟩

private theorem im_inv_eq_zero {k : ℕ} (U : Gate k)
    (hU : ∀ y x, ((U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (y x : Fin k → Bool) :
    (((U⁻¹ : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0 := by
  have hinv : ((U⁻¹ : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)ᴴ := rfl
  rw [hinv, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, hU x y, neg_zero]

private theorem im_controlledGate_eq_zero {k : ℕ} (U : Gate k)
    (hU : ∀ y x, ((U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (y x : Fin (k + 1) → Bool) :
    ((Gate.controlledGate U : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y x).im = 0 := by
  rw [Gate.controlledGate_apply]
  split_ifs
  · exact Complex.zero_im
  · exact Complex.one_im
  · exact Complex.zero_im
  · exact hU _ _

private theorem query_toPlacedGate_succ {m : ℕ} (U : UnitaryOracle) (q : UnitaryOracleQueryCode)
    (hq : q.WellFormed m) (hq' : q.WellFormed (m + 1)) :
    q.toPlacedGate U hq' = (q.toPlacedGate U hq).mapWires Fin.castSuccEmb := by
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl with
  | none =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires]
    congr 1
  | some c =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, PlacedGate.mapWires]
    congr 1

private theorem realSimulates_toRealUCodes {m : ℕ} (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    {codes : UnitaryOracleCircuit} (hcodes : ∀ inst ∈ codes, inst.WellFormed m) :
    (UnitaryOracleCircuit.toCircuit (m + 1) U
      ((toRealUCodes m codes).map realUInstToGate)).RealSimulates
      (UnitaryOracleCircuit.toCircuit m U codes) := by
  rw [UnitaryOracleCircuit.toCircuit, List.filterMap_map, toRealUCodes,
    UnitaryOracleCircuit.toCircuit]
  refine Circuit.realSimulates_filterMap_flatMap fun inst hinst => ?_
  have hwf := hcodes inst hinst
  cases inst with
  | gate c =>
    have hleft :
        ((PhaseGateCode.realCodes m c).map Sum.inl).filterMap
          (UnitaryOracleGateCode.toPlacedGate? (m + 1) U ∘ realUInstToGate) =
        Circuit.ofCodes (m + 1) (PhaseGateCode.toRealCodes m [c]) := by
      simp [List.filterMap_map, Circuit.ofCodes, PhaseGateCode.toRealCodes, Function.comp_def,
        realUInstToGate, UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?]
    rw [hleft]
    exact PhaseGateCode.realSimulates_toRealCodes fun c' hc' =>
      (List.mem_singleton.mp hc') ▸ hwf
  | query q =>
    have hq : q.WellFormed m := hwf
    have hq' : q.WellFormed (m + 1) :=
      ⟨hq.1, fun w hw => Nat.lt_succ_of_lt (hq.2.1 w hw),
        fun c' hc' => ⟨Nat.lt_succ_of_lt (hq.2.2 c' hc').1, (hq.2.2 c' hc').2⟩⟩
    simp only [List.filterMap_cons, List.filterMap_nil, Function.comp_apply, realUInstToGate,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hq, dite_eq_left hq']
    rw [query_toPlacedGate_succ U q hq hq']
    refine PlacedGate.realSimulates_mapWires_castSuccEmb _ fun y x => ?_
    rcases q with ⟨inv, ctrl, wires⟩
    cases ctrl with
    | none =>
      simp only [UnitaryOracleQueryCode.toPlacedGate]
      cases inv <;> [exact hU wires.length y x; exact im_inv_eq_zero _ (hU wires.length) y x]
    | some c =>
      simp only [UnitaryOracleQueryCode.toPlacedGate]
      cases inv
      · exact im_controlledGate_eq_zero _ (hU wires.length) y x
      · exact im_controlledGate_eq_zero _ (im_inv_eq_zero _ (hU wires.length)) y x

private theorem computableInPolyTime_toRealUCodes {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → ℕ} {codes : γ → UnitaryOracleCircuit}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcodes : ComputableInPolyTime codes encIn (encList encUnitaryOracleGateCode)) :
    ComputableInPolyTime (fun c => toRealUCodes (r c) (codes c))
      encIn (encList encRealUInst) := by
  have hsum : ComputableInPolyTime
      (fun g : UnitaryOracleGateCode => match g with | .gate c => Sum.inl c | .query q => .inr q)
      encUnitaryOracleGateCode (encSum encPhaseGateCode encUnitaryOracleQueryCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  have hstep : ComputableInPolyTime
      (fun p : γ × UnitaryOracleGateCode =>
        (match p.2 with | .gate c => Sum.inl c | .query q => Sum.inr q).elim
          (fun c => (PhaseGateCode.realCodes (r p.1) c).map Sum.inl)
          (fun q => [Sum.inr q]))
      (encProd encIn encUnitaryOracleGateCode) (encList encRealUInst) := by
    refine ComputableInPolyTime.sumElimWithInput
      (hsum.comp (ComputableInPolyTime.snd _ _)) ?_ ?_
    · unfold PhaseGateCode.realCodes PhaseGateCode.phaseCodes
      fun_prop
    · fun_prop
  have hstep' : ComputableInPolyTime
      (fun p : γ × UnitaryOracleGateCode =>
        match p.2 with
        | .gate c => (PhaseGateCode.realCodes (r p.1) c).map Sum.inl
        | .query q => [Sum.inr q])
      (encProd encIn encUnitaryOracleGateCode) (encList encRealUInst) :=
    hstep.of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl
  unfold toRealUCodes
  exact ComputableInPolyTime.flatMapWith hstep' ComputableInPolyTime.id' hcodes

/-! ### Realified witness embedding, acceptance operator, and trace-of-powers bounds -/

private def realWitnessEmb (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    Fin ((V.description ℓ).witnessLength + 1) ↪ Fin ((V.description ℓ).width + 1) where
  toFun := Fin.lastCases (Fin.last (V.description ℓ).width)
    (fun i => (V.witnessQubits ℓ i).castSucc)
  inj' i j := by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j₀ hij => ?_) j
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact absurd hij.symm (Fin.castSucc_ne_last _)
    · refine Fin.lastCases (fun hij => ?_) (fun j₀ hij => ?_) j
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd hij (Fin.castSucc_ne_last _)
      · simp only [Fin.lastCases_castSucc] at hij
        exact congrArg Fin.castSucc ((V.witnessQubits ℓ).injective (Fin.castSucc_injective _ hij))

@[simp] private theorem realWitnessEmb_last (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ) :
    realWitnessEmb V ℓ (Fin.last (V.description ℓ).witnessLength) =
      Fin.last (V.description ℓ).width :=
  Fin.lastCases_last (motive := fun _ => Fin ((V.description ℓ).width + 1))

@[simp] private theorem realWitnessEmb_castSucc (V : UniformUnitaryOracleVerifierFamily) (ℓ : ℕ)
    (i : Fin (V.description ℓ).witnessLength) :
    realWitnessEmb V ℓ i.castSucc = (V.witnessQubits ℓ i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin ((V.description ℓ).width + 1)) i

private def realReg (w m : ℕ) (x u : List Bool) : List Bool :=
  x ++ u.take m ++ List.replicate (w - (x.length + m)) false ++ [u.getD m false]

private theorem ofFn_glue_realWitnessEmb (V : UniformUnitaryOracleVerifierFamily) (x : List Bool)
    (u : Fin ((V.description x.length).witnessLength + 1) → Bool) :
    List.ofFn (glue (realWitnessEmb V x.length) u
        (inputState ((V.description x.length).width + 1) x)) =
      realReg (V.description x.length).width (V.description x.length).witnessLength x
        (List.ofFn u) := by
  unfold realReg
  have hle : x.length + (V.description x.length).witnessLength ≤ (V.description x.length).width :=
    (V.wellFormed x.length).input_le
  have hlen_xm : (x ++ (List.ofFn u).take (V.description x.length).witnessLength).length =
      x.length + (V.description x.length).witnessLength := by
    simp only [List.length_append, List.length_take, List.length_ofFn]
    omega
  have hlen_prefix : (x ++ (List.ofFn u).take (V.description x.length).witnessLength ++
      List.replicate ((V.description x.length).width -
        (x.length + (V.description x.length).witnessLength)) false).length =
      (V.description x.length).width := by
    rw [List.length_append, hlen_xm, List.length_replicate]
    omega
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, hlen_prefix, List.length_singleton]
  · intro j hj₁ hj₂
    simp only [List.length_ofFn] at hj₁
    rw [List.getElem_ofFn]
    by_cases hj_last : j = (V.description x.length).width
    · subst hj_last
      rw [← show realWitnessEmb V x.length (Fin.last (V.description x.length).witnessLength) =
            ⟨(V.description x.length).width, hj₁⟩ from
            Fin.ext (by simp only [realWitnessEmb_last, Fin.val_last]),
        glue_apply_emb, List.getElem_append_right hlen_prefix.le, List.getElem_singleton,
        List.getD_ofFn_of_lt u (Nat.lt_succ_self (V.description x.length).witnessLength) false]
      rfl
    · have hjw : j < (V.description x.length).width := by omega
      have hnot (hout : j < x.length ∨ x.length + (V.description x.length).witnessLength ≤ j) :
          ∀ i : Fin ((V.description x.length).witnessLength + 1),
            realWitnessEmb V x.length i ≠ ⟨j, hj₁⟩ := fun i =>
        Fin.lastCases
          (fun h => by
            have hv := congrArg Fin.val h
            simp only [realWitnessEmb_last, Fin.val_last] at hv
            omega)
          (fun i₀ h => by
            have hv := congrArg Fin.val h
            simp only [realWitnessEmb_castSucc, Fin.val_castSucc,
              UniformUnitaryOracleVerifierFamily.witnessQubits, blockEmb_apply_val] at hv
            have hi0 := i₀.isLt
            omega) i
      rw [List.getElem_append_left (hlen_prefix.symm ▸ hjw)]
      by_cases hjx : j < x.length
      · rw [glue_of_not _ _ _ (hnot (Or.inl hjx)), inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjx, Option.getD_some,
          List.getElem_append_left (show j < _ by rw [hlen_xm]; omega),
          List.getElem_append_left hjx]
      · by_cases hjm : j < x.length + (V.description x.length).witnessLength
        · let k : Fin (V.description x.length).witnessLength := ⟨j - x.length, by omega⟩
          have hemb : realWitnessEmb V x.length (Fin.castSucc k) = ⟨j, hj₁⟩ := Fin.ext (by
            simp only [realWitnessEmb_castSucc, Fin.val_castSucc,
              UniformUnitaryOracleVerifierFamily.witnessQubits, blockEmb_apply_val, k]
            omega)
          rw [← hemb, glue_apply_emb,
            List.getElem_append_left (show j < _ by rw [hlen_xm]; omega),
            List.getElem_append_right (not_lt.mp hjx), List.getElem_take, List.getElem_ofFn]
          rfl
        · rw [glue_of_not _ _ _ (hnot (Or.inr (not_lt.mp hjm))), inputState,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hjx), Option.getD_none,
            List.getElem_append_right (show _ ≤ j by rw [hlen_xm]; omega), List.getElem_replicate]

private theorem embedState_realWitnessEmb_realEncode (V : UniformUnitaryOracleVerifierFamily)
    (x : List Bool) (ψ : Qubits (V.description x.length).witnessLength) :
    embedState (realWitnessEmb V x.length)
        (inputState ((V.description x.length).width + 1) x) (realEncode ψ) =
      realEncode (V.initialState x ψ) := by
  let w := (V.description x.length).width
  let m := (V.description x.length).witnessLength
  have hle : x.length ≤ w := Nat.le_trans (Nat.le_add_right _ _) (V.wellFormed x.length).input_le
  ext z
  rw [← Fin.snoc_init_self z]
  set y := Fin.init z
  set b := z (Fin.last w)
  rw [embedState_apply, realEncode_apply_snoc, UniformUnitaryOracleVerifierFamily.initialState,
    embedState_apply]
  have hagree :
      AgreeOff (realWitnessEmb V x.length) (Fin.snoc y b) (inputState (w + 1) x) ↔
      AgreeOff (V.witnessQubits x.length) y (inputState w x) := by
    constructor
    · intro h j hj
      have hnot : ∀ i : Fin (m + 1), realWitnessEmb V x.length i ≠ j.castSucc := by
        intro i
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · intro heq
          rw [realWitnessEmb_last] at heq
          exact Fin.castSucc_ne_last j heq.symm
        · intro heq
          rw [realWitnessEmb_castSucc] at heq
          exact hj i₀ (Fin.castSucc_injective _ heq)
      have hstep := h j.castSucc hnot
      rw [Fin.snoc_castSucc, inputState_succ hle, Fin.snoc_castSucc] at hstep
      exact hstep
    · intro h j
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · intro hnot
        have hlast := hnot (Fin.last m)
        rw [realWitnessEmb_last] at hlast
        exact absurd rfl hlast
      · intro hnot
        have hnot₀ : ∀ i : Fin m, V.witnessQubits x.length i ≠ j₀ := fun i hi =>
          hnot i.castSucc (by rw [realWitnessEmb_castSucc, hi])
        rw [Fin.snoc_castSucc, inputState_succ hle, Fin.snoc_castSucc]
        exact h j₀ hnot₀
  by_cases ha : AgreeOff (V.witnessQubits x.length) y (inputState w x)
  · rw [ite_eq_left (hagree.mpr ha), ite_eq_left ha]
    have hcomp : Fin.snoc y b ∘ realWitnessEmb V x.length =
        Fin.snoc (y ∘ V.witnessQubits x.length) b := by
      funext i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp only [Function.comp_apply, realWitnessEmb_last, Fin.snoc_last]
      · simp only [Function.comp_apply, realWitnessEmb_castSucc, Fin.snoc_castSucc]
    rw [hcomp, realEncode_apply_snoc]
  · rw [ite_eq_right (mt hagree.mp ha), ite_eq_right ha]
    cases b <;> simp

private noncomputable def realAcceptMap (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) :
    Qubits ((V.description x.length).witnessLength + 1) →ₗ[ℂ]
      EuclideanSpace ℂ (accepting ((V.description x.length).width + 1)) :=
  restrictOutcomes (accepting ((V.description x.length).width + 1)) ∘ₗ
    (Circuit.eval
      (UnitaryOracleCircuit.toCircuit ((V.description x.length).width + 1) U
        ((toRealUCodes (V.description x.length).width
          (V.description x.length).instructions).map realUInstToGate))).toLinearMap ∘ₗ
    (embedState (realWitnessEmb V x.length)
      (inputState ((V.description x.length).width + 1) x)).toLinearMap

/-- **Realified acceptance operator** `Q_x = B_x† B_x` on `m + 1` witness qubits for a uniform
unitary-oracle verifier `V` querying a real-valued unitary oracle `U` on input `x`. -/
noncomputable def realAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) :
    Qubits ((V.description x.length).witnessLength + 1) →ₗ[ℂ]
      Qubits ((V.description x.length).witnessLength + 1) :=
  (realAcceptMap V U x).adjoint ∘ₗ realAcceptMap V U x

/-- The realified acceptance operator `realAcceptOp V U x` is positive. -/
theorem isPositive_realAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) : (realAcceptOp V U x).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self _

private theorem re_inner_realAcceptOp (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool)
    (Φ : Qubits ((V.description x.length).witnessLength + 1)) :
    RCLike.re (inner ℂ Φ (realAcceptOp V U x Φ)) =
      measureProb
        (Circuit.eval
          (UnitaryOracleCircuit.toCircuit ((V.description x.length).width + 1) U
            ((toRealUCodes (V.description x.length).width
              (V.description x.length).instructions).map realUInstToGate))
          (embedState (realWitnessEmb V x.length)
            (inputState ((V.description x.length).width + 1) x) Φ))
        (accepting ((V.description x.length).width + 1)) := by
  rw [realAcceptOp, LinearMap.re_inner_adjoint_comp_self_apply, realAcceptMap]
  exact norm_restrictOutcomes_sq _ _

/-- On any real-encoded witness `realEncode ψ`, the quadratic form of `realAcceptOp V U x` equals
the acceptance probability `V.acceptProb U x ψ` whenever `U` is real-valued. -/
theorem re_inner_realAcceptOp_realEncode (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (x : List Bool) (ψ : Qubits (V.description x.length).witnessLength) :
    RCLike.re (inner ℂ (realEncode ψ) (realAcceptOp V U x (realEncode ψ))) =
      V.acceptProb U x ψ := by
  rw [re_inner_realAcceptOp, embedState_realWitnessEmb_realEncode,
    (realSimulates_toRealUCodes U hU (V.wellFormed x.length).instructions).eval_realEncode _,
    show accepting ((V.description x.length).width + 1) =
      univ.filter (fun z : Fin ((V.description x.length).width + 1) → Bool =>
        Fin.init z ∈ accepting (V.description x.length).width) from
      onesAt_succ (by simpa using (V.wellFormed x.length).width_pos),
    measureProb_realEncode]
  rfl

private theorem norm_realEncode_sq {m : ℕ} (ψ : Qubits m) :
    ‖realEncode ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [← measureProb_univ, ← measureProb_univ]
  have huniv : (univ : Finset (Fin (m + 1) → Bool)) =
      univ.filter (fun z : Fin (m + 1) → Bool => Fin.init z ∈ (univ : Finset (Fin m → Bool))) := by
    simp
  rw [huniv, measureProb_realEncode]

private theorem norm_realEncode {m : ℕ} (ψ : Qubits m) : ‖realEncode ψ‖ = ‖ψ‖ := by
  have hsq := norm_realEncode_sq ψ
  nlinarith [norm_nonneg (realEncode ψ), norm_nonneg ψ]

private theorem measureProb_realEncode_add_I_smul {m : ℕ} (u v : Qubits m)
    (S : Finset (Fin m → Bool)) :
    measureProb (realEncode u + Complex.I • realEncode v)
        (univ.filter fun z : Fin (m + 1) → Bool => Fin.init z ∈ S) =
      measureProb u S + measureProb v S := by
  rw [← measureProb_realEncode u S, ← measureProb_realEncode v S]
  unfold measureProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    realEncode_apply]
  cases z (Fin.last m)
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [↓reduceIte, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

private theorem acceptProb_le_mul_norm_sq (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) {s : ℝ}
    (hs : ∀ φ : Qubits (V.description x.length).witnessLength,
      ‖φ‖ = 1 → V.acceptProb U x φ ≤ s)
    (ψ : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x ψ ≤ s * ‖ψ‖ ^ 2 := by
  by_cases h0 : ψ = 0
  · subst h0
    simp [UniformUnitaryOracleVerifierFamily.acceptProb, UniformUnitaryOracleVerifierFamily.run,
      measureProb]
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
    let φ : Qubits (V.description x.length).witnessLength := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    have hφ : ‖φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hrun_eq : V.run U x ψ = (‖ψ‖ : ℂ) • V.run U x φ := by
      conv_lhs =>
        rw [show ψ = (‖ψ‖ : ℂ) • φ by
          simp only [φ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
            Complex.ofReal_one, one_smul]]
      simp only [UniformUnitaryOracleVerifierFamily.run, map_smul]
    have hprob_eq : V.acceptProb U x ψ = ‖ψ‖ ^ 2 * V.acceptProb U x φ := by
      simp only [UniformUnitaryOracleVerifierFamily.acceptProb, hrun_eq, measureProb,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hpos.le, mul_pow, ← Finset.mul_sum]
    rw [hprob_eq, mul_comm s]
    exact mul_le_mul_of_nonneg_left (hs φ hφ) (sq_nonneg _)

/-- Soundness lifts from `m`-qubit witnesses to every unit state on the `(m + 1)`-qubit realified
witness space by decomposing `Φ = realEncode ψR + i • realEncode ψI`. -/
theorem re_inner_realAcceptOp_le (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (x : List Bool) {s : ℝ}
    (hs : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ s)
    (Φ : Qubits ((V.description x.length).witnessLength + 1)) (hΦ : ‖Φ‖ = 1) :
    RCLike.re (inner ℂ Φ (realAcceptOp V U x Φ)) ≤ s := by
  let m := (V.description x.length).witnessLength
  let w := (V.description x.length).width
  let ψR : Qubits m := WithLp.toLp 2 fun y =>
    ⟨(Φ.ofLp (Fin.snoc y false)).re, (Φ.ofLp (Fin.snoc y true)).re⟩
  let ψI : Qubits m := WithLp.toLp 2 fun y =>
    ⟨(Φ.ofLp (Fin.snoc y false)).im, (Φ.ofLp (Fin.snoc y true)).im⟩
  have hΦ_eq : Φ = realEncode ψR + Complex.I • realEncode ψI := by
    ext z
    rw [← Fin.snoc_init_self z]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      realEncode_apply_snoc]
    cases z (Fin.last m) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, ψR, ψI]; rw [mul_comm Complex.I];
       exact (Complex.re_add_im _).symm)
  have hnorm_sum : ‖ψR‖ ^ 2 + ‖ψI‖ ^ 2 = 1 := by
    have h1 : ‖Φ‖ ^ 2 = 1 := by rw [hΦ, one_pow]
    rw [← h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_bitString_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ψR, ψI, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [re_inner_realAcceptOp, hΦ_eq, map_add, map_smul, map_add, map_smul,
    embedState_realWitnessEmb_realEncode, embedState_realWitnessEmb_realEncode,
    (realSimulates_toRealUCodes U hU (V.wellFormed x.length).instructions).eval_realEncode _,
    (realSimulates_toRealUCodes U hU (V.wellFormed x.length).instructions).eval_realEncode _,
    show accepting (w + 1) =
      univ.filter (fun z : Fin (w + 1) → Bool => Fin.init z ∈ accepting w) from
      onesAt_succ (by simpa using (V.wellFormed x.length).width_pos),
    measureProb_realEncode_add_I_smul]
  have hR := acceptProb_le_mul_norm_sq V U x hs ψR
  have hI := acceptProb_le_mul_norm_sq V U x hs ψI
  calc V.acceptProb U x ψR + V.acceptProb U x ψI
      ≤ s * ‖ψR‖ ^ 2 + s * ‖ψI‖ ^ 2 := add_le_add hR hI
    _ = s * (‖ψR‖ ^ 2 + ‖ψI‖ ^ 2) := by ring
    _ = s := by rw [hnorm_sum, mul_one]

private theorem inner_ket_realAcceptOp_ket (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) (u v : Fin ((V.description x.length).witnessLength + 1) → Bool) :
    inner ℂ (ket u) (realAcceptOp V U x (ket v)) =
      (instOnesPairGap Sum.getLeft? (Sum.elim (fun _ s => (s, false)) qAction) [0]
          (toRealUCodes (V.description x.length).width (V.description x.length).instructions)
          (realReg (V.description x.length).width (V.description x.length).witnessLength x
            (List.ofFn u))
          (realReg (V.description x.length).width (V.description x.length).witnessLength x
            (List.ofFn v)) : ℂ) /
        2 ^ realHadamardCount (V.description x.length).instructions := by
  have hmap (z : Fin ((V.description x.length).witnessLength + 1) → Bool) :
      realAcceptMap V U x (ket z) =
        restrictOutcomes (accepting ((V.description x.length).width + 1))
          (Circuit.run
            ((toRealUCodes (V.description x.length).width
              (V.description x.length).instructions).filterMap
              (UnitaryOracleGateCode.toPlacedGate? ((V.description x.length).width + 1) U ∘
                realUInstToGate))
            (glue (realWitnessEmb V x.length) z
              (inputState ((V.description x.length).width + 1) x))) := by
    change restrictOutcomes _ (Circuit.eval _ (embedState _ _ (ket z))) = _
    rw [embedState_ket, UnitaryOracleCircuit.toCircuit, List.filterMap_map]
    rfl
  rw [realAcceptOp, LinearMap.comp_apply, LinearMap.adjoint_inner_right, hmap, hmap,
    inner_restrictOutcomes, accepting,
    sum_onesAt_star_run_inst_mul_run (asGate := Sum.getLeft?)
      (instWf := Sum.elim (GateCode.WellFormed _) (UnitaryOracleQueryCode.WellFormed _))
      (Sum.elim (fun _ s => (s, false)) qAction)
      (fun inst g hg hwf => by
        rcases inst with g' | q
        · simp only [Sum.getLeft?_inl, Option.some.injEq] at hg
          subst hg
          exact ⟨hwf, rfl⟩
        · simp at hg)
      (fun inst hnone hwf => by
        rcases inst with g | q
        · simp at hnone
        · have hq : q.WellFormed ((V.description x.length).width + 1) := hwf
          exact ⟨q.toPlacedGate U hq,
            by simp [realUInstToGate, UnitaryOracleGateCode.toPlacedGate?, hq],
            fun z => hqEval q hq z⟩)
      [0] _ (wellFormed_toRealUCodes (V.wellFormed x.length).instructions),
    ofFn_glue_realWitnessEmb, ofFn_glue_realWitnessEmb, instHadamardCount_toRealUCodes]

/-- **Closed-path trace gap** of a realified unitary-oracle verifier `V` with monomial query action
`qAction` on input `x` and exponent `d`: the integer `2^{hd} Re Tr(Q_x^d)` computed as a sum over
closed paths of length `d` through `(m + 1)`-bit realified witness strings of products of pair
gaps. -/
noncomputable def realTraceGap
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (V : UniformUnitaryOracleVerifierFamily) (x : List Bool) (d : ℕ) : ℤ :=
  ∑ p : Fin (d + 1) → Fin ((V.description x.length).witnessLength + 1) → Bool,
    if p 0 = p (Fin.last d) then
      ∏ i : Fin d, instOnesPairGap Sum.getLeft? (Sum.elim (fun _ s => (s, false)) qAction) [0]
        (toRealUCodes (V.description x.length).width (V.description x.length).instructions)
        (realReg (V.description x.length).width (V.description x.length).witnessLength x
          (List.ofFn (p i.castSucc)))
        (realReg (V.description x.length).width (V.description x.length).witnessLength x
          (List.ofFn (p i.succ)))
    else 0

/-- **`Re Tr(Q_x^d) = realTraceGap qAction V x d / 2^{hd}`**: exact trace-of-powers identity for
any real monomial unitary oracle `U`. -/
theorem re_trace_realAcceptOp_pow (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (_hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) (d : ℕ) :
    RCLike.re (LinearMap.trace ℂ _ (realAcceptOp V U x ^ d)) =
      (realTraceGap qAction V x d : ℝ) /
        2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
  have htr :
      LinearMap.trace ℂ _ (realAcceptOp V U x ^ d) =
        (realTraceGap qAction V x d : ℂ) /
          2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
    rw [LinearMap.trace_pow_eq_sum (EuclideanSpace.basisFun _ ℂ), realTraceGap, Int.cast_sum,
      sum_div]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [Int.cast_prod, pow_mul,
        ← Fin.prod_const d ((2 : ℂ) ^ realHadamardCount (V.description x.length).instructions),
        ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
      exact inner_ket_realAcceptOp_ket V U qAction hqEval x _ _
    · simp
  rw [htr]
  simpa using Complex.ofReal_re ((realTraceGap qAction V x d : ℝ) /
    2 ^ (realHadamardCount (V.description x.length).instructions * d))

/-- **Completeness trace-power bound**: if some unit witness is accepted with probability at least
`c ≥ 0`, then `c^d * 2^{hd} ≤ realTraceGap qAction V x d`. -/
theorem pow_mul_le_realTraceGap (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) {c : ℝ} (hc : 0 ≤ c)
    (h : ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb U x ψ) (d : ℕ) :
    c ^ d * 2 ^ (realHadamardCount (V.description x.length).instructions * d) ≤
      realTraceGap qAction V x d := by
  obtain ⟨ψ, hψ, hcψ⟩ := h
  have hΦ : ‖realEncode ψ‖ = 1 := (norm_realEncode ψ).trans hψ
  have hle : c ≤ RCLike.re (inner ℂ (realEncode ψ) (realAcceptOp V U x (realEncode ψ))) := by
    rwa [re_inner_realAcceptOp_realEncode V U hU]
  have hpow := (isPositive_realAcceptOp V U x).pow_le_re_trace_pow hΦ hc hle d
  rwa [re_trace_realAcceptOp_pow V U qAction hqLen hqEval, le_div_iff₀ (by positivity)] at hpow

/-- **Soundness trace-power bound**: if every unit witness is accepted with probability at most `s`,
then `realTraceGap qAction V x d ≤ 2^{m + 1} * s^d * 2^{hd}`. -/
theorem realTraceGap_le (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) {s : ℝ}
    (h : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ s) (d : ℕ) :
    (realTraceGap qAction V x d : ℝ) ≤
      2 ^ ((V.description x.length).witnessLength + 1) * s ^ d *
        2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
  have hpow := (isPositive_realAcceptOp V U x).re_trace_pow_le
    (fun Φ hΦ => re_inner_realAcceptOp_le V U hU x h Φ hΦ) d
  rwa [re_trace_realAcceptOp_pow V U qAction hqLen hqEval, div_le_iff₀ (by positivity),
    finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hpow

/-- **Nonnegativity of `realTraceGap`**: since `realAcceptOp V U x` is positive, every power has
nonnegative integer trace gap. -/
theorem realTraceGap_nonneg (V : UniformUnitaryOracleVerifierFamily) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) (d : ℕ) :
    0 ≤ realTraceGap qAction V x d := by
  have hlow := pow_mul_le_realTraceGap V U hU qAction hqLen hqEval x (c := 0) le_rfl
    ⟨ket 0, norm_ket _, V.acceptProb_nonneg _ _ _⟩ d
  have hnn : (0 : ℝ) ≤ realTraceGap qAction V x d :=
    (mul_nonneg (pow_nonneg le_rfl _) (by positivity)).trans hlow
  exact_mod_cast hnn

/-- **Two-sided trace-of-powers eigenvalue gap** for any real monomial unitary oracle on a finite
instance `x`: if some unit witness achieves acceptance probability `≥ c ≥ 0` and every unit witness
achieves acceptance probability `≤ s`, then `c^d ≤ Re Tr(Q_x^d) ≤ 2^{m + 1} s^d`. -/
theorem re_trace_realAcceptOp_pow_bounds (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (x : List Bool) {c s : ℝ} (hc : 0 ≤ c)
    (hcomp : ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb U x ψ)
    (hsound : ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ s) (d : ℕ) :
    c ^ d ≤ RCLike.re (LinearMap.trace ℂ _ (realAcceptOp V U x ^ d)) ∧
      RCLike.re (LinearMap.trace ℂ _ (realAcceptOp V U x ^ d)) ≤
        2 ^ ((V.description x.length).witnessLength + 1) * s ^ d := by
  have hden : (0 : ℝ) < 2 ^ (realHadamardCount (V.description x.length).instructions * d) := by
    positivity
  rw [re_trace_realAcceptOp_pow V U qAction hqLen hqEval, le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨pow_mul_le_realTraceGap V U hU qAction hqLen hqEval x hc hcomp d,
    realTraceGap_le V U hU qAction hqLen hqEval x hsound d⟩

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Probability Quantum _root_.Turing.MultiTapeTM

/-! ### Shared `GapP^A` trace-gap membership -/

private theorem computableInPolyTime_realHadamardCount_verifier {α : Type} {enc : α ↪ List Bool}
    (V : UniformUnitaryOracleVerifierFamily) :
    ComputableInPolyTime
      (fun a : α => realHadamardCount (V.description (enc a).length).instructions)
      enc encUnary := by
  open scoped UnitaryOracleCircuitDescription in
  have hdesc : ComputableInPolyTime (fun a : α => V.description (enc a).length)
      enc encUnitaryOracleCircuitDescription :=
    V.computableInPolyTime_description.comp (ComputableInPolyTime.encoding_length enc)
  have hW : ComputableInPolyTime (fun a : α => (V.description (enc a).length).width)
      enc encUnary := by fun_prop
  have hgs : ComputableInPolyTime
      (fun a : α => toRealUCodes (V.description (enc a).length).width
        (V.description (enc a).length).instructions)
      enc (encList encRealUInst) :=
    computableInPolyTime_toRealUCodes hW (by fun_prop)
  simpa only [instHadamardCount_toRealUCodes] using
    computableInPolyTime_instHadamardCount (ComputableInPolyTime.sumGetLeft? .id') hgs

/-- **The closed-path trace gap of any `FP^A`-simulable real monomial unitary-oracle verifier is in
`GapPWithOracle A`** for every polynomial-time unary exponent `d`. -/
theorem realTraceGap_mem_GapPWithOracle {α : Type} {enc : α ↪ List Bool}
    (A : Set (List Bool)) (V : UniformUnitaryOracleVerifierFamily)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_ppt : IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits)
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ q s res,
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (q, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    (fun a => realTraceGap qAction V (enc a) (d a)) ∈ GapPWithOracle A enc := by
  open scoped UnitaryOracleCircuitDescription in
  have hdesc : ComputableInPolyTime (fun a : α => V.description (enc a).length)
      enc encUnitaryOracleCircuitDescription :=
    V.computableInPolyTime_description.comp (ComputableInPolyTime.encoding_length enc)
  let W : α → ℕ := fun a => (V.description (enc a).length).width
  let m : α → ℕ := fun a => (V.description (enc a).length).witnessLength
  let gs : α → List RealUInst := fun a =>
    toRealUCodes (W a) (V.description (enc a).length).instructions
  have hW : ComputableInPolyTime W enc encUnary := by dsimp only [W]; fun_prop
  have hm : ComputableInPolyTime m enc encUnary := by dsimp only [m]; fun_prop
  have hgs : ComputableInPolyTime gs enc (encList encRealUInst) :=
    computableInPolyTime_toRealUCodes hW (by fun_prop)
  -- Step 1: pair gap as a `GapPWithOracle A` function on `((α × List Bool) × ℕ)`
  let encIdx := encProd (encProd enc encBits) encUnary
  let reg : (α × List Bool) × ℕ → List Bool := fun x =>
    realReg (W x.1.1) (m x.1.1) (enc x.1.1) (BitString.listBlock (m x.1.1 + 1) x.1.2 x.2)
  have hreg : ComputableInPolyTime reg encIdx encBits := by
    dsimp only [reg, realReg, BitString.listBlock]
    fun_prop
  let reg' : (α × List Bool) × ℕ → List Bool := fun x => reg (x.1, x.2 + 1)
  have hreg' : ComputableInPolyTime reg' encIdx encBits := hreg.comp (by fun_prop)
  let defaultQ : UnitaryOracleQueryCode := ⟨false, none, []⟩
  have hpairGap :
      (fun x : (α × List Bool) × ℕ =>
        instOnesPairGap Sum.getLeft? (Sum.elim (fun _ s => (s, false)) qAction) [0]
          (gs x.1.1) (reg x) (reg' x)) ∈
      GapPWithOracle A encIdx :=
    instOnesPairGap_mem_GapPWithOracle (encInst := encRealUInst) A Sum.getLeft?
      (fun _ => Sum.elim (fun _ s => (s, false)) qAction)
      (fun p => qProg (p.2.1.getRight?.getD defaultQ, p.2.2))
      (by polytime)
      (hqProg_ppt.preprocess (by polytime))
      (fun _ inst s res hnone hres => by
        rcases inst with g | q
        · simp at hnone
        · exact hqProg_len q s res hres)
      (fun _ inst s hnone => by
        rcases inst with g | q
        · simp at hnone
        · exact hqProg_interp q s)
      (by polytime)
      hreg hreg'
  -- Step 2: product over `d` steps and sum over closed paths of `(d + 1) * (m + 1)` bits
  have hprod := GapPWithOracle.prod_range_mem hpairGap
    (r := fun x : α × List Bool => d x.1) (by fun_prop)
  let closed : α × List Bool → Bool := fun x =>
    decide (BitString.listBlock (m x.1 + 1) x.2 0 = BitString.listBlock (m x.1 + 1) x.2 (d x.1))
  have hclosed : ComputableInPolyTime closed (encProd enc encBits) encBool := by
    dsimp only [closed, BitString.listBlock]
    fun_prop
  have hsum := GapPWithOracle.sum_bits_mem
    (GapPWithOracle.ite_mem hclosed hprod GapPWithOracle.zero_mem)
    (r := fun a => (d a + 1) * (m a + 1)) (by fun_prop)
  convert hsum using 2 with a
  rw [realTraceGap]
  refine (Fintype.sum_equiv BitString.blocksEquiv _ _ fun w => ?_).symm
  have hblock (i : ℕ) (hi : i < d a + 1) :
      BitString.listBlock (m a + 1) (List.ofFn w) i = List.ofFn (BitString.block w ⟨i, hi⟩) :=
    BitString.listBlock_ofFn w ⟨i, hi⟩
  rw [BitString.blocksEquiv_apply]
  refine if_congr ?_ ?_ rfl
  · change decide (_ = _) = true ↔ _
    rw [decide_eq_true_iff, hblock 0 (by omega), hblock (d a) (by omega), List.ofFn_inj]
    exact Iff.rfl
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [gs, reg, reg']
    rw [hblock i (Nat.lt_succ_of_lt i.isLt), hblock (i + 1) (Nat.succ_lt_succ i.isLt)]
    rfl

/-! ### Bernoulli separation and `QMA^U ⊆ A₀PP^A` -/

/-- Intermediate oracle-independent step (not a standalone cited endpoint; instantiated in
`A0PPContainment.lean` and `Collapse.lean`): **`QMA^U ⊆ A₀PP^A`** for any caller-supplied
`FP^A`-simulable real monomial unitary oracle `U`. With realified witness width `m + 1` and trace
exponent `J = 2 (m + 2)`, setting `g₀ = 6^J · realTraceGap` and `T₀ = (3 · 2^h)^J` gives `T₀ < g₀`
on yes-instances (`c = 2 / 3`) and `0 ≤ g₀ ∧ 2 g₀ ≤ T₀` on no-instances (`s = 1 / 3`). Doubling to
`g = g₀ + g₀` and `T = 2 T₀ + 1` satisfies both strict inequalities of `A0PPWithOracle A`. -/
theorem QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial {α : Type}
    (A : Set (List Bool)) (U : UnitaryOracle)
    (hU : ∀ k y x, ((U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0)
    (qAction : UnitaryOracleQueryCode → List Bool → List Bool × Bool)
    (hqLen : ∀ q s, (qAction q s).1.length = s.length)
    (hqEval : ∀ {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (z : Fin k → Bool),
      ∃ z' : Fin k → Bool, List.ofFn z' = (qAction q (List.ofFn z)).1 ∧
        (q.toPlacedGate U hq).eval (ket z) =
          (if (qAction q (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')
    (qProg : UnitaryOracleQueryCode × List Bool → WordQueryComp Unit (List Bool × Bool))
    (hqProg_ppt : IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits)
      (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (qProg p)))
    (hqProg_len : ∀ q s res,
      res ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (qProg (q, s))) →
        res.1.length ≤ s.length)
    (hqProg_interp : ∀ q s,
      OracleComp.interpret (m := Id) (languageOracle A) (qProg (q, s)) = qAction q s)
    (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle U enc ⊆ A0PPWithOracle A enc := by
  rintro L ⟨V, hV⟩
  open scoped UnitaryOracleCircuitDescription in
  have hdesc : ComputableInPolyTime (fun a : α => V.description (enc a).length)
      enc encUnitaryOracleCircuitDescription :=
    V.computableInPolyTime_description.comp (ComputableInPolyTime.encoding_length enc)
  let m : α → ℕ := fun a => (V.description (enc a).length).witnessLength
  let h : α → ℕ := fun a => realHadamardCount (V.description (enc a).length).instructions
  let J : α → ℕ := fun a => 2 * (m a + 2)
  have hm : ComputableInPolyTime m enc encUnary := by dsimp only [m]; fun_prop
  have hh : ComputableInPolyTime h enc encUnary :=
    computableInPolyTime_realHadamardCount_verifier (enc := enc) V
  have hJ : ComputableInPolyTime J enc encUnary := by dsimp only [J]; fun_prop
  let g₀ : α → ℤ := fun a => (6 : ℤ) ^ J a * realTraceGap qAction V (enc a) (J a)
  let T₀ : α → ℤ := fun a => ((3 : ℤ) * 2 ^ h a) ^ J a
  have h6J : ComputableInPolyTime (fun a : α => (6 : ℤ) ^ J a) enc encIntBin := by fun_prop
  have hT₀ : ComputableInPolyTime T₀ enc encIntBin := by dsimp only [T₀]; fun_prop
  have hg₀ : g₀ ∈ GapPWithOracle A enc :=
    GapPWithOracle.mul_mem
      (mem_GapPWithOracle_of_polyTime (h6J.computableInPolyTimeWithOracle A))
      (realTraceGap_mem_GapPWithOracle A V qAction qProg hqProg_ppt hqProg_len hqProg_interp hJ)
  have hT : ComputableInPolyTime (fun a => 2 * T₀ a + 1) enc encIntBin := by fun_prop
  refine ⟨g₀ + g₀, GapPWithOracle.add_mem hg₀ hg₀, fun a => 2 * T₀ a + 1,
    hT.computableInPolyTimeWithOracle A, fun a => ?_⟩
  have hTr : (T₀ a : ℝ) = (3 : ℝ) ^ J a * 2 ^ (h a * J a) := by
    simp only [T₀]
    push_cast
    rw [mul_pow, ← pow_mul]
  have hJpos : J a ≠ 0 := by dsimp only [J]; omega
  change (a ∈ L → 2 * T₀ a + 1 < g₀ a + g₀ a) ∧
    (a ∉ L → 0 ≤ g₀ a + g₀ a ∧ 2 * (g₀ a + g₀ a) < 2 * T₀ a + 1)
  constructor
  · intro ha
    have hlow := pow_mul_le_realTraceGap V U hU qAction hqLen hqEval (enc a)
      (by norm_num : (0 : ℝ) ≤ 2 / 3) ((hV a).1 ha) (J a)
    have hlt : (3 : ℝ) ^ J a < ((2 / 3 : ℝ) * 6) ^ J a :=
      pow_lt_pow_left₀ (by norm_num) (by positivity) hJpos
    rw [mul_pow] at hlt
    have hreal : (T₀ a : ℝ) < (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a) := by
      rw [hTr]
      calc (3 : ℝ) ^ J a * 2 ^ (h a * J a)
          < (2 / 3 : ℝ) ^ J a * (6 : ℝ) ^ J a * 2 ^ (h a * J a) := by gcongr
        _ = (6 : ℝ) ^ J a * ((2 / 3 : ℝ) ^ J a * 2 ^ (h a * J a)) := by ring
        _ ≤ (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    have hgt : T₀ a < g₀ a := by exact_mod_cast hreal
    omega
  · intro hna
    have hup := realTraceGap_le V U hU qAction hqLen hqEval (enc a) ((hV a).2 hna) (J a)
    have hbern : (2 : ℝ) ^ (m a + 1 + 1) * (2 : ℝ) ^ (2 * (m a + 1 + 1)) ≤
        ((2 : ℝ) + 1) ^ (2 * (m a + 1 + 1)) :=
      Real.two_pow_mul_pow_le (B := 2) (by omega) (m a + 1)
    have hreal : 2 * (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a) ≤ (T₀ a : ℝ) := by
      rw [hTr]
      calc 2 * (6 : ℝ) ^ J a * realTraceGap qAction V (enc a) (J a)
          ≤ 2 * (6 : ℝ) ^ J a *
              (2 ^ (m a + 1) * (1 / 3 : ℝ) ^ J a * 2 ^ (h a * J a)) := by gcongr
        _ = 2 ^ (m a + 1 + 1) * ((1 / 3 : ℝ) * 6) ^ J a * 2 ^ (h a * J a) := by
            rw [mul_pow]; ring
        _ = 2 ^ (m a + 1 + 1) * (2 : ℝ) ^ J a * 2 ^ (h a * J a) := by norm_num
        _ ≤ (3 : ℝ) ^ J a * 2 ^ (h a * J a) := by
            have h3 : (2 : ℝ) ^ (m a + 1 + 1) * (2 : ℝ) ^ J a ≤ (3 : ℝ) ^ J a := by
              simpa only [J, show m a + 2 = m a + 1 + 1 from rfl,
                show (2 : ℝ) + 1 = 3 by norm_num] using hbern
            gcongr
    have hle : 2 * g₀ a ≤ T₀ a := by
      have hreal' :
          (2 * ((6 : ℤ) ^ J a * realTraceGap qAction V (enc a) (J a)) : ℝ) ≤ (T₀ a : ℝ) := by
        cast_linarith
      exact_mod_cast hreal'
    have hg₀_nonneg : 0 ≤ g₀ a :=
      mul_nonneg (pow_nonneg (by decide) _)
        (realTraceGap_nonneg V U hU qAction hqLen hqEval (enc a) (J a))
    omega

end Cslib.Complexity
