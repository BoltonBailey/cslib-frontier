/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonStep
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform quantum oracle circuit deciding Simon's decision language

When every slice `n ≥ 1` of `B : Set (List Bool)` satisfies `Cslib.QueryComplexity.SimonPromise`
(`Cslib.Complexity.IsSimonOracle B`), the unary decision language `Cslib.Complexity.simonLanguage B`
lies in `Cslib.Complexity.BQPWithOracle B encBits`
(`Cslib.Complexity.simonLanguage_mem_BQPWithOracle`).

On input `x` of length `ℓ`, one uniform oracle circuit family runs `(ℓ + 2)` parallel Simon rounds
side by side via `hadamardCodes` and `simonStepCodes`, applies a second `hadamardCodes` layer, and
compiles `1 ≤ ℓ ∧ x.all id ∧ (kernelVecBits ℓ (listRows (ℓ + 2) ℓ xs)).any id` (reusing
`Cslib.AffineDisperser.Li.kernelVecBits` for polynomial-time `𝔽₂` Gaussian elimination) into
reversible classical gates, matching the acceptance probability of `Cslib.Quantum.simonAlg`
(`simonAlg_spec`).

## Main results

* `Cslib.Complexity.simonLanguage_mem_BQPWithOracle`: `IsSimonOracle B → simonLanguage B ∈ BQP^B`.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
-/

public section

namespace Cslib.Complexity

open Finset Quantum Quantum.GateCode _root_.Turing _root_.Turing.MultiTapeTM Circuits
  Circuits.Boolean AffineDisperser.Li

/-! ### `𝔽₂` kernel test via `AffineDisperser.Li.kernelVecBits` -/

private def simonHasKernel (m n : ℕ) (bits : List Bool) : Bool :=
  (kernelVecBits n (BitString.listRows m n bits)).any id

private theorem simonHasKernel_ofFn_iff {m n : ℕ} (zs : Fin m × Fin n → Bool) :
    simonHasKernel m n (List.ofFn (zs ∘ finProdFinEquiv.symm)) = true ↔
      ∃ s : Fin n → Bool, s ≠ 0 ∧ ∀ r : Fin m, Function.curry zs r ⬝ᵥ s = false := by
  have hM_eq : BitString.listRows m n (List.ofFn (zs ∘ finProdFinEquiv.symm)) =
      List.ofFn fun r : Fin m => List.ofFn (Function.curry zs r) := by
    rw [BitString.listRows_ofFn]
    exact List.ofFn_inj.mpr (funext fun r => List.ofFn_inj.mpr (funext fun j => by
      simp [BitString.block]))
  set M := BitString.listRows m n (List.ofFn (zs ∘ finProdFinEquiv.symm))
  have hmul (v : Fin n → ZMod 2) (r : Fin m) :
      Matrix.mulVec (rowsToZModMatrix m n M) v r =
        BitString.bitEquiv.symm (Function.curry zs r ⬝ᵥ fun j => BitString.bitEquiv (v j)) := by
    simp [Matrix.mulVec, dotProduct, map_sum, rowsToZModMatrix, BitString.bitsToZMod, M, hM_eq,
      List.getD_eq_getElem?_getD]
  constructor
  · intro htrue
    set v := BitString.bitsToZMod n (kernelVecBits n M)
    have hv_ne : v ≠ 0 := fun hv0 => Bool.false_ne_true
      (((bitsToZModVec_eq_zero_iff (length_kernelVecBits n M)).mp hv0).symm.trans htrue)
    exact ⟨fun j => BitString.bitEquiv (v j),
      fun hs0 => hv_ne (funext fun j => by
        simpa [BitString.bitEquiv_symm_false] using
          congrArg BitString.bitEquiv.symm (congrFun hs0 j)),
      fun r => BitString.bitEquiv.symm.injective (by
        simpa [hmul, BitString.bitEquiv_symm_false] using
          congrFun (mulVec_kernelVecBits (r := m) (n := n) M (by simp [M, hM_eq])
            (by simp [M, hM_eq])) r)⟩
  · rintro ⟨s, hs_ne, hortho⟩
    exact kernelVecBits_any_of_exists (r := m) (n := n) M (by simp [M, hM_eq]) (by simp [M, hM_eq])
      ⟨fun j => BitString.bitEquiv.symm (s j),
        fun hv0 => hs_ne (funext fun j => BitString.bitEquiv.symm.injective (by
          simpa [BitString.bitEquiv_symm_false] using congrFun hv0 j)),
        funext fun r => by simp [hmul, hortho r, BitString.bitEquiv_symm_false]⟩

private theorem computableInPolyTime_simonHasKernel :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => simonHasKernel x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary encUnary) encBits) encBool := by
  have _ := ComputableInPolyTime.bitsRowsWithInput
    (input := encProd (encProd encUnary encUnary) encBits)
    (count := fun x => x.1.1) (width := fun x => x.1.2) (word := fun x => x.2)
    (by polytime) (by polytime) (by polytime)
  have _ := computableInPolyTime_kernelVecBits
  polytime [simonHasKernel]

/-! ### Uniform Simon oracle circuit construction -/

private def simonInW (ℓ : ℕ) : ℕ := ℓ + (ℓ + 2) * ℓ

private def simonPostFn : ℕ × List Bool → List Bool := fun ⟨ℓ, w⟩ =>
  [decide (1 ≤ ℓ) && (w.take ℓ).all id &&
    simonHasKernel (ℓ + 2) ℓ ((w.drop ℓ).take ((ℓ + 2) * ℓ))]

private theorem computableInPolyTime_simonPostFn :
    ComputableInPolyTime simonPostFn (encProd encUnary encBits) encBits := by
  have _ := computableInPolyTime_simonHasKernel
  polytime [simonPostFn]

private def simonXBase (n ℓ : ℕ) : ℕ := 2 * n + 2 * ℓ + 2

private def simonYsBase (postGates : ℕ → ℕ) (n ℓ : ℕ) : ℕ :=
  simonXBase n ℓ + simonInW ℓ + postGates ℓ + 1

private def simonTotalW (postGates : ℕ → ℕ) (n ℓ : ℕ) : ℕ :=
  simonYsBase postGates n ℓ + (ℓ + 2) * ℓ

private def simonQueryPairs (ℓ : ℕ) : List (ℕ × ℕ) :=
  (List.range (ℓ + 2)).flatMap fun r => (List.range ℓ).map fun j => (r, j)

private def simonQueryInsts (postGates : ℕ → ℕ) (n ℓ : ℕ) : OracleCircuit :=
  (simonQueryPairs ℓ).flatMap fun rj =>
    simonStepCodes ℓ (simonXBase n ℓ + ℓ) (simonYsBase postGates n ℓ) rj.1 rj.2

private def simonCircuitDesc
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ) (n ℓ : ℕ) : OracleCircuitDescription :=
  { width := simonTotalW postGates n ℓ
    queryWidth := 2 * ℓ + 1
    responseWidth := 1
    quantumInputWidth := 0
    outputWidth := 1
    instructions :=
      ((moveInputCodes (simonXBase n ℓ) ℓ ++
        hadamardCodes (simonXBase n ℓ + ℓ) ((ℓ + 2) * ℓ)).map
        fun g => OracleGateCode.gate ⟨false, g⟩) ++
      simonQueryInsts postGates n ℓ ++
      ((hadamardCodes (simonXBase n ℓ + ℓ) ((ℓ + 2) * ℓ) ++
        compileBoolBitCodes (simonInW ℓ) (simonXBase n ℓ) (postCircuits ℓ).code).map
        fun g => OracleGateCode.gate ⟨false, g⟩) }

private theorem computableInPolyTime_simonCircuitDesc
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ)
    (hpostCode : ComputableInPolyTime (fun ℓ => (postCircuits ℓ).code) encUnary encCode)
    (hpostGates : ComputableInPolyTime postGates encUnary encUnary) :
    ComputableInPolyTime
      (fun sz : OracleInputSize =>
        simonCircuitDesc postCircuits postGates sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encOracleCircuitDescription := by
  open scoped OracleInputSize in
  have hℓ : ComputableInPolyTime OracleInputSize.classicalInputLength
      encOracleInputSize encUnary := by polytime
  have hxB : ComputableInPolyTime
      (fun sz : OracleInputSize => simonXBase sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by polytime [simonXBase]
  have hhad := computableInPolyTime_hadamardCodes
    (o := fun sz : OracleInputSize =>
      simonXBase sz.securityParameter sz.classicalInputLength + sz.classicalInputLength)
    (p := fun sz : OracleInputSize => (sz.classicalInputLength + 2) * sz.classicalInputLength)
    (by polytime [simonXBase]) (by polytime)
  exact encOracleCircuitDescription_mk_polyTime
    (by polytime [simonTotalW, simonYsBase, simonXBase, simonInW])
    (by polytime) (.const 1) (.const 0) (.const 1)
    (((computableInPolyTime_toOracleGates
        ((computableInPolyTime_moveInputCodes hxB hℓ).listAppend' hhad)).listAppend'
      (ComputableInPolyTime.flatMapWithInput
        (list := fun sz : OracleInputSize => simonQueryPairs sz.classicalInputLength)
        (by polytime [simonQueryPairs])
        (computableInPolyTime_simonStepCodes (by polytime) (by polytime [simonXBase])
          (by polytime [simonYsBase, simonXBase, simonInW]) (by polytime)
          (by polytime)))).listAppend'
      (computableInPolyTime_toOracleGates
        (hhad.listAppend' (computableInPolyTime_compileBoolBitCodes
          (inW := fun sz : OracleInputSize => simonInW sz.classicalInputLength)
          (by polytime [simonInW]) hxB (hpostCode.comp hℓ)))))

private theorem wellFormed_simonCircuitDesc
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ) (hpg : ∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ) (n ℓ : ℕ) :
    (simonCircuitDesc postCircuits postGates n ℓ).WellFormed ⟨n, ℓ⟩ := by
  refine ⟨by dsimp [simonCircuitDesc, simonTotalW, simonYsBase, simonXBase]; omega,
    by dsimp [simonCircuitDesc, simonTotalW, simonYsBase, simonXBase]; omega,
    by dsimp [simonCircuitDesc, simonTotalW, simonYsBase, simonXBase]; omega, fun inst hinst => ?_⟩
  simp only [simonCircuitDesc, simonQueryInsts, simonQueryPairs, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_range] at hinst ⊢
  rcases hinst with (⟨g, hm | hh, rfl⟩ | ⟨_, ⟨r, hr, j, hj, rfl⟩, hmem⟩) | ⟨g, hh | hp, rfl⟩
  · exact (isClassical_moveInputCodes (by dsimp [simonXBase]; omega)
      (by dsimp [simonTotalW, simonYsBase, simonInW]; omega) g hm).2
  · exact wellFormed_hadamardCodes (by dsimp [simonTotalW, simonYsBase, simonInW]; omega) g hh
  · obtain ⟨hc1, hc2⟩ := isClassical_simonStepCodes
      (W := simonTotalW postGates n ℓ) (xsBase := simonXBase n ℓ + ℓ)
      (ysBase := simonYsBase postGates n ℓ) hr hj
      (by dsimp [simonXBase]; omega) (by dsimp [simonYsBase, simonInW]; omega) le_rfl
    exact wellFormed_classical_query_classical hc1 hc2
      (by dsimp [simonTotalW, simonYsBase, simonXBase]; omega) inst hmem
  · exact wellFormed_hadamardCodes (by dsimp [simonTotalW, simonYsBase, simonInW]; omega) g hh
  · exact (isClassical_compileBoolBitCodes (postCircuits ℓ).code
      (by dsimp [simonXBase]; omega)
      (by have := hpg ℓ; dsimp [simonTotalW, simonYsBase]; omega) g hp).2

/-! ### Basis-state layout and query loop semantics -/

private def simonKet {W ℓ : ℕ} (x : List Bool) (xB ysB : ℕ)
    (z y : Fin ((ℓ + 2) * ℓ) → Bool) : Fin W → Bool := fun k =>
  if xB ≤ k.val ∧ k.val < xB + ℓ then x.getD (k.val - xB) false
  else if h1 : xB + ℓ ≤ k.val ∧ k.val < xB + ℓ + (ℓ + 2) * ℓ then
    z ⟨k.val - (xB + ℓ), by omega⟩
  else if h2 : ysB ≤ k.val ∧ k.val < ysB + (ℓ + 2) * ℓ then
    y ⟨k.val - ysB, by omega⟩
  else false

private theorem simonKet_injective {W ℓ xB ysB : ℕ} {x : List Bool}
    (hys : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB) (hW : ysB + (ℓ + 2) * ℓ ≤ W) :
    Function.Injective (Function.uncurry (simonKet (W := W) (ℓ := ℓ) x xB ysB)) := by
  rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ heq
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · simpa [simonKet, show ¬(xB + ℓ + t.val < xB + ℓ) by omega, t.isLt] using
      congrFun heq ⟨xB + ℓ + t.val, by have := t.isLt; omega⟩
  · simpa [simonKet, show ¬(ysB + t.val < xB + ℓ) by omega,
      show ¬(ysB + t.val < xB + ℓ + (ℓ + 2) * ℓ) by omega, t.isLt] using
      congrFun heq ⟨ysB + t.val, by have := t.isLt; omega⟩

private noncomputable def simonFlatG (B : Set (List Bool)) (ℓ : ℕ)
    (a : Fin ((ℓ + 2) * ℓ) → Bool) : Fin ((ℓ + 2) * ℓ) → Bool := fun t =>
  oracleSimonFun B ℓ (BitString.block a (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2

private theorem eval_simonStepCodes_partY (B : Set (List Bool)) {W ℓ xB ysB : ℕ}
    (x : List Bool) (hxB : 2 * ℓ + 2 ≤ xB) (hys : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB)
    (hW : ysB + (ℓ + 2) * ℓ ≤ W) (a : Fin ((ℓ + 2) * ℓ) → Bool) {r j : ℕ}
    (hr : r < ℓ + 2) (hj : j < ℓ) :
    let partY (K : ℕ) : Fin ((ℓ + 2) * ℓ) → Bool := fun t =>
      if t.val < K then simonFlatG B ℓ a t else false
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
        (simonStepCodes ℓ (xB + ℓ) ysB r j))
      (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j)))) =
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j + 1))) := by
  intro partY
  have hrℓ : r * ℓ + j < (ℓ + 2) * ℓ := by nlinarith
  rw [eval_simonStepCodes_ket B hr hj (by omega) hys hW
    (fun p hp => by
      rw [readBit_of_lt _ (by omega)]
      dsimp only [simonKet]
      split_ifs <;> first | rfl | omega)
    (by
      rw [readBit_of_lt _ (by omega)]
      dsimp only [simonKet, partY]
      split_ifs <;> first | rfl | omega)]
  congr 1
  rw [show (fun i : Fin ℓ =>
      readBit (simonKet (W := W) (ℓ := ℓ) x xB ysB a (partY (r * ℓ + j)))
        (xB + ℓ + (r * ℓ + i.val))) = BitString.block a ⟨r, hr⟩ from funext fun i => by
    have hi : r * ℓ + i.val < (ℓ + 2) * ℓ := by nlinarith [i.isLt]
    rw [readBit_of_lt _ (by omega)]
    dsimp only [simonKet]
    rw [ite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩, BitString.block_apply]
    exact congrArg a (Fin.ext (by dsimp [finProdFinEquiv]; rw [Nat.add_sub_cancel_left]; ring))]
  funext k
  simp only [Function.update_apply, Fin.ext_iff, simonKet, partY]
  split_ifs <;> try first | rfl | omega
  rw [show (⟨k.val - ysB, _⟩ : Fin ((ℓ + 2) * ℓ)) = ⟨r * ℓ + j, hrℓ⟩ from Fin.ext (by dsimp; omega),
    simonFlatG, (finProdFinEquiv.symm_apply_eq (y := (⟨r, hr⟩, ⟨j, hj⟩))).mpr
      (Fin.ext (by dsimp [finProdFinEquiv]; ring))]

private theorem eval_simonQueryInsts_ket (B : Set (List Bool)) (postGates : ℕ → ℕ)
    {ℓ : ℕ} (x : List Bool) (a : Fin ((ℓ + 2) * ℓ) → Bool) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
        (simonQueryInsts postGates 0 ℓ))
      (ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a 0)) =
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a (simonFlatG B ℓ a)) := by
  intro W xB ysB
  let step (ps : List (ℕ × ℕ)) :=
    Circuit.eval (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
      (ps.flatMap fun rj => simonStepCodes ℓ (xB + ℓ) ysB rj.1 rj.2))
  let state (K : ℕ) :=
    ket (simonKet (W := W) (ℓ := ℓ) x xB ysB a fun t =>
      if t.val < K then simonFlatG B ℓ a t else false)
  have hstep_app (p q : List (ℕ × ℕ)) (ψ : Qubits W) : step (p ++ q) ψ = step q (step p ψ) := by
    simp [step, OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append]
  have hrow (r : ℕ) (hr : r < ℓ + 2) (J : ℕ) (hJ : J ≤ ℓ) :
      step ((List.range J).map (r, ·)) (state (r * ℓ)) = state (r * ℓ + J) := by
    induction J with
    | zero => simp [step, OracleCircuit.toCircuit]
    | succ J ih =>
      rw [List.range_succ, List.map_append, hstep_app, ih (by omega)]
      simpa only [step, state, List.map_singleton, List.flatMap_singleton, Nat.add_assoc] using
        eval_simonStepCodes_partY B (W := W) (ℓ := ℓ) (xB := xB) (ysB := ysB) x
          (by dsimp [xB, simonXBase]; omega) (by dsimp [ysB, simonYsBase, simonInW]; omega)
          le_rfl a hr (by omega)
  have hall (R : ℕ) (hR : R ≤ ℓ + 2) :
      step ((List.range R).flatMap fun r => (List.range ℓ).map (r, ·)) (state 0) =
        state (R * ℓ) := by
    induction R with
    | zero => simp [step, OracleCircuit.toCircuit]
    | succ R ih =>
      rw [List.range_succ, List.flatMap_append, hstep_app, ih (by omega)]
      simpa [List.flatMap_singleton, Nat.succ_mul] using hrow R (by omega) ℓ le_rfl
  simpa [step, state, simonQueryInsts, simonQueryPairs, xB, ysB, Pi.zero_def, Bool.zero_eq_false]
    using hall (ℓ + 2) le_rfl

private theorem mem_accepting_simonPost_iff
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (hpostEval : ∀ (ℓ : ℕ) (w : Fin (simonInW ℓ) → Bool) (j : Fin 1),
      (postCircuits ℓ).eval Circuits.Boolean.interpretation w j =
        (simonPostFn (ℓ, List.ofFn w)).getD j.val false)
    (postGates : ℕ → ℕ) (hpg : ∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ)
    {ℓ : ℕ} (x : List Bool) (hx : x.length = ℓ) (z y : Fin ((ℓ + 2) * ℓ) → Bool) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    classicalRun (compileBoolBitCodes (simonInW ℓ) xB (postCircuits ℓ).code)
      (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) ∈ accepting W ↔
      (decide (1 ≤ ℓ) && x.all id && simonHasKernel (ℓ + 2) ℓ (List.ofFn z)) = true := by
  intro W xB ysB
  have hz_le : xB + (simonInW ℓ + (postCircuits ℓ).code.1.length + 1) ≤ W := by
    have := hpg ℓ
    dsimp [W, simonTotalW, simonYsBase]
    omega
  let w : List Bool := x ++ List.ofFn z
  have hw_len : w.length = simonInW ℓ := by simp [w, simonInW, hx]
  rw [mem_accepting_classicalRun_compileBoolBitCodes (postCircuits ℓ)
      (by dsimp [xB, simonXBase]; omega) hz_le hw_len
      (fun p hp => by
        have : xB ≤ ysB := by dsimp [ysB, simonYsBase]; omega
        rw [readBit_of_lt _ (by omega)]
        dsimp only [simonKet]
        split_ifs <;> first | rfl | omega)
      (fun p hp1 hp2 => by
        have := hpg ℓ
        have hnot_ys : ¬(ysB ≤ p) := by dsimp [ysB, simonYsBase]; omega
        rw [readBit_of_lt _ (by omega)]
        simp only [simonKet, w, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.getElem?_ofFn, hx, hnot_ys, false_and, ↓reduceDIte]
        split_ifs <;> try first | rfl | omega
        exact congrArg z (Fin.ext (by dsimp; omega))),
    hpostEval,
    show (List.ofFn fun i : Fin (simonInW ℓ) => w[i.val]'(by rw [hw_len]; exact i.isLt)) = w from
      List.ext_getElem (by simp [hw_len]) (by simp)]
  simp [simonPostFn, w, List.take_left' hx, List.drop_left' hx,
    List.take_of_length_le (List.length_ofFn (f := z)).le]

private theorem simonAcceptProb_eq_simonAlg {B : Set (List Bool)} {ℓ : ℕ} {x : List Bool}
    (hℓ_pos : 1 ≤ ℓ) (hall_true : ∀ b ∈ x, b = true)
    (W xB ysB : ℕ) (ψ₂ : Qubits W)
    (hψ₂_ket : ∀ z y : Fin ((ℓ + 2) * ℓ) → Bool,
      ψ₂.ofLp (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ) *
          ∑ a with simonFlatG B ℓ a = y, ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ)) :
    let N := Fintype.card ((Fin ℓ → Bool) × Fin ℓ)
    let E : Fin N ≃ (Fin ℓ → Bool) × Fin ℓ := (Fintype.equivFin _).symm
    let i₀ : Fin N := ⟨0, Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hℓ_pos⟩)⟩⟩
    let X := QueryComplexity.simonInput E (oracleSimonFun B ℓ)
    (∑ zy : (Fin ((ℓ + 2) * ℓ) → Bool) × (Fin ((ℓ + 2) * ℓ) → Bool),
      if (decide (1 ≤ ℓ) && x.all id && simonHasKernel (ℓ + 2) ℓ (List.ofFn zy.1)) = true then
        ‖ψ₂.ofLp (simonKet (W := W) (ℓ := ℓ) x xB ysB zy.1 zy.2)‖ ^ 2
      else 0) =
    measureProb (run (simonAlg (ℓ + 2) E i₀) (simonInit i₀) X ((ℓ + 2) * ℓ))
      (simonAccept (ℓ + 2) ℓ) := by
  classical
  intro N E i₀ X
  let eFlat : (Fin (ℓ + 2) × Fin ℓ → Bool) ≃ (Fin ((ℓ + 2) * ℓ) → Bool) :=
    Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)
  have heFlat_G (u : Fin (ℓ + 2) × Fin ℓ → Bool) :
      simonFlatG B ℓ (eFlat u) = eFlat (simonG E X u) := funext fun t => by
    simp only [simonFlatG, eFlat, X, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      simonG_apply, QueryComplexity.simonFun_simonInput]
    congr 2
    exact funext fun i => by simp [BitString.block, Function.curry]
  have hc_eq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ) =
      (((Real.sqrt (2 ^ Fintype.card (Fin (ℓ + 2) × Fin ℓ)))⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, inv_pow]
    congr 1
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      (by rw [pow_right_comm, Real.sq_sqrt (by norm_num)]; norm_cast)).symm
  have hamp_eq (u v : Fin (ℓ + 2) × Fin ℓ → Bool) :
      ψ₂.ofLp (simonKet (W := W) x xB ysB (eFlat u) (eFlat v)) =
        (run (simonAlg (ℓ + 2) E i₀) (simonInit i₀) X ((ℓ + 2) * ℓ)).ofLp (i₀, false, ⟨u, v⟩) := by
    rw [hψ₂_ket, run_simonAlg_apply, ite_eq_left ⟨rfl, rfl⟩, ← hc_eq, Finset.sum_filter,
      Finset.sum_filter]
    congr 1
    exact (Fintype.sum_equiv eFlat _ _ fun b => by
      simp [heFlat_G, show eFlat b ⬝ᵥ eFlat u = b ⬝ᵥ u from
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl]).symm
  simp only [decide_eq_true hℓ_pos, (List.all_eq_true (p := id)).mpr hall_true, Bool.true_and]
  symm
  rw [measureProb, ← Finset.univ_inter (simonAccept (ℓ + 2) ℓ), ← Finset.sum_ite_mem Finset.univ,
    Fintype.sum_prod_type,
    Fintype.sum_eq_single i₀ fun i hi =>
      Finset.sum_eq_zero fun ⟨_, _⟩ _ => by simp [run_simonAlg_apply, hi],
    Fintype.sum_prod_type, Fintype.sum_eq_single false fun b hb =>
      Finset.sum_eq_zero fun _ _ => by simp [run_simonAlg_apply, hb]]
  refine Fintype.sum_equiv
    ⟨fun w : SimonWork (ℓ + 2) ℓ => (eFlat w.xs, eFlat w.ys),
      fun p => ⟨eFlat.symm p.1, eFlat.symm p.2⟩,
      fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩ _ _ fun ⟨u, v⟩ => ?_
  simp only [Equiv.coe_fn_mk, mem_simonAccept, hamp_eq]
  exact if_congr (simonHasKernel_ofFn_iff u).symm rfl rfl

private noncomputable def simonPostState (B : Set (List Bool)) {W ℓ : ℕ}
    (x : List Bool) (xB ysB : ℕ) : Qubits W :=
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)
  ∑ a : Fin ((ℓ + 2) * ℓ) → Bool, c • ∑ z : Fin ((ℓ + 2) * ℓ) → Bool,
    (((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) * c) •
      ket (simonKet (W := W) (ℓ := ℓ) x xB ysB z (simonFlatG B ℓ a))

private theorem simonPostState_apply (B : Set (List Bool)) {W ℓ : ℕ}
    (x : List Bool) (xB ysB : ℕ) (hys : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB)
    (hW : ysB + (ℓ + 2) * ℓ ≤ W) (z y : Fin ((ℓ + 2) * ℓ) → Bool) :
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ((ℓ + 2) * ℓ)
    (simonPostState B (W := W) (ℓ := ℓ) x xB ysB).ofLp
        (simonKet (W := W) (ℓ := ℓ) x xB ysB z y) =
      c * c * ∑ a with simonFlatG B ℓ a = y, ((BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
  classical
  dsimp only [simonPostState]
  have hket_iff (z' y' : Fin ((ℓ + 2) * ℓ) → Bool) :
      simonKet (W := W) (ℓ := ℓ) x xB ysB z y = simonKet (W := W) (ℓ := ℓ) x xB ysB z' y' ↔
        z' = z ∧ y' = y := by
    simpa [Function.uncurry, eq_comm] using
      (simonKet_injective (W := W) (ℓ := ℓ) (x := x) hys hW).eq_iff (a := (z, y)) (b := (z', y'))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, hket_iff, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [hz']) (by simp)]
  simp only [true_and]
  split_ifs <;> ring

private theorem eval_simonCircuitDesc_eq (B : Set (List Bool))
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ) {ℓ : ℕ} (x : List Bool) (hx : x.length = ℓ) :
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    let H := languageOracleTable B (2 * ℓ + 1) 1
    let pc := compileBoolBitCodes (simonInW ℓ) xB (postCircuits ℓ).code
    Circuit.eval (OracleCircuit.toCircuit W H
        (simonCircuitDesc postCircuits postGates 0 ℓ).instructions)
      (ket (inputState W (false :: x))) =
      Quantum.Circuit.eval (Quantum.Circuit.ofCodes W pc)
        (simonPostState B (W := W) (ℓ := ℓ) x xB ysB) := by
  classical
  intro W xB ysB H pc
  have hxsW : (xB + ℓ) + (ℓ + 2) * ℓ ≤ W := by
    dsimp [W, xB, simonTotalW, simonYsBase, simonInW]
    omega
  have h1xB : ℓ + 1 ≤ xB := by dsimp [xB, simonXBase]; omega
  have hmove_ket : classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x)) =
      simonKet (W := W) (ℓ := ℓ) x xB ysB 0 0 := funext fun k => by
    rw [← readBit_fin (classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x))) k,
      classicalRun_moveInputCodes h1xB (by omega) hx]
    dsimp only [simonKet, Pi.zero_apply, Bool.zero_eq_false]
    split_ifs <;> rfl
  have hglue_ket (a z y : Fin ((ℓ + 2) * ℓ) → Bool) :
      glue (blockEmb (xB + ℓ) hxsW) z (simonKet (W := W) (ℓ := ℓ) x xB ysB a y) =
        simonKet (W := W) (ℓ := ℓ) x xB ysB z y := funext fun k => by
    rw [glue_blockEmb_apply hxsW]
    dsimp only [simonKet]
    split_ifs <;> first | rfl | omega
  have hcomp_ket (a y : Fin ((ℓ + 2) * ℓ) → Bool) :
      simonKet (W := W) (ℓ := ℓ) x xB ysB a y ∘ blockEmb (xB + ℓ) hxsW = a := funext fun t => by
    dsimp only [Function.comp_apply, simonKet]
    split_ifs <;> try (simp only [blockEmb_apply_val] at *; omega)
    exact congrArg a (Fin.ext (by dsimp only [Fin.val_mk]; rw [blockEmb_apply_val]; omega))
  simp only [simonCircuitDesc, OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, Quantum.Circuit.ofCodes_append]
  congr 1
  rw [Quantum.Circuit.eval_ofCodes_ket (isClassical_moveInputCodes h1xB (by omega)), hmove_ket,
    eval_hadamardCodes_ket hxsW _ fun i => congrFun (hcomp_ket 0 0) i]
  simp only [map_sum, map_smul, hglue_ket]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  rw [eval_simonQueryInsts_ket B postGates x a, eval_hadamardCodes_ket_signVal hxsW, hcomp_ket]
  exact Finset.sum_congr rfl fun z _ => congrArg (_ • ket ·) (hglue_ket _ z _)

private theorem simonPrePost_acceptProb_eq
    (B : Set (List Bool))
    (postCircuits : ∀ ℓ, Circuits.Circuit Circuits.Boolean.signature (simonInW ℓ) 1)
    (postGates : ℕ → ℕ)
    (hpostEval : ∀ (ℓ : ℕ) (w : Fin (simonInW ℓ) → Bool) (j : Fin 1),
      (postCircuits ℓ).eval Circuits.Boolean.interpretation w j =
        (simonPostFn (ℓ, List.ofFn w)).getD j.val false)
    (hpg : ∀ ℓ, (postCircuits ℓ).code.1.length = postGates ℓ)
    (x : List Bool) :
    let ℓ := x.length
    let D := simonCircuitDesc postCircuits postGates 0 ℓ
    let W := simonTotalW postGates 0 ℓ
    let xB := simonXBase 0 ℓ
    let ysB := simonYsBase postGates 0 ℓ
    let ψ₂ := simonPostState B (W := W) (ℓ := ℓ) x xB ysB
    measureProb (Circuit.eval (OracleCircuit.toCircuit D.width
        (languageOracleTable B D.queryWidth D.responseWidth) D.instructions)
      (ket (inputState D.width (false :: x)))) (accepting D.width) =
      ∑ zy : (Fin ((ℓ + 2) * ℓ) → Bool) × (Fin ((ℓ + 2) * ℓ) → Bool),
        if (decide (1 ≤ ℓ) && x.all id && simonHasKernel (ℓ + 2) ℓ (List.ofFn zy.1)) = true then
          ‖ψ₂.ofLp (simonKet (W := W) (ℓ := ℓ) x xB ysB zy.1 zy.2)‖ ^ 2
        else 0 := by
  classical
  intro ℓ D W xB ysB ψ₂
  have hys_le : xB + ℓ + (ℓ + 2) * ℓ ≤ ysB := by dsimp [xB, ysB, simonYsBase, simonInW]; omega
  change measureProb (Circuit.eval (OracleCircuit.toCircuit W (languageOracleTable B (2 * ℓ + 1) 1)
      (simonCircuitDesc postCircuits postGates 0 ℓ).instructions)
    (ket (inputState W (false :: x)))) (accepting W) = _
  rw [eval_simonCircuitDesc_eq B postCircuits postGates (ℓ := ℓ) x rfl,
    Quantum.Circuit.measureProb_eval_ofCodes (isClassical_compileBoolBitCodes (postCircuits ℓ).code
      (by dsimp [xB, simonXBase]; omega)
      (by have := hpg ℓ; dsimp [W, xB, simonTotalW, simonYsBase]; omega))]
  rw [← Finset.sum_subset
    (Finset.subset_univ
      (Finset.univ.image (Function.uncurry (simonKet (W := W) (ℓ := ℓ) x xB ysB))))
    fun Y _ hY => by
      suffices h0 : ψ₂.ofLp Y = 0 by
        simpa only [ite_eq_right_iff, sq_eq_zero_iff, norm_eq_zero] using fun _ => h0
      simp only [ψ₂, simonPostState, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, ket_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ <|
        Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ <|
          ite_eq_right fun h => hY (Finset.mem_image.mpr ⟨(z, _), Finset.mem_univ _, h.symm⟩)]
  rw [Finset.sum_image (g := Function.uncurry (simonKet (W := W) (ℓ := ℓ) x xB ysB))
    fun _ _ _ _ h => simonKet_injective hys_le le_rfl h]
  exact Finset.sum_congr rfl fun ⟨z, y⟩ _ =>
    if_congr (mem_accepting_simonPost_iff postCircuits hpostEval postGates hpg x rfl z y) rfl rfl

/-- **Simon's quantum algorithm in `BQPWithOracle`** [Simon][Simon1997]: for every Simon promise
oracle `B`, `simonLanguage B ∈ BQPWithOracle B encBits`. -/
theorem simonLanguage_mem_BQPWithOracle {B : Set (List Bool)} (hB : IsSimonOracle B) :
    simonLanguage B ∈ BQPWithOracle B encBits := by
  classical
  obtain ⟨postCircuits, hpostCode, hpostEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := simonInW) (m := fun _ => 1) (by polytime [simonInW]) (.const 1)
      computableInPolyTime_simonPostFn
  let postGates : ℕ → ℕ := fun ℓ => (postCircuits ℓ).code.1.length
  have hpostGates_pt : ComputableInPolyTime postGates encUnary encUnary := by
    have _ := hpostCode.fst'
    polytime [postGates]
  let F : UniformOracleCircuitFamily :=
    { description n ℓ := simonCircuitDesc postCircuits postGates n ℓ
      computableInPolyTime_description :=
        computableInPolyTime_simonCircuitDesc postCircuits postGates hpostCode hpostGates_pt
      wellFormed n ℓ := wellFormed_simonCircuitDesc postCircuits postGates (fun _ => rfl) n ℓ }
  refine mem_BQPWithOracle.mpr ⟨F, fun x => ?_⟩
  dsimp only [encBits_apply]
  let ℓ := x.length
  have hprob_eq := (F.languageAcceptProb_eq B x).trans
    ((congrArg (measureProb · _) (F.languageRun_eq B x)).trans
      (simonPrePost_acceptProb_eq B postCircuits postGates hpostEval (fun _ => rfl) x))
  by_cases hvalid : (∀ b ∈ x, b = true) ∧ 1 ≤ ℓ
  · obtain ⟨hall_true, hℓ_pos⟩ := hvalid
    obtain ⟨s, hs_prom⟩ := hB ℓ hℓ_pos
    have hprob_simon := hprob_eq.trans
      (simonAcceptProb_eq_simonAlg hℓ_pos hall_true (simonTotalW postGates 0 ℓ) (simonXBase 0 ℓ)
        (simonYsBase postGates 0 ℓ) _
        (simonPostState_apply B x _ _ (by dsimp [ℓ, simonYsBase, simonInW]; omega) le_rfl))
    let E := (Fintype.equivFin ((Fin ℓ → Bool) × Fin ℓ)).symm
    let i₀ : Fin (Fintype.card ((Fin ℓ → Bool) × Fin ℓ)) :=
      ⟨0, Fintype.card_pos_iff.mpr ⟨(0, ⟨0, hℓ_pos⟩)⟩⟩
    have hspec := (simonAlg_spec E i₀).2 (QueryComplexity.simonInput E (oracleSimonFun B ℓ)) s
      (by simpa only [QueryComplexity.simonFun_simonInput] using hs_prom)
    rw [← hprob_simon] at hspec
    rw [simonLanguage, Set.mem_ofPred_eq, and_iff_right hall_true, and_iff_right hℓ_pos,
      not_injective_iff_ne_zero_of_simonPromise hs_prom]
    by_cases hs0 : s = 0 <;>
      simp only [hs0, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
        BitString.bitVal_false, BitString.bitVal_true, IsEmpty.forall_iff, forall_true_left,
        true_and, and_true] at hspec ⊢ <;>
      linarith [abs_lt.mp hspec]
  · have hcond : (decide (1 ≤ x.length) && x.all id) = false :=
      Bool.eq_false_iff.mpr fun h => hvalid
        (And.symm (by
          simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, id_eq] using h))
    exact ⟨fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hvalid, fun _ => by
      rw [hprob_eq]
      simp only [hcond, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      norm_num⟩

end Cslib.Complexity
