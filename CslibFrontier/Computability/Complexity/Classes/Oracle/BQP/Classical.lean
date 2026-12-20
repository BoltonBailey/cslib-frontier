/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Classical bounded-error oracle computation in `BQPWithOracle`

Every problem in `BPPWithOracle A enc` lies in `BQPWithOracle A enc`
(`Cslib.Complexity.BPPWithOracle_subset_BQPWithOracle`), and hence every problem in
`PWithOracle A enc` lies in `BQPWithOracle A enc`
(`Cslib.Complexity.PWithOracle_subset_BQPWithOracle`)
[Bernstein and Vazirani][BernsteinVazirani1997].

By `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_replayOutput`, a relativized `BPP`
verifier `V` reading `R(ℓ) = p(ℓ)` random bits is realized by a finite oracle Turing machine under
a polynomial clock `T(ℓ)`. On inputs of length `ℓ`, the uniform quantum oracle circuit family moves
`x` to a dedicated register, prepares `R(ℓ)` fair coin qubits with `Cslib.Quantum.hadamardCodes`
([Watrous][Watrous2008], Section IV.3), runs `T(ℓ)` reversible prefix-query + `.query` +
uncomputation replay stages ([Arora and Barak][AroraBarak09], Chapter 10), and compiles the final
replayed output bit into qubit `0`. Distinct coin strings stay orthogonal and never interfere.

## Main results

* `Cslib.Complexity.BPPWithOracle_subset_BQPWithOracle`: `BPP^A ⊆ BQP^A`.
* `Cslib.Complexity.PWithOracle_subset_BQPWithOracle`: `P^A ⊆ BQP^A`.

## References

* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 10
* [J. Watrous, *Quantum computational complexity*][Watrous2008], Section IV.3
-/

public section

namespace Cslib.Complexity

open Finset Quantum Quantum.GateCode _root_.Turing _root_.Turing.MultiTapeTM Circuits
  Circuits.Boolean

/-! ### Uniform reversible replay circuit for `BPP^A ⊆ BQP^A` -/

private def bppInW (R T : ℕ → ℕ) (ℓ : ℕ) : ℕ := ℓ + R ℓ + T ℓ

private def bppStepFn {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) (R T : ℕ → ℕ) :
    (ℕ × ℕ) × List Bool → List Bool := fun ⟨⟨ℓ, s⟩, w⟩ =>
  let xPart := w.take ℓ
  let rPart := (w.drop ℓ).take (R ℓ)
  let ansPart := ((w.drop ℓ).drop (R ℓ)).take (T ℓ)
  let inp := delimit xPart ++ rPart
  let cfg := machine.replayPrefix inp ansPart s
  if (machine.pendingQuery cfg).isSome then
    encodeQueryWord (T ℓ + 1) (machine.pendingRequest cfg)
  else
    List.replicate (T ℓ + 1) false

private theorem computableInPolyTime_bppStepFn {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {R T : ℕ → ℕ}
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) :
    ComputableInPolyTime (bppStepFn machine R T)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  have _ := machine.replayPrefix_isQuery_pt
  have _ := machine.replayPrefix_pendingRequest_pt
  have _ := @computableInPolyTime_encodeQueryWord
  polytime [bppStepFn]

private def bppOutFn {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) (R T : ℕ → ℕ) :
    ℕ × List Bool → List Bool := fun ⟨ℓ, w⟩ =>
  let xPart := w.take ℓ
  let rPart := (w.drop ℓ).take (R ℓ)
  let ansPart := ((w.drop ℓ).drop (R ℓ)).take (T ℓ)
  [(machine.replayOutput (delimit xPart ++ rPart) ansPart).headD false]

private theorem computableInPolyTime_bppOutFn {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {R T : ℕ → ℕ}
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) :
    ComputableInPolyTime (bppOutFn machine R T) (encProd encUnary encBits) encBits := by
  have _ := machine.computableInPolyTime_replayOutput
  polytime [bppOutFn]

private def bppXBase (T : ℕ → ℕ) (n ℓ : ℕ) : ℕ := 2 * n + 1 + ℓ + (T ℓ + 2)

private def bppTotalW (R T gatesSum : ℕ → ℕ) (n ℓ : ℕ) : ℕ :=
  bppXBase T n ℓ + bppInW R T ℓ + gatesSum ℓ + 1

private def bppStepInsts (R T : ℕ → ℕ)
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (n ℓ s : ℕ) : OracleCircuit :=
  let code := (stepCircuits (ℓ, s)).code
  let z := bppInW R T ℓ + code.1.length
  let evalG := (Reversible.codes (bppInW R T ℓ) z code.1).map (GateCode.shift (bppXBase T n ℓ))
  let copyG := copyQueryCodes (bppXBase T n ℓ) z (T ℓ + 1) code.2
  let storeG : List GateCode :=
    [⟨false, bppXBase T n ℓ + ℓ + R ℓ + s, [T ℓ + 1]⟩,
     ⟨false, T ℓ + 1, [bppXBase T n ℓ + ℓ + R ℓ + s]⟩]
  ((evalG ++ copyG).map fun g => OracleGateCode.gate ⟨false, g⟩) ++ [.query] ++
    ((copyG ++ evalG.reverse ++ storeG).map fun g => OracleGateCode.gate ⟨false, g⟩)

private def bppAllPost (R T : ℕ → ℕ)
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1) (n ℓ : ℕ) : OracleCircuit :=
  ((List.range (T ℓ)).flatMap (bppStepInsts R T stepCircuits n ℓ)) ++
    ((compileBoolBitCodes (bppInW R T ℓ) (bppXBase T n ℓ) (outCircuits ℓ).code).map
      fun g => OracleGateCode.gate ⟨false, g⟩)

private def bppReplayDesc (R T gatesSum : ℕ → ℕ)
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1) (n ℓ : ℕ) :
    OracleCircuitDescription :=
  { width := bppTotalW R T gatesSum n ℓ
    queryWidth := T ℓ + 1
    responseWidth := 1
    quantumInputWidth := 0
    outputWidth := 1
    instructions :=
      ((moveInputCodes (bppXBase T n ℓ) ℓ ++
        hadamardCodes (bppXBase T n ℓ + ℓ) (R ℓ)).map fun g => OracleGateCode.gate ⟨false, g⟩) ++
      bppAllPost R T stepCircuits outCircuits n ℓ }

private theorem computableInPolyTime_bppReplayDesc {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hgatesSum : ComputableInPolyTime gatesSum encUnary encUnary)
    (hstepCode : ComputableInPolyTime (fun ls => (stepCircuits ls).code)
      (encProd encUnary encUnary) encCode)
    (houtCode : ComputableInPolyTime (fun ℓ => (outCircuits ℓ).code) encUnary encCode) :
    ComputableInPolyTime
      (fun sz : OracleInputSize =>
        bppReplayDesc R T gatesSum stepCircuits outCircuits sz.securityParameter
          sz.classicalInputLength)
      encOracleInputSize encOracleCircuitDescription := by
  open scoped OracleInputSize in
  have hℓ : ComputableInPolyTime OracleInputSize.classicalInputLength
      encOracleInputSize encUnary := by polytime
  have hxB : ComputableInPolyTime
      (fun sz : OracleInputSize => bppXBase T sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by polytime [bppXBase]
  have hinW : ComputableInPolyTime
      (fun sz : OracleInputSize => bppInW R T sz.classicalInputLength)
      encOracleInputSize encUnary := by polytime [bppInW]
  have hQ : ComputableInPolyTime (fun sz : OracleInputSize => T sz.classicalInputLength + 1)
      encOracleInputSize encUnary := by polytime
  have hW : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        bppTotalW R T gatesSum sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by polytime [bppTotalW, bppXBase, bppInW]
  have hinit := computableInPolyTime_toOracleGates
    ((computableInPolyTime_moveInputCodes hxB hℓ).listAppend'
      (computableInPolyTime_hadamardCodes (o := fun sz : OracleInputSize =>
        bppXBase T sz.securityParameter sz.classicalInputLength + sz.classicalInputLength)
        (by polytime) (hR.comp hℓ)))
  have fst := ComputableInPolyTime.fst encOracleInputSize encUnary
  have hsc := hstepCode.comp ((hℓ.comp fst).pair (.snd _ _))
  have hz_p : ComputableInPolyTime
      (fun p : OracleInputSize × ℕ => bppInW R T p.1.classicalInputLength +
        (stepCircuits (p.1.classicalInputLength, p.2)).code.1.length)
      (encProd encOracleInputSize encUnary) encUnary := by
    have _ := hsc.fst'
    polytime [bppInW]
  have hstore := computableInPolyTime_swapStoreCodes
    (a := fun p : OracleInputSize × ℕ =>
      bppXBase T p.1.securityParameter p.1.classicalInputLength +
        p.1.classicalInputLength + R p.1.classicalInputLength + p.2)
    (by polytime [bppXBase]) (hQ.comp fst)
  have heval := computableInPolyTime_map_shift (hxB.comp fst)
    (Reversible.computableInPolyTime_codes (hinW.comp fst) hz_p hsc.fst')
  have hcopy := computableInPolyTime_copyQueryCodes (hxB.comp fst) hz_p (hQ.comp fst) hsc.snd'
  have hstepPair : ComputableInPolyTime
      (fun p : OracleInputSize × ℕ =>
        bppStepInsts R T stepCircuits p.1.securityParameter p.1.classicalInputLength p.2)
      (encProd encOracleInputSize encUnary) (encList encOracleGateCode) :=
    ((computableInPolyTime_toOracleGates (heval.listAppend' hcopy)).listAppend'
        (.const [OracleGateCode.query])).listAppend'
      (computableInPolyTime_toOracleGates
        ((hcopy.listAppend' (ComputableInPolyTime.listReverseWithInput heval)).listAppend' hstore))
  have hallPost : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        bppAllPost R T stepCircuits outCircuits sz.securityParameter sz.classicalInputLength)
      encOracleInputSize (encList encOracleGateCode) :=
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hT.comp hℓ))
        hstepPair).listAppend'
      (computableInPolyTime_toOracleGates
        (computableInPolyTime_compileBoolBitCodes hinW hxB (houtCode.comp hℓ)))
  exact encOracleCircuitDescription_mk_polyTime hW hQ (.const 1) (.const 0) (.const 1)
    (hinit.listAppend' hallPost)

private theorem isClassical_bppStepInsts {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    {n ℓ s : ℕ} (hs : s < T ℓ)
    (hlen : (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ) :
    let code := (stepCircuits (ℓ, s)).code
    let z := bppInW R T ℓ + code.1.length
    let evalG := (Reversible.codes (bppInW R T ℓ) z code.1).map (GateCode.shift (bppXBase T n ℓ))
    let copyG := copyQueryCodes (bppXBase T n ℓ) z (T ℓ + 1) code.2
    let storeG : List GateCode :=
      [⟨false, bppXBase T n ℓ + ℓ + R ℓ + s, [T ℓ + 1]⟩,
       ⟨false, T ℓ + 1, [bppXBase T n ℓ + ℓ + R ℓ + s]⟩]
    IsClassical (bppTotalW R T gatesSum n ℓ) (evalG ++ copyG) ∧
      IsClassical (bppTotalW R T gatesSum n ℓ) (copyG ++ evalG.reverse ++ storeG) := by
  intro code z evalG copyG storeG
  have heval := isClassical_map_shift (W := bppTotalW R T gatesSum n ℓ) (o := bppXBase T n ℓ)
    (by dsimp [bppTotalW, z, code]; omega)
    (Reversible.isClassical_codes (n := bppInW R T ℓ) (gates := code.1) le_rfl (Nat.lt_succ_self _))
  have hcopy := isClassical_copyQueryCodes (W := bppTotalW R T gatesSum n ℓ)
    (xBase := bppXBase T n ℓ) (z := z) (Q := T ℓ + 1) code.2
    (by dsimp [bppXBase]; omega) (by dsimp [bppTotalW, z, code]; omega)
  have hstore : IsClassical (bppTotalW R T gatesSum n ℓ) storeG := fun g hg => by
    simp only [storeG, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      exact ⟨rfl, by simp [GateCode.WellFormed, bppTotalW, bppXBase, bppInW]; omega⟩
  exact ⟨IsClassical.append.mpr ⟨heval, hcopy⟩,
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcopy, heval.reverse⟩, hstore⟩⟩

private theorem wellFormed_bppReplayDesc {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hstepLen : ∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ)
    (houtLen : ∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ) (n ℓ : ℕ) :
    (bppReplayDesc R T gatesSum stepCircuits outCircuits n ℓ).WellFormed ⟨n, ℓ⟩ := by
  refine ⟨by dsimp [bppReplayDesc, bppTotalW, bppXBase]; omega,
    by dsimp [bppReplayDesc, bppTotalW, bppXBase]; omega,
    by dsimp [bppReplayDesc, bppTotalW, bppXBase]; omega, fun inst hinst => ?_⟩
  simp only [bppReplayDesc, bppAllPost, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at hinst ⊢
  rcases hinst with ⟨g, hm | hh, rfl⟩ | ⟨s, hs, hmem⟩ | ⟨g, hg, rfl⟩
  · exact (isClassical_moveInputCodes (by dsimp [bppXBase]; omega)
      (by dsimp [bppTotalW, bppInW]; omega) g hm).2
  · exact wellFormed_hadamardCodes (by dsimp [bppTotalW, bppInW]; omega) g hh
  · obtain ⟨hc1, hc2⟩ := isClassical_bppStepInsts stepCircuits hs (hstepLen ℓ s hs)
    exact wellFormed_classical_query_classical hc1 hc2
      (by dsimp [bppTotalW, bppXBase]; omega) inst hmem
  · exact (isClassical_compileBoolBitCodes (outCircuits ℓ).code (by dsimp [bppXBase]; omega)
      (by have := houtLen ℓ; dsimp [bppTotalW]; omega) g hg).2

/-! ### Stage-by-stage state invariant and acceptance probability -/

private noncomputable def bppTranscript {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) : List Bool :=
  open Classical in
  machine.oracleReplies (fun w => decide (w ∈ A)) (T x.length) (delimit x ++ List.ofFn r)

private noncomputable def bppStageWord {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) (s : ℕ) : List Bool :=
  x ++ List.ofFn r ++
    ((bppTranscript machine A R T x r).take s ++ List.replicate (T x.length - s) false)

private noncomputable def bppStageKet {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    {W : ℕ} (xB : ℕ) (x : List Bool) (r : Fin (R x.length) → Bool) (s : ℕ) : Fin W → Bool :=
  fun q =>
    if xB ≤ q.val ∧ q.val < xB + bppInW R T x.length then
      (bppStageWord machine A R T x r s).getD (q.val - xB) false
    else false

private theorem length_bppStageWord {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s ≤ T x.length) :
    (bppStageWord machine A R T x r s).length = bppInW R T x.length := by
  simp only [bppStageWord, bppTranscript, List.length_append, List.length_ofFn, List.length_take,
    machine.length_oracleReplies, List.length_replicate, bppInW]
  omega

private theorem bppStageWord_getD {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s ≤ T x.length) (j : ℕ) :
    (bppStageWord machine A R T x r s).getD j false =
      if j < x.length then x.getD j false
      else if j < x.length + R x.length then (List.ofFn r).getD (j - x.length) false
      else if j < x.length + R x.length + s then
        (bppTranscript machine A R T x r).getD (j - (x.length + R x.length)) false
      else false := by
  have htr : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  simp only [bppStageWord, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.getElem?_take, List.getElem?_replicate, List.length_ofFn, List.length_take, htr,
    Nat.sub_sub]
  split_ifs <;> first | rfl | omega

private theorem bppStepFn_stageWord {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s < T x.length) :
    bppStepFn machine R T ((x.length, s), bppStageWord machine A R T x r s) =
      let cfg := machine.replayPrefix (delimit x ++ List.ofFn r)
        (bppTranscript machine A R T x r) s
      if (machine.pendingQuery cfg).isSome then
        encodeQueryWord (T x.length + 1) (machine.pendingRequest cfg)
      else List.replicate (T x.length + 1) false := by
  have htr : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  simp only [bppStepFn, bppStageWord, MultiTapePTM.replayPrefix, List.append_assoc,
    List.take_left, List.drop_left, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn,
    List.take_of_length_le (by simp [htr]; omega :
      ((bppTranscript machine A R T x r).take s ++
        List.replicate (T x.length - s) false).length ≤ T x.length),
    List.take_left' (by simp [htr, hs.le] : ((bppTranscript machine A R T x r).take s).length = s)]
  rfl

private theorem readBit_bppStageKet {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ) {W : ℕ}
    (xB : ℕ) (x : List Bool) (r : Fin (R x.length) → Bool) (hW : xB + bppInW R T x.length ≤ W)
    (s : ℕ) (hs : s ≤ T x.length) (p : ℕ) :
    readBit (bppStageKet machine A R T (W := W) xB x r s) p =
      if xB ≤ p then (bppStageWord machine A R T x r s).getD (p - xB) false else false := by
  have hlen := length_bppStageWord machine A R T x r hs
  by_cases hp : p < W
  · rw [readBit_of_lt _ hp]
    dsimp only [bppStageKet]
    split_ifs <;> first | rfl | omega |
      (rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none])
  · rw [readBit_of_le _ (not_lt.mp hp)]
    split_ifs <;> first | rfl |
      (rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none])

private theorem bppStepInsts_query_reply {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s < T x.length)
    (hlen : (stepCircuits (x.length, s)).code.1.length ≤ gatesSum x.length) :
    let W := bppTotalW R T gatesSum 0 x.length
    let Q := T x.length + 1
    let xB := bppXBase T 0 x.length
    let code := (stepCircuits (x.length, s)).code
    let z := bppInW R T x.length + code.1.length
    let evalG := (Reversible.codes (bppInW R T x.length) z code.1).map (GateCode.shift xB)
    let copyG := copyQueryCodes xB z Q code.2
    let Y₂ := classicalRun (evalG ++ copyG) (bppStageKet machine A R T (W := W) xB x r s)
    readBit Y₂ Q = false ∧
      (languageOracleBit A fun i : Fin Q => readBit Y₂ i.val) =
        (bppTranscript machine A R T x r).getD s false := by
  classical
  intro W Q xB code z evalG copyG Y₂
  have hbounds : Q < xB ∧ xB + (z + 1) ≤ W := by
    dsimp [W, Q, xB, z, code, bppTotalW, bppXBase]
    omega
  have hread := readBit_bppStageKet machine A R T xB x r (W := W) (by dsimp [W, bppTotalW]; omega)
    s hs.le
  have hsw_len := length_bppStageWord machine A R T x r hs.le
  obtain ⟨hY₁_out_blk, hY₁_out⟩ := Reversible.readBit_shiftedCodes_outQubit
    (stepCircuits (x.length, s)) hbounds.2 hsw_len fun p hp _ => by rw [hread p, ite_eq_left hp]
  set Y₁ := classicalRun evalG (bppStageKet machine A R T (W := W) xB x r s)
  rw [show Y₂ = classicalRun copyG Y₁ from classicalRun_append evalG copyG _]
  refine ⟨by
    rw [readBit_classicalRun_copyQueryCodes _ hbounds.1.le (by omega) Y₁ Q,
      ite_eq_right (lt_irrefl _), hY₁_out_blk _ (.inl hbounds.1), hread _,
      ite_eq_right (by omega)], ?_⟩
  have hstep_val := bppStepFn_stageWord machine A R T x r hs
  have hofFn_q : (List.ofFn fun i : Fin Q => readBit (classicalRun copyG Y₁) i.val) =
      bppStepFn machine R T ((x.length, s), bppStageWord machine A R T x r s) := by
    refine List.ext_getElem
      (by rw [List.length_ofFn, hstep_val]; dsimp only; split_ifs <;> simp [Q])
      fun i hi₁ hi₂ => ?_
    have hiQ : i < Q := by simpa only [List.length_ofFn] using hi₁
    rw [List.getElem_ofFn, readBit_classicalRun_copyQueryCodes _ hbounds.1.le (by omega) Y₁ i,
      ite_eq_left hiQ, hY₁_out_blk i (.inl (by omega)), hread i, ite_eq_right (by omega),
      Bool.false_xor, hY₁_out ⟨i, hiQ⟩, hstepEval,
      show (List.ofFn fun j : Fin (bppInW R T x.length) =>
          (bppStageWord machine A R T x r s)[j.val]'(by rw [hsw_len]; exact j.isLt)) =
          bppStageWord machine A R T x r s from List.ext_getElem (by simp [hsw_len]) (by simp),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
  rw [languageOracleBit, hofFn_q, hstep_val, bppTranscript,
    machine.getD_oracleReplies _ (T x.length) _ s hs]
  dsimp only
  split_ifs with hq
  · have hle := machine.length_pendingRequest_replayPrefix_le (delimit x ++ List.ofFn r)
      (machine.oracleReplies (fun w => decide (w ∈ A)) (T x.length) (delimit x ++ List.ofFn r)) s
    rw [machine.length_oracleReplies] at hle
    rw [decodeQueryWord_encodeQueryWord (by omega), Option.elim_some]
  · simp

private theorem eval_bppStepInsts_ket {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s < T x.length)
    (hlen : (stepCircuits (x.length, s)).code.1.length ≤ gatesSum x.length) :
    let W := bppTotalW R T gatesSum 0 x.length
    let xB := bppXBase T 0 x.length
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable A (T x.length + 1) 1)
        (bppStepInsts R T stepCircuits 0 x.length s))
      (ket (bppStageKet machine A R T (W := W) xB x r s)) =
      ket (bppStageKet machine A R T (W := W) xB x r (s + 1)) := by
  classical
  intro W xB
  have hbounds : T x.length + 1 < xB ∧
      xB + (bppInW R T x.length + (stepCircuits (x.length, s)).code.1.length + 1) ≤ W ∧
      xB + x.length + R x.length + s < W := by
    dsimp [W, xB, bppTotalW, bppXBase, bppInW] at ⊢ hlen
    omega
  obtain ⟨hc1, hc2⟩ := isClassical_bppStepInsts (n := 0) stepCircuits hs hlen
  obtain ⟨hY₂_Q, hreply⟩ := bppStepInsts_query_reply machine A stepCircuits hstepEval x r hs hlen
  have hread := readBit_bppStageKet machine A R T xB x r (W := W) (by omega)
  simp only [bppStepInsts, OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode]
  rw [Quantum.Circuit.eval_ofCodes_ket hc1,
    eval_query_ket_of_response_false A (by omega) hY₂_Q,
    Quantum.Circuit.eval_ofCodes_ket hc2, hreply]
  congr 1
  rw [classicalRun_append,
    classicalRun_uncompute_copy_and_eval (stepCircuits (x.length, s)).code.2
      (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self _)) hbounds.2.1 hbounds.1
      (by omega) _ _,
    classicalRun_moveBit (by omega) hbounds.2.2 (by omega)
      (by
        rw [hread s hs.le _, ite_eq_left (by omega), bppStageWord_getD machine A R T x r hs.le]
        split_ifs <;> first | rfl | omega)
      (by rw [hread s hs.le _, ite_eq_right (by omega)])]
  refine funext_readBit fun p => ?_
  rw [readBit_update, hread s hs.le p, hread (s + 1) (Nat.succ_le_of_lt hs) p]
  simp only [bppStageWord_getD machine A R T x r hs.le,
    bppStageWord_getD machine A R T x r (Nat.succ_le_of_lt hs)]
  split_ifs <;> try first | rfl | omega
  exact congrArg (fun k => (bppTranscript machine A R T x r).getD k false) (by omega)

private theorem bppAllPost_measureProb_ket {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {V : α × List Bool → Bool} {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (houtEval : ∀ (ℓ : ℕ) (w : Fin (bppInW R T ℓ) → Bool) (j : Fin 1),
      (outCircuits ℓ).eval interpretation w j =
        (bppOutFn machine R T (ℓ, List.ofFn w)).getD j.val false)
    (hstepLen : ∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ)
    (houtLen : ∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ)
    (hreplay_out : ∀ (a : α) (r : Fin (R (enc a).length) → Bool),
      (machine.replayOutput (delimit (enc a) ++ List.ofFn r)
        (bppTranscript machine A R T (enc a) r)).headD false = V (a, List.ofFn r))
    (a : α) (r : Fin (R (enc a).length) → Bool) :
    let x := enc a
    let W := bppTotalW R T gatesSum 0 x.length
    let xB := bppXBase T 0 x.length
    let H := languageOracleTable A (T x.length + 1) 1
    measureProb
      (Circuit.eval
        (OracleCircuit.toCircuit W H (bppAllPost R T stepCircuits outCircuits 0 x.length))
        (ket (bppStageKet machine A R T (W := W) xB x r 0))) (accepting W) =
      if V (a, List.ofFn r) = true then 1 else 0 := by
  classical
  intro x W xB H
  have hall_steps (t : ℕ) (ht : t ≤ T x.length) :
      Circuit.eval (OracleCircuit.toCircuit W H
          ((List.range t).flatMap (bppStepInsts R T stepCircuits 0 x.length)))
        (ket (bppStageKet machine A R T (W := W) xB x r 0)) =
      ket (bppStageKet machine A R T (W := W) xB x r t) := by
    induction t with
    | zero => simp [OracleCircuit.toCircuit]
    | succ s ih =>
      rw [List.range_succ, List.flatMap_append, OracleCircuit.toCircuit_append,
        Quantum.Circuit.eval_append, ih (by omega), List.flatMap_singleton,
        eval_bppStepInsts_ket machine A stepCircuits hstepEval x r (by omega)
          (hstepLen x.length s (by omega))]
  have hbounds :
      0 < xB ∧ xB + (bppInW R T x.length + (outCircuits x.length).code.1.length + 1) ≤ W := by
    have := houtLen x.length
    dsimp [W, xB, bppTotalW, bppXBase]
    omega
  have hread := readBit_bppStageKet machine A R T xB x r (W := W) (by omega) (T x.length) le_rfl
  have hsw_len := length_bppStageWord machine A R T x r le_rfl
  rw [bppAllPost, OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
    hall_steps (T x.length) le_rfl, OracleCircuit.toCircuit_map_gateCode,
    Quantum.Circuit.eval_ofCodes_ket (isClassical_compileBoolBitCodes _ hbounds.1 hbounds.2),
    measureProb_ket]
  refine if_congr ?_ rfl rfl
  rw [mem_accepting_classicalRun_compileBoolBitCodes (outCircuits x.length) hbounds.1 hbounds.2
    hsw_len (fun p hp => by rw [hread p, ite_eq_right (by omega)])
    (fun p hp _ => by rw [hread p, ite_eq_left hp]), houtEval,
    show (List.ofFn fun i : Fin (bppInW R T x.length) =>
        (bppStageWord machine A R T x r (T x.length))[i.val]'(by rw [hsw_len]; exact i.isLt)) =
        bppStageWord machine A R T x r (T x.length) from
      List.ext_getElem (by simp [hsw_len]) (by simp)]
  simp only [bppOutFn, bppStageWord, Nat.sub_self, List.replicate_zero, List.append_nil,
    List.take_of_length_le
      (show (bppTranscript machine A R T x r).length = T x.length from
        machine.length_oracleReplies _ (T x.length) _).le,
    List.append_assoc, List.take_left, List.drop_left, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn, Fin.val_zero, List.getD_cons_zero, x, hreplay_out]

private theorem eval_bppReplay_acceptProb_eq {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {V : α × List Bool → Bool} {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (houtEval : ∀ (ℓ : ℕ) (w : Fin (bppInW R T ℓ) → Bool) (j : Fin 1),
      (outCircuits ℓ).eval interpretation w j =
        (bppOutFn machine R T (ℓ, List.ofFn w)).getD j.val false)
    (hstepLen : ∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ)
    (houtLen : ∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ)
    (hreplay_out : ∀ (a : α) (r : Fin (R (enc a).length) → Bool),
      (machine.replayOutput (delimit (enc a) ++ List.ofFn r)
        (bppTranscript machine A R T (enc a) r)).headD false = V (a, List.ofFn r))
    (a : α) :
    let D := bppReplayDesc R T gatesSum stepCircuits outCircuits 0 (enc a).length
    measureProb (Circuit.eval (OracleCircuit.toCircuit D.width
        (languageOracleTable A D.queryWidth D.responseWidth) D.instructions)
      (ket (inputState D.width (false :: enc a)))) (accepting D.width) =
      ((univ.filter fun r : Fin (R (enc a).length) → Bool =>
        V (a, List.ofFn r) = true).card : ℝ) / 2 ^ R (enc a).length := by
  classical
  dsimp only [bppReplayDesc]
  let x := enc a
  let W := bppTotalW R T gatesSum 0 x.length
  let xB := bppXBase T 0 x.length
  have h1xB : x.length + 1 ≤ xB := by dsimp [xB, bppXBase]; omega
  have hrW : (xB + x.length) + R x.length ≤ W := by dsimp [W, bppTotalW, bppInW]; omega
  let U : Qubits W →ₗᵢ[ℂ] Qubits W :=
    (Quantum.Circuit.eval (OracleCircuit.toCircuit W (languageOracleTable A (T x.length + 1) 1)
      (bppAllPost R T stepCircuits outCircuits 0 x.length))).toLinearIsometry
  set X_moved := classicalRun (moveInputCodes xB x.length) (inputState W (false :: x))
  have hglue_eq (r : Fin (R x.length) → Bool) :
      glue (blockEmb (xB + x.length) hrW) r X_moved =
        bppStageKet machine A R T (W := W) xB x r 0 := funext fun q => by
    rw [glue_blockEmb_apply hrW, ← readBit_fin X_moved q,
      classicalRun_moveInputCodes h1xB (by omega) rfl,
      ← readBit_fin (bppStageKet machine A R T (W := W) xB x r 0) q,
      readBit_bppStageKet machine A R T xB x r (by dsimp [W, bppTotalW]; omega) 0 (Nat.zero_le _)]
    simp only [bppStageWord_getD machine A R T x r (Nat.zero_le _), List.getD_eq_getElem?_getD,
      List.getElem?_ofFn]
    split_ifs <;> try first | rfl | omega
    exact congrArg r (Fin.ext (by dsimp; omega))
  simp only [OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, Quantum.Circuit.ofCodes_append]
  rw [Quantum.Circuit.eval_ofCodes_ket (isClassical_moveInputCodes h1xB
      (by dsimp [x, W, xB, bppTotalW, bppInW]; omega)),
    eval_hadamardCodes_ket hrW X_moved fun i => by
      rw [← readBit_fin X_moved, blockEmb_apply_val,
        classicalRun_moveInputCodes h1xB (by omega) rfl, ite_eq_right (by omega)]]
  simp_rw [hglue_eq]
  have horth : Orthonormal ℂ fun r : Fin (R x.length) → Bool =>
      ket (bppStageKet machine A R T (W := W) xB x r 0) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ fun r₁ r₂ h => by
      simpa only [← hglue_eq, glue_comp] using congrArg (· ∘ blockEmb (xB + x.length) hrW) h
  have hU_ket (r) := bppAllPost_measureProb_ket machine stepCircuits outCircuits hstepEval houtEval
    hstepLen houtLen hreplay_out a r
  change measureProb (U _) _ = _
  rw [measureProb_map_sum_orthonormal U horth
      (fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R x.length) (accepting W)
      (fun r => V (a, List.ofFn r) = true)
      (fun r hr => by
        simpa only [U, LinearIsometryEquiv.coe_toLinearIsometry, ite_eq_left hr] using hU_ket r)
      (fun r hr => by
        simpa only [U, LinearIsometryEquiv.coe_toLinearIsometry, ite_eq_right hr] using hU_ket r),
    sum_const, nsmul_eq_mul, norm_pow, ← pow_mul, mul_comm (R x.length) 2, pow_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num),
    inv_pow, div_eq_mul_inv]

/-- **`BPP^A ⊆ BQP^A`** [Bernstein and Vazirani][BernsteinVazirani1997]: a classical bounded-error
polynomial-time oracle machine is simulated exactly on every random coin string by a uniform family
of quantum oracle circuits. -/
theorem BPPWithOracle_subset_BQPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : BPPWithOracle A enc ⊆ BQPWithOracle A enc := by
  classical
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨k, m, machine, q, hreplay⟩ := hV.exists_replayOutput
  let R : ℕ → ℕ := fun ℓ => p.eval ℓ
  let T : ℕ → ℕ := fun ℓ => q.eval (2 * ℓ + 1 + R ℓ)
  have hR_pt : ComputableInPolyTime R encUnary encUnary := by polytime [R]
  have hT_pt : ComputableInPolyTime T encUnary encUnary := by polytime [T]
  obtain ⟨stepCircuits, hstepCode, hstepEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := fun ls : ℕ × ℕ => bppInW R T ls.1) (m := fun ls : ℕ × ℕ => T ls.1 + 1)
      (by polytime [bppInW]) (by polytime)
      (computableInPolyTime_bppStepFn machine hR_pt hT_pt)
  obtain ⟨outCircuits, houtCode, houtEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := bppInW R T) (m := fun _ => 1) (by polytime [bppInW]) (.const 1)
      (computableInPolyTime_bppOutFn machine hR_pt hT_pt)
  let gatesSum : ℕ → ℕ := fun ℓ =>
    (((List.range (T ℓ)).map fun s => (stepCircuits (ℓ, s)).code.1).flatten).length +
      (outCircuits ℓ).code.1.length
  have hgatesSum_pt : ComputableInPolyTime gatesSum encUnary encUnary := by
    have _ := (ComputableInPolyTime.flatten encGate).comp
      (ComputableInPolyTime.mapWithInput
        (list := fun ℓ => List.range (T ℓ)) (f := fun ℓ s => (stepCircuits (ℓ, s)).code.1)
        (by polytime) hstepCode.fst')
    have _ := houtCode.fst'
    polytime [gatesSum]
  have hstepLen (ℓ s : ℕ) (hs : s < T ℓ) : (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ :=
    (List.sublist_flatten_of_mem
      (List.mem_map_of_mem (f := fun s => (stepCircuits (ℓ, s)).code.1)
        (List.mem_range.mpr hs))).length_le.trans (Nat.le_add_right _ _)
  let F : UniformOracleCircuitFamily :=
    { description n ℓ := bppReplayDesc R T gatesSum stepCircuits outCircuits n ℓ
      computableInPolyTime_description :=
        computableInPolyTime_bppReplayDesc stepCircuits outCircuits hR_pt hT_pt hgatesSum_pt
          hstepCode houtCode
      wellFormed n ℓ :=
        wellFormed_bppReplayDesc stepCircuits outCircuits hstepLen
          (fun _ => Nat.le_add_left _ _) n ℓ }
  refine mem_BQPWithOracle.mpr ⟨F, fun a => ?_⟩
  rw [F.languageAcceptProb_eq, F.languageRun_eq,
    eval_bppReplay_acceptProb_eq machine stepCircuits outCircuits hstepEval houtEval hstepLen
      (fun _ => Nat.le_add_left _ _) (fun a' r => by
        have hrep := hreplay (a', List.ofFn r)
        simp only [length_encProd, encBits_apply, List.length_ofFn] at hrep
        exact congrArg (·.headD false) hrep) a]
  have hpos : (0 : ℝ) < 2 ^ p.eval (enc a).length := by positivity
  refine ⟨fun ha => (le_div_iff₀ hpos).mpr (by
      have := (hL a).1 ha
      cast_linarith),
    fun hna => (div_le_iff₀ hpos).mpr (by
      have := boundedErrorAt_false_iff.mp ((hL a).2 hna)
      dsimp only [acceptCount] at this
      cast_linarith)⟩

/-- **`P^A ⊆ BQP^A`**: deterministic polynomial-time oracle computation embeds into bounded-error
quantum polynomial-time oracle computation via `P^A ⊆ BPP^A ⊆ BQP^A`. -/
theorem PWithOracle_subset_BQPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : PWithOracle A enc ⊆ BQPWithOracle A enc :=
  (PWithOracle_subset_BPPWithOracle A enc).trans (BPPWithOracle_subset_BQPWithOracle A enc)

end Cslib.Complexity
