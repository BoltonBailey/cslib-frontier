/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.QIP
public import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Tactic.PolyTime

/-!
# `QMA ⊆ QIP`

A `QMA` verification is a quantum interactive proof with a single message, from the prover: the
prover sends the witness and the verifier runs its circuit. This file makes that precise for the
uniform models of the library. A verifier family `V` (`Cslib.Quantum.UniformVerifierFamily`)
becomes the interactive verifier `Cslib.Quantum.UniformInteractiveVerifier.ofVerifierFamily V`,
whose only exchange has an empty verifier turn. Its private register is the register of `V`, its
message register has the witness length of `V`, and its final turn is the circuit of `V` with the
witness qubits `n, …, n + w - 1` renumbered to the message qubits. On the empty input with a
nonempty witness, qubit `0` of `V` is a witness qubit, so the final turn ends with a swap that
returns the answer to qubit `0`, which the interactive verifier measures.

A prover strategy is a unitary `U` on the message register and `p` private qubits, applied to
zeros. Writing `U |0⟩ = ∑_z ψ_z ⊗ |z⟩` over the basis strings `z` of the private qubits, the
interactive verifier accepts with probability `∑_z V.acceptProb x ψ_z`, and `∑_z ‖ψ_z‖² = 1`.
Hence:

* every unit witness `ψ` is sent by a prover without private qubits, by any unitary that maps
  `|0⟩` to `ψ`, and is accepted exactly as `V` accepts `ψ`
  (`Cslib.Quantum.UniformInteractiveVerifier.exists_strategy_ofVerifierFamily`);
* a bound `s` on the acceptance probability of `V` over unit witnesses bounds the acceptance
  probability against every prover, whatever the size of its private register
  (`Cslib.Quantum.UniformInteractiveVerifier.acceptProb_ofVerifierFamily_le`). A prover entangled
  with its private qubits sends a mixed witness, which does no better than a pure one.

So `QMA ⊆ QIP` (`Cslib.Complexity.QMA_subset_QIP`). This is the inclusion `QMA ⊆ QIP(1) ⊆ QIP`
behind the identification `QIP(1) = QMA` noted in [Watrous2008, §VI.2]. The source states it
without proof, and the proof here is direct. The converse inclusion `QIP(1) ⊆ QMA` and the
message-count classes `QIP(m)` are not formalized.

## Main definitions

* `Cslib.Quantum.UniformInteractiveVerifier.ofVerifierFamily`: a `QMA` verifier family as a
  one-message interactive verifier.

## Main results

* `Cslib.Quantum.UniformInteractiveVerifier.exists_strategy_ofVerifierFamily`: a prover sends any
  unit witness.
* `Cslib.Quantum.UniformInteractiveVerifier.acceptProb_ofVerifierFamily_le`: soundness against
  every prover.
* `Cslib.Complexity.PromiseQMA_subset_PromiseQIP`, `Cslib.Complexity.QMA_subset_QIP`: `QMA ⊆ QIP`,
  for promise problems and for decision problems.

## References

* [J. Watrous, *Quantum computational complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM

namespace UniformInteractiveVerifier

/-- The wire numbering that moves the witness qubits `n, …, n + w - 1` of a `QMA` verifier to the
message qubits `m, …, m + w - 1` and fixes every other qubit. -/
private def verifierWireMap (n w m j : ℕ) : ℕ :=
  if decide (n ≤ j) && decide (j < n + w) then m + (j - n) else j

private theorem verifierWireMap_of_not_mem {n w m j : ℕ} (h : ¬(n ≤ j ∧ j < n + w)) :
    verifierWireMap n w m j = j := by
  simp only [verifierWireMap, Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte]

private def verifierWireEmb (n w m : ℕ) : Fin m ↪ Fin (m + w) where
  toFun i := ⟨verifierWireMap n w m i.val, by
    unfold verifierWireMap
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · omega⟩
  inj' i j hij := by
    have hval := congrArg Fin.val hij
    simp only [verifierWireMap] at hval
    ext
    split_ifs at hval with hi hj hj <;>
      simp_all only [Bool.and_eq_true, decide_eq_true_eq] <;> omega

private theorem wellFormed_relabel_gateCode {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : GateCode} (hg : g.WellFormed m) :
    (PhaseGateCode.relabel ρ ⟨false, g⟩).WellFormed N := by
  rw [← PhaseGateCode.isSome_toPlacedGate?_iff,
    PhaseGateCode.toPlacedGate?_relabel e ρ hρ (c := ⟨false, g⟩) hg, Option.isSome_map,
    PhaseGateCode.isSome_toPlacedGate?_iff]
  exact hg

/-- The final turn of the interactive verifier of a `QMA` verifier `V`: the gates of `V` with the
witness qubits renumbered to the message register. On the empty input with a nonempty witness,
qubit `0` of `V` is a witness qubit, now qubit `V.width 0`, and a final swap returns it to qubit
`0`. -/
private def verifierFinalTurn (V : UniformVerifierFamily) (n : ℕ) : List PhaseGateCode :=
  (V.gates n).map (fun g =>
    PhaseGateCode.relabel (verifierWireMap n (V.witnessLength n) (V.width n)) ⟨false, g⟩) ++
    if (n == 0) && decide (0 < V.witnessLength n) then
      (GateCode.swapCodes (V.width n)).map fun g => ⟨false, g⟩
    else []

private theorem computableInPolyTime_verifierFinalTurn (V : UniformVerifierFamily) :
    ComputableInPolyTime (verifierFinalTurn V) encUnary (encList encPhaseGateCode) := by
  have _ := V.computableInPolyTime_width
  have _ := V.computableInPolyTime_witnessLength
  have hwire : ComputableInPolyTime
      (fun p : ℕ × ℕ => verifierWireMap p.1 (V.witnessLength p.1) (V.width p.1) p.2)
      (encProd encUnary encUnary) encUnary := by polytime [verifierWireMap]
  have hrel : ComputableInPolyTime (fun p : ℕ × GateCode => PhaseGateCode.relabel
      (verifierWireMap p.1 (V.witnessLength p.1) (V.width p.1)) ⟨false, p.2⟩)
      (encProd encUnary encGateCode) encPhaseGateCode := by
    have _ := hwire.comp (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × GateCode => (p.1, p.2.target)) (encProd encUnary encGateCode) _)
    have _ := ComputableInPolyTime.mapWith hwire (.fst encUnary encGateCode)
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.controls)
        (encProd encUnary encGateCode) _)
    dsimp only [PhaseGateCode.relabel, GateCode.relabel]
    fun_prop
  have _ := ComputableInPolyTime.mapWithInput
    (f := fun n g => PhaseGateCode.relabel
      (verifierWireMap n (V.witnessLength n) (V.width n)) ⟨false, g⟩)
    V.computableInPolyTime_gates hrel
  polytime [verifierFinalTurn, GateCode.swapCodes, GateCode.swapWireCodes]

/-- **A `QMA` verifier family as a one-message interactive verifier.** The only exchange has an
empty verifier turn, after which the prover sends the witness in the message register. The final
turn is the circuit of `V` with its witness qubits renumbered to the message register. -/
def ofVerifierFamily (V : UniformVerifierFamily) : UniformInteractiveVerifier where
  privateWidth := V.width
  messageWidth := V.witnessLength
  exchangeTurns _ := [[]]
  finalTurn := verifierFinalTurn V
  computableInPolyTime_privateWidth := V.computableInPolyTime_width
  computableInPolyTime_messageWidth := V.computableInPolyTime_witnessLength
  computableInPolyTime_exchangeTurns := .const _
  computableInPolyTime_finalTurn := computableInPolyTime_verifierFinalTurn V
  le_privateWidth := V.le_width
  privateWidth_pos := V.width_pos
  wellFormed n gates hgates g hg := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hgates
    rcases hgates with rfl | rfl
    · simp at hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact wellFormed_relabel_gateCode (verifierWireEmb n (V.witnessLength n) (V.width n))
          (verifierWireMap n (V.witnessLength n) (V.width n)) (fun _ => rfl)
          (V.wellFormed n g' hg')
      · split_ifs at hg with hc
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          exact (GateCode.isClassical_swapCodes (V.width_pos n) (by omega) g' hg').2
        · simp at hg

/-- The unnormalized message state `ψ_z` that the prover unitary `U` leaves beside the basis string
`z` of its private qubits: `U |0⟩ = ∑_z ψ_z ⊗ |z⟩`. -/
private noncomputable def proverSlice {w p : ℕ} (U : Gate (w + p)) (z : Fin p → Bool) :
    Qubits w :=
  WithLp.toLp 2 fun b =>
    (U : Matrix (Fin (w + p) → Bool) (Fin (w + p) → Bool) ℂ) (Fin.append b z) (fun _ => false)

private theorem sum_norm_sq_proverSlice {w p : ℕ} (U : Gate (w + p)) :
    ∑ z : Fin p → Bool, ‖proverSlice U z‖ ^ 2 = 1 := by
  rw [← one_pow 2, ← norm_ket (fun _ : Fin (w + p) => false),
    ← LinearIsometryEquiv.norm_map (unitaryEquiv U), EuclideanSpace.norm_sq_eq,
    ← (Fin.appendEquiv w p).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => (EuclideanSpace.norm_sq_eq _).trans
    (Finset.sum_congr rfl fun b _ => by
      simp [proverSlice, Fin.appendEquiv, unitaryEquiv_apply, Matrix.mulVec, dotProduct])

private theorem measureProb_prover_then_verifier {m w p : ℕ} (hm : 0 < m)
    (x : List Bool) (hx : x.length ≤ m) (U : Gate (w + p)) (C : Circuit (m + w)) :
    measureProb
        (Circuit.run
          ([⟨w + p, U, blockEmb m (Nat.add_assoc m w p).ge⟩] ++ C.mapWires (Fin.castAddEmb p))
          (inputState (m + w + p) x))
        (accepting (m + w + p)) =
      ∑ z : Fin p → Bool,
        measureProb
          (C.eval (embedState (blockEmb m le_rfl) (inputState (m + w) x) (proverSlice U z)))
          (accepting (m + w)) := by
  set emb := blockEmb m (Nat.add_assoc m w p).ge
  let φ (z : Fin p → Bool) : Qubits (m + w) :=
    embedState (blockEmb m le_rfl) (inputState (m + w) x) (proverSlice U z)
  have hψ₀ : PlacedGate.eval ⟨w + p, U, emb⟩ (ket (inputState (m + w + p) x)) =
      ∑ z, embedState (Fin.castAddEmb p) (Fin.append (fun _ => false) z) (φ z) := by
    have hU : unitaryEquiv U (ket fun _ => false) =
        ∑ z, ∑ b, (proverSlice U z).ofLp b • ket (Fin.append b z) := by
      rw [← sum_smul_ket (unitaryEquiv U _), ← (Fin.appendEquiv w p).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => by
        simp [proverSlice, Fin.appendEquiv, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hglue (z : Fin p → Bool) (b : Fin w → Bool) :
        glue emb (Fin.append b z) (inputState (m + w + p) x) =
          glue (Fin.castAddEmb p) (glue (blockEmb m le_rfl) b (inputState (m + w) x))
            (Fin.append (fun _ => false) z) := funext <| Fin.addCases (fun j => by
      rw [show Fin.castAdd p j = Fin.castAddEmb p j from rfl, glue_apply_emb]
      by_cases hjm : j.val < m
      · rw [glue_of_not _ _ _ fun i hi => absurd (congrArg Fin.val hi) (by simp [emb]; omega),
          glue_of_not _ _ _ fun i hi => absurd (congrArg Fin.val hi) (by simp; omega)]
        rfl
      · rw [show Fin.castAddEmb p j = emb (Fin.castAdd p ⟨j.val - m, by omega⟩) from
            Fin.ext (by simp [emb]; omega), glue_apply_emb, Fin.append_left]
        exact (glue_apply_emb (blockEmb m le_rfl) b (inputState (m + w) x)
          ⟨j.val - m, by omega⟩).symm.trans (congrArg _ (Fin.ext (by simp; omega)))) fun c => by
      rw [glue_of_not (Fin.castAddEmb p) _ _ fun i hi =>
          absurd (congrArg Fin.val hi) (by simp; omega),
        Fin.append_right, show Fin.natAdd (m + w) c = emb (Fin.natAdd w c) from
          Fin.ext (by simp [emb]; omega), glue_apply_emb, Fin.append_right]
    rw [show ket (inputState (m + w + p) x) =
        embedState emb (inputState (m + w + p) x) (ket fun _ => false) by
          rw [embedState_ket, show (fun _ => false) = inputState (m + w + p) x ∘ emb from
            funext fun i => by simp [emb, inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega : x.length ≤ i.val + m)], glue_self],
      PlacedGate.eval, PlacedGate.matrix, eval_place_embedState, hU, map_sum]
    exact Finset.sum_congr rfl fun z _ => by
      simp only [φ, embedState_eq_sum (blockEmb m le_rfl), map_sum, map_smul, embedState_ket, hglue]
  have hmp {k : ℕ} (ψ : Qubits k) : measureProb ψ (accepting k) =
      ∑ y, if y ∈ accepting k then ‖ψ.ofLp y‖ ^ 2 else 0 := by simp [measureProb]
  simp only [Circuit.run, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, hψ₀, map_sum,
    Circuit.eval_mapWires_embedState, hmp]
  rw [← (Fin.appendEquiv (m + w) p).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v _ => ?_
  dsimp only [Fin.appendEquiv, Equiv.coe_fn_mk]
  have hag (z') :
      AgreeOff (Fin.castAddEmb p) (Fin.append v z) (Fin.append (fun _ => false) z') ↔ z = z' :=
    ⟨fun h => funext fun c => by
        simpa using h (Fin.natAdd (m + w) c) fun i hi =>
          absurd (congrArg Fin.val hi) (by simp; omega),
      fun h => Fin.addCases (fun a hj => (hj a rfl).elim) fun c _ => by simp [h]⟩
  simp [WithLp.ofLp_sum, embedState_apply, hag, φ,
    show Fin.append v z ∘ Fin.castAdd p = v from funext (Fin.append_left v z),
    mem_accepting (by omega : 0 < m + w + p), mem_accepting (by omega : 0 < m + w),
    show Fin.append v z ⟨0, by omega⟩ = v ⟨0, by omega⟩ from Fin.append_left v z ⟨0, by omega⟩]

private theorem embedState_message_eq_verifier (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    embedState (blockEmb (V.width x.length) le_rfl)
        (inputState (V.width x.length + V.witnessLength x.length) x) ψ =
      embedState (verifierWireEmb x.length (V.witnessLength x.length) (V.width x.length))
        (inputState (V.width x.length + V.witnessLength x.length) x)
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ) := by
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let e : Fin m ↪ Fin (m + w) := verifierWireEmb n w m
  have hnw : n + w ≤ m := V.add_witnessLength_le n
  change embedState (blockEmb m le_rfl) (inputState (m + w) x) ψ =
    embedState e (inputState (m + w) x) (embedState (V.witnessQubits n) (inputState m x) ψ)
  rw [embedState_eq_sum, embedState_eq_sum (V.witnessQubits n), map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [map_smul, embedState_ket]
  congr 2
  funext j
  by_cases hjm : j.val < m
  · rw [glue_of_not _ _ _ fun i hi => absurd (congrArg Fin.val hi) (by simp; omega)]
    by_cases hwin : n ≤ j.val ∧ j.val < n + w
    · refine (glue_of_not _ _ _ fun i hi => ?_).symm
      have hval : verifierWireMap n w m i.val = j.val := congrArg Fin.val hi
      unfold verifierWireMap at hval
      split_ifs at hval with h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
    · have hej : e ⟨j.val, hjm⟩ = j := Fin.ext (verifierWireMap_of_not_mem hwin)
      rw [← hej, glue_apply_emb, glue_of_not _ _ _ fun i hi => absurd (congrArg Fin.val hi)
        (by simp [UniformVerifierFamily.witnessQubits]; omega), hej]
      rfl
  · have hjlt : j.val < m + w := j.isLt
    rw [show j = blockEmb m le_rfl ⟨j.val - m, by omega⟩ from Fin.ext (by simp; omega),
      glue_apply_emb,
      show blockEmb m le_rfl _ = e (V.witnessQubits n ⟨j.val - m, by omega⟩) from
        Fin.ext (by simp [e, verifierWireEmb, verifierWireMap,
          UniformVerifierFamily.witnessQubits, show j.val - m + n < n + w by omega]; omega),
      glue_apply_emb, glue_apply_emb]

private theorem measureProb_verifierFinalTurn (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    measureProb
        ((Circuit.ofPhaseCodes (V.width x.length + V.witnessLength x.length)
            (verifierFinalTurn V x.length)).eval
          (embedState (blockEmb (V.width x.length) le_rfl)
            (inputState (V.width x.length + V.witnessLength x.length) x) ψ))
        (accepting (V.width x.length + V.witnessLength x.length)) =
      V.acceptProb x ψ := by
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let e : Fin m ↪ Fin (m + w) := verifierWireEmb n w m
  let φ : Qubits m := (Circuit.ofCodes m (V.gates n)).eval
    (embedState (V.witnessQubits n) (inputState m x) ψ)
  have hsplit : Circuit.ofPhaseCodes (m + w) (verifierFinalTurn V n) =
      (Circuit.ofCodes m (V.gates n)).mapWires e ++
        if (n == 0) && decide (0 < w) then
          Circuit.ofCodes (m + w) (GateCode.swapCodes m) else [] := by
    rw [verifierFinalTurn, Circuit.ofPhaseCodes, List.filterMap_append]
    refine congrArg₂ (· ++ ·) ?_ (by split_ifs <;> [exact Circuit.ofPhaseCodes_map _; rfl])
    rw [← Circuit.ofPhaseCodes_map (V.gates n)]
    simpa [Circuit.ofPhaseCodes, List.map_map, Function.comp_def] using
      Circuit.ofPhaseCodes_map_relabel e (verifierWireMap n w m) (fun _ => rfl)
        (codes := (V.gates n).map (PhaseGateCode.mk false))
        (fun c hc => match List.mem_map.mp hc with | ⟨g, hg, h⟩ => h ▸ V.wellFormed n g hg)
  have hmw : 0 < m + w := Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right m w)
  change measureProb ((Circuit.ofPhaseCodes (m + w) (verifierFinalTurn V n)).eval
    (embedState (blockEmb m le_rfl) (inputState (m + w) x) ψ)) (accepting (m + w)) = _
  rw [hsplit, embedState_message_eq_verifier V x ψ, Circuit.eval_append,
    Circuit.eval_mapWires_embedState]
  change measureProb ((if (n == 0) && decide (0 < w) then
      Circuit.ofCodes (m + w) (GateCode.swapCodes m) else []).eval
    (embedState e (inputState (m + w) x) φ)) (accepting (m + w)) = measureProb φ (accepting m)
  by_cases hc : ((n == 0) && decide (0 < w)) = true
  · have hcn : n = 0 ∧ 0 < w := by simpa using hc
    have he0 : e ⟨0, V.width_pos n⟩ = ⟨m, by omega⟩ :=
      Fin.ext (by simp [e, verifierWireEmb, verifierWireMap, hcn.1, hcn.2])
    rw [ite_eq_left hc, Circuit.measureProb_eval_ofCodes
      (GateCode.isClassical_swapCodes (V.width_pos n) (by omega))]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans
      ((sum_agreeOff_comp e (inputState (m + w) x) fun z =>
        if z ∈ accepting m then ‖φ.ofLp z‖ ^ 2 else 0).trans (by simp [measureProb]))
    rw [if_congr (by
        rw [mem_accepting_classicalRun_swapCodes (V.width_pos n) (by omega),
          readBit_of_lt _ (by omega), mem_accepting (V.width_pos n), Function.comp_apply, he0] :
        _ ↔ y ∘ e ∈ accepting m) rfl rfl, embedState_apply]
    split_ifs <;> simp
  · rw [ite_eq_right hc, Circuit.eval_nil]
    exact measureProb_embedState_accepting (V.width_pos n) hmw e
      (Fin.ext <| verifierWireMap_of_not_mem (j := 0) fun ⟨h1, h2⟩ => hc (by simp; omega)) _ _

/-- The index of the only prover response to `ofVerifierFamily V`. -/
private abbrev firstTurnIdx (V : UniformVerifierFamily) (n : ℕ) :
    Fin ((ofVerifierFamily V).exchangeTurns n).length :=
  ⟨0, Nat.zero_lt_one⟩

private theorem acceptProb_ofVerifierFamily (V : UniformVerifierFamily) (x : List Bool)
    {p : ℕ} (strategy : (ofVerifierFamily V).Strategy x.length p) :
    (ofVerifierFamily V).acceptProb x strategy =
      ∑ z : Fin p → Bool,
        V.acceptProb x (proverSlice (strategy (firstTurnIdx V x.length)) z) :=
  ((ofVerifierFamily V).acceptProb_eq_measureProb x strategy).trans <|
    (measureProb_prover_then_verifier (V.width_pos x.length) x (V.le_width x.length)
      (strategy (firstTurnIdx V x.length))
      (Circuit.ofPhaseCodes _ (verifierFinalTurn V x.length))).trans
      (Finset.sum_congr rfl fun _ _ => measureProb_verifierFinalTurn V x _)

/-- **A prover sends any unit witness**: for every unit witness state `ψ` of a `QMA` verifier `V`,
some prover without private qubits is accepted by `ofVerifierFamily V` exactly as `V` accepts
`ψ`. -/
theorem exists_strategy_ofVerifierFamily (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) (hψ : ‖ψ‖ = 1) :
    ∃ strategy : (ofVerifierFamily V).Strategy x.length 0,
      (ofVerifierFamily V).acceptProb x strategy = V.acceptProb x ψ := by
  obtain ⟨U, hU⟩ := exists_gate_prep ψ hψ
  let strategy : (ofVerifierFamily V).Strategy x.length 0 := fun _ => U
  refine ⟨strategy, ?_⟩
  rw [acceptProb_ofVerifierFamily, Fintype.sum_unique]
  refine congrArg (V.acceptProb x) ?_
  ext b
  have happ (z : Fin 0 → Bool) : Fin.append b z = b := funext fun i => Fin.append_left b z i
  simpa [proverSlice, strategy, happ, unitaryEquiv_apply, Matrix.mulVec, dotProduct] using
    congrArg (fun φ : Qubits (V.witnessLength x.length) => φ.ofLp b) hU

/-- **Soundness against every prover**: a bound `s` on the acceptance probability of a `QMA`
verifier `V` over unit witness states bounds the acceptance probability of `ofVerifierFamily V`
against every prover strategy, with any number `p` of private qubits. -/
theorem acceptProb_ofVerifierFamily_le (V : UniformVerifierFamily) (x : List Bool) {s : ℝ}
    (hs : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ s)
    {p : ℕ} (strategy : (ofVerifierFamily V).Strategy x.length p) :
    (ofVerifierFamily V).acceptProb x strategy ≤ s := by
  rw [acceptProb_ofVerifierFamily]
  calc ∑ z : Fin p → Bool, V.acceptProb x (proverSlice (strategy (firstTurnIdx V x.length)) z)
      ≤ ∑ z : Fin p → Bool, s * ‖proverSlice (strategy (firstTurnIdx V x.length)) z‖ ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        let φ : Qubits (V.witnessLength x.length) :=
          proverSlice (strategy (firstTurnIdx V x.length)) z
        change V.acceptProb x φ ≤ s * ‖φ‖ ^ 2
        by_cases hφ : φ = 0
        · simpa [hφ] using (V.acceptProb_smul x 0 0).le
        · have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
          have hsmul := V.acceptProb_smul x (‖φ‖ : ℂ) ((‖φ‖ : ℂ)⁻¹ • φ)
          rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hsmul
          nlinarith [hs ((‖φ‖ : ℂ)⁻¹ • φ) (by simp [norm_smul, hpos.ne']), sq_nonneg ‖φ‖]
    _ = s := by rw [← Finset.mul_sum, sum_norm_sq_proverSlice, mul_one]

end UniformInteractiveVerifier

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum

variable {α : Type} {enc : α ↪ List Bool}

/-- **`QMA ⊆ QIP` for promise problems**: a `QMA` verifier with completeness `2 / 3` and soundness
`1 / 3` is a one-message quantum interactive proof with the same bounds. -/
theorem PromiseQMA_subset_PromiseQIP :
    PromiseQMA enc ⊆ PromiseQIP enc := by
  rintro Q ⟨V, hV⟩
  refine ⟨.ofVerifierFamily V, fun a ha => ?_, fun a ha _ strategy =>
    UniformInteractiveVerifier.acceptProb_ofVerifierFamily_le V (enc a) ((hV a).2 ha) strategy⟩
  obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
  obtain ⟨strategy, hprob⟩ :=
    UniformInteractiveVerifier.exists_strategy_ofVerifierFamily V (enc a) ψ hψ
  exact ⟨0, strategy, hprob.symm ▸ hacc⟩

/-- **`QMA ⊆ QIP`**: the witness is the prover's only message. -/
theorem QMA_subset_QIP : QMA enc ⊆ QIP enc :=
  fun _ hA => PromiseQMA_subset_PromiseQIP hA

end Cslib.Complexity
