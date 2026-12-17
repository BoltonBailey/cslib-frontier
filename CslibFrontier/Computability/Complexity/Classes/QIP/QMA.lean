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

private theorem verifierWireMap_of_mem {n w m j : ℕ} (h1 : n ≤ j) (h2 : j < n + w) :
    verifierWireMap n w m j = m + (j - n) := by
  simp [verifierWireMap, h1, h2]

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
  have hgates := V.computableInPolyTime_gates
  have hwire : ComputableInPolyTime
      (fun p : ℕ × ℕ => verifierWireMap p.1 (V.witnessLength p.1) (V.width p.1) p.2)
      (encProd encUnary encUnary) encUnary := by polytime [verifierWireMap]
  have hrel : ComputableInPolyTime
      (fun p : ℕ × GateCode =>
        PhaseGateCode.relabel
          (verifierWireMap p.1 (V.witnessLength p.1) (V.width p.1)) ⟨false, p.2⟩)
      (encProd encUnary encGateCode) encPhaseGateCode := by
    have hpt : ComputableInPolyTime (fun p : ℕ × GateCode => (p.1, p.2.target))
        (encProd encUnary encGateCode) (encProd encUnary encUnary) := by fun_prop
    have _ : ComputableInPolyTime
        (fun p : ℕ × GateCode =>
          verifierWireMap p.1 (V.witnessLength p.1) (V.width p.1) p.2.target)
        (encProd encUnary encGateCode) encUnary :=
      hwire.comp hpt
    have _ : ComputableInPolyTime
        (fun p : ℕ × GateCode =>
          p.2.controls.map (verifierWireMap p.1 (V.witnessLength p.1) (V.width p.1)))
        (encProd encUnary encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith hwire
        (ComputableInPolyTime.fst encUnary encGateCode) (by fun_prop)
    dsimp only [PhaseGateCode.relabel, GateCode.relabel]
    fun_prop
  have _ : ComputableInPolyTime
      (fun n => (V.gates n).map fun g =>
        PhaseGateCode.relabel (verifierWireMap n (V.witnessLength n) (V.width n)) ⟨false, g⟩)
      encUnary (encList encPhaseGateCode) :=
    ComputableInPolyTime.mapWithInput hgates hrel
  have _ : ComputableInPolyTime
      (fun n => if (n == 0) && decide (0 < V.witnessLength n) then
        (GateCode.swapCodes (V.width n)).map fun g => ⟨false, g⟩
      else [])
      encUnary (encList encPhaseGateCode) := by
    simp only [GateCode.swapCodes, GateCode.swapWireCodes, List.map_cons, List.map_nil]
    polytime
  polytime [verifierFinalTurn]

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
  have hsum : ∑ z : Fin p → Bool, ‖proverSlice U z‖ ^ 2 =
      ∑ v : Fin (w + p) → Bool,
        ‖(U : Matrix (Fin (w + p) → Bool) (Fin (w + p) → Bool) ℂ) v (fun _ => false)‖ ^ 2 := by
    rw [← (Fin.appendEquiv w p).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hcol :
      ∑ v : Fin (w + p) → Bool,
          ‖(U : Matrix (Fin (w + p) → Bool) (Fin (w + p) → Bool) ℂ) v (fun _ => false)‖ ^ 2 =
        ‖unitaryEquiv U (ket (fun _ : Fin (w + p) => false))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Matrix.mulVec, dotProduct]
  rw [hsum, hcol, LinearIsometryEquiv.norm_map, norm_ket, one_pow]

private theorem proverWires_append {m w p : ℕ} (v : Fin (m + w) → Bool) (z : Fin p → Bool) :
    Fin.append v z ∘ blockEmb m (Nat.add_assoc m w p).ge =
      Fin.append (v ∘ blockEmb m le_rfl) z := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.append_left]
    have hidx : blockEmb m (Nat.add_assoc m w p).ge (Fin.castAdd p a) =
        Fin.castAdd p (blockEmb m le_rfl a) := Fin.ext (by simp)
    simp only [Function.comp_apply, hidx, Fin.append_left]
  · rw [Fin.append_right]
    have hidx : blockEmb m (Nat.add_assoc m w p).ge (Fin.natAdd w b) =
        Fin.natAdd (m + w) b := Fin.ext (by simp; omega)
    simp only [Function.comp_apply, hidx, Fin.append_right]

private theorem agreeOff_proverWires_append_iff {m w p : ℕ} {x : List Bool}
    (v : Fin (m + w) → Bool) (z : Fin p → Bool) :
    AgreeOff (blockEmb m (Nat.add_assoc m w p).ge) (Fin.append v z)
        (inputState (m + w + p) x) ↔
      AgreeOff (blockEmb m le_rfl) v (inputState (m + w) x) := by
  constructor
  · intro h j hj
    have hjp : ∀ i : Fin (w + p),
        blockEmb m (Nat.add_assoc m w p).ge i ≠ Fin.castAdd p j := by
      intro i hi
      have hval := congrArg Fin.val hi
      simp only [blockEmb_apply_val, Fin.val_castAdd] at hval
      exact hj ⟨j.val - m, by omega⟩ (Fin.ext (by simp; omega))
    have h' := h (Fin.castAdd p j) hjp
    simpa only [Fin.append_left, inputState, Fin.val_castAdd] using h'
  · intro h j
    induction j using Fin.addCases with
    | left a =>
      intro hj
      have ha : ∀ i : Fin w, blockEmb m le_rfl i ≠ a := fun i hi =>
        hj (Fin.castAdd p i) (Fin.ext (by simpa using congrArg Fin.val hi))
      have h' := h a ha
      simpa only [Fin.append_left, inputState, Fin.val_castAdd] using h'
    | right b =>
      intro hj
      exact absurd (Fin.ext (by simp; omega) :
        blockEmb m (Nat.add_assoc m w p).ge (Fin.natAdd w b) = Fin.natAdd (m + w) b)
        (hj (Fin.natAdd w b))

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
  set gP : PlacedGate (m + w + p) := ⟨w + p, U, blockEmb m (Nat.add_assoc m w p).ge⟩
  set ψ₀ : Qubits (m + w + p) := gP.eval (ket (inputState (m + w + p) x))
  have hrun :
      Circuit.run ([gP] ++ C.mapWires (Fin.castAddEmb p)) (inputState (m + w + p) x) =
        (C.mapWires (Fin.castAddEmb p)).eval ψ₀ := by
    simp [Circuit.run, ψ₀]
  have hinput_zero : inputState (m + w + p) x ∘ gP.wires = fun _ => false := by
    funext i
    simp only [Function.comp_apply, gP, inputState, blockEmb_apply_val, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : x.length ≤ i.val + m), Option.getD_none]
  have hψ₀ (v : Fin (m + w) → Bool) (z : Fin p → Bool) :
      ψ₀.ofLp (Fin.append v z) =
        (embedState (blockEmb m le_rfl) (inputState (m + w) x) (proverSlice U z)).ofLp v := by
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, embedState_apply]
    have hcond : (∀ j, (¬∃ i, gP.wires i = j) →
        Fin.append v z j = inputState (m + w + p) x j) ↔
        AgreeOff (blockEmb m le_rfl) v (inputState (m + w) x) := by
      rw [← agreeOff_proverWires_append_iff (m := m) (w := w) (p := p) (x := x) v z]
      exact forall_congr' fun j => by simp [gP]
    rw [if_congr hcond rfl rfl]
    split_ifs
    · change (U : Matrix (Fin (w + p) → Bool) (Fin (w + p) → Bool) ℂ)
          (Fin.append v z ∘ blockEmb m (Nat.add_assoc m w p).ge)
          (inputState (m + w + p) x ∘ gP.wires) = _
      rw [proverWires_append, hinput_zero]
      rfl
    · rfl
  have heval (v : Fin (m + w) → Bool) (z : Fin p → Bool) :
      ((C.mapWires (Fin.castAddEmb p)).eval ψ₀).ofLp (Fin.append v z) =
        (C.eval (embedState (blockEmb m le_rfl) (inputState (m + w) x)
          (proverSlice U z))).ofLp v := by
    simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Circuit.matrix_mapWires, ite_mul, zero_mul]
    rw [← (Fin.appendEquiv (m + w) p).sum_comp, Fintype.sum_prod_type]
    have hagree (v' : Fin (m + w) → Bool) (z' : Fin p → Bool) :
        AgreeOff (Fin.castAddEmb p) (Fin.append v z) (Fin.append v' z') ↔ z = z' := by
      constructor
      · intro h
        funext b
        have h' := h (Fin.natAdd (m + w) b) fun i hi => by
          have := congrArg Fin.val hi
          simp at this
          omega
        simpa only [Fin.append_right] using h'
      · rintro rfl j
        induction j using Fin.addCases with
        | left a => intro hj; exact absurd rfl (hj a)
        | right b => intro _; simp only [Fin.append_right]
    have happ (w' : Fin (m + w) → Bool) (z' : Fin p → Bool) :
        Fin.appendEquiv (m + w) p (w', z') = Fin.append w' z' := rfl
    have hcomp (w' : Fin (m + w) → Bool) (z' : Fin p → Bool) :
        Fin.append w' z' ∘ (Fin.castAddEmb p : Fin (m + w) → Fin (m + w + p)) = w' := by
      funext i
      exact Fin.append_left w' z' i
    refine Finset.sum_congr rfl fun v' _ => ?_
    simp only [happ, hagree, hcomp]
    rw [Finset.sum_eq_single z (fun z' _ hz' => ite_eq_right (Ne.symm hz')) (by simp)]
    rw [ite_eq_left rfl, hψ₀]
  rw [hrun, measureProb, ← Finset.univ_inter (accepting (m + w + p)),
    ← Finset.filter_mem_eq_inter, Finset.sum_filter,
    ← (Fin.appendEquiv (m + w) p).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [measureProb, ← Finset.univ_inter (accepting (m + w)),
    ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hacc : Fin.append v z ∈ accepting (m + w + p) ↔ v ∈ accepting (m + w) := by
    rw [mem_accepting (by omega), mem_accepting (by omega)]
    have h0 : (⟨0, by omega⟩ : Fin (m + w + p)) = Fin.castAdd p ⟨0, by omega⟩ := rfl
    rw [h0, Fin.append_left]
  change (if Fin.append v z ∈ accepting (m + w + p) then
      ‖((C.mapWires (Fin.castAddEmb p)).eval ψ₀).ofLp (Fin.append v z)‖ ^ 2 else 0) = _
  rw [heval]
  exact if_congr hacc rfl rfl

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
  have hcomp : ∀ i : Fin w, e (V.witnessQubits n i) = blockEmb m le_rfl i := fun i => by
    ext
    change verifierWireMap n w m (i.val + n) = i.val + m
    rw [verifierWireMap_of_mem (by omega) (by omega)]
    omega
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [map_smul, embedState_ket]
  congr 2
  funext j
  by_cases hjm : j.val < m
  · have hnot_blk : ∀ i : Fin w, blockEmb m le_rfl i ≠ j := fun i hi => by
      have := congrArg Fin.val hi
      simp only [blockEmb_apply_val] at this
      omega
    rw [glue_of_not _ _ _ hnot_blk]
    by_cases hwin : n ≤ j.val ∧ j.val < n + w
    · have hnot_e : ∀ i : Fin m, e i ≠ j := fun i hi => by
        have hval : verifierWireMap n w m i.val = j.val := congrArg Fin.val hi
        by_cases hiw : n ≤ i.val ∧ i.val < n + w
        · rw [verifierWireMap_of_mem hiw.1 hiw.2] at hval; omega
        · rw [verifierWireMap_of_not_mem hiw] at hval; omega
      rw [glue_of_not _ _ _ hnot_e]
    · let hj : Fin m := ⟨j.val, hjm⟩
      have hej : e hj = j := by
        ext
        exact verifierWireMap_of_not_mem hwin
      have hnot_w : ∀ i : Fin w, V.witnessQubits n i ≠ hj := fun i hi => by
        have : i.val + n = j.val := congrArg Fin.val hi
        omega
      rw [← hej, glue_apply_emb, glue_of_not _ _ _ hnot_w, hej]
      rfl
  · have hjlt : j.val < m + w := j.isLt
    let i : Fin w := ⟨j.val - m, by omega⟩
    have hi : blockEmb m le_rfl i = j := Fin.ext (by simp [i]; omega)
    rw [← hi, glue_apply_emb, ← hcomp i, glue_apply_emb, glue_apply_emb]

/-- Reading the answer of a state embedded along `e`: if the outcomes `y` with `g y` accepting are
those whose restriction `y ∘ e` is accepting, their total probability is the acceptance
probability of the embedded state. -/
private theorem sum_embedState_accepting {m N : ℕ} (e : Fin m ↪ Fin N) (x₀ : Fin N → Bool)
    (φ : Qubits m) (g : (Fin N → Bool) → Fin N → Bool)
    (hg : ∀ y, g y ∈ accepting N ↔ y ∘ e ∈ accepting m) :
    (∑ y, if g y ∈ accepting N then ‖(embedState e x₀ φ).ofLp y‖ ^ 2 else 0) =
      measureProb φ (accepting m) := by
  have hterm (y : Fin N → Bool) :
      (if g y ∈ accepting N then ‖(embedState e x₀ φ).ofLp y‖ ^ 2 else 0) =
      if AgreeOff e y x₀ then
        (if y ∘ e ∈ accepting m then ‖φ.ofLp (y ∘ e)‖ ^ 2 else 0)
      else 0 := by
    rw [if_congr (hg y) rfl rfl, embedState_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y _ => hterm y,
    sum_agreeOff_comp e x₀ fun z => if z ∈ accepting m then ‖φ.ofLp z‖ ^ 2 else 0,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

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
  have hmain : Circuit.ofPhaseCodes (m + w)
      ((V.gates n).map fun g =>
        PhaseGateCode.relabel (verifierWireMap n w m) ⟨false, g⟩) =
      (Circuit.ofCodes m (V.gates n)).mapWires e := by
    have hmap : ((V.gates n).map fun g =>
        PhaseGateCode.relabel (verifierWireMap n w m) ⟨false, g⟩) =
        ((V.gates n).map fun g => ⟨false, g⟩).map
          (PhaseGateCode.relabel (verifierWireMap n w m)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, Circuit.ofPhaseCodes_map_relabel e (verifierWireMap n w m) (fun _ => rfl)
      (fun c hc => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact V.wellFormed n g hg), Circuit.ofPhaseCodes_map]
  have hsplit : Circuit.ofPhaseCodes (m + w) (verifierFinalTurn V n) =
      (Circuit.ofCodes m (V.gates n)).mapWires e ++
        if (n == 0) && decide (0 < w) then
          Circuit.ofCodes (m + w) (GateCode.swapCodes m)
        else [] := by
    unfold verifierFinalTurn
    rw [Circuit.ofPhaseCodes, List.filterMap_append]
    change Circuit.ofPhaseCodes (m + w) _ ++ Circuit.ofPhaseCodes (m + w) _ = _
    rw [hmain]
    congr 1
    split_ifs
    · exact Circuit.ofPhaseCodes_map _
    · rfl
  have hmw : 0 < m + w := Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right m w)
  rw [show Circuit.ofPhaseCodes (V.width x.length + V.witnessLength x.length)
        (verifierFinalTurn V x.length) =
      (Circuit.ofCodes m (V.gates n)).mapWires e ++
        if (n == 0) && decide (0 < w) then
          Circuit.ofCodes (m + w) (GateCode.swapCodes m)
        else [] from hsplit,
    embedState_message_eq_verifier V x ψ, Circuit.eval_append,
    Circuit.eval_mapWires_embedState]
  change measureProb ((if (n == 0) && decide (0 < w) then
      Circuit.ofCodes (m + w) (GateCode.swapCodes m) else []).eval
    (embedState e (inputState (m + w) x) φ)) (accepting (m + w)) = measureProb φ (accepting m)
  by_cases hc : ((n == 0) && decide (0 < w)) = true
  · rw [ite_eq_left hc]
    have hcn : n = 0 ∧ 0 < w := by
      simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hc
    have he0 : e ⟨0, V.width_pos n⟩ = ⟨m, by omega⟩ := by
      ext
      change verifierWireMap n w m 0 = m
      rw [verifierWireMap_of_mem (by omega) (by omega)]
      omega
    rw [Circuit.measureProb_eval_ofCodes
      (GateCode.isClassical_swapCodes (V.width_pos n) (by omega))]
    have hacc (y : Fin (m + w) → Bool) :
        GateCode.classicalRun (GateCode.swapCodes m) y ∈ accepting (m + w) ↔
          y ∘ e ∈ accepting m := by
      rw [mem_accepting hmw, mem_accepting (V.width_pos n), Function.comp_apply, he0,
        ← readBit_fin (GateCode.classicalRun _ y)]
      change readBit (GateCode.classicalRun (GateCode.swapCodes m) y) 0 = true ↔ _
      rw [GateCode.readBit_classicalRun_swapCodes (V.width_pos n) (by omega),
        readBit_of_lt _ (by omega)]
    exact sum_embedState_accepting e _ φ _ hacc
  · rw [ite_eq_right hc, Circuit.eval_nil]
    have hnot : ¬(n ≤ 0 ∧ 0 < n + w) := by
      intro ⟨h1, h2⟩
      exact hc (by simp [show n = 0 by omega, show 0 < w by omega])
    have he0 : e ⟨0, V.width_pos n⟩ = ⟨0, hmw⟩ := by
      ext
      change verifierWireMap n w m 0 = 0
      exact verifierWireMap_of_not_mem hnot
    rw [measureProb, ← Finset.univ_inter (accepting (m + w)), ← Finset.filter_mem_eq_inter,
      Finset.sum_filter]
    exact sum_embedState_accepting e _ φ id fun y => by
      rw [id, mem_accepting hmw, mem_accepting (V.width_pos n), Function.comp_apply, he0]

/-- The index of the only prover response to `ofVerifierFamily V`. -/
private abbrev firstTurnIdx (V : UniformVerifierFamily) (n : ℕ) :
    Fin ((ofVerifierFamily V).exchangeTurns n).length :=
  ⟨0, Nat.zero_lt_one⟩

private theorem acceptProb_ofVerifierFamily (V : UniformVerifierFamily) (x : List Bool)
    {p : ℕ} (strategy : (ofVerifierFamily V).Strategy x.length p) :
    (ofVerifierFamily V).acceptProb x strategy =
      ∑ z : Fin p → Bool,
        V.acceptProb x (proverSlice (strategy (firstTurnIdx V x.length)) z) := by
  let U : Gate (V.witnessLength x.length + p) := strategy (firstTurnIdx V x.length)
  have hinter : ((ofVerifierFamily V).interaction x.length strategy :
        Circuit (V.width x.length + V.witnessLength x.length + p)) =
      ([⟨V.witnessLength x.length + p, U,
          blockEmb (V.width x.length) (Nat.add_assoc _ _ _).ge⟩] ++
        (Circuit.ofPhaseCodes (V.width x.length + V.witnessLength x.length)
          (verifierFinalTurn V x.length)).mapWires (Fin.castAddEmb p) :
        Circuit (V.width x.length + V.witnessLength x.length + p)) :=
    rfl
  change measureProb
    (Circuit.run ((ofVerifierFamily V).interaction x.length strategy :
        Circuit (V.width x.length + V.witnessLength x.length + p))
      (inputState (V.width x.length + V.witnessLength x.length + p) x))
    (accepting (V.width x.length + V.witnessLength x.length + p)) = _
  rw [hinter]
  exact (measureProb_prover_then_verifier (V.width_pos x.length) x (V.le_width x.length) U
    (Circuit.ofPhaseCodes _ (verifierFinalTurn V x.length))).trans
      (Finset.sum_congr rfl fun z _ => measureProb_verifierFinalTurn V x _)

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
  have hb := congrArg (fun φ : Qubits (V.witnessLength x.length) => φ.ofLp b) hU
  simpa [proverSlice, strategy, happ, unitaryEquiv_apply, Matrix.mulVec, dotProduct] using hb

/-- **Soundness against every prover**: a bound `s` on the acceptance probability of a `QMA`
verifier `V` over unit witness states bounds the acceptance probability of `ofVerifierFamily V`
against every prover strategy, with any number `p` of private qubits. -/
theorem acceptProb_ofVerifierFamily_le (V : UniformVerifierFamily) (x : List Bool) {s : ℝ}
    (hs : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ s)
    {p : ℕ} (strategy : (ofVerifierFamily V).Strategy x.length p) :
    (ofVerifierFamily V).acceptProb x strategy ≤ s := by
  rw [acceptProb_ofVerifierFamily]
  have hbound (φ : Qubits (V.witnessLength x.length)) : V.acceptProb x φ ≤ s * ‖φ‖ ^ 2 := by
    by_cases hφ : φ = 0
    · subst hφ
      have h0 : V.acceptProb x 0 = 0 := by
        simpa using V.acceptProb_smul x 0 0
      simp [h0]
    · have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
      let c : ℂ := (‖φ‖ : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      have hnorm : ‖c⁻¹ • φ‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
          inv_mul_cancel₀ (ne_of_gt hpos)]
      have hsmul : φ = c • (c⁻¹ • φ) := by simp [smul_smul, mul_inv_cancel₀ hc]
      conv_lhs => rw [hsmul]
      rw [V.acceptProb_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith [hs (c⁻¹ • φ) hnorm, sq_nonneg ‖φ‖]
  calc
    ∑ z : Fin p → Bool, V.acceptProb x (proverSlice (strategy (firstTurnIdx V x.length)) z)
        ≤ ∑ z : Fin p → Bool, s * ‖proverSlice (strategy (firstTurnIdx V x.length)) z‖ ^ 2 :=
      Finset.sum_le_sum fun z _ => hbound _
    _ = s * ∑ z : Fin p → Bool, ‖proverSlice (strategy (firstTurnIdx V x.length)) z‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = s := by rw [sum_norm_sq_proverSlice, mul_one]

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
