/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Multiprover
public import CslibFrontier.Computability.Complexity.Classes.QIP
import CslibFrontier.Foundations.Quantum.Bipartite

/-!
# Quantum multiprover interactive proofs

The verifier uses polynomially many rounds and provers. Independent local responses may use
an arbitrary shared finite-dimensional quantum state, following the register layout and
alternation model of [KobayashiMatsumoto2003, §3.2, Definition 2, arXiv:cs/0102013v5].

Compared with [KobayashiMatsumoto2003, §3.2, Definition 2, arXiv:cs/0102013v5], this
formalization makes the following deliberate choices (matching `Cslib.Complexity.PromiseQIP` and
`Cslib.Complexity.QIP` in `CslibFrontier/Computability/Complexity/Classes/QIP.lean`):

* **Two-sided bounded error `(2/3, 1/3)`**: KM03 Definition 2 defines `QMIP` for languages with
  one-sided perfect completeness `1` and soundness `1/2` (`QMIP(poly, poly, q'_ent, 1, 1/2)`),
  whereas `PromiseQMIP` and `QMIP` here use two-sided thresholds `(2/3, 1/3)`. Equivalence between
  `(2/3, 1/3)` and `(1, 1/2)` is not proved here.
* **Single uniform verifier outside all finite `p`**: KM03 Definition 2 quantifies
  `∃ q_ent, ∀ q'_ent ≥ q_ent` over entanglement bounds and lets the polynomial-time generated
  verifier circuit depend directly on the input `x`. Here a single uniform verifier
  `V : UniformMultiproverVerifier` is quantified outside all finite per-prover private widths
  `p : ℕ` (giving arbitrary finite prior entanglement on `V.proverCount |enc a| * p` private
  qubits) and receives `enc a` in its initial basis state `inputState`.
* **Promise-problem generalization**: `Cslib.Complexity.PromiseQMIP` extends the class to promise
  problems (`PromiseProblem α`), with languages recovered via `PromiseProblem.ofSet`.
* **Contrast with `Cslib.Complexity.MIPStar`**: `Cslib.Complexity.MIPStar`
  (`CslibFrontier/Computability/Complexity/Classes/MIPStar/Defs.lean`) models one-round
  two-prover classical-message entangled games (`MIP*_{1,1/2}(2,1)`), whereas `QMIP` allows
  polynomially many rounds and provers exchanging quantum messages with a quantum verifier.

A single-prover quantum interactive proof (`Cslib.Complexity.QIP`) is the one-prover special
case: on completeness the single prover starts in `|0⟩`, and on soundness any initial prover
private state either commutes past a zero-exchange verifier (leaving qubit `0` unchanged) or is
prepared from `|0⟩` inside the first prover turn (`Cslib.Complexity.PromiseQIP_subset_PromiseQMIP`,
`Cslib.Complexity.QIP_subset_QMIP`).

## Main definitions

* `Cslib.Complexity.PromiseQMIP` and `Cslib.Complexity.QMIP`: the promise and language classes.

## Main results

* `Cslib.Complexity.PromiseQIP_subset_PromiseQMIP` and `Cslib.Complexity.QIP_subset_QMIP`:
  `QIP ⊆ QMIP` for promise problems and languages.
-/

public section

namespace Cslib.Complexity

open Cslib.Quantum Turing.MultiTapeTM

/-- Quantum multiprover interactive proofs for promise problems with unrestricted finite prior
entanglement and two-sided bounded error `(2/3, 1/3)` under a single uniform verifier quantified
outside all finite private widths `p` (cf. [KobayashiMatsumoto2003, §3.2, Definition 2,
arXiv:cs/0102013v5], which uses `(1, 1/2)` error bounds and `∃ q_ent, ∀ q'_ent ≥ q_ent` for
languages). -/
@[expose] def PromiseQMIP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ V : UniformMultiproverVerifier,
    (∀ a ∈ X.yes, ∃ (p : ℕ) (state : Qubits (V.proverCount (enc a).length * p))
      (strategy : V.Strategy (enc a).length p), ‖state‖ = 1 ∧
      2 / 3 ≤ V.acceptProb (enc a) state strategy) ∧
    (∀ a ∈ X.no, ∀ (p : ℕ) (state : Qubits (V.proverCount (enc a).length * p))
      (strategy : V.Strategy (enc a).length p), ‖state‖ = 1 →
      V.acceptProb (enc a) state strategy ≤ 1 / 3)}

/-- Quantum multiprover interactive proofs for languages, with soundness on the complement
(two-sided `(2/3, 1/3)` variant of [KobayashiMatsumoto2003, §3.2, Definition 2,
arXiv:cs/0102013v5]). -/
@[expose] def QMIP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQMIP enc}

section QIPInclusion

/-- View a single-prover interactive verifier as a one-prover multiprover verifier. -/
private abbrev singleProver (V : UniformInteractiveVerifier) : UniformMultiproverVerifier where
  toUniformInteractiveVerifier := V
  proverCount _ := 1
  messagePerProver := V.messageWidth
  computableInPolyTime_proverCount := .const 1
  computableInPolyTime_messagePerProver := V.computableInPolyTime_messageWidth
  proverCount_pos _ := Nat.one_pos
  messageWidth_eq _ := (Nat.one_mul _).symm

private theorem proverWires_singleProver (V : UniformInteractiveVerifier) (n p : ℕ) :
    (V.proverWires n p).trans (finCongr (by rw [Nat.one_mul])).toEmbedding =
      (singleProver V).proverWires n p 0 := by
  ext a
  refine Fin.addCases (fun k => ?_) (fun r => ?_) a
  · change ((V.proverWires n p (Fin.castAdd p k) : Fin _).val) =
      ((singleProver V).proverWires n p 0 (Fin.castAdd p k)).val
    rw [UniformMultiproverVerifier.proverWires_castAdd]
    simp [UniformInteractiveVerifier.proverWires, interactionProverWires]
  · change ((V.proverWires n p (Fin.natAdd (V.messageWidth n) r) : Fin _).val) =
      ((singleProver V).proverWires n p 0 (Fin.natAdd (V.messageWidth n) r)).val
    rw [UniformMultiproverVerifier.proverWires_natAdd]
    simp [UniformInteractiveVerifier.proverWires, interactionProverWires]

private theorem interaction_singleProver (V : UniformInteractiveVerifier) (n p : ℕ)
    (s : V.Strategy n p) :
    (singleProver V).interaction n (fun j _ => s j) =
      (V.interaction n s).mapWires (finCongr (by rw [Nat.one_mul])).toEmbedding := by
  let e : Fin (V.privateWidth n + V.messageWidth n + p) ↪
      Fin (V.privateWidth n + V.messageWidth n + 1 * p) :=
    (finCongr (by rw [Nat.one_mul])).toEmbedding
  have hV : (V.verifierWires n p).trans e = V.verifierWires n (1 * p) := by
    ext i
    rfl
  have hP := proverWires_singleProver V n p
  simp only [UniformMultiproverVerifier.interaction, UniformInteractiveVerifier.interaction,
    interactionCircuit, Circuit.mapWires_append, Circuit.mapWires_mapWires]
  congr 1
  simp only [Circuit.mapWires, List.map_flatten, List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero, List.map_append,
    List.map_cons, List.map_nil]
  congr 1
  · change _ = (Circuit.mapWires (V.verifierWires n p) _).mapWires e
    rw [Circuit.mapWires_mapWires, hV]
    rfl
  · simp [PlacedGate.mapWires, ← hP, UniformInteractiveVerifier.proverWires]

private theorem embedState_cast_eq (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (state : Qubits (1 * p)) :
    let m := V.privateWidth x.length + V.messageWidth x.length
    let e : Fin (m + p) ↪ Fin (m + 1 * p) := (finCongr (by rw [Nat.one_mul])).toEmbedding
    let c : (Fin (1 * p) → Bool) ≃ (Fin p → Bool) :=
      Equiv.arrowCongr (finCongr (Nat.one_mul p)) (Equiv.refl Bool)
    embedState e (inputState (m + 1 * p) x)
        (embedState (Fin.natAddEmb m) (inputState (m + p) x) (reindexVec c state)) =
      embedState (Fin.natAddEmb m) (inputState (m + 1 * p) x) state := by
  intro m e c
  ext y
  have he : AgreeOff e y (inputState (m + 1 * p) x) := fun j hj =>
    (hj ((finCongr (by rw [Nat.one_mul])).symm j) ((finCongr _).apply_symm_apply j)).elim
  rw [embedState_apply, ite_eq_left he, embedState_apply, embedState_apply, reindexVec_apply]
  have hnat (i : Fin p) : e (Fin.natAddEmb m i) =
      Fin.natAddEmb m (finCongr (Nat.one_mul p).symm i) := Fin.ext rfl
  have hiff : AgreeOff (Fin.natAddEmb m) (y ∘ e) (inputState (m + p) x) ↔
      AgreeOff (Fin.natAddEmb m) y (inputState (m + 1 * p) x) := by
    refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · have hj' : ∀ i : Fin p, Fin.natAddEmb m i ≠ (finCongr (by rw [Nat.one_mul])).symm j :=
        fun i hi => hj (finCongr (Nat.one_mul p).symm i)
          ((hnat i).symm.trans (by simpa [e] using congrArg e hi))
      simpa [e, inputState] using h ((finCongr (by rw [Nat.one_mul])).symm j) hj'
    · exact h (e j) fun i hi => hj (finCongr (Nat.one_mul p) i)
        (e.injective ((hnat _).trans (by simpa using hi)))
  rw [if_congr hiff rfl rfl]
  split_ifs
  · exact congrArg state.ofLp (funext fun i => congrArg y (Fin.ext rfl))
  · rfl

private theorem acceptProb_singleProver (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (state : Qubits (1 * p)) (strategy : (singleProver V).Strategy x.length p) :
    (singleProver V).acceptProb x state strategy =
      measureProb ((V.interaction x.length (fun j => strategy j 0)).eval
        (embedState (Fin.natAddEmb (V.privateWidth x.length + V.messageWidth x.length))
          (inputState _ x)
          (reindexVec (Equiv.arrowCongr (finCongr (Nat.one_mul p)) (Equiv.refl Bool)) state)))
        (accepting _) := by
  let m := V.privateWidth x.length + V.messageWidth x.length
  let e : Fin (m + p) ↪ Fin (m + 1 * p) := (finCongr (by rw [Nat.one_mul])).toEmbedding
  have hmp : 0 < m + p := by
    have hpw := V.privateWidth_pos x.length
    omega
  have hm1p : 0 < m + 1 * p := by omega
  change measureProb (((singleProver V).interaction x.length strategy).eval
    (embedState (Fin.natAddEmb m) (inputState (m + 1 * p) x) state)) (accepting (m + 1 * p)) = _
  have hstrat : strategy = fun j _ => strategy j 0 := by
    ext j i : 2
    exact congrArg (strategy j) (Subsingleton.elim i 0)
  rw [hstrat, interaction_singleProver, ← embedState_cast_eq V x state,
    Circuit.eval_mapWires_embedState]
  exact measureProb_embedState_accepting hmp hm1p e rfl _ _

private theorem embedState_inputState_ket_false (V : UniformInteractiveVerifier)
    (x : List Bool) (p : ℕ) :
    let m := V.privateWidth x.length + V.messageWidth x.length
    embedState (Fin.natAddEmb m) (inputState (m + p) x) (ket fun _ => false) =
      ket (inputState (m + p) x) := by
  intro m
  rw [embedState_ket]
  congr 1
  ext j
  by_cases hj : ∃ i : Fin p, Fin.natAddEmb m i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [glue_apply_emb, inputState]
    have hle : x.length ≤ m + i.val := by
      have hpw := V.le_privateWidth x.length
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  · exact glue_of_not _ _ _ (forall_not_of_not_exists hj)

private theorem acceptProb_singleProver_ket_false (V : UniformInteractiveVerifier)
    (x : List Bool) {p : ℕ} (s : V.Strategy x.length p) :
    (singleProver V).acceptProb x (ket fun _ => false) (fun j _ => s j) = V.acceptProb x s := by
  rw [acceptProb_singleProver]
  have hcast :
      reindexVec (Equiv.arrowCongr (finCongr (Nat.one_mul p)) (Equiv.refl Bool))
          (ket fun _ => false) =
        ket (fun _ => false) := by
    ext y
    rw [reindexVec_apply, ket_apply, ket_apply]
    refine if_congr ⟨fun h => funext fun i => ?_,
      fun h => funext fun i => congrFun h (finCongr (Nat.one_mul p) i)⟩ rfl rfl
    simpa using congrFun h ((finCongr (Nat.one_mul p)).symm i)
  rw [hcast, embedState_inputState_ket_false, V.acceptProb_eq_measureProb]
  rfl

private theorem matrix_prep_turn_zero {m w p : ℕ}
    (pW : Fin (w + p) ↪ Fin (m + p))
    (hpW : (Fin.natAddEmb w).trans pW = Fin.natAddEmb m)
    (vTurn : List PhaseGateCode → Circuit m) (ft : List PhaseGateCode)
    (t0 : List PhaseGateCode) (rest : List (List PhaseGateCode))
    (s₀ : Fin (t0 :: rest).length → Gate (w + p)) (U : Gate p)
    (hcomm : ((vTurn t0).mapWires (Fin.castAddEmb p)).matrix * place (Fin.natAddEmb m) U =
      place (Fin.natAddEmb m) U * ((vTurn t0).mapWires (Fin.castAddEmb p)).matrix) :
    let Umsg : Gate (w + p) := place (Fin.natAddEmb w) U
    let s : Fin (t0 :: rest).length → Gate (w + p) :=
      fun j => if j.val = 0 then s₀ j * Umsg else s₀ j
    let build (st : Fin (t0 :: rest).length → Gate (w + p)) : Circuit (m + p) :=
      (List.ofFn fun i : Fin (t0 :: rest).length =>
        (vTurn (t0 :: rest)[i]).mapWires (Fin.castAddEmb p) ++ [⟨_, st i, pW⟩]).flatten ++
        (vTurn ft).mapWires (Fin.castAddEmb p)
    (build s).matrix = (build s₀).matrix * place (Fin.natAddEmb m) U := by
  intro Umsg s build
  have hplace : place pW Umsg = place (Fin.natAddEmb m) U := by rw [place_place, hpW]
  have htail : (List.ofFn fun i : Fin rest.length =>
        (vTurn (t0 :: rest)[i.succ]).mapWires (Fin.castAddEmb p) ++ [⟨_, s i.succ, pW⟩]) =
      (List.ofFn fun i : Fin rest.length =>
        (vTurn (t0 :: rest)[i.succ]).mapWires (Fin.castAddEmb p) ++ [⟨_, s₀ i.succ, pW⟩]) :=
    congrArg List.ofFn (funext fun i => by simp [s])
  have ht0 : (t0 :: rest)[(0 : Fin (t0 :: rest).length)] = t0 := rfl
  simp only [build, List.ofFn_succ, ht0, List.flatten_cons, List.append_assoc, htail,
    Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix]
  simp only [s, Fin.val_zero, ↓reduceIte, map_mul, hplace]
  simp only [mul_assoc, ← hcomm]

private theorem exists_prep_of_turns {m w p : ℕ} (hm : 0 < m)
    (pW : Fin (w + p) ↪ Fin (m + p))
    (hpW : (Fin.natAddEmb w).trans pW = Fin.natAddEmb m)
    (vTurn : List PhaseGateCode → Circuit m) (ft : List PhaseGateCode)
    (ts : List (List PhaseGateCode)) (x₀ : Fin (m + p) → Bool)
    (hket : embedState (Fin.natAddEmb m) x₀ (ket fun _ => false) = ket x₀)
    (ψ : Qubits p) (hψ : ‖ψ‖ = 1) (s₀ : Fin ts.length → Gate (w + p)) :
    let build (st : Fin ts.length → Gate (w + p)) : Circuit (m + p) :=
      (List.ofFn fun i : Fin ts.length =>
        (vTurn ts[i]).mapWires (Fin.castAddEmb p) ++ [⟨_, st i, pW⟩]).flatten ++
        (vTurn ft).mapWires (Fin.castAddEmb p)
    ∃ s : Fin ts.length → Gate (w + p),
      measureProb ((build s₀).eval (embedState (Fin.natAddEmb m) x₀ ψ)) (accepting (m + p)) =
        measureProb ((build s).run x₀) (accepting (m + p)) := by
  intro build
  obtain ⟨U, hU⟩ := exists_gate_prep ψ hψ
  have hdisj : ∀ a b, Fin.castAddEmb p a ≠ Fin.natAddEmb m b := fun a b h => by
    have hval := congrArg Fin.val h
    simp at hval
    omega
  have hcomm (C : Circuit m) :
      (C.mapWires (Fin.castAddEmb p)).matrix * place (Fin.natAddEmb m) U =
        place (Fin.natAddEmb m) U * (C.mapWires (Fin.castAddEmb p)).matrix := by
    simpa [Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
      Function.Embedding.refl_trans, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix] using
      Circuit.matrix_comm_mapWires_of_disjoint (Fin.castAddEmb p) (Fin.natAddEmb m)
        hdisj C [⟨p, U, Function.Embedding.refl _⟩]
  have hinit : embedState (Fin.natAddEmb m) x₀ ψ =
      unitaryEquiv (place (Fin.natAddEmb m) U) (ket x₀) := by
    rw [← hU, ← eval_place_embedState, hket]
  cases ts with
  | nil =>
    refine ⟨s₀, ?_⟩
    have hnil : build s₀ = (vTurn ft).mapWires (Fin.castAddEmb p) := rfl
    rw [hnil, hinit, Circuit.eval, ← unitaryEquiv_mul, hcomm, unitaryEquiv_mul]
    exact measureProb_unitaryEquiv_place_of_agreeOff (Fin.natAddEmb m) U _ fun y x h => by
      have h0 : ∀ i : Fin p, Fin.natAddEmb m i ≠ ⟨0, by omega⟩ := fun i hi => by
        have hval := congrArg Fin.val hi
        simp at hval
        omega
      rw [mem_accepting (by omega), mem_accepting (by omega), h ⟨0, by omega⟩ h0]
  | cons t0 rest =>
    let Umsg : Gate (w + p) := place (Fin.natAddEmb w) U
    let s : Fin (t0 :: rest).length → Gate (w + p) :=
      fun j => if j.val = 0 then s₀ j * Umsg else s₀ j
    refine ⟨s, ?_⟩
    have hmat := matrix_prep_turn_zero pW hpW vTurn ft t0 rest s₀ U (hcomm (vTurn t0))
    have hrun : (build s).run x₀ = (build s₀).eval (embedState (Fin.natAddEmb m) x₀ ψ) := by
      rw [Circuit.run, Circuit.eval, hmat, unitaryEquiv_mul, hinit]
      rfl
    rw [hrun]

private theorem exists_singleProver_strategy (V : UniformInteractiveVerifier) (x : List Bool)
    {p : ℕ} (state : Qubits (1 * p)) (hstate : ‖state‖ = 1)
    (strategy : (singleProver V).Strategy x.length p) :
    ∃ s : V.Strategy x.length p,
      (singleProver V).acceptProb x state strategy = V.acceptProb x s := by
  simp_rw [acceptProb_singleProver, V.acceptProb_eq_measureProb]
  have hpW : (Fin.natAddEmb (V.messageWidth x.length)).trans (V.proverWires x.length p) =
      Fin.natAddEmb (V.privateWidth x.length + V.messageWidth x.length) := by
    ext i
    simp only [Function.Embedding.trans_apply, UniformInteractiveVerifier.proverWires,
      interactionProverWires, blockEmb_apply_val, Fin.natAddEmb_apply, Fin.val_natAdd]
    omega
  have hm : 0 < V.privateWidth x.length + V.messageWidth x.length :=
    Nat.lt_of_lt_of_le (V.privateWidth_pos x.length) (Nat.le_add_right _ _)
  exact exists_prep_of_turns hm
    (V.proverWires x.length p) hpW (Circuit.ofPhaseCodes _) (V.finalTurn x.length)
    (V.exchangeTurns x.length) (inputState _ x) (embedState_inputState_ket_false V x p)
    (reindexVec (Equiv.arrowCongr (finCongr (Nat.one_mul p)) (Equiv.refl Bool)) state)
    (by simpa using hstate) (fun j => strategy j 0)

end QIPInclusion

/-- **`QIP ⊆ QMIP` for promise problems**: a single-prover quantum interactive proof is a
one-prover quantum multiprover interactive proof under the same two-sided `(2/3, 1/3)` uniform
verifier convention (cf. [KobayashiMatsumoto2003, §3.2, Definition 2, arXiv:cs/0102013v5]). -/
theorem PromiseQIP_subset_PromiseQMIP {α : Type} {enc : α ↪ List Bool} :
    PromiseQIP enc ⊆ PromiseQMIP enc := by
  rintro X ⟨V, hyes, hno⟩
  refine ⟨singleProver V, fun a ha => ?_, fun a ha p state strategy hstate => ?_⟩
  · obtain ⟨p, s, hacc⟩ := hyes a ha
    refine ⟨p, ket (fun _ => false), fun j _ => s j, norm_ket _, ?_⟩
    rwa [acceptProb_singleProver_ket_false]
  · obtain ⟨s, hprob⟩ := exists_singleProver_strategy V (enc a) state hstate strategy
    rw [hprob]
    exact hno a ha p s

/-- **`QIP ⊆ QMIP`**: single-prover quantum interactive proofs are contained in entangled
quantum multiprover interactive proofs under the shared two-sided `(2/3, 1/3)` uniform verifier
convention (cf. [KobayashiMatsumoto2003, §3.2, Definition 2, arXiv:cs/0102013v5]). -/
theorem QIP_subset_QMIP {α : Type} {enc : α ↪ List Bool} :
    QIP enc ⊆ QMIP enc :=
  fun _ hA => PromiseQIP_subset_PromiseQMIP hA

end Cslib.Complexity
