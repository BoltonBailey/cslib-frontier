/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Constant-rate local depolarizing noise for layered quantum circuits

This module formalizes an i.i.d. single-qubit depolarizing (stochastic Pauli) noise model for
layered quantum circuits, acting on **every** qubit at every step—state preparation (`t = 0`),
after each of the `D` circuit layers (`t = 1, …, D`), and immediately before computational-basis
readout (`t = D + 1`)—with zero noiseless wires.

## Main definitions

* `Cslib.Quantum.PauliError`, `Cslib.Quantum.pauliErrorGate`, `Cslib.Quantum.depolWeight`:
  single-qubit Pauli errors `X^{e.x} Z^{e.z}` and their depolarizing probability weights
  `(1 - λ)` on identity and `λ / 3` on each of `{X, Z, XZ}`.
* `Cslib.Quantum.FaultTrajectory`, `Cslib.Quantum.pauliLayer`,
  `Cslib.Quantum.faultTrajectoryProb`, `Cslib.Quantum.noisyCircuit`,
  `Cslib.Quantum.noisyEval`, `Cslib.Quantum.noisyMeasureProb`:
  all-layer, all-qubit i.i.d. stochastic Pauli trajectories, noisy circuit execution, and noisy
  measurement probabilities.
* `Cslib.Quantum.depolLayerDensity`, `Cslib.Quantum.noisyCircuitDensity`:
  CPTP density-matrix depolarizing channels and full noisy circuit density-matrix evolution.
* `Cslib.Quantum.pairEmb`, `Cslib.Quantum.pairDataWireEmb`,
  `Cslib.Quantum.pairDisjointLayeredCircuit`, `Cslib.Quantum.pairCoordFaulty`:
  pair-disjoint depth-2 circuit layout on `M + M` qubits and per-pair fault indicators.
* `Cslib.Quantum.bernoulliProb`:
  i.i.d. product Bernoulli probability weights on `Fin M → Bool`.

## Main results

* `Cslib.Quantum.depolWeight_nonneg`, `Cslib.Quantum.sum_depolWeight`,
  `Cslib.Quantum.faultTrajectoryProb_nonneg`, `Cslib.Quantum.sum_faultTrajectoryProb`,
  `Cslib.Quantum.pauliLayer_matrix_apply`, `Cslib.Quantum.noisyMeasureProb_ge_of_good`,
  `Cslib.Quantum.noisyMeasureProb_zero`:
  basic normalization, exact Pauli-layer matrix entries, and zero-noise recovery.
* `Cslib.Quantum.isDensityMatrix_depolLayerDensity`,
  `Cslib.Quantum.isDensityMatrix_noisyCircuitDensity`,
  `Cslib.Quantum.noisyMeasureProb_eq_density_trace`:
  exact equivalence between stochastic Pauli trajectory unraveling and CPTP density-matrix
  depolarizing channel evolution.
* `Cslib.Quantum.pairFactor_noisyEval_support_agreeOff`,
  `Cslib.Quantum.pairDisjoint_noisyEval_support_agreeOff`:
  pair-disjoint fault-isolation theorem showing that every outcome in the support of a noisy
  execution agrees with some ideal-support outcome on all fault-free qubit pairs.
* `Cslib.Quantum.bernoulliProb_nonneg`, `Cslib.Quantum.sum_bernoulliProb_eq_one`,
  `Cslib.Quantum.sum_faultTrajectoryProb_pairCoordFaulty`,
  `Cslib.Quantum.bernoulliProb_split`:
  exact i.i.d. Bernoulli pushforward of per-pair fault indicators with rate
  `1 - (1 - λ) ^ (2 * (D + 2))` and block product factorization.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped ComplexOrder

/-! ### Section 1: Single-qubit Pauli errors and depolarizing weights -/

/-- A single-qubit Pauli error `X^{e.x} Z^{e.z}`: `⟨false, false⟩ = I`, `⟨true, false⟩ = X`,
`⟨false, true⟩ = Z`, and `⟨true, true⟩ = XZ = -i Y`. -/
@[ext]
structure PauliError where
  /-- Whether an `X` bit-flip component is present. -/
  x : Bool
  /-- Whether a `Z` phase-flip component is present. -/
  z : Bool

instance : DecidableEq PauliError := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.z = b.z)
    ⟨fun ⟨hx, hz⟩ => PauliError.ext hx hz, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance : Fintype PauliError :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.x, e.z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The single-qubit unitary gate `X^{e.x} Z^{e.z}` corresponding to a Pauli error `e`. -/
@[expose] noncomputable def pauliErrorGate (e : PauliError) : Gate 1 :=
  (if e.x then Gate.not else 1) * (if e.z then Gate.pauliZ else 1)

@[simp] theorem pauliErrorGate_id : pauliErrorGate ⟨false, false⟩ = 1 := by
  simp only [pauliErrorGate, Bool.false_eq_true, ↓reduceIte, mul_one]

@[simp] theorem pauliErrorGate_apply (e : PauliError) (y x : Fin 1 → Bool) :
    (pauliErrorGate e : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = (x 0 ^^ e.x) then (if e.z && x 0 then (-1 : ℂ) else 1) else 0 := by
  rcases e with ⟨bx, bz⟩
  simp only [pauliErrorGate, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · cases bx <;> cases bz <;> cases hx : x 0 <;> cases hy : y 0 <;>
      simp [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
        Matrix.one_apply, funext_iff, hx, hy]
  · intro w _ hwx
    have h0 : w 0 ≠ x 0 := fun h => hwx (funext fun i => by simpa [Fin.eq_zero i] using h)
    cases bz <;> simp [hwx, h0]
  · exact fun h => absurd (Finset.mem_univ x) h

/-- Single-qubit depolarizing probability weight: `1 - lam` for the identity error
`⟨false, false⟩`, and `lam / 3` for each of the three non-identity Pauli errors `X, Z, XZ`. -/
@[expose] noncomputable def depolWeight (lam : ℝ) (e : PauliError) : ℝ :=
  if e = ⟨false, false⟩ then 1 - lam else lam / 3

theorem depolWeight_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (e : PauliError) :
    0 ≤ depolWeight lam e := by
  dsimp only [depolWeight]
  split_ifs <;> linarith

theorem sum_depolWeight {lam : ℝ} : ∑ e : PauliError, depolWeight lam e = 1 := by
  rw [← Fintype.sum_equiv (Equiv.mk (fun p : Bool × Bool => PauliError.mk p.1 p.2)
    (fun e => (e.x, e.z)) (fun _ => rfl) (fun _ => rfl)) _ _ fun _ => rfl, Fintype.sum_prod_type]
  simp only [Equiv.coe_fn_mk, Fintype.sum_bool, depolWeight, PauliError.mk.injEq,
    Bool.true_eq_false, and_false, false_and, and_self, ↓reduceIte]
  ring

/-! ### Section 2: Indexed disjoint-wire tensor products and Pauli noise layers -/

/-- Sequential composition of two indexed circuits on the same pairwise disjoint embeddings
merges wire-by-wire. -/
private theorem Circuit.matrix_flatMap_mapWires_append {α : Type*} {m N : ℕ}
    (L : List α) (e : α → (Fin m ↪ Fin N)) (C₁ C₂ : α → Circuit m)
    (hL : L.Pairwise fun a b => ∀ i j, e a i ≠ e b j) :
    Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₂ a)) *
      Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₁ a)) =
      Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₁ a ++ C₂ a)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hL
    have hcomm : Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) *
        Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) =
        Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) *
          Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) :=
      Circuit.matrix_comm_of_disjoint fun g₁ hg₁ g₂ hg₂ i j => by
        simp only [Circuit.mapWires, List.mem_flatMap, List.mem_map] at hg₁ hg₂
        rcases hg₁ with ⟨_, _, rfl⟩
        rcases hg₂ with ⟨b, hb, _, _, rfl⟩
        exact ha b hb _ _
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, Circuit.mapWires_append,
      Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append,
      mul_assoc, ← mul_assoc (Circuit.matrix (Circuit.mapWires (e a) (C₂ a))), hcomm,
      mul_assoc, ← mul_assoc, ih hL]

/-- All-layer, all-qubit i.i.d. Pauli fault trajectory for a depth-`D` circuit on `n` qubits:
`t = 0` is state-preparation / input-wire noise, `t = 1, …, D` is post-layer noise after each of
the `D` gate layers, and `t = D + 1` is measurement readout noise. -/
abbrev FaultTrajectory (D n : ℕ) := Fin (D + 2) → Fin n → PauliError

/-- A full-register Pauli noise layer placing `pauliErrorGate (p q)` on every qubit `q : Fin n`. -/
@[expose] noncomputable def pauliLayer {n : ℕ} (p : Fin n → PauliError) : Circuit n :=
  (List.finRange n).map fun q => PlacedGate.mk 1 (pauliErrorGate (p q)) (wire1 q)

private theorem pauliLayer_matrix_eq_singleLayer {n : ℕ} (p : Fin n → PauliError) :
    Circuit.matrix (pauliLayer p) = singleLayer (fun q => pauliErrorGate (p q)) := by
  rw [singleLayer_eq_matrix, singleLayerCircuit_eq]
  congr 1
  exact List.map_congr_left fun q _ => congrArg _ (Function.Embedding.ext fun _ => by simp)

theorem pauliLayer_matrix_apply {n : ℕ} (p : Fin n → PauliError) (y x : Fin n → Bool) :
    (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = (fun q => x q ^^ (p q).x) then
        ∏ q : Fin n, (if (p q).z && x q then (-1 : ℂ) else 1)
      else 0 := by
  rw [pauliLayer_matrix_eq_singleLayer, singleLayer_apply]
  simp only [pauliErrorGate_apply, Fintype.prod_ite_zero, ← funext_iff]

private theorem pauliLayer_id_matrix {n : ℕ} :
    Circuit.matrix (pauliLayer (fun _ : Fin n => ⟨false, false⟩)) = 1 := by
  rw [pauliLayer_matrix_eq_singleLayer]
  simp only [pauliErrorGate_id, singleLayer_one]

/-- Probability of a single full-register Pauli layer under rate `lam`. -/
@[expose] noncomputable def pauliLayerProb {n : ℕ} (lam : ℝ) (p : Fin n → PauliError) : ℝ :=
  ∏ q : Fin n, depolWeight lam (p q)

theorem pauliLayerProb_nonneg {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (p : Fin n → PauliError) : 0 ≤ pauliLayerProb lam p :=
  Finset.prod_nonneg fun q _ => depolWeight_nonneg h0 h1 (p q)

theorem sum_pauliLayerProb {n : ℕ} {lam : ℝ} :
    ∑ p : Fin n → PauliError, pauliLayerProb lam p = 1 := by
  simp only [pauliLayerProb, ← Fintype.prod_sum, sum_depolWeight, Finset.prod_const_one]

/-- Joint probability of an i.i.d. Pauli fault trajectory `E` at depolarizing rate `lam`. -/
@[expose] noncomputable def faultTrajectoryProb {D n : ℕ} (lam : ℝ) (E : FaultTrajectory D n) : ℝ :=
  ∏ t : Fin (D + 2), ∏ q : Fin n, depolWeight lam (E t q)

theorem faultTrajectoryProb_nonneg {D n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (E : FaultTrajectory D n) : 0 ≤ faultTrajectoryProb lam E :=
  Finset.prod_nonneg fun t _ => pauliLayerProb_nonneg h0 h1 (E t)

theorem sum_faultTrajectoryProb {D n : ℕ} {lam : ℝ} :
    ∑ E : FaultTrajectory D n, faultTrajectoryProb lam E = 1 := by
  change ∑ E : Fin (D + 2) → Fin n → PauliError, ∏ t, pauliLayerProb lam (E t) = 1
  rw [← Fintype.prod_sum]
  simp only [sum_pauliLayerProb, Finset.prod_const_one]

/-- Interleave Pauli noise layers around every layer of `L` (preparation noise `E 0` plus
post-layer noise `E 1, …, E D`), before the final measurement readout noise. -/
@[expose] noncomputable def noisyCircuitBody {n : ℕ} :
    (L : List (List (PlacedGate n))) → (Fin (L.length + 1) → Fin n → PauliError) → Circuit n
  | [], E => pauliLayer (E 0)
  | layer :: rest, E =>
      pauliLayer (E 0) ++ layer ++ noisyCircuitBody rest (fun t => E t.succ)

/-- Full noisy circuit for layered circuit `L` under fault trajectory `E`:
`pauliLayer (E 0) ++ L_0 ++ pauliLayer (E 1) ++ … ++ L_{D-1} ++ pauliLayer (E D) ++`
`pauliLayer (E (D + 1))`. -/
@[expose] noncomputable def noisyCircuit {n : ℕ} (L : List (List (PlacedGate n)))
    (E : FaultTrajectory L.length n) : Circuit n :=
  noisyCircuitBody L (fun t => E t.castSucc) ++ pauliLayer (E (Fin.last (L.length + 1)))

private theorem noisyCircuit_matrix_id {n : ℕ} (L : List (List (PlacedGate n))) :
    Circuit.matrix (noisyCircuit L (fun _ _ => ⟨false, false⟩)) = Circuit.matrix L.flatten := by
  have hbody (L : List (List (PlacedGate n))) :
      Circuit.matrix (noisyCircuitBody L (fun _ _ => ⟨false, false⟩)) =
        Circuit.matrix L.flatten := by
    induction L with
    | nil => simp [noisyCircuitBody, pauliLayer_id_matrix]
    | cons layer rest ih => simp [noisyCircuitBody, pauliLayer_id_matrix, ih]
  simp [noisyCircuit, pauliLayer_id_matrix, hbody]

/-- Pure state obtained by executing `L` on `ψ` along fault trajectory `E`. -/
@[expose] noncomputable def noisyEval {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (E : FaultTrajectory L.length n) : Qubits n :=
  Circuit.eval (noisyCircuit L E) ψ

/-- Measurement probability of outcomes in `S` for layered circuit `L` on input state `ψ` under
i.i.d. local depolarizing noise of rate `lam`. -/
@[expose] noncomputable def noisyMeasureProb {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (lam : ℝ) (S : Finset (Fin n → Bool)) : ℝ :=
  ∑ E : FaultTrajectory L.length n, faultTrajectoryProb lam E * measureProb (noisyEval L ψ E) S

theorem noisyMeasureProb_nonneg {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (S : Finset (Fin n → Bool)) :
    0 ≤ noisyMeasureProb L ψ lam S :=
  Finset.sum_nonneg fun E _ =>
    mul_nonneg (faultTrajectoryProb_nonneg h0 h1 E) (measureProb_nonneg _ _)

theorem noisyMeasureProb_ge_of_good {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (S : Finset (Fin n → Bool))
    (Good : Finset (FaultTrajectory L.length n))
    (hGood : ∀ E ∈ Good, measureProb (noisyEval L ψ E) S = 1) :
    ∑ E ∈ Good, faultTrajectoryProb lam E ≤ noisyMeasureProb L ψ lam S := by
  refine (Finset.sum_congr rfl fun E hE =>
    (mul_one _).symm.trans (congrArg _ (hGood E hE).symm)).trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good) fun E _ _ =>
    mul_nonneg (faultTrajectoryProb_nonneg h0 h1 E) (measureProb_nonneg _ _)

/-- Zero depolarizing noise (`lam = 0`) recovers the exact ideal circuit measurement probability. -/
theorem noisyMeasureProb_zero {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (S : Finset (Fin n → Bool)) :
    noisyMeasureProb L ψ 0 S = measureProb (Circuit.eval L.flatten ψ) S := by
  have hprob (E : FaultTrajectory L.length n) :
      faultTrajectoryProb 0 E = if E = (fun _ _ => ⟨false, false⟩) then 1 else 0 := by
    simp only [faultTrajectoryProb, depolWeight, sub_zero, zero_div,
      Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
  simp only [noisyMeasureProb, hprob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, noisyEval, Circuit.eval, noisyCircuit_matrix_id]

/-! ### Section 3: Exact CPTP density-matrix depolarizing channel equivalence -/

/-- One-layer all-qubit i.i.d. local depolarizing CPTP channel on `n`-qubit density matrices. -/
@[expose] noncomputable def depolLayerDensity {n : ℕ} (lam : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ p : Fin n → PauliError,
    (((∏ q : Fin n, depolWeight lam (p q)) : ℝ) : ℂ) •
      ((Circuit.matrix (pauliLayer p) : Matrix _ _ ℂ) * ρ *
        (Circuit.matrix (pauliLayer p) : Matrix _ _ ℂ)ᴴ)

/-- The local depolarizing layer channel preserves density matrices (`IsDensityMatrix`) for all
`0 ≤ lam ≤ 1`. -/
theorem isDensityMatrix_depolLayerDensity {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolLayerDensity lam ρ) := by
  refine ⟨Matrix.posSemidef_sum Finset.univ fun p _ => ?_, ?_⟩
  · convert (hρ.conj_unitary (Circuit.matrix (pauliLayer p)).property).posSemidef.smul
      (pauliLayerProb_nonneg h0 h1 p)
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, pauliLayerProb]
  · simp only [depolLayerDensity, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      fun p => (hρ.conj_unitary (Circuit.matrix (pauliLayer p)).property).trace_eq_one,
      mul_one, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal sum_pauliLayerProb

/-- Body of the CPTP density-matrix evolution of a layered circuit `L`: initial state-preparation
depolarizing channel followed by each layer's unitary conjugation and post-layer depolarizing
channel. -/
@[expose] noncomputable def noisyCircuitBodyDensity {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  L.foldl (fun σ layer =>
    depolLayerDensity lam
      ((Circuit.matrix layer : Matrix _ _ ℂ) * σ * (Circuit.matrix layer : Matrix _ _ ℂ)ᴴ))
    (depolLayerDensity lam ρ)

/-- Full CPTP density-matrix evolution of a layered circuit `L` under all-layer, all-qubit local
depolarizing noise at rate `lam` (state-preparation noise, post-layer noise after each layer, and
final measurement readout noise). -/
@[expose] noncomputable def noisyCircuitDensity {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  depolLayerDensity lam (noisyCircuitBodyDensity L ρ lam)

private theorem isDensityMatrix_noisyCircuitBodyDensity {n : ℕ}
    (L : List (List (PlacedGate n))) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (noisyCircuitBodyDensity L ρ lam) := by
  induction L generalizing ρ with
  | nil => exact isDensityMatrix_depolLayerDensity h0 h1 hρ
  | cons layer rest ih =>
    exact ih ((isDensityMatrix_depolLayerDensity h0 h1 hρ).conj_unitary
      (Circuit.matrix layer).property)

/-- Full noisy circuit density-matrix evolution preserves density matrices (`IsDensityMatrix`) for
all `0 ≤ lam ≤ 1`. -/
theorem isDensityMatrix_noisyCircuitDensity {n : ℕ}
    (L : List (List (PlacedGate n))) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (noisyCircuitDensity L ρ lam) :=
  isDensityMatrix_depolLayerDensity h0 h1 (isDensityMatrix_noisyCircuitBodyDensity L h0 h1 hρ)

private theorem unitary_conj_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (U : Matrix ι ι ℂ) * pureState ψ * (U : Matrix ι ι ℂ)ᴴ = pureState (unitaryEquiv U ψ) := by
  ext y z
  sum_ring [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, unitaryEquiv_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']

private theorem unitary_conj_mul {n : ℕ} (U V : Gate n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (U : Matrix _ _ ℂ) * ((V : Matrix _ _ ℂ) * ρ * (V : Matrix _ _ ℂ)ᴴ) * (U : Matrix _ _ ℂ)ᴴ =
      ((U * V : Gate n) : Matrix _ _ ℂ) * ρ * ((U * V : Gate n) : Matrix _ _ ℂ)ᴴ := by
  simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem sum_conj_comp {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w₁ : ι → ℝ) (U₁ : ι → Gate n) (w₂ : κ → ℝ) (U₂ : κ → Gate n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ j : κ, ((w₂ j : ℝ) : ℂ) • ((U₂ j : Matrix _ _ ℂ) *
        (∑ i : ι, ((w₁ i : ℝ) : ℂ) • ((U₁ i : Matrix _ _ ℂ) * ρ * (U₁ i : Matrix _ _ ℂ)ᴴ)) *
        (U₂ j : Matrix _ _ ℂ)ᴴ)) =
      ∑ p : κ × ι, (((w₂ p.1 * w₁ p.2) : ℝ) : ℂ) •
        (((U₂ p.1 * U₁ p.2 : Gate n) : Matrix _ _ ℂ) * ρ *
          ((U₂ p.1 * U₁ p.2 : Gate n) : Matrix _ _ ℂ)ᴴ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
    smul_smul, unitary_conj_mul, Complex.ofReal_mul]

private theorem noisyCircuitBodyDensity_eq_sum_conj {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    noisyCircuitBodyDensity L ρ lam =
      ∑ E : Fin (L.length + 1) → Fin n → PauliError,
        (((∏ t : Fin (L.length + 1), pauliLayerProb lam (E t)) : ℝ) : ℂ) •
          ((Circuit.matrix (noisyCircuitBody L E) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (noisyCircuitBody L E) : Matrix _ _ ℂ)ᴴ) := by
  induction L generalizing ρ with
  | nil =>
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n → PauliError)).symm _ _ fun p => ?_
    simp [noisyCircuitBody, pauliLayerProb]
  | cons layer rest ih =>
    change noisyCircuitBodyDensity rest _ lam = _
    rw [ih]
    simp_rw [unitary_conj_mul]
    rw [depolLayerDensity]
    refine (sum_conj_comp (fun p => ∏ q : Fin n, depolWeight lam (p q))
      (fun p => Circuit.matrix (pauliLayer p))
      (fun E' : Fin (rest.length + 1) → Fin n → PauliError => ∏ t, pauliLayerProb lam (E' t))
      (fun E' => Circuit.matrix (noisyCircuitBody rest E') * Circuit.matrix layer) ρ).trans ?_
    refine Fintype.sum_equiv
      ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Fin n → PauliError)) _ _ fun ⟨E', p⟩ => ?_
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.consEquiv_apply]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, noisyCircuitBody, Circuit.matrix_append, mul_assoc,
      pauliLayerProb, mul_comm (∏ q : Fin n, depolWeight lam (p q))]
    rfl

/-- **Exact Kraus/trajectory unraveling of `noisyCircuitDensity`**: the CPTP density-matrix
depolarizing evolution equals the `faultTrajectoryProb`-weighted mixture of unitary conjugations
over all fault trajectories `E`. -/
private theorem noisyCircuitDensity_eq_sum_conj {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    noisyCircuitDensity L ρ lam =
      ∑ E : FaultTrajectory L.length n,
        ((faultTrajectoryProb lam E : ℝ) : ℂ) •
          ((Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ)ᴴ) := by
  rw [noisyCircuitDensity, noisyCircuitBodyDensity_eq_sum_conj, depolLayerDensity]
  refine (sum_conj_comp
    (fun E' : Fin (L.length + 1) → Fin n → PauliError => ∏ t, pauliLayerProb lam (E' t))
    (fun E' => Circuit.matrix (noisyCircuitBody L E'))
    (fun p => ∏ q : Fin n, depolWeight lam (p q))
    (fun p => Circuit.matrix (pauliLayer p)) ρ).trans ?_
  refine Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin n → PauliError) _ _ fun ⟨p, E'⟩ => ?_
  simp only [Fin.snocEquiv_apply, faultTrajectoryProb, pauliLayerProb, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, noisyCircuit, Circuit.matrix_append,
    mul_comm (∏ q : Fin n, depolWeight lam (p q))]

/-- **Exact equivalence between stochastic Pauli trajectory probabilities and CPTP density-matrix
Born readout**: for every input state `ψ`, depolarizing rate `lam`, and outcome set `S`,
`noisyMeasureProb L ψ lam S` equals the diagonal trace of `noisyCircuitDensity L (pureState ψ) lam`
over `S`. -/
theorem noisyMeasureProb_eq_density_trace {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (lam : ℝ) (S : Finset (Fin n → Bool)) :
    noisyMeasureProb L ψ lam S =
      ∑ y ∈ S, (noisyCircuitDensity L (pureState ψ) lam y y).re := by
  rw [noisyCircuitDensity_eq_sum_conj]
  simp_rw [unitary_conj_pureState]
  sum_ring [noisyMeasureProb, measureProb, noisyEval, Circuit.eval, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.re_sum, pureState_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Section 4: Pair-disjoint fault isolation theorem -/

/-- The two-qubit embedding of pair `r : Fin M` inside `M + M` qubits:
wire `0 ↦ r` (input register `blockEmb 0`) and wire `1 ↦ M + r` (data register `blockEmb M`). -/
@[expose] def pairEmb (M : ℕ) (r : Fin M) : Fin 2 ↪ Fin (M + M) where
  toFun q := if q.val = 0 then ⟨r.val, by omega⟩ else ⟨M + r.val, by omega⟩
  inj' q₁ q₂ h := by
    have hv := congrArg Fin.val h
    by_cases h1 : q₁.val = 0 <;> by_cases h2 : q₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceIte] at hv; omega
    · simp only [h1, h2, ↓reduceIte] at hv; omega
    · exact Fin.ext (by omega)

@[simp] theorem pairEmb_zero (M : ℕ) (r : Fin M) :
    pairEmb M r 0 = ⟨r.val, by omega⟩ := rfl

@[simp] theorem pairEmb_one (M : ℕ) (r : Fin M) :
    pairEmb M r 1 = ⟨M + r.val, by omega⟩ := rfl

/-- Distinct pair embeddings act on disjoint wires. -/
theorem pairEmb_disjoint {M : ℕ} {r₁ r₂ : Fin M} (hne : r₁ ≠ r₂) (q₁ q₂ : Fin 2) :
    pairEmb M r₁ q₁ ≠ pairEmb M r₂ q₂ := by
  intro h
  have hv : (if q₁.val = 0 then r₁.val else M + r₁.val) =
      if q₂.val = 0 then r₂.val else M + r₂.val := by
    simpa [pairEmb, apply_ite Fin.val] using congrArg Fin.val h
  split_ifs at hv <;> exact hne (Fin.ext (by omega))

/-- Every wire in `Fin (M + M)` lies in the range of some `pairEmb M r`. -/
theorem pairEmb_surj (M : ℕ) (q : Fin (M + M)) :
    ∃ (r : Fin M) (b : Fin 2), pairEmb M r b = q := by
  by_cases hq : q.val < M
  · exact ⟨⟨q.val, hq⟩, 0, Fin.ext rfl⟩
  · exact ⟨⟨q.val - M, by omega⟩, 1, Fin.ext (by simp only [pairEmb_one]; omega)⟩

private theorem pairEmb_pairwise (M : ℕ) :
    (List.finRange M).Pairwise fun r₁ r₂ => ∀ q₁ q₂, pairEmb M r₁ q₁ ≠ pairEmb M r₂ q₂ :=
  (List.nodup_finRange M).imp fun hne => pairEmb_disjoint hne

private theorem matrix_pairFlatMap_apply {M : ℕ} (C : Fin M → Circuit 2)
    (y x : Fin (M + M) → Bool) :
    (Circuit.matrix ((List.finRange M).flatMap fun r =>
        Circuit.mapWires (pairEmb M r) (C r)) : Matrix _ _ ℂ) y x =
      ∏ r : Fin M, (Circuit.matrix (C r) : Matrix _ _ ℂ) (y ∘ pairEmb M r) (x ∘ pairEmb M r) := by
  rw [Circuit.matrix_flatMap_mapWires_indexed _ (pairEmb M) C (pairEmb_pairwise M),
    ite_eq_left fun q hq => by
      obtain ⟨r, b, hrb⟩ := pairEmb_surj M q
      exact absurd hrb (hq r (List.mem_finRange r) b),
    ← Fin.prod_ofFn, List.ofFn_eq_map]

/-- The single-qubit embedding of the `r`-th data wire `M + r` inside `M + M` qubits. -/
@[expose] def pairDataWireEmb (M : ℕ) (r : Fin M) : Fin 1 ↪ Fin (M + M) :=
  wire1 ⟨M + r.val, by omega⟩

/-- Layer 1 of a pair-disjoint depth-2 circuit on `M + M` qubits: places a 2-qubit gate `G₁ r`
on `(inWire r, dataWire r)` for each `r : Fin M`. -/
@[expose] noncomputable def pairDisjointLayer1 {M : ℕ} (G₁ : Fin M → Gate 2) :
    List (PlacedGate (M + M)) :=
  (List.finRange M).map fun r => PlacedGate.mk 2 (G₁ r) (pairEmb M r)

/-- Layer 2 of a pair-disjoint depth-2 circuit on `M + M` qubits: places a 1-qubit gate `G₂ r`
on `dataWire r` for each `r : Fin M`. -/
@[expose] noncomputable def pairDisjointLayer2 {M : ℕ} (G₂ : Fin M → Gate 1) :
    List (PlacedGate (M + M)) :=
  (List.finRange M).map fun r => PlacedGate.mk 1 (G₂ r) (pairDataWireEmb M r)

/-- Pair-disjoint depth-2 layered circuit `[L₁, L₂]` on `M + M` qubits. -/
@[expose] noncomputable def pairDisjointLayeredCircuit {M : ℕ}
    (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    List (List (PlacedGate (M + M))) :=
  [pairDisjointLayer1 G₁, pairDisjointLayer2 G₂]

/-- Every pair-disjoint layered circuit has depth `2`. -/
@[simp] theorem pairDisjointLayeredCircuit_depth {M : ℕ}
    (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    (pairDisjointLayeredCircuit G₁ G₂).length = 2 :=
  rfl

/-- Every layer of `pairDisjointLayeredCircuit G₁ G₂` consists of pairwise wire-disjoint gates. -/
theorem pairDisjointLayeredCircuit_pairwise {M : ℕ} (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    ∀ L ∈ pairDisjointLayeredCircuit G₁ G₂,
      L.Pairwise fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
  intro L hL
  simp only [pairDisjointLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact List.pairwise_map.mpr (pairEmb_pairwise M)
  · refine List.pairwise_map.mpr ((List.nodup_finRange M).imp fun hne _ _ h => ?_)
    exact hne (Fin.ext (by simpa [pairDataWireEmb] using congrArg Fin.val h))

/-- Every gate in every layer of `pairDisjointLayeredCircuit G₁ G₂` has arity at most `2`. -/
theorem pairDisjointLayeredCircuit_arity {M : ℕ} (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    ∀ L ∈ pairDisjointLayeredCircuit G₁ G₂, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  simp only [pairDisjointLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> rcases List.mem_map.mp hg with ⟨_, -, rfl⟩ <;> simp

/-- Boolean fault indicator for qubit pair `r = (inWire r, dataWire r)` across all `D + 2` noise
steps of a fault trajectory `E` on `M + M` qubits. -/
@[expose] def pairCoordFaulty {D M : ℕ} (E : FaultTrajectory D (M + M)) (r : Fin M) : Bool :=
  decide (∃ t : Fin (D + 2),
    E t ⟨r.val, by omega⟩ ≠ ⟨false, false⟩ ∨ E t ⟨M + r.val, by omega⟩ ≠ ⟨false, false⟩)

private noncomputable def pairPauliCircuit {M : ℕ} (p : Fin (M + M) → PauliError) (r : Fin M) :
    Circuit 2 :=
  [PlacedGate.mk 1 (pauliErrorGate (p ⟨r.val, by omega⟩)) (wire1 0),
   PlacedGate.mk 1 (pauliErrorGate (p ⟨M + r.val, by omega⟩)) (wire1 1)]

private theorem pairPauliCircuit_matrix_id {M : ℕ} (p : Fin (M + M) → PauliError) (r : Fin M)
    (h0 : p ⟨r.val, by omega⟩ = ⟨false, false⟩)
    (h1 : p ⟨M + r.val, by omega⟩ = ⟨false, false⟩) :
    Circuit.matrix (pairPauliCircuit p r) = 1 := by
  simp only [pairPauliCircuit, h0, h1, pauliErrorGate_id, Circuit.matrix_cons, Circuit.matrix_nil,
    PlacedGate.matrix, map_one, mul_one]

private theorem pauliLayer_matrix_eq_pairFlatMap {M : ℕ} (p : Fin (M + M) → PauliError) :
    Circuit.matrix (pauliLayer p) =
      Circuit.matrix ((List.finRange M).flatMap fun r =>
        Circuit.mapWires (pairEmb M r) (pairPauliCircuit p r)) := by
  refine Subtype.ext (Matrix.ext fun y x => ?_)
  rw [matrix_pairFlatMap_apply, pauliLayer_matrix_eq_singleLayer, singleLayer_apply,
    Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  change _ = (Circuit.matrix (pauliLayer fun b => p (pairEmb M r b)) : Matrix _ _ ℂ)
    (y ∘ pairEmb M r) (x ∘ pairEmb M r)
  rw [pauliLayer_matrix_eq_singleLayer, singleLayer_apply, Fin.prod_univ_two]
  rfl

private theorem pairFactor_noisyCircuitBody {M : ℕ}
    (L : List (List (PlacedGate (M + M))))
    (hL : ∀ layer ∈ L, ∃ C : Fin M → Circuit 2,
      Circuit.matrix layer =
        Circuit.matrix ((List.finRange M).flatMap fun r => Circuit.mapWires (pairEmb M r) (C r)))
    (E : Fin (L.length + 1) → Fin (M + M) → PauliError) :
    ∃ (C_ideal C_noisy : Fin M → Circuit 2),
      Circuit.matrix L.flatten =
        Circuit.matrix ((List.finRange M).flatMap fun r =>
          Circuit.mapWires (pairEmb M r) (C_ideal r)) ∧
      Circuit.matrix (noisyCircuitBody L E) =
        Circuit.matrix ((List.finRange M).flatMap fun r =>
          Circuit.mapWires (pairEmb M r) (C_noisy r)) ∧
      ∀ r : Fin M,
        (∀ t : Fin (L.length + 1),
          E t ⟨r.val, by omega⟩ = ⟨false, false⟩ ∧ E t ⟨M + r.val, by omega⟩ = ⟨false, false⟩) →
        Circuit.matrix (C_noisy r) = Circuit.matrix (C_ideal r) := by
  induction L with
  | nil =>
    refine ⟨fun _ => [], fun r => pairPauliCircuit (E 0) r,
      congrArg Circuit.matrix (List.flatMap_eq_nil_iff.mpr fun _ _ => rfl).symm,
      pauliLayer_matrix_eq_pairFlatMap (E 0), fun r hr => ?_⟩
    rw [pairPauliCircuit_matrix_id (E 0) r (hr 0).1 (hr 0).2, Circuit.matrix_nil]
  | cons layer rest ih =>
    obtain ⟨C_layer, hlayer⟩ := hL layer List.mem_cons_self
    obtain ⟨C_ri, C_rn, hri, hrn, hclean⟩ :=
      ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) (fun t => E t.succ)
    refine ⟨fun r => C_layer r ++ C_ri r,
      fun r => pairPauliCircuit (E 0) r ++ C_layer r ++ C_rn r, ?_, ?_, fun r hr => ?_⟩
    · rw [List.flatten_cons, Circuit.matrix_append, hri, hlayer,
        Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) _ _ (pairEmb_pairwise M)]
    · rw [noisyCircuitBody, Circuit.matrix_append, Circuit.matrix_append, hrn, hlayer,
        pauliLayer_matrix_eq_pairFlatMap (E 0),
        Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) _ _ (pairEmb_pairwise M),
        Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) _ _ (pairEmb_pairwise M)]
    · simp only [Circuit.matrix_append, pairPauliCircuit_matrix_id (E 0) r (hr 0).1 (hr 0).2,
        mul_one, hclean r fun t => hr t.succ]

/-- **General pair-factored fault-isolation theorem**: for ANY layered circuit `L` on `M + M`
qubits whose layers factor across the disjoint pairs `pairEmb M r` (arbitrary depth `D`), every
computational-basis outcome `u` with nonzero amplitude in `noisyEval L ψ E` agrees on EVERY
fault-free pair `r` (both input and data wires) with some outcome `v` in the support of the ideal
state `Circuit.eval L.flatten ψ`. -/
theorem pairFactor_noisyEval_support_agreeOff {M : ℕ}
    (L : List (List (PlacedGate (M + M))))
    (hL : ∀ layer ∈ L, ∃ C : Fin M → Circuit 2,
      Circuit.matrix layer =
        Circuit.matrix ((List.finRange M).flatMap fun r => Circuit.mapWires (pairEmb M r) (C r)))
    (ψ : Qubits (M + M)) (E : FaultTrajectory L.length (M + M)) (u : Fin (M + M) → Bool)
    (hu : (noisyEval L ψ E).ofLp u ≠ 0) :
    ∃ v : Fin (M + M) → Bool,
      (Circuit.eval L.flatten ψ).ofLp v ≠ 0 ∧
      ∀ r : Fin M, pairCoordFaulty E r = false →
        u ⟨r.val, by omega⟩ = v ⟨r.val, by omega⟩ ∧
        u ⟨M + r.val, by omega⟩ = v ⟨M + r.val, by omega⟩ := by
  obtain ⟨C_ideal, C_body, hideal, hbody, hbody_clean⟩ :=
    pairFactor_noisyCircuitBody L hL (fun t => E t.castSucc)
  let C_noisy (r : Fin M) : Circuit 2 :=
    C_body r ++ pairPauliCircuit (E (Fin.last (L.length + 1))) r
  let W (r : Fin M) : Gate 2 := Circuit.matrix (C_noisy r) * (Circuit.matrix (C_ideal r))⁻¹
  let C_W (r : Fin M) : Circuit 2 := [PlacedGate.mk 2 (W r) (Function.Embedding.refl _)]
  have hCW (r : Fin M) : Circuit.matrix (C_W r) = W r := Subtype.ext <| Matrix.ext fun y x => by
    simp [C_W, PlacedGate.matrix_apply, Function.Embedding.coe_refl]
  have hW_eq : Circuit.matrix (noisyCircuit L E) =
      Circuit.matrix ((List.finRange M).flatMap fun r => Circuit.mapWires (pairEmb M r) (C_W r)) *
        Circuit.matrix L.flatten := by
    rw [noisyCircuit, Circuit.matrix_append, pauliLayer_matrix_eq_pairFlatMap, hbody,
      Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) C_body _ (pairEmb_pairwise M), hideal,
      Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) C_ideal C_W (pairEmb_pairwise M)]
    refine Subtype.ext (Matrix.ext fun y x => ?_)
    rw [matrix_pairFlatMap_apply, matrix_pairFlatMap_apply]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Circuit.matrix_append, hCW, W, mul_assoc, inv_mul_cancel, mul_one, C_noisy]
  simp only [noisyEval, Circuit.eval, hW_eq, unitaryEquiv_mul, unitaryEquiv_apply, Matrix.mulVec,
    dotProduct] at hu
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  refine ⟨v, right_ne_zero_of_mul hv, fun r hr => ?_⟩
  have hWuv := left_ne_zero_of_mul hv
  rw [matrix_pairFlatMap_apply] at hWuv
  rw [pairCoordFaulty, decide_eq_false_iff_not] at hr
  push Not at hr
  have hWr : W r = 1 := by
    have hlast := hr (Fin.last (L.length + 1))
    simp only [W, C_noisy, Circuit.matrix_append,
      pairPauliCircuit_matrix_id (E (Fin.last (L.length + 1))) r hlast.1 hlast.2, one_mul,
      hbody_clean r fun t => hr t.castSucc, mul_inv_cancel]
  have hne : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (u ∘ pairEmb M r) (v ∘ pairEmb M r) ≠ 0 := by
    intro h0
    refine hWuv (Finset.prod_eq_zero (Finset.mem_univ r) ?_)
    rwa [hCW, hWr]
  have hpair_eq : u ∘ pairEmb M r = v ∘ pairEmb M r :=
    by_contra fun h => hne (Matrix.one_apply_ne h)
  exact ⟨congrFun hpair_eq 0, congrFun hpair_eq 1⟩

/-- **Pair-disjoint depth-2 fault-isolation theorem**: for `L = pairDisjointLayeredCircuit G₁ G₂`
on `M + M` qubits, every outcome `u` in the support of `noisyEval L ψ E` agrees on every
fault-free coordinate `r` (`pairCoordFaulty E r = false`) with some outcome `v` in the support of
the ideal state `Circuit.eval L.flatten ψ`. -/
theorem pairDisjoint_noisyEval_support_agreeOff {M : ℕ}
    (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1)
    (ψ : Qubits (M + M)) (E : FaultTrajectory 2 (M + M)) (u : Fin (M + M) → Bool)
    (hu : (noisyEval (pairDisjointLayeredCircuit G₁ G₂) ψ E).ofLp u ≠ 0) :
    ∃ v : Fin (M + M) → Bool,
      (Circuit.eval (pairDisjointLayeredCircuit G₁ G₂).flatten ψ).ofLp v ≠ 0 ∧
      ∀ r : Fin M, pairCoordFaulty E r = false →
        u ⟨M + r.val, by omega⟩ = v ⟨M + r.val, by omega⟩ := by
  have hfactor : ∀ layer ∈ pairDisjointLayeredCircuit G₁ G₂,
      ∃ C : Fin M → Circuit 2,
        Circuit.matrix layer =
          Circuit.matrix ((List.finRange M).flatMap fun r =>
            Circuit.mapWires (pairEmb M r) (C r)) := by
    intro layer hlayer
    simp only [pairDisjointLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hlayer
    rcases hlayer with rfl | rfl
    · exact ⟨fun r => [PlacedGate.mk 2 (G₁ r) (Function.Embedding.refl _)], congrArg _ <| by
        simp [pairDisjointLayer1, PlacedGate.mapWires, List.map_eq_flatMap]⟩
    · refine ⟨fun r => [PlacedGate.mk 1 (G₂ r) (wire1 1)], congrArg _ ?_⟩
      simp only [pairDisjointLayer2, Circuit.mapWires_cons, Circuit.mapWires_nil,
        PlacedGate.mapWires, List.map_eq_flatMap]
      exact List.flatMap_congr fun r _ =>
        congrArg List.singleton (congrArg _ (Function.Embedding.ext fun _ => rfl))
  obtain ⟨v, hv, hagree⟩ :=
    pairFactor_noisyEval_support_agreeOff (pairDisjointLayeredCircuit G₁ G₂) hfactor ψ E u hu
  exact ⟨v, hv, fun r hr => (hagree r hr).2⟩

/-! ### Section 5: Exact Bernoulli pushforward and block factorization -/

/-- Product Bernoulli probability weight `∏_r (if f r then q else 1 - q)` on `Fin M → Bool`. -/
@[expose] noncomputable def bernoulliProb (q : ℝ) (M : ℕ) (f : Fin M → Bool) : ℝ :=
  ∏ r : Fin M, if f r then q else 1 - q

theorem bernoulliProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : ℕ} (f : Fin M → Bool) :
    0 ≤ bernoulliProb q M f :=
  Finset.prod_nonneg fun r _ => by
    cases f r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem sum_bernoulliProb_eq_one (q : ℝ) (M : ℕ) :
    ∑ f : Fin M → Bool, bernoulliProb q M f = 1 := by
  simp only [bernoulliProb,
    ← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b then q else 1 - q)]
  exact Finset.prod_eq_one fun _ _ => by simp

private def pairTrajEquiv (D M : ℕ) :
    FaultTrajectory D (M + M) ≃ (Fin M → Fin (D + 2) → PauliError × PauliError) where
  toFun E r t := (E t ⟨r.val, by omega⟩, E t ⟨M + r.val, by omega⟩)
  invFun F t q :=
    if hq : q.val < M then (F ⟨q.val, hq⟩ t).1 else (F ⟨q.val - M, by omega⟩ t).2
  left_inv E := by
    funext t q
    dsimp only
    split_ifs with hq
    · rfl
    · congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv F := by
    funext r t
    have hnot : ¬ (M + r.val < M) := by omega
    dsimp only
    rw [dite_eq_left r.isLt, dite_eq_right hnot]
    have hfin : (⟨M + r.val - M, by omega⟩ : Fin M) = r := Fin.ext (by dsimp only; omega)
    rw [hfin]

private def localPairFaulty {D : ℕ} (g : Fin (D + 2) → PauliError × PauliError) : Bool :=
  decide (∃ t : Fin (D + 2), (g t).1 ≠ ⟨false, false⟩ ∨ (g t).2 ≠ ⟨false, false⟩)

private noncomputable def localPairWeight {D : ℕ} (lam : ℝ)
    (g : Fin (D + 2) → PauliError × PauliError) : ℝ :=
  ∏ t : Fin (D + 2), depolWeight lam (g t).1 * depolWeight lam (g t).2

private theorem sum_localPairWeight {D : ℕ} (lam : ℝ) :
    ∑ g : Fin (D + 2) → PauliError × PauliError, localPairWeight lam g = 1 := by
  simp only [localPairWeight, ← Fintype.prod_sum
    (fun (_ : Fin (D + 2)) (p : PauliError × PauliError) =>
      depolWeight lam p.1 * depolWeight lam p.2)]
  exact Finset.prod_eq_one fun _ _ => by
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, sum_depolWeight]

private theorem sum_localPairWeight_eq_bool {D : ℕ} (lam : ℝ) (b : Bool) :
    (∑ g : Fin (D + 2) → PauliError × PauliError,
      if localPairFaulty g = b then localPairWeight lam g else 0) =
    if b then 1 - (1 - lam) ^ (2 * (D + 2)) else 1 - (1 - (1 - lam) ^ (2 * (D + 2))) := by
  let g₀ : Fin (D + 2) → PauliError × PauliError := fun _ => (⟨false, false⟩, ⟨false, false⟩)
  have hiff (g : Fin (D + 2) → PauliError × PauliError) : localPairFaulty g = false ↔ g = g₀ := by
    simp [localPairFaulty, g₀, funext_iff, Prod.ext_iff]
  have hfalse : (∑ g : Fin (D + 2) → PauliError × PauliError,
      if localPairFaulty g = false then localPairWeight lam g else 0) =
      (1 - lam) ^ (2 * (D + 2)) := by
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, localPairWeight, g₀,
      depolWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul]
  cases b
  · simpa using hfalse
  · simp only [↓reduceIte]
    have hsplit : (∑ g : Fin (D + 2) → PauliError × PauliError,
          if localPairFaulty g = true then localPairWeight lam g else 0) +
        (∑ g : Fin (D + 2) → PauliError × PauliError,
          if localPairFaulty g = false then localPairWeight lam g else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← sum_localPairWeight lam]
      exact Finset.sum_congr rfl fun g _ => by cases localPairFaulty g <;> simp
    linarith

private theorem sum_faultTrajectoryProb_pairCoordFaulty_eq {D M : ℕ} (lam : ℝ)
    (f : Fin M → Bool) :
    ∑ E ∈ Finset.univ.filter (fun E : FaultTrajectory D (M + M) => pairCoordFaulty E = f),
      faultTrajectoryProb lam E =
      bernoulliProb (1 - (1 - lam) ^ (2 * (D + 2))) M f := by
  rw [Finset.sum_filter, Fintype.sum_equiv (pairTrajEquiv D M) _
    (fun F => ∏ r : Fin M, if localPairFaulty (F r) = f r then localPairWeight lam (F r) else 0)]
  · rw [← Fintype.prod_sum
      (fun (r : Fin M) (g : Fin (D + 2) → PauliError × PauliError) =>
        if localPairFaulty g = f r then localPairWeight lam g else 0)]
    exact Finset.prod_congr rfl fun r _ => sum_localPairWeight_eq_bool lam (f r)
  · intro E
    have hprob : faultTrajectoryProb lam E =
        ∏ r : Fin M, localPairWeight lam (pairTrajEquiv D M E r) :=
      (Finset.prod_congr rfl fun t _ => by
        rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
        rfl).trans Finset.prod_comm
    rw [hprob]
    simp only [Fintype.prod_ite_zero, ← funext_iff]
    rfl

/-- **Exact i.i.d. Bernoulli pushforward of per-pair fault indicators**: for any depth `D`, pair
count `M`, depolarizing rate `lam`, and decidable predicate `P` on `Fin M → Bool`, the total
fault-trajectory probability of `P (pairCoordFaulty E)` equals the exact product Bernoulli
probability of `P` with per-pair fault rate `1 - (1 - lam) ^ (2 * (D + 2))`. -/
theorem sum_faultTrajectoryProb_pairCoordFaulty {D M : ℕ} (lam : ℝ)
    (P : (Fin M → Bool) → Prop) [DecidablePred P] :
    ∑ E ∈ Finset.univ.filter (fun E : FaultTrajectory D (M + M) => P (pairCoordFaulty E)),
      faultTrajectoryProb lam E =
      ∑ f ∈ Finset.univ.filter P,
        bernoulliProb (1 - (1 - lam) ^ (2 * (D + 2))) M f := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := pairCoordFaulty)
    fun _ hE => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hE).2⟩]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← sum_faultTrajectoryProb_pairCoordFaulty_eq lam f]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact (Finset.mem_filter.mp hf).2

/-- **Block factorization of `bernoulliProb`**: splitting `Fin (a * b) → Bool` into `a` blocks of
size `b` along `finProdFinEquiv` factors `bernoulliProb q (a * b) f` into the product of the `a`
block Bernoulli weights. -/
theorem bernoulliProb_split (q : ℝ) (a b : ℕ) (f : Fin (a * b) → Bool) :
    bernoulliProb q (a * b) f =
      ∏ i : Fin a, bernoulliProb q b (fun j : Fin b =>
        f ⟨i.val * b + j.val, by
          have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
          have h2 : i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
          linarith⟩) := by
  simp only [bernoulliProb]
  rw [← Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  congr 3
  apply Fin.ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ring

end Cslib.Quantum
