/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract pair-of-paths quantum channel simulation

This module formalizes the abstract pair-of-paths channel simulator underlying the
van Melkebeek–Watson unbounded-error simulation of bounded-error quantum computation
[vanMelkebeekWatson2012], [FortnowRogers1999], [Watrous2003].

Maintaining two computational-basis configurations `(x, x')` on `q` qubits, a parity sign bit `σ`,
and an active/aborted flag (`PairState q`), every well-formed `ChannelOp` updates `(x, x', σ)` via
at most two fair coins: classical gates act deterministically on both paths, Hadamard gates branch
both paths with phase `(-1)^(x_t b + x'_t b')`, mid-circuit measurements and resets abort
cross-terms with `x_t ≠ x'_t`, and classically controlled Hadamards draw a balancing coin on the
`0`-branch so that every branching operation scales the tracked signed expectation matrix by `1 / 2`
uniformly.

## Main definitions

* `Cslib.Quantum.PairState`: active `(x, x', σ)` or aborted (`dead`) state of the pair-of-paths
  simulator on `q` qubits.
* `Cslib.Quantum.ChannelOp.isBranching`: whether a channel operation consumes a Hadamard branch
  factor of `1 / 2`.
* `Cslib.Quantum.fairCoin`, `Cslib.Quantum.fairCoinPair`: uniform fair coin and fair coin pair.
* `Cslib.Quantum.pairStepPMF`, `Cslib.Quantum.pairInit`, `Cslib.Quantum.pairRunPMF`: single-step
  and multi-step pair-of-paths transition kernels.
* `Cslib.Quantum.signedExpectMat`: signed expectation matrix
  `Pr[alive y y' false] - Pr[alive y y' true]`.
* `Cslib.Quantum.pairReadoutPMF`, `Cslib.Quantum.shiftBranchPMF`, `Cslib.Quantum.vmwAcceptPMF`:
  branch-0 readout, branch-1 threshold shift, and combined two-branch acceptance distribution.

## Main results

* `Cslib.Quantum.signedExpectMat_bind_pairStepPMF`, `Cslib.Quantum.signedExpectMat_pairRunPMF`:
  exact single-step and multi-step matrix invariants
  `signedExpectMat (pairRunPMF q ops (pairInit q)) = (2 ^ ops.branchCount)⁻¹ • evalDM q ops`.
* `Cslib.Quantum.vmwAcceptProb_eq`, `Cslib.Quantum.half_lt_vmwAcceptProb_iff`: exact acceptance
  bias identity `1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)` and
  strict-majority threshold preservation.

## Implementation notes

* The `PairState q` kernel is kept exact over `PMF` with `ℝ≥0∞` weights and transferred to
  `ℂ`-valued density matrices via `signedExpectMat`, avoiding amplitude rounding and ancilla qubits.
* `pairRunPMF` is defined as a left fold over `ops`, with `pairRunPMF_bind` capturing linearity in
  the initial distribution so the Word-RAM compiler correctness proof can compose single steps
  directly.

## References

* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Probability
open scoped ENNReal

/-! ### Pair-of-paths state space and transition kernel -/

/-- State of the pair-of-paths bias simulator on `q` qubits: either aborted (`dead`, contributing
zero acceptance bias) or active with two basis configurations `(x, x')` and parity sign `sign`
(`false` for `+1`, `true` for `-1`). -/
inductive PairState (q : ℕ) where
  /-- Aborted branch (will output a fresh fair coin, contributing zero bias). -/
  | dead
  /-- Active pair of computational-basis states with accumulated parity sign. -/
  | alive (x x' : Fin q → Bool) (sign : Bool)
  deriving DecidableEq

/-- `Fintype` instance for `PairState q`. -/
noncomputable instance (q : ℕ) : Fintype (PairState q) :=
  Fintype.ofEquiv (Option ((Fin q → Bool) × (Fin q → Bool) × Bool))
    { toFun
        | none => .dead
        | some (x, x', σ) => .alive x x' σ
      invFun
        | .dead => none
        | .alive x x' σ => some (x, x', σ)
      left_inv := fun o => by rcases o with _ | ⟨x, x', σ⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Whether a `ChannelOp` performs a Hadamard branch (`hadamard` or `condHadamard`). -/
@[expose] def ChannelOp.isBranching : ChannelOp → Bool
  | .hadamard _ | .condHadamard _ _ => true
  | _ => false

private theorem ChannelOp.branchCount_cons (op : ChannelOp) (ops : List ChannelOp) :
    ChannelOp.branchCount (op :: ops) =
      ChannelOp.branchCount ops + if op.isBranching then 1 else 0 := by
  cases op <;> simp [ChannelOp.branchCount, ChannelOp.isBranching]

/-- Uniform fair coin distribution on `Bool`. -/
@[expose] noncomputable def fairCoin : PMF Bool :=
  PMF.uniformOfFintype Bool

/-- Uniform pair of fair coins on `Bool × Bool`. -/
@[expose] noncomputable def fairCoinPair : PMF (Bool × Bool) :=
  PMF.uniformOfFintype (Bool × Bool)

private theorem fairCoin_apply (b : Bool) : fairCoin b = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairCoin]

private theorem fairCoinPair_apply (p : Bool × Bool) : fairCoinPair p = (4 : ℝ≥0∞)⁻¹ := by
  simp [fairCoinPair]

/-- Drawing two independent `fairCoin`s is equivalent to drawing from `fairCoinPair`. -/
theorem fairCoin_bind_fairCoin {α : Type*} (f : Bool → Bool → α) :
    (fairCoin.bind fun b => fairCoin.map fun b' => f b b') =
      fairCoinPair.map fun bb => f bb.1 bb.2 := by
  ext a
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, fairCoin_apply, fairCoinPair_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  simp only [mul_add, mul_ite, mul_zero, h4]

/-- Single-step pair-of-paths transition kernel for `op : ChannelOp` on `q` qubits. -/
@[expose] noncomputable def pairStepPMF (q : ℕ) (op : ChannelOp) :
    PairState q → PMF (PairState q)
  | .dead => PMF.pure .dead
  | .alive x x' σ =>
    match op with
    | .hadamard t =>
      if ht : t < q then
        fairCoinPair.map fun bb =>
          .alive (Function.update x ⟨t, ht⟩ bb.1) (Function.update x' ⟨t, ht⟩ bb.2)
            (σ ^^ (x ⟨t, ht⟩ && bb.1) ^^ (x' ⟨t, ht⟩ && bb.2))
      else PMF.pure (.alive x x' σ)
    | .not t =>
      if ht : t < q then
        PMF.pure (.alive (Function.update x ⟨t, ht⟩ (!(x ⟨t, ht⟩)))
          (Function.update x' ⟨t, ht⟩ (!(x' ⟨t, ht⟩))) σ)
      else PMF.pure (.alive x x' σ)
    | .cnot c t =>
      if h : c < q ∧ t < q then
        PMF.pure (.alive (Function.update x ⟨t, h.2⟩ (x ⟨t, h.2⟩ ^^ x ⟨c, h.1⟩))
          (Function.update x' ⟨t, h.2⟩ (x' ⟨t, h.2⟩ ^^ x' ⟨c, h.1⟩)) σ)
      else PMF.pure (.alive x x' σ)
    | .toffoli c₁ c₂ t =>
      if h : c₁ < q ∧ c₂ < q ∧ t < q then
        let ⟨hc₁, hc₂, ht⟩ := h
        PMF.pure (.alive
          (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩)))
          (Function.update x' ⟨t, ht⟩ (x' ⟨t, ht⟩ ^^ (x' ⟨c₁, hc₁⟩ && x' ⟨c₂, hc₂⟩))) σ)
      else PMF.pure (.alive x x' σ)
    | .measure t =>
      if ht : t < q then
        if x ⟨t, ht⟩ = x' ⟨t, ht⟩ then PMF.pure (.alive x x' σ) else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .reset t =>
      if ht : t < q then
        if x ⟨t, ht⟩ = x' ⟨t, ht⟩ then
          PMF.pure (.alive (Function.update x ⟨t, ht⟩ false)
            (Function.update x' ⟨t, ht⟩ false) σ)
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .condNot c t =>
      if h : c < q ∧ t < q then
        if x ⟨c, h.1⟩ = x' ⟨c, h.1⟩ then
          if x ⟨c, h.1⟩ then
            PMF.pure (.alive (Function.update x ⟨t, h.2⟩ (!(x ⟨t, h.2⟩)))
              (Function.update x' ⟨t, h.2⟩ (!(x' ⟨t, h.2⟩))) σ)
          else PMF.pure (.alive x x' σ)
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .condHadamard c t =>
      if h : c < q ∧ t < q then
        if x ⟨c, h.1⟩ = x' ⟨c, h.1⟩ then
          if x ⟨c, h.1⟩ then
            fairCoinPair.map fun bb =>
              .alive (Function.update x ⟨t, h.2⟩ bb.1) (Function.update x' ⟨t, h.2⟩ bb.2)
                (σ ^^ (x ⟨t, h.2⟩ && bb.1) ^^ (x' ⟨t, h.2⟩ && bb.2))
          else
            fairCoin.map fun b => if b then .dead else .alive x x' σ
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)

/-- Initial point-mass pair state `(|0^q⟩, |0^q⟩, +1)`. -/
@[expose] noncomputable def pairInit (q : ℕ) : PMF (PairState q) :=
  PMF.pure (.alive (inputState q []) (inputState q []) false)

/-- Run a sequence of `ChannelOp`s through the pair-of-paths kernel. -/
@[expose] noncomputable def pairRunPMF (q : ℕ) (ops : List ChannelOp)
    (μ : PMF (PairState q)) : PMF (PairState q) :=
  ops.foldl (fun ν op => ν.bind (pairStepPMF q op)) μ

@[simp] theorem pairRunPMF_nil (q : ℕ) (μ : PMF (PairState q)) :
    pairRunPMF q [] μ = μ := rfl

@[simp] theorem pairRunPMF_cons (q : ℕ) (op : ChannelOp) (ops : List ChannelOp)
    (μ : PMF (PairState q)) :
    pairRunPMF q (op :: ops) μ = pairRunPMF q ops (μ.bind (pairStepPMF q op)) := rfl

/-- Linearity of `pairRunPMF` in the initial distribution. -/
theorem pairRunPMF_bind (q : ℕ) (ops : List ChannelOp) (μ : PMF (PairState q)) :
    μ.bind (fun s => pairRunPMF q ops (PMF.pure s)) = pairRunPMF q ops μ := by
  induction ops generalizing μ with
  | nil => simp
  | cons op ops ih =>
    simp only [pairRunPMF_cons, PMF.pure_bind]
    rw [← ih (μ.bind (pairStepPMF q op)), PMF.bind_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun s _ => (ih _).symm

/-- Signed expectation matrix of a `PairState q` distribution: entry `(y, y')` is
`Pr[alive y y' false] - Pr[alive y y' true]`. -/
@[expose] noncomputable def signedExpectMat {q : ℕ} (μ : PMF (PairState q)) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun y y' =>
    ((μ (.alive y y' false)).toReal : ℂ) - ((μ (.alive y y' true)).toReal : ℂ)

/-! ### Signed expectation matrix invariants -/

section SignedExpect

variable {q : ℕ}

private noncomputable abbrev basisMat (x x' : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.single x x' 1

private theorem signedExpectMat_pure_dead :
    signedExpectMat (PMF.pure (.dead : PairState q)) = 0 := by
  ext y y'
  simp [signedExpectMat, PMF.pure_apply]

private theorem signedExpectMat_pure_alive (x x' : Fin q → Bool) (σ : Bool) :
    signedExpectMat (PMF.pure (.alive x x' σ)) =
      (if σ then (-1 : ℂ) else 1) • basisMat x x' := by
  ext y y'
  cases σ <;> by_cases h : x = y ∧ x' = y' <;>
    simp [signedExpectMat, PMF.pure_apply, eq_comm, h]

private theorem signedExpectMat_bind {α : Type*} [Fintype α] (μ : PMF α)
    (K : α → PMF (PairState q)) :
    signedExpectMat (μ.bind K) =
      ∑ a : α, ((μ a).toReal : ℂ) • signedExpectMat (K a) := by
  ext y y'
  simp only [signedExpectMat, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Cslib.Probability.PMF.bind_apply_toReal]
  push_cast
  simp only [← Finset.sum_sub_distrib, mul_sub]

private theorem signedExpectMat_eq_sum (μ : PMF (PairState q)) :
    signedExpectMat μ =
      ∑ st : PairState q, ((μ st).toReal : ℂ) • signedExpectMat (PMF.pure st) := by
  simpa only [PMF.bind_pure] using signedExpectMat_bind μ PMF.pure

private theorem signedExpectMat_map {α : Type*} [Fintype α] (μ : PMF α)
    (g : α → PairState q) :
    signedExpectMat (μ.map g) =
      ∑ a : α, ((μ a).toReal : ℂ) • signedExpectMat (PMF.pure (g a)) := by
  rw [← PMF.bind_pure_comp, signedExpectMat_bind]
  rfl

private theorem conj_single_apply (A : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (x x' y y' : Fin q → Bool) :
    (A * basisMat x x' * Aᴴ) y y' = A y x * star (A y' x') := by
  simp [basisMat, Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and]

private theorem projBitMat_mul_mul_projBitMat {t : ℕ} (ht : t < q) (b : Bool)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    (projBitMat q t b * M * (projBitMat q t b)ᴴ) y y' =
      if y ⟨t, ht⟩ = b ∧ y' ⟨t, ht⟩ = b then M y y' else 0 := by
  rw [projBitMat_conjTranspose]
  simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
  by_cases hy : y ⟨t, ht⟩ = b <;> by_cases hy' : y' ⟨t, ht⟩ = b <;> simp [hy, hy']

private theorem projBitMat_mul_conj_apply {c : ℕ} (hc : c < q) (b : Bool)
    (U ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    (projBitMat q c b * U * ρ * (projBitMat q c b * U)ᴴ) y y' =
      if y ⟨c, hc⟩ = b ∧ y' ⟨c, hc⟩ = b then (U * ρ * Uᴴ) y y' else 0 := by
  have hassoc :
      projBitMat q c b * U * ρ * (projBitMat q c b * U)ᴴ =
        projBitMat q c b * (U * ρ * Uᴴ) * (projBitMat q c b)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, projBitMat_mul_mul_projBitMat hc]

private theorem projBitMat_conj_basis {t : ℕ} (ht : t < q) (b : Bool)
    (x x' : Fin q → Bool) :
    projBitMat q t b * basisMat x x' * (projBitMat q t b)ᴴ =
      if x ⟨t, ht⟩ = b ∧ x' ⟨t, ht⟩ = b then basisMat x x' else 0 := by
  ext y y'
  rw [projBitMat_mul_mul_projBitMat ht]
  by_cases h : x = y ∧ x' = y'
  · obtain ⟨rfl, rfl⟩ := h
    split_ifs <;> simp [basisMat]
  · split_ifs <;> simp [basisMat, h]

private theorem condGate_single {c : ℕ} (hc : c < q)
    (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (x x' : Fin q → Bool) (s : ℂ)
    (hpres : ∀ y z, U y z ≠ 0 → y ⟨c, hc⟩ = z ⟨c, hc⟩) :
    let M := s • basisMat x x'
    projBitMat q c false * M * (projBitMat q c false)ᴴ +
      (projBitMat q c true * U) * M * (projBitMat q c true * U)ᴴ =
      if x ⟨c, hc⟩ = x' ⟨c, hc⟩ then
        if x ⟨c, hc⟩ then U * M * Uᴴ else M
      else 0 := by
  intro M
  ext y y'
  simp only [Matrix.add_apply, M, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    projBitMat_conj_basis hc, projBitMat_mul_conj_apply hc]
  have hU : (if y ⟨c, hc⟩ = true ∧ y' ⟨c, hc⟩ = true then (U * basisMat x x' * Uᴴ) y y' else 0) =
      if x ⟨c, hc⟩ = true ∧ x' ⟨c, hc⟩ = true then (U * basisMat x x' * Uᴴ) y y' else 0 := by
    by_cases hz : (U * basisMat x x' * Uᴴ) y y' = 0
    · simp [hz]
    · rw [conj_single_apply] at hz
      rw [hpres y x (left_ne_zero_of_mul hz),
        hpres y' x' (fun h => right_ne_zero_of_mul hz (by simp [h]))]
  rw [hU]
  cases hx : x ⟨c, hc⟩ <;> cases hx' : x' ⟨c, hc⟩ <;> simp

private theorem applyDM_zero (op : ChannelOp) : op.applyDM q 0 = 0 := by
  cases op <;> simp [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM]

private theorem applyDM_add (op : ChannelOp)
    (M N : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    op.applyDM q (M + N) = op.applyDM q M + op.applyDM q N := by
  cases op <;> simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    Matrix.mul_add, Matrix.add_mul] <;> abel

private theorem applyDM_smul (op : ChannelOp) (c : ℂ)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    op.applyDM q (c • M) = c • op.applyDM q M := by
  cases op <;> simp [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    smul_add]

private theorem applyDM_sum {ι : Type*} (s : Finset ι) (op : ChannelOp)
    (f : ι → Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    op.applyDM q (∑ i ∈ s, f i) = ∑ i ∈ s, op.applyDM q (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact applyDM_zero op
  | cons a s _ ih => simp only [Finset.sum_cons, applyDM_add, ih]

private theorem gateMat_col {g : GateCode} {pg : PlacedGate q}
    (hpg : GateCode.toPlacedGate? q g = some pg) (a b : Fin q → Bool) :
    (Circuit.matrix (Circuit.ofCodes q [g])).val a b = (pg.eval (ket b)).ofLp a := by
  have h : (Circuit.eval (Circuit.ofCodes q [g]) (ket b)).ofLp a =
      (Circuit.matrix (Circuit.ofCodes q [g])).val a b := by
    simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← h]
  simp [Circuit.ofCodes, hpg]

private theorem gateMat_hadamard_col {t : ℕ} (ht : t < q) (a b : Fin q → Bool) :
    (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val a b =
      ∑ c : Bool, (if b ⟨t, ht⟩ && c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if a = Function.update b ⟨t, ht⟩ c then 1 else 0) := by
  have hpg : GateCode.toPlacedGate? q ⟨true, t, []⟩ =
      some ⟨1, Gate.hadamard, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [GateCode.toPlacedGate?, ht]
  rw [gateMat_col hpg, GateCode.eval_toPlacedGate_hadamard_ket hpg ht b]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]

private theorem ctrlNot_col {t : ℕ} (ht : t < q) (cs : List ℕ)
    (hwf : GateCode.WellFormed q ⟨false, t, cs⟩) (f : (Fin q → Bool) → (Fin q → Bool))
    (hf : ∀ x, f x = Function.update x ⟨t, ht⟩
      (x ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn x).getD c false))
    (a b : Fin q → Bool) :
    (Circuit.matrix (Circuit.ofCodes q [⟨false, t, cs⟩])).val a b = if a = f b then 1 else 0 := by
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
  rw [gateMat_col hpg, GateCode.eval_toPlacedGate_ket hpg ht b, ← hf b, ket_apply]

private theorem ctrlNot_single {t : ℕ} (ht : t < q) (cs : List ℕ)
    (hwf : GateCode.WellFormed q ⟨false, t, cs⟩) (f : (Fin q → Bool) → (Fin q → Bool))
    (hf : ∀ x, f x = Function.update x ⟨t, ht⟩
      (x ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn x).getD c false))
    (x x' : Fin q → Bool) :
    (Circuit.matrix (Circuit.ofCodes q [⟨false, t, cs⟩])).val * basisMat x x' *
      (Circuit.matrix (Circuit.ofCodes q [⟨false, t, cs⟩])).valᴴ =
      basisMat (f x) (f x') := by
  ext y y'
  rw [conj_single_apply, ctrlNot_col ht cs hwf f hf, ctrlNot_col ht cs hwf f hf]
  by_cases h1 : y = f x <;> by_cases h2 : y' = f x' <;>
    simp [basisMat, h1, h2, Ne.symm]

private theorem hadamard_single {t : ℕ} (ht : t < q) (x x' : Fin q → Bool) (σ : Bool) :
    signedExpectMat (fairCoinPair.map fun bb =>
      PairState.alive (Function.update x ⟨t, ht⟩ bb.1) (Function.update x' ⟨t, ht⟩ bb.2)
        (σ ^^ (x ⟨t, ht⟩ && bb.1) ^^ (x' ⟨t, ht⟩ && bb.2))) =
    (1 / 2 : ℂ) • ((Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val *
      signedExpectMat (PMF.pure (.alive x x' σ)) *
      (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).valᴴ) := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h4 : (((4 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 4 := by norm_num
  ext y y'
  rw [signedExpectMat_map, signedExpectMat_pure_alive]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, signedExpectMat_pure_alive,
    fairCoinPair_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Fintype.sum_prod_type,
    Matrix.mul_smul, Matrix.smul_mul, conj_single_apply, gateMat_hadamard_col ht, star_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, h4, basisMat, Matrix.single_apply]
  by_cases h1 : y = Function.update x ⟨t, ht⟩ b1 <;>
    by_cases h2 : y' = Function.update x' ⟨t, ht⟩ b2
  · simp only [h1, h2, ↓reduceIte, and_self, mul_one]
    cases σ <;> cases (x ⟨t, ht⟩ && b1) <;> cases (x' ⟨t, ht⟩ && b2) <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, map_one, map_neg, one_mul, neg_mul, mul_one, mul_neg] <;>
      first | linear_combination -(1 / 2 : ℂ) * hsqrt | linear_combination (1 / 2 : ℂ) * hsqrt
  · simp [h1, h2, Ne.symm]
  · simp [h1, h2, Ne.symm]
  · simp [h1, h2, Ne.symm]

private theorem resetK1_conj_basis {t : ℕ} (ht : t < q) (x x' : Fin q → Bool) :
    (flipBitMat q t * projBitMat q t true) * basisMat x x' *
      (flipBitMat q t * projBitMat q t true)ᴴ =
      if x ⟨t, ht⟩ = true ∧ x' ⟨t, ht⟩ = true then
        basisMat (Function.update x ⟨t, ht⟩ false) (Function.update x' ⟨t, ht⟩ false)
      else 0 := by
  have hfp (a b : Fin q → Bool) :
      (flipBitMat q t * projBitMat q t true) a b =
        if a = Function.update b ⟨t, ht⟩ false ∧ b ⟨t, ht⟩ = true then 1 else 0 := by
    simp only [flipBitMat, projBitMat, ht, ↓reduceDIte, mul_diagonal]
    by_cases hb : b ⟨t, ht⟩ = true <;> simp [hb]
  ext y y'
  rw [conj_single_apply, hfp, hfp]
  cases hx : x ⟨t, ht⟩ <;> cases hx' : x' ⟨t, ht⟩ <;> simp only [Bool.false_eq_true, and_false,
    ↓reduceIte, star_zero, mul_zero, zero_mul, Matrix.zero_apply, and_true, and_self]
  by_cases h1 : y = Function.update x ⟨t, ht⟩ false <;>
    by_cases h2 : y' = Function.update x' ⟨t, ht⟩ false <;>
    simp [basisMat, h1, h2, Ne.symm]

/-- **One-step pair-of-paths matrix invariant:** for every well-formed `ChannelOp` (unitary,
mid-circuit measurement, reset, or classically controlled gate), advancing `μ` by `pairStepPMF`
applies `op.applyDM q` to `signedExpectMat μ`, scaled by `1 / 2` on branching gates and `1`
otherwise. -/
theorem signedExpectMat_bind_pairStepPMF {op : ChannelOp} (hwf : op.WellFormed q)
    (μ : PMF (PairState q)) :
    signedExpectMat (μ.bind (pairStepPMF q op)) =
      (if op.isBranching then (1 / 2 : ℂ) else 1) • op.applyDM q (signedExpectMat μ) := by
  -- Reduce by linearity from arbitrary `μ` to pure active basis states `.alive x x' σ`.
  suffices hbasis : ∀ (x x' : Fin q → Bool) (σ : Bool),
      signedExpectMat (pairStepPMF q op (.alive x x' σ)) =
        (if op.isBranching then (1 / 2 : ℂ) else 1) •
          op.applyDM q (signedExpectMat (PMF.pure (.alive x x' σ))) by
    rw [signedExpectMat_bind, signedExpectMat_eq_sum μ, applyDM_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun st _ => ?_
    rw [applyDM_smul, smul_comm]
    cases st with
    | dead => simp [pairStepPMF, signedExpectMat_pure_dead, applyDM_zero]
    | alive x x' σ => rw [hbasis]
  intro x x' σ
  simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    ChannelOp.isBranching]
  cases op with
  | hadamard t =>
    have ht : t < q := hwf
    simpa only [pairStepPMF, ht, ↓reduceDIte, ↓reduceIte] using hadamard_single ht x x' σ
  | not t =>
    have ht : t < q := hwf
    simp only [pairStepPMF, ht, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_smul,
      signedExpectMat_pure_alive, Matrix.mul_smul, Matrix.smul_mul]
    rw [ctrlNot_single ht [] (by simp [GateCode.WellFormed, ht])
      (fun u => Function.update u ⟨t, ht⟩ (!u ⟨t, ht⟩)) (fun _ => by simp)]
  | cnot c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    simp only [pairStepPMF, hc, ht, and_self, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_smul,
      signedExpectMat_pure_alive, Matrix.mul_smul, Matrix.smul_mul]
    rw [ctrlNot_single ht [c] (by simp [GateCode.WellFormed, hc, ht, hne.symm])
      (fun u => Function.update u ⟨t, ht⟩ (u ⟨t, ht⟩ ^^ u ⟨c, hc⟩))
      (fun _ => by simp [List.getD_eq_getElem?_getD, hc])]
  | toffoli c₁ c₂ t =>
    obtain ⟨hc1, hc2, ht, h12, h1t, h2t⟩ := hwf
    simp only [pairStepPMF, hc1, hc2, ht, and_self, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      one_smul, signedExpectMat_pure_alive, Matrix.mul_smul, Matrix.smul_mul]
    rw [ctrlNot_single ht [c₁, c₂]
      (by simp [GateCode.WellFormed, hc1, hc2, ht, h12, h1t.symm, h2t.symm])
      (fun u => Function.update u ⟨t, ht⟩ (u ⟨t, ht⟩ ^^ (u ⟨c₁, hc1⟩ && u ⟨c₂, hc2⟩)))
      (fun _ => by simp [List.getD_eq_getElem?_getD, hc1, hc2])]
  | measure t =>
    have ht : t < q := hwf
    simp only [pairStepPMF, ht, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_smul,
      signedExpectMat_pure_alive, Matrix.mul_smul, Matrix.smul_mul, projBitMat_conj_basis ht]
    cases hx : x ⟨t, ht⟩ <;> cases hx' : x' ⟨t, ht⟩ <;>
      simp [signedExpectMat_pure_dead, signedExpectMat_pure_alive]
  | reset t =>
    have ht : t < q := hwf
    simp only [pairStepPMF, ht, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_smul,
      signedExpectMat_pure_alive, Matrix.mul_smul, Matrix.smul_mul, projBitMat_conj_basis ht,
      resetK1_conj_basis ht]
    cases hx : x ⟨t, ht⟩ <;> cases hx' : x' ⟨t, ht⟩
    · have hu1 : Function.update x ⟨t, ht⟩ false = x := by rw [← hx, Function.update_eq_self]
      have hu2 : Function.update x' ⟨t, ht⟩ false = x' := by rw [← hx', Function.update_eq_self]
      simp [signedExpectMat_pure_alive, hu1, hu2]
    · simp [signedExpectMat_pure_dead]
    · simp [signedExpectMat_pure_dead]
    · simp [signedExpectMat_pure_alive]
  | condNot c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    have hct : (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
    have hnot := ctrlNot_single ht [] (by simp [GateCode.WellFormed, ht])
      (fun u => Function.update u ⟨t, ht⟩ (!u ⟨t, ht⟩)) (fun _ => by simp) x x'
    have hcond := condGate_single hc
      (Circuit.matrix (Circuit.ofCodes q [⟨false, t, []⟩])).val x x' (if σ then -1 else 1)
      (fun y z hz => by
        rw [ctrlNot_col ht [] (by simp [GateCode.WellFormed, ht])
          (fun u => Function.update u ⟨t, ht⟩ (!u ⟨t, ht⟩)) (fun _ => by simp)] at hz
        split_ifs at hz with h
        · rw [h, Function.update_of_ne hct]
        · exact absurd rfl hz)
    simp only [pairStepPMF, hc, ht, and_self, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_smul,
      signedExpectMat_pure_alive] at hcond ⊢
    rw [hcond]
    by_cases h1 : x ⟨c, hc⟩ = x' ⟨c, hc⟩
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : x ⟨c, hc⟩ = true <;> simp [h2, signedExpectMat_pure_alive, hnot]
    · simp [h1, signedExpectMat_pure_dead]
  | condHadamard c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    have hct : (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
    have hH := hadamard_single ht x x' σ
    have hcond := condGate_single hc
      (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val x x' (if σ then -1 else 1)
      (fun y z hz => by
        rw [gateMat_hadamard_col ht] at hz
        by_contra hne'
        exact hz (Finset.sum_eq_zero fun b _ => by
          have hne'' : y ≠ Function.update z ⟨t, ht⟩ b := fun h =>
            hne' (by simpa [Function.update_of_ne hct] using congrFun h ⟨c, hc⟩)
          simp [hne'']))
    simp only [pairStepPMF, hc, ht, and_self, ↓reduceDIte, ↓reduceIte,
      signedExpectMat_pure_alive] at hH hcond ⊢
    rw [hcond]
    by_cases h1 : x ⟨c, hc⟩ = x' ⟨c, hc⟩
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : x ⟨c, hc⟩ = true
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact hH
      · rw [ite_eq_right h2, ite_eq_right h2, signedExpectMat_map, Fintype.sum_bool]
        simp [fairCoin_apply, signedExpectMat_pure_dead, signedExpectMat_pure_alive]
    · simp [h1, signedExpectMat_pure_dead]

private theorem runDM_smul (ops : List ChannelOp) (c : ℂ)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    ChannelOp.runDM q ops (c • M) = c • ChannelOp.runDM q ops M := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih =>
    rw [ChannelOp.runDM_cons, ChannelOp.runDM_cons, applyDM_smul, ih]

/-- **Multi-step pair-of-paths matrix invariant:** running `ops` from `pairInit q` produces a
signed expectation matrix equal to `evalDM q ops` divided by `2 ^ ops.branchCount`. -/
theorem signedExpectMat_pairRunPMF {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    signedExpectMat (pairRunPMF q ops (pairInit q)) =
      ((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.evalDM q ops := by
  have hgen : ∀ (ops : List ChannelOp) (_hwf : ∀ op ∈ ops, op.WellFormed q)
      (μ : PMF (PairState q)),
      signedExpectMat (pairRunPMF q ops μ) =
        ((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.runDM q ops (signedExpectMat μ) := by
    intro ops
    induction ops with
    | nil =>
      intro _ μ
      simp [ChannelOp.branchCount]
    | cons op ops ih =>
      intro hwf μ
      rw [pairRunPMF_cons, ChannelOp.runDM_cons,
        ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)),
        signedExpectMat_bind_pairStepPMF (hwf op List.mem_cons_self),
        ChannelOp.branchCount_cons, runDM_smul, smul_smul]
      congr 1
      cases op.isBranching <;> simp [pow_succ, mul_comm]
  have hinit : signedExpectMat (pairInit q) = pureState (ket (inputState q [])) := by
    rw [pairInit, signedExpectMat_pure_alive]
    ext y y'
    by_cases hy : y = inputState q [] <;> by_cases hy' : y' = inputState q [] <;>
      simp [pureState_apply, ket_apply, eq_comm, hy, hy']
  rw [hgen ops hwf (pairInit q), hinit]
  rfl

end SignedExpect

/-! ### Two-branch acceptance distribution and bias identity -/

/-- Branch-0 final readout of a `PairState q`: if active with matching registers and qubit `0`
equal to `1`, emit `!sign`; otherwise emit a fair coin. -/
@[expose] noncomputable def pairReadoutPMF (q : ℕ) : PairState q → PMF Bool
  | .dead => fairCoin
  | .alive x x' σ =>
    if x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true then PMF.pure (!σ) else fairCoin

/-- Branch-1 threshold-shift distribution for `h` branching operations: with probability
`2 ^ (-(h + 1))` emit `false`, otherwise emit a fair coin. -/
@[expose] noncomputable def shiftBranchPMF : ℕ → PMF Bool
  | 0 => fairCoin.bind fun b => if b then fairCoin else PMF.pure false
  | h + 1 => fairCoin.bind fun b => if b then fairCoin else shiftBranchPMF h

/-- Full two-branch van Melkebeek–Watson acceptance distribution for `ops` on `q` qubits. -/
@[expose] noncomputable def vmwAcceptPMF (q : ℕ) (ops : List ChannelOp) : PMF Bool :=
  fairCoin.bind fun branch =>
    if branch then shiftBranchPMF (ChannelOp.branchCount ops)
    else (pairRunPMF q ops (pairInit q)).bind (pairReadoutPMF q)

private theorem shiftBranchPMF_true (h : ℕ) :
    ((shiftBranchPMF h) true).toReal = 1 / 2 - 1 / 2 ^ (h + 2) := by
  induction h with
  | zero =>
    simp only [shiftBranchPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, PMF.pure_apply, fairCoin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  | succ h ih =>
    simp only [shiftBranchPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, fairCoin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ih]
    ring

private theorem pairReadoutPMF_true_toReal {q : ℕ} (hq : 0 < q) (μ : PMF (PairState q)) :
    ((μ.bind (pairReadoutPMF q)) true).toReal =
      1 / 2 + (1 / 2 : ℝ) * (∑ y ∈ onesAt q [0], (signedExpectMat μ y y).re) := by
  have hst (st : PairState q) :
      (pairReadoutPMF q st true).toReal =
        1 / 2 + (1 / 2 : ℝ) * (∑ y ∈ onesAt q [0], (signedExpectMat (PMF.pure st) y y).re) := by
    cases st with
    | dead => simp [pairReadoutPMF, fairCoin_apply, signedExpectMat_pure_dead]
    | alive x x' σ =>
      have hmem : ∀ y, y ∈ onesAt q [0] ↔ y ⟨0, hq⟩ = true := fun y => by simp [onesAt, hq]
      simp only [pairReadoutPMF, signedExpectMat_pure_alive, Matrix.smul_apply, smul_eq_mul,
        basisMat, Matrix.single_apply]
      by_cases h : x = x' ∧ x ⟨0, hq⟩ = true
      · rw [ite_eq_left ⟨h.1, hq, h.2⟩, Finset.sum_eq_single x]
        · cases σ <;> norm_num [h.1, PMF.pure_apply]
        · intro y _ hne
          simp [hne.symm]
        · exact fun hn => absurd ((hmem x).mpr h.2) hn
      · rw [ite_eq_right (fun ⟨h1, _, h2⟩ => h ⟨h1, h2⟩), Finset.sum_eq_zero]
        · simp only [fairCoin_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
          norm_num
        · intro y hy
          have hne : ¬(x = y ∧ x' = y) := fun ⟨h1, h2⟩ =>
            h ⟨h1.trans h2.symm, h1 ▸ (hmem y).mp hy⟩
          simp [hne]
  rw [Cslib.Probability.PMF.bind_apply_toReal]
  simp_rw [hst, mul_add, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal_mul_const]
  congr 1
  rw [signedExpectMat_eq_sum μ, Finset.mul_sum]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Exact van Melkebeek–Watson acceptance probability identity:** for every well-formed channel
sequence `ops` on `q > 0` qubits, the two-branch pair-of-paths simulator accepts with probability
`1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)`. -/
theorem vmwAcceptProb_eq {q : ℕ} (hq : 0 < q) {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    ((vmwAcceptPMF q ops) true).toReal =
      1 / 2 + (ChannelOp.acceptProb q ops - 1 / 2) / 2 ^ (ChannelOp.branchCount ops + 2) := by
  rw [vmwAcceptPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, fairCoin_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, shiftBranchPMF_true, pairReadoutPMF_true_toReal hq,
    signedExpectMat_pairRunPMF hwf]
  have hsum :
      (∑ y ∈ onesAt q [0],
        ((((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.evalDM q ops) y y).re) =
      ChannelOp.acceptProb q ops / 2 ^ ChannelOp.branchCount ops := by
    rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb, Complex.re_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, ChannelOp.evalDM, div_eq_inv_mul]
    have hinv : (((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ : ℂ) =
        (((2 : ℝ) ^ ChannelOp.branchCount ops)⁻¹ : ℝ) := by
      push_cast
      rfl
    rw [hinv, Complex.re_ofReal_mul]
  rw [hsum, pow_add]
  ring

/-- **Strict-majority threshold preservation:** the pair-of-paths simulator accepts with
probability strictly greater than `1 / 2` iff the quantum channel circuit accepts with probability
strictly greater than `1 / 2`. -/
theorem half_lt_vmwAcceptProb_iff {q : ℕ} (hq : 0 < q) {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    (1 / 2 : ℝ) < ((vmwAcceptPMF q ops) true).toReal ↔
      (1 / 2 : ℝ) < ChannelOp.acceptProb q ops := by
  rw [vmwAcceptProb_eq hq hwf, lt_add_iff_pos_right,
    div_pos_iff_of_pos_right (pow_pos two_pos _), sub_pos]

end Cslib.Quantum
