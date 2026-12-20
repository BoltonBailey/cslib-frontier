/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StoquasticHamiltonian
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Classes.SBP
import CslibFrontier.Computability.Circuit.Quantum.AcceptOperator
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Power
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# The stoquastic Merlin–Arthur class `StoqMA`

`StoqMA` [BravyiBessenTerhal2006] is the subclass of `QMA` whose verifier uses only classical
reversible gates (`NOT`, `CNOT`, `Toffoli`) together with `|+⟩` ancilla qubits prepared by an
initial Hadamard layer and a final single-qubit measurement in the `X` basis `{|+⟩, |-⟩}` (realized
in the standard `{H, NOT, CNOT, Toffoli}` gate set by applying `H` then `NOT` to qubit `0` before
computational-basis measurement of qubit `0` in `|1⟩`).

## Main definitions

* `Cslib.Quantum.UniformStoqVerifierFamily`: polynomial-time uniform families of stoquastic
  verifiers (`IsClassical` circuit with `plusAncillas` initial `|+⟩` ancillas and `X`-basis output
  measurement).
* `Cslib.Quantum.UniformStoqVerifierFamily.toUniformVerifierFamily`: embedding into
  `UniformVerifierFamily` by prepending the Hadamard layer and appending `H_0, NOT_0`.
* `Cslib.Quantum.UniformStoqVerifierFamily.acceptProb`: acceptance probability on an input word and
  witness state.
* `Cslib.Complexity.PromiseProblem.IsStoqMAVerifier`, `Cslib.Complexity.PromiseStoqMAAt`,
  `Cslib.Complexity.PromiseStoqMA`, `Cslib.Complexity.StoqMA`: gap-parametrized, canonical
  inverse-polynomial-gap `PromiseStoqMA` around `3 / 4`, and decision specialization `StoqMA`.

## Main results

* `Cslib.Quantum.UniformStoqVerifierFamily.acceptProb_eq_sum_pairs`: exact `X`-basis measurement
  formula `(1 / 2) ‖ψ‖² + (1 / 2) ∑_y Re (φ_y* φ_{flip0 y})`.
* `Cslib.Quantum.UniformStoqVerifierFamily.acceptProb_le_absState`: nonnegative-witness optimality.
* `Cslib.Quantum.UniformStoqVerifierFamily.acceptProb_ge_half_of_nonneg`: stoquastic acceptance
  floor `1 / 2 ≤ V.acceptProb x ψ` on unit nonnegative real witnesses.
* `Cslib.Complexity.PromiseStoqMAAt_subset_PromiseQMAAt`: `PromiseStoqMAAt c s ⊆ PromiseQMAAt c s`.
* `Cslib.Complexity.PromiseStoqMA_subset_PromiseQMA`:
  `PromiseStoqMA enc ⊆ PromiseQMA enc` via 3-coin affine bias
  shift (`3 / 4 ± δ ↦ 1 / 2 ± δ / 2`) and Kitaev parallel majority-vote amplification.
* `Cslib.Complexity.StoqMA_subset_QMA`: `StoqMA enc ⊆ QMA enc`.
* `Cslib.Complexity.mem_PromiseStoqMA_of_merlinArthurVerifier`,
  `Cslib.Complexity.promiseClass_MA_subset_PromiseStoqMA`,
  `Cslib.Complexity.MA_subset_StoqMA`: promise and decision Merlin–Arthur inclusion into `StoqMA`.
* `Cslib.Complexity.StoqMA_subset_SBP`: `StoqMA enc ⊆ SBP enc` via trace powers of the
  entrywise-nonnegative stoquastic acceptance operator.

## References

* [S. Bravyi, A. J. Bessen, B. M. Terhal, *Merlin–Arthur games and stoquastic complexity*]
  [BravyiBessenTerhal2006].
* [L. Babai, *Trading group theory for randomness*][Babai1985].
* [J. Watrous, *Quantum computational complexity*][Watrous2008].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09].
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

/-! ### Uniform families of stoquastic verifiers -/

/-- A **polynomial-time uniform family of stoquastic verifiers** ([BravyiBessenTerhal2006]): on
inputs of length `n`, the register has `width n` qubits partitioned into the `n` input qubits
`0, …, n - 1`, `witnessLength n` witness qubits, `plusAncillas n` ancilla qubits initialized in
`|+⟩`, and the remaining ancilla qubits initialized in `|0⟩`. The body `gates n` consists strictly
of classical reversible gates (`NOT`, `CNOT`, `Toffoli`), and the final measurement accepts when
qubit `0` is measured in `|+⟩`. -/
structure UniformStoqVerifierFamily where
  /-- Total number of qubits on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Number of witness qubits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  /-- Number of `|+⟩` ancilla qubits prepared immediately after the witness. -/
  plusAncillas : ℕ → ℕ
  /-- Classical reversible gate codes (`NOT`, `CNOT`, `Toffoli`) applied after `|+⟩` preparation. -/
  gates : ℕ → List GateCode
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  computableInPolyTime_plusAncillas : ComputableInPolyTime plusAncillas encUnary encUnary
  computableInPolyTime_gates : ComputableInPolyTime gates encUnary (encList encGateCode)
  width_pos : ∀ n, 0 < width n
  layout_le : ∀ n, n + witnessLength n + plusAncillas n ≤ width n
  isClassical : ∀ n, GateCode.IsClassical (width n) (gates n)

namespace UniformStoqVerifierFamily

variable (V : UniformStoqVerifierFamily)

/-- The witness qubits `n, …, n + witnessLength n - 1` on inputs of length `n`. -/
@[expose] def witnessQubits (n : ℕ) : Fin (V.witnessLength n) ↪ Fin (V.width n) :=
  blockEmb n (by have := V.layout_le n; omega)

/-- Embed a stoquastic verifier into `UniformVerifierFamily` by prepending the Hadamard layer on
the `plusAncillas` block and appending `H_0` followed by `NOT_0` so that computational-basis
acceptance (`y 0 = true`) measures qubit `0` in `|+⟩`. -/
@[expose] def toUniformVerifierFamily : UniformVerifierFamily where
  width := V.width
  gates n :=
    hadamardCodes (n + V.witnessLength n) (V.plusAncillas n) ++ V.gates n ++
      [⟨true, 0, []⟩, ⟨false, 0, []⟩]
  computableInPolyTime_width := V.computableInPolyTime_width
  computableInPolyTime_gates := by
    have hw := V.computableInPolyTime_witnessLength
    have hp := V.computableInPolyTime_plusAncillas
    have hg := V.computableInPolyTime_gates
    have hh := computableInPolyTime_hadamardCodes (enc := encUnary)
      (o := fun n => n + V.witnessLength n) (p := V.plusAncillas) (by fun_prop) hp
    fun_prop
  le_width n := by have := V.layout_le n; omega
  width_pos := V.width_pos
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact wellFormed_hadamardCodes (V.layout_le n) g hg
      · exact (V.isClassical n g hg).2
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨V.width_pos n, rfl⟩
      · obtain rfl := List.mem_singleton.mp hg
        simp only [GateCode.WellFormed, List.length_nil, Nat.zero_le, List.nodup_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton,
          forall_eq, true_and]
        exact V.width_pos n
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le n := by have := V.layout_le n; omega

/-- Acceptance probability of a stoquastic verifier on input `x` and witness `ψ`. -/
@[expose] noncomputable def acceptProb (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) : ℝ :=
  V.toUniformVerifierFamily.acceptProb x ψ

/-- Acceptance probabilities of a stoquastic verifier are nonnegative. -/
theorem acceptProb_nonneg (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    0 ≤ V.acceptProb x ψ :=
  V.toUniformVerifierFamily.acceptProb_nonneg x ψ

/-- Acceptance probabilities of a stoquastic verifier are bounded by `‖ψ‖ ^ 2`. -/
theorem acceptProb_le (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ ≤ ‖ψ‖ ^ 2 :=
  V.toUniformVerifierFamily.acceptProb_le x ψ

/-- The state after preparing the `plusAncillas` block in `|+⟩` and before applying `V.gates`. -/
@[expose] noncomputable def plusInitState (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    Qubits (V.width x.length) :=
  Circuit.eval
    (Circuit.ofCodes (V.width x.length)
      (hadamardCodes (x.length + V.witnessLength x.length) (V.plusAncillas x.length)))
    (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ)

/-- The state after applying `V.gates` to `V.plusInitState x ψ` and before the final `X`-basis
measurement (`H_0`, `NOT_0`). -/
@[expose] noncomputable def finalClassicalState (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) : Qubits (V.width x.length) :=
  Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length)) (V.plusInitState x ψ)

private theorem norm_plusInitState (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    ‖V.plusInitState x ψ‖ = ‖ψ‖ := by
  rw [plusInitState, Circuit.norm_eval, LinearIsometry.norm_map]

private theorem norm_finalClassicalState (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    ‖V.finalClassicalState x ψ‖ = ‖ψ‖ := by
  rw [finalClassicalState, Circuit.norm_eval, V.norm_plusInitState]

/-! ### Exact `X`-basis measurement formula -/

/-- Flip qubit `0` of a `W`-bit basis string (`0 < W`). -/
private def flipQ0 {W : ℕ} (hW : 0 < W) (y : Fin W → Bool) : Fin W → Bool :=
  Function.update y ⟨0, hW⟩ (!y ⟨0, hW⟩)

private theorem flipQ0_involutive {W : ℕ} (hW : 0 < W) : Function.Involutive (flipQ0 hW) := by
  intro y
  funext j
  by_cases hj : j = ⟨0, hW⟩ <;> simp [flipQ0, hj]

private theorem readBit_flipQ0_of_ne {W : ℕ} (hW : 0 < W) (z : Fin W → Bool)
    {k : ℕ} (hk : k ≠ 0) : readBit (flipQ0 hW z) k = readBit z k := by
  by_cases hkW : k < W
  · rw [readBit_of_lt _ hkW, readBit_of_lt _ hkW]
    simp [flipQ0, Fin.ext_iff, hk]
  · rw [readBit_of_le _ (not_lt.mp hkW), readBit_of_le _ (not_lt.mp hkW)]

/-- Characterization of strings whose `0`-th coordinate update to `false` equals `y`. -/
private theorem eq_update_false_iff {W : ℕ} (hW : 0 < W) {y z : Fin W → Bool}
    (hy0 : y ⟨0, hW⟩ = false) :
    y = Function.update z ⟨0, hW⟩ false ↔ z = y ∨ z = flipQ0 hW y := by
  let q0 : Fin W := ⟨0, hW⟩
  constructor
  · intro h
    cases hz : z q0
    · left
      funext j
      by_cases hj : j = q0
      · subst hj; rw [hz, hy0]
      · have := congrFun h j
        rw [Function.update_of_ne hj] at this
        exact this.symm
    · right
      funext j
      by_cases hj : j = q0
      · subst hj; simp [flipQ0, q0, hz, hy0]
      · have := congrFun h j
        rw [Function.update_of_ne hj] at this
        simp [flipQ0, q0, hj, this]
  · rintro (rfl | rfl)
    · funext j
      by_cases hj : j = q0
      · subst hj; rw [Function.update_self, hy0]
      · rw [Function.update_of_ne hj]
    · funext j
      by_cases hj : j = q0
      · subst hj; rw [Function.update_self, hy0]
      · simp [flipQ0, q0, hj]

/-- Amplitude of `H_0 φ` at a basis string `y` with `y 0 = false`. -/
private theorem eval_hadamard_zero_apply_false {W : ℕ} (hW : 0 < W) {gH : PlacedGate W}
    (hgH : toPlacedGate? W ⟨true, 0, []⟩ = some gH) (φ : Qubits W)
    {y : Fin W → Bool} (hy0 : y ⟨0, hW⟩ = false) :
    (gH.eval φ).ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp y + φ.ofLp (flipQ0 hW y)) := by
  let q0 : Fin W := ⟨0, hW⟩
  conv_lhs => rw [← sum_smul_ket φ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    eval_toPlacedGate_hadamard_ket hgH hW, Fintype.sum_bool, WithLp.ofLp_add, Pi.add_apply,
    ket_apply, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hterm (z : Fin W → Bool) :
      φ.ofLp z *
        (((if z ⟨0, hW⟩ = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (if y = Function.update z ⟨0, hW⟩ true then 1 else 0) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y = Function.update z ⟨0, hW⟩ false then 1 else 0)) =
      if z = y ∨ z = flipQ0 hW y then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * φ.ofLp z else 0 := by
    have hne_true : y ≠ Function.update z ⟨0, hW⟩ true := fun h => by
      have h0 := congrFun h ⟨0, hW⟩
      simp only [hy0, Function.update_self] at h0
      cases h0
    simp only [hne_true, ↓reduceIte, mul_zero, zero_add, eq_update_false_iff hW hy0]
    split_ifs <;> ring
  simp_rw [hterm]
  have hne : y ≠ flipQ0 hW y := fun h => by
    have h0 := congrFun h q0
    simp only [flipQ0, q0, Function.update_self, hy0] at h0
    cases h0
  rw [Finset.sum_eq_add y (flipQ0 hW y) hne]
  · simp only [true_or, or_true, ↓reduceIte]
    ring
  · intro z _ hz
    simp only [hz.1, hz.2, or_self, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ y) h
  · intro h; exact absurd (Finset.mem_univ (flipQ0 hW y)) h

/-- Complex parallelogram expansion for `(√2)⁻¹ (a + b)`. -/
private theorem norm_inv_sqrt_two_mul_add_sq (a b : ℂ) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a + b)‖ ^ 2 =
      (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) + (star a * b).re := by
  have hs : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hadd : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hre : (a * (starRingEnd ℂ) b).re = (star a * b).re := by
      have h1 := Complex.conj_re (a * (starRingEnd ℂ) b)
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
      rw [← h1]
      rfl
    linarith
  rw [norm_mul, mul_pow, hs, hadd]
  ring

/-- Partitioning a cube sum into accepting strings and their `flipQ0` partners. -/
private theorem sum_accepting_add_flipQ0 {W : ℕ} {M : Type*} [AddCommMonoid M]
    (hW : 0 < W) (f : (Fin W → Bool) → M) :
    ∑ y ∈ accepting W, (f y + f (flipQ0 hW y)) = ∑ y : Fin W → Bool, f y := by
  rw [Finset.sum_add_distrib]
  have hcompl : ∑ y ∈ accepting W, f (flipQ0 hW y) = ∑ y ∈ (accepting W)ᶜ, f y := by
    refine Finset.sum_nbij' (flipQ0 hW) (flipQ0 hW) (fun y hy => ?_) (fun y hy => ?_)
      (fun y _ => flipQ0_involutive hW y) (fun y _ => flipQ0_involutive hW y) (fun _ _ => rfl)
    · rw [Finset.mem_compl, mem_accepting hW]
      have hy0 : y ⟨0, hW⟩ = true := (mem_accepting hW).mp hy
      simp [flipQ0, hy0]
    · rw [Finset.mem_compl, mem_accepting hW] at hy
      rw [mem_accepting hW]
      simp only [flipQ0, Function.update_self]
      cases h : y ⟨0, hW⟩
      · rfl
      · exact absurd h hy
  rw [hcompl, Finset.sum_add_sum_compl]

/-- Amplitude of `NOT_0 ∘ H_0` on an accepting basis string `y` (`y 0 = true`). -/
private theorem eval_hadamard_not_zero_accepting {W : ℕ} (hW : 0 < W) (φ : Qubits W)
    {y : Fin W → Bool} (hy : y ∈ accepting W) :
    (Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) φ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp y + φ.ofLp (flipQ0 hW y)) := by
  obtain ⟨gH, hgH⟩ : ∃ g, toPlacedGate? W ⟨true, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨hW, rfl⟩)
  obtain ⟨gX, hgX⟩ : ∃ g, toPlacedGate? W ⟨false, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr (by simp [WellFormed, hW]))
  have hC : Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩] = [gH, gX] := by
    simp [Circuit.ofCodes, hgH, hgX]
  have hgX_ket (z : Fin W → Bool) : gX.eval (ket z) = ket (flipQ0 hW z) := by
    simpa only [List.all_nil, Bool.xor_true, flipQ0] using eval_toPlacedGate_ket hgX hW z
  have hgX_apply (χ : Qubits W) (z : Fin W → Bool) :
      (gX.eval χ).ofLp z = χ.ofLp (flipQ0 hW z) :=
    gX.eval_apply_of_involutive (flipQ0_involutive hW) hgX_ket χ z
  have hy0 : y ⟨0, hW⟩ = true := (mem_accepting hW).mp hy
  have hfy0 : flipQ0 hW y ⟨0, hW⟩ = false := by simp [flipQ0, hy0]
  rw [hC, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, hgX_apply,
    eval_hadamard_zero_apply_false hW hgH φ hfy0, flipQ0_involutive hW y, add_comm]

/-- Action of `H_0` followed by `NOT_0` on an arbitrary state `φ : Qubits W` measured on qubit `0`
in state `1`: this is the `X`-basis `|+⟩` measurement probability
`(1 / 2) ‖φ‖² + (1 / 2) ∑_y Re (star (φ y) * φ (flip0 y))`. -/
private theorem measureProb_hadamard_not_zero {W : ℕ} (hW : 0 < W) (φ : Qubits W) :
    measureProb (Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) φ)
        (accepting W) =
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ y : Fin W → Bool,
          (star (φ.ofLp y) * φ.ofLp (Function.update y ⟨0, hW⟩ (!y ⟨0, hW⟩))).re := by
  rw [measureProb]
  have hacc_eq :
      ∑ y ∈ accepting W,
          ‖(Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) φ).ofLp y‖ ^ 2 =
        ∑ y ∈ accepting W,
          ((1 / 2 : ℝ) * (‖φ.ofLp y‖ ^ 2 + ‖φ.ofLp (flipQ0 hW y)‖ ^ 2) +
            (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [eval_hadamard_not_zero_accepting hW φ hy]
    exact norm_inv_sqrt_two_mul_add_sq (φ.ofLp y) (φ.ofLp (flipQ0 hW y))
  rw [hacc_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_accepting_add_flipQ0 hW (fun y => ‖φ.ofLp y‖ ^ 2), EuclideanSpace.norm_sq_eq]
  have hcross_sum :
      ∑ y ∈ accepting W, (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re =
        (1 / 2 : ℝ) * ∑ y : Fin W → Bool, (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re := by
    have hsymm (y : Fin W → Bool) :
        (star (φ.ofLp (flipQ0 hW y)) * φ.ofLp (flipQ0 hW (flipQ0 hW y))).re =
          (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re := by
      rw [flipQ0_involutive hW y, ← Complex.conj_re (star (φ.ofLp (flipQ0 hW y)) * φ.ofLp y)]
      simp [mul_comm]
    have h2 :
        ∑ y : Fin W → Bool, (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re =
          2 * ∑ y ∈ accepting W, (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re := by
      rw [← sum_accepting_add_flipQ0 hW (fun y => (star (φ.ofLp y) * φ.ofLp (flipQ0 hW y)).re)]
      simp_rw [hsymm, ← two_mul, ← Finset.mul_sum]
    linarith
  rw [hcross_sum]
  rfl

/-- **Exact `X`-basis measurement formula** for a stoquastic verifier: after preparing the `|+⟩`
ancillas and running the classical reversible permutation `V.gates`, the acceptance probability is
`(1 / 2) ‖ψ‖² + (1 / 2) ∑_y Re (star (φ y) * φ (flip0 y))`. -/
theorem acceptProb_eq_sum_pairs (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ =
      (1 / 2 : ℝ) * ‖ψ‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ y : Fin (V.width x.length) → Bool,
          (star ((V.finalClassicalState x ψ).ofLp y) *
            (V.finalClassicalState x ψ).ofLp
              (Function.update y ⟨0, V.width_pos x.length⟩
                (!y ⟨0, V.width_pos x.length⟩))).re := by
  have hrun :
      Circuit.eval (Circuit.ofCodes (V.width x.length) (V.toUniformVerifierFamily.gates x.length))
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ) =
      Circuit.eval (Circuit.ofCodes (V.width x.length) [⟨true, 0, []⟩, ⟨false, 0, []⟩])
        (V.finalClassicalState x ψ) := by
    simp only [toUniformVerifierFamily, Circuit.ofCodes_append, Circuit.eval_append,
      finalClassicalState, plusInitState]
  change measureProb
    (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.toUniformVerifierFamily.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
    (accepting (V.width x.length)) = _
  rw [hrun, measureProb_hadamard_not_zero (V.width_pos x.length), V.norm_finalClassicalState]

/-- Amplitude expansion of `V.plusInitState x ψ` in the computational basis: each basis string in
the support agrees with `x` on `0, …, n - 1` and is `false` on `n + w + p, …, W - 1`, with
amplitude `ψ_z * (1 / √2)^p`. -/
private theorem plusInitState_eq_sum (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.plusInitState x ψ =
      ∑ z : Fin (V.witnessLength x.length) → Bool,
        ∑ r : Fin (V.plusAncillas x.length) → Bool,
          (ψ.ofLp z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ V.plusAncillas x.length) •
            ket (inputState (V.width x.length) (x ++ List.ofFn z ++ List.ofFn r)) := by
  set n := x.length
  set w := V.witnessLength n
  set p := V.plusAncillas n
  set W := V.width n
  have hwp : n + w + p ≤ W := V.layout_le n
  have hw : n + w ≤ W := by omega
  rw [plusInitState, witnessQubits, embedState_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, glue_blockEmb_inputState hw x rfl z,
    eval_hadamardCodes_ket hwp _ fun i => by simp [inputState, List.getD_eq_getElem?_getD, n, w],
    smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul, glue_blockEmb_inputState hwp _ (by simp [n, w]) r]

/-- Pointwise amplitude of `V.plusInitState x (absState ψ)`: replacing the witness by its
entrywise modulus replaces every amplitude of `plusInitState` by its modulus. -/
private theorem plusInitState_absState_apply (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) (y : Fin (V.width x.length) → Bool) :
    (V.plusInitState x (absState ψ)).ofLp y = ((‖(V.plusInitState x ψ).ofLp y‖ : ℝ) : ℂ) := by
  let n := x.length
  let w := V.witnessLength n
  let p := V.plusAncillas n
  let W := V.width n
  have hwp : n + w + p ≤ W := V.layout_le n
  have hw : n + w ≤ W := by omega
  let X : (Fin w → Bool) × (Fin p → Bool) → Fin W → Bool :=
    fun zr => inputState W (x ++ List.ofFn zr.1 ++ List.ofFn zr.2)
  have hX (zr : (Fin w → Bool) × (Fin p → Bool)) :
      X zr = glue (blockEmb (n + w) hwp) zr.2 (glue (blockEmb n hw) zr.1 (inputState W x)) := by
    rw [glue_blockEmb_inputState hw x rfl, glue_blockEmb_inputState hwp _ (by simp [n, w])]
  have hXinj : Function.Injective X := by
    rintro ⟨z, r⟩ ⟨z', r'⟩ h
    rw [hX, hX] at h
    obtain rfl : r = r' := by simpa using congrArg (· ∘ blockEmb (n + w) hwp) h
    refine Prod.ext (funext fun i => ?_) rfl
    have hne (j) : blockEmb (n + w) hwp j ≠ blockEmb n hw i := by fin_index [blockEmb_apply_val]
    have hi := congrFun h (blockEmb n hw i)
    rwa [glue_of_not _ _ _ hne, glue_of_not _ _ _ hne, glue_apply_emb, glue_apply_emb] at hi
  have heval (φ : Qubits w) :
      (V.plusInitState x φ).ofLp y =
        ∑ zr : (Fin w → Bool) × (Fin p → Bool),
          if y = X zr then φ.ofLp zr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p else 0 := by
    rw [V.plusInitState_eq_sum x φ,
      ← Fintype.sum_prod_type (f := fun zr : (Fin w → Bool) × (Fin p → Bool) =>
        (φ.ofLp zr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket (X zr)),
      WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  rw [heval (absState ψ), heval ψ]
  by_cases hy : ∃ zr, y = X zr
  · obtain ⟨zr, rfl⟩ := hy
    have hsingle (φ : Qubits w) :
        (∑ zr' : (Fin w → Bool) × (Fin p → Bool),
          if X zr = X zr' then φ.ofLp zr'.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p else 0) =
        φ.ofLp zr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p := by
      rw [Finset.sum_eq_single zr]
      · simp only [↓reduceIte]
      · intro zr' _ hne
        simp [show X zr ≠ X zr' from fun h => hne (hXinj h).symm]
      · intro h; exact absurd (Finset.mem_univ zr) h
    rw [hsingle (absState ψ), hsingle ψ, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    simp only [absState, Complex.ofReal_mul, Complex.ofReal_pow]
  · have hzero (φ : Qubits w) :
        (∑ zr : (Fin w → Bool) × (Fin p → Bool),
          if y = X zr then φ.ofLp zr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p else 0) = 0 :=
      Finset.sum_eq_zero fun zr _ => by simp [show y ≠ X zr from fun h => hy ⟨zr, h⟩]
    rw [hzero (absState ψ), hzero ψ, norm_zero, Complex.ofReal_zero]

/-- Replacing the witness by `absState ψ` replaces every amplitude of `finalClassicalState` by its
modulus. -/
private theorem finalClassicalState_absState_apply (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) (y : Fin (V.width x.length) → Bool) :
    (V.finalClassicalState x (absState ψ)).ofLp y =
      ((‖(V.finalClassicalState x ψ).ofLp y‖ : ℝ) : ℂ) := by
  simp only [finalClassicalState, Circuit.eval_ofCodes_apply (V.isClassical x.length)]
  exact V.plusInitState_absState_apply x ψ _

/-- **Nonnegative-witness optimality**: replacing any quantum witness `ψ` by its entrywise modulus
`absState ψ` can only increase the acceptance probability of a stoquastic verifier
([BravyiBessenTerhal2006]). -/
theorem acceptProb_le_absState (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ ≤ V.acceptProb x (absState ψ) := by
  rw [V.acceptProb_eq_sum_pairs x ψ, V.acceptProb_eq_sum_pairs x (absState ψ), norm_absState]
  refine add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [V.finalClassicalState_absState_apply, V.finalClassicalState_absState_apply]
  have hrhs :
      (star ((‖(V.finalClassicalState x ψ).ofLp y‖ : ℝ) : ℂ) *
        ((‖(V.finalClassicalState x ψ).ofLp
          (Function.update y ⟨0, V.width_pos x.length⟩
            (!y ⟨0, V.width_pos x.length⟩))‖ : ℝ) : ℂ)).re =
      ‖(V.finalClassicalState x ψ).ofLp y‖ *
        ‖(V.finalClassicalState x ψ).ofLp
          (Function.update y ⟨0, V.width_pos x.length⟩
            (!y ⟨0, V.width_pos x.length⟩))‖ := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs]
  calc (star ((V.finalClassicalState x ψ).ofLp y) *
          (V.finalClassicalState x ψ).ofLp
            (Function.update y ⟨0, V.width_pos x.length⟩
              (!y ⟨0, V.width_pos x.length⟩))).re
      ≤ ‖star ((V.finalClassicalState x ψ).ofLp y) *
          (V.finalClassicalState x ψ).ofLp
            (Function.update y ⟨0, V.width_pos x.length⟩
              (!y ⟨0, V.width_pos x.length⟩))‖ := Complex.re_le_norm _
    _ = ‖(V.finalClassicalState x ψ).ofLp y‖ *
          ‖(V.finalClassicalState x ψ).ofLp
            (Function.update y ⟨0, V.width_pos x.length⟩
              (!y ⟨0, V.width_pos x.length⟩))‖ := by
        rw [norm_mul, norm_star]

/-- **Stoquastic acceptance floor**: every normalized entrywise nonnegative real witness is
accepted with probability at least `1 / 2` ([BravyiBessenTerhal2006]). -/
theorem acceptProb_ge_half_of_nonneg (x : List Bool) (ψ : Qubits (V.witnessLength x.length))
    (hnn : IsNonnegRealState ψ) (hnorm : ‖ψ‖ = 1) :
    (1 / 2 : ℝ) ≤ V.acceptProb x ψ := by
  have habs : absState ψ = ψ := by
    ext z
    simp only [absState]
    have hψz : ψ.ofLp z = ((ψ.ofLp z).re : ℂ) := Complex.ext rfl (by simp [(hnn z).1])
    rw [hψz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn z).2]
  rw [← habs, V.acceptProb_eq_sum_pairs x (absState ψ), norm_absState, hnorm, one_pow, mul_one]
  have hsum_nonneg :
      0 ≤ ∑ y : Fin (V.width x.length) → Bool,
        (star ((V.finalClassicalState x (absState ψ)).ofLp y) *
          (V.finalClassicalState x (absState ψ)).ofLp
            (Function.update y ⟨0, V.width_pos x.length⟩
              (!y ⟨0, V.width_pos x.length⟩))).re := by
    refine Finset.sum_nonneg fun y _ => ?_
    rw [V.finalClassicalState_absState_apply, V.finalClassicalState_absState_apply]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith

end UniformStoqVerifierFamily

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Finset GateCode Turing.MultiTapeTM

variable {α : Type}

/-! ### `PromiseStoqMA` and canonical inclusions into `PromiseQMA` / `QMA` -/

/-- The stoquastic verifier family `V` decides the promise problem `Q` with completeness `c` and
soundness `s`. -/
@[expose] def PromiseProblem.IsStoqMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ)
    (V : UniformStoqVerifierFamily) (Q : PromiseProblem α) : Prop :=
  Q.IsQMAVerifier enc c s V.toUniformVerifierFamily

/-- Stoquastic verifier inequalities at arbitrary bounds. As with `PromiseQMAAt`, these
bounds may contain noncomputable advice. `PromiseStoqMA` below uses effective bounds. -/
@[expose] def PromiseStoqMAAt (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ V : UniformStoqVerifierFamily, Q.IsStoqMAVerifier enc c s V}

/-- **`PromiseStoqMA`**: canonical inverse-polynomial-gap stoquastic Merlin–Arthur class centered
at `3 / 4` ([BravyiBessenTerhal2006]), with completeness `3 / 4 + 1 / (4 (p(n) + 1))` and
soundness `3 / 4 - 1 / (4 (p(n) + 1))`. -/
@[expose] def PromiseStoqMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (V : UniformStoqVerifierFamily) (p : Polynomial ℕ),
    Q.IsStoqMAVerifier enc
      (fun n => 3 / 4 + 1 / (4 * (p.eval n + 1 : ℝ)))
      (fun n => 3 / 4 - 1 / (4 * (p.eval n + 1 : ℝ))) V}

/-- **`StoqMA`**: the decision-problem specialization of `PromiseStoqMA`. -/
@[expose] def StoqMA (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseStoqMA enc}

/-! ### Inclusions `PromiseStoqMAAt ⊆ PromiseQMAAt` and `PromiseStoqMA ⊆ PromiseQMA(2/3, 1/3)` -/

/-- Every stoquastic verifier family is a valid `QMA` verifier family with the same thresholds. -/
theorem PromiseStoqMAAt_subset_PromiseQMAAt {c s : ℕ → ℝ} {enc : α ↪ List Bool} :
    PromiseStoqMAAt c s enc ⊆ PromiseQMAAt c s enc := by
  rintro Q ⟨V, hV⟩
  exact ⟨V.toUniformVerifierFamily, hV⟩

section QMAShiftAndAmplify

/-- Classical post-processing gates implementing the 3-coin affine acceptance shift
`p ↦ 1 / 8 + (1 / 2) p`: on register `0..W-1` (verifier output at qubit `0`), three coin qubits
`W, W+1, W+2`, output ancilla `W+3`, and scratch ancilla `W+4`, sets qubit `0` to
`(y₀ ∧ c₀) ⊕ (¬c₀ ∧ c₁ ∧ c₂)`. -/
private def shiftPostCodes (W : ℕ) : List GateCode :=
  [⟨false, W + 3, [0, W]⟩,
   ⟨false, W, []⟩,
   ⟨false, W + 4, [W + 1, W + 2]⟩,
   ⟨false, W + 3, [W, W + 4]⟩] ++ swapCodes (W + 3)

private theorem isClassical_shiftPostCodes {W : ℕ} (hW : 0 < W) :
    GateCode.IsClassical (W + 5) (shiftPostCodes W) := by
  unfold shiftPostCodes
  rw [GateCode.IsClassical.append]
  refine ⟨?_, isClassical_swapCodes (by omega) (by omega)⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]⟩

private theorem readBit_classicalRun_shiftPostCodes {W : ℕ} (hW : 0 < W)
    (X : Fin (W + 5) → Bool)
    (h3 : readBit X (W + 3) = false) (h4 : readBit X (W + 4) = false) :
    readBit (classicalRun (shiftPostCodes W) X) 0 =
      ((readBit X 0 && readBit X W) ^^
        (!readBit X W && (readBit X (W + 1) && readBit X (W + 2)))) := by
  unfold shiftPostCodes
  rw [classicalRun_append, readBit_classicalRun_swapCodes (by omega) (by omega)]
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    List.all_cons, List.all_nil, Bool.and_true, h3, h4, Bool.false_xor]
  have hltW : W < W + 5 := by omega
  have hlt3 : W + 3 < W + 5 := by omega
  have hlt4 : W + 4 < W + 5 := by omega
  simp [hltW, hlt3, hlt4, Bool.and_comm]

/-- Transform any uniform quantum verifier `V` into a uniform quantum verifier accepting with exact
probability `(1 / 8) ‖ψ‖² + (1 / 2) V.acceptProb x ψ`, shifting `3 / 4 ± δ` to `1 / 2 ± δ / 2`. -/
private def shiftHalfEighth (V : UniformVerifierFamily) : UniformVerifierFamily where
  width n := V.width n + 5
  gates n := V.gates n ++ hadamardCodes (V.width n) 3 ++ shiftPostCodes (V.width n)
  computableInPolyTime_width := by
    have hw := V.computableInPolyTime_width
    fun_prop
  computableInPolyTime_gates := by
    have hw := V.computableInPolyTime_width
    have hg := V.computableInPolyTime_gates
    have hh := computableInPolyTime_hadamardCodes (enc := encUnary)
      (o := V.width) (p := fun _ => 3) hw (ComputableInPolyTime.const 3)
    have hp : ComputableInPolyTime (fun n => shiftPostCodes (V.width n))
        encUnary (encList encGateCode) := by
      unfold shiftPostCodes swapCodes swapWireCodes
      fun_prop
    fun_prop
  le_width n := by have := V.le_width n; omega
  width_pos n := by omega
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · have hsh := (V.wellFormed n g hg).shift (o := 0) (N := V.width n + 5) (by omega)
        simpa [GateCode.shift_zero] using hsh
      · exact wellFormed_hadamardCodes (by omega) g hg
    · exact (isClassical_shiftPostCodes (V.width_pos n) g hg).2
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le n := by have := V.add_witnessLength_le n; omega

/-- Embedding of the witness into the `W + 5`-qubit register factors through the `W`-qubit block. -/
private theorem embedState_shiftHalfEighth_init (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    embedState (blockEmb x.length (by have := V.add_witnessLength_le x.length; omega))
        (inputState (V.width x.length + 5) x) ψ =
      embedState (blockEmb 0 (by omega : 0 + V.width x.length ≤ V.width x.length + 5))
        (fun _ => false)
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ) := by
  let n := x.length
  let W := V.width n
  let eW : Fin W ↪ Fin (W + 5) := blockEmb 0 (by omega)
  let eWit : Fin (V.witnessLength n) ↪ Fin (W + 5) :=
    blockEmb n (by have := V.add_witnessLength_le n; omega)
  ext y
  rw [embedState_apply, embedState_apply]
  by_cases hOffW : AgreeOff eW y (fun _ => false)
  · rw [ite_eq_left hOffW, embedState_apply]
    have hOffWit :
        AgreeOff eWit y (inputState (W + 5) x) ↔
          AgreeOff (V.witnessQubits n) (y ∘ eW) (inputState W x) := by
      constructor
      · intro h j hj
        have hj' : ∀ i, eWit i ≠ eW j := fun i hi => hj i (Fin.ext (by
          have := congrArg Fin.val hi
          simpa [UniformVerifierFamily.witnessQubits, eWit, eW] using this))
        have hxj : inputState (W + 5) x (eW j) = inputState W x j := rfl
        simpa [Function.comp_apply, hxj] using h (eW j) hj'
      · intro h j hj
        by_cases hjW : (j : ℕ) < W
        · have hej : eW ⟨j, hjW⟩ = j := Fin.ext (by simp [eW])
          have hj' : ∀ i, V.witnessQubits n i ≠ ⟨j, hjW⟩ := fun i hi => hj i (Fin.ext (by
            have := congrArg Fin.val hi
            simpa [UniformVerifierFamily.witnessQubits, eWit] using this))
          have hxj : inputState W x ⟨j, hjW⟩ = inputState (W + 5) x j := rfl
          simpa [Function.comp_apply, hej, hxj] using h ⟨j, hjW⟩ hj'
        · have hnot : ∀ i, eW i ≠ j := fun i hi => hjW (by
            have := congrArg Fin.val hi; simp [eW] at this; omega)
          have hxn : n ≤ (j : ℕ) := by have := V.le_width n; omega
          rw [hOffW j hnot]
          exact (List.getD_eq_default x false hxn).symm
    rw [if_congr hOffWit rfl rfl]
    split_ifs <;> rfl
  · rw [ite_eq_right hOffW]
    refine ite_eq_right fun hOff => hOffW fun j hj => ?_
    have hjW : W ≤ (j : ℕ) := by
      by_contra hlt
      exact hj ⟨j, by omega⟩ (Fin.ext (by simp [eW]))
    have hnotw : ∀ i, eWit i ≠ j := fun i hi => by
      have hval := congrArg Fin.val hi
      have hle := V.add_witnessLength_le n
      simp [eWit] at hval
      omega
    have hxn : n ≤ (j : ℕ) := by have := V.le_width n; omega
    exact (hOff j hnotw).trans (List.getD_eq_default x false hxn)

/-- Embedding `(y, r)` into the first `W + 3` wires of a `(W + 5)`-qubit register. -/
private noncomputable def shiftEncYR {W : ℕ}
    (yr : (Fin W → Bool) × (Fin 3 → Bool)) : Fin (W + 5) → Bool :=
  glue (blockEmb W (by omega)) yr.2 (glue (blockEmb 0 (by omega)) yr.1 (fun _ => false))

private theorem shiftEncYR_injective (W : ℕ) : Function.Injective (shiftEncYR (W := W)) := by
  let eW : Fin W ↪ Fin (W + 5) := blockEmb 0 (by omega)
  let eC : Fin 3 ↪ Fin (W + 5) := blockEmb W (by omega)
  rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ h
  obtain rfl : r₁ = r₂ := by
    have := congrArg (· ∘ eC) h
    simpa [shiftEncYR, eC] using this
  refine Prod.ext (funext fun i => ?_) rfl
  have hne : ∀ j, eC j ≠ eW i := fun j hij => by
    have := congrArg Fin.val hij
    simp [eC, eW] at this
    omega
  have hi := congrFun h (eW i)
  change glue eC r₁ (glue eW y₁ (fun _ => false)) (eW i) =
    glue eC r₁ (glue eW y₂ (fun _ => false)) (eW i) at hi
  simpa only [glue_of_not _ _ _ hne, glue_apply_emb] using hi

/-- Pointwise amplitudes after preparing the 3 fresh `|+⟩` coin qubits on wires `W, W+1, W+2`. -/
private theorem shiftHalfEighth_hadamard_norm {W : ℕ} (φ : Qubits W) :
    let ψ₁ := Circuit.eval (Circuit.ofCodes (W + 5) (hadamardCodes W 3))
      (embedState (blockEmb 0 (by omega)) (fun _ => false) φ)
    (∀ yr : (Fin W → Bool) × (Fin 3 → Bool),
      ‖ψ₁.ofLp (shiftEncYR yr)‖ ^ 2 = (1 / 8 : ℝ) * ‖φ.ofLp yr.1‖ ^ 2) ∧
    (∀ X : Fin (W + 5) → Bool, (∀ yr, shiftEncYR yr ≠ X) → ψ₁.ofLp X = 0) := by
  intro ψ₁
  let eW : Fin W ↪ Fin (W + 5) := blockEmb 0 (by omega)
  have hψ₁_sum :
      ψ₁ = ∑ yr : (Fin W → Bool) × (Fin 3 → Bool),
        (φ.ofLp yr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3) • ket (shiftEncYR yr) := by
    rw [show ψ₁ = Circuit.eval (Circuit.ofCodes (W + 5) (hadamardCodes W 3))
        (embedState eW (fun _ => false) φ) from rfl,
      embedState_eq_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, eval_hadamardCodes_ket (o := W) (p := 3) (by omega) _ fun i => ?_, smul_sum]
    · exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _
    · refine glue_of_not _ _ _ fun j hj => ?_
      have hj' := congrArg Fin.val hj
      rw [show (eW j : ℕ) = j.val + 0 from rfl, blockEmb_apply_val] at hj'
      omega
  have hψ₁_apply (X : Fin (W + 5) → Bool) :
      ψ₁.ofLp X = ∑ yr : (Fin W → Bool) × (Fin 3 → Bool),
        if X = shiftEncYR yr then φ.ofLp yr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 else 0 := by
    rw [hψ₁_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  refine ⟨fun yr => ?_, fun X hX => ?_⟩
  · rw [hψ₁_apply, Finset.sum_eq_single yr]
    · simp only [↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹)]
      have hsq : ((Real.sqrt 2)⁻¹ ^ 3) ^ 2 = (1 / 8 : ℝ) := by
        rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, inv_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      rw [mul_pow, hsq, mul_comm]
    · intro yr' _ hne
      simp [show shiftEncYR yr ≠ shiftEncYR yr' from fun h => hne (shiftEncYR_injective W h).symm]
    · intro h; exact absurd (Finset.mem_univ yr) h
  · rw [hψ₁_apply]
    exact Finset.sum_eq_zero fun yr _ => by simp [Ne.symm (hX yr)]

/-- Acceptance criterion of `shiftPostCodes W` on an encoded basis string `shiftEncYR yr`. -/
private theorem shiftPostCodes_accepting_iff {W : ℕ} (hW : 0 < W)
    (yr : (Fin W → Bool) × (Fin 3 → Bool)) :
    classicalRun (shiftPostCodes W) (shiftEncYR yr) ∈ accepting (W + 5) ↔
      ((yr.1 ⟨0, hW⟩ && yr.2 0) ^^ (!yr.2 0 && (yr.2 1 && yr.2 2))) = true := by
  have hW5 : 0 < W + 5 := by omega
  let eW : Fin W ↪ Fin (W + 5) := blockEmb 0 (by omega)
  let eC : Fin 3 ↪ Fin (W + 5) := blockEmb W (by omega)
  rw [mem_accepting hW5]
  have h0 : readBit (shiftEncYR yr) 0 = yr.1 ⟨0, hW⟩ := by
    rw [readBit_of_lt _ hW5]
    have hne : ∀ j, eC j ≠ ⟨0, hW5⟩ := fun j hj => by
      have := congrArg Fin.val hj; simp [eC] at this; omega
    have h0e : (⟨0, hW5⟩ : Fin (W + 5)) = eW ⟨0, hW⟩ := Fin.ext (by simp [eW])
    dsimp only [shiftEncYR]
    rw [glue_of_not _ _ _ hne, h0e, glue_apply_emb]
  have hWbit (k : Fin 3) : readBit (shiftEncYR yr) (W + k.val) = yr.2 k := by
    have hk : W + k.val < W + 5 := by omega
    rw [readBit_of_lt _ hk]
    have hke : (⟨W + k.val, hk⟩ : Fin (W + 5)) = eC k := Fin.ext (by simp [eC]; omega)
    dsimp only [shiftEncYR]
    rw [hke, glue_apply_emb]
  have hzero (k : ℕ) (hk3 : 3 ≤ k) (hk5 : k < 5) : readBit (shiftEncYR yr) (W + k) = false := by
    rw [readBit_of_lt _ (by omega)]
    dsimp only [shiftEncYR]
    rw [glue_of_not _ _ _ (fun j hj => by
          have := congrArg Fin.val hj; simp at this; omega),
      glue_of_not _ _ _ (fun j hj => by
          have := congrArg Fin.val hj; simp at this; omega)]
  have hbit := readBit_classicalRun_shiftPostCodes hW (shiftEncYR yr)
    (hzero 3 (by omega) (by omega)) (hzero 4 (by omega) (by omega))
  rw [readBit_of_lt _ hW5] at hbit
  have hW0 := hWbit 0
  have hW1 := hWbit 1
  have hW2 := hWbit 2
  simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at hW0 hW1 hW2
  rw [hbit, h0, hW0, hW1, hW2]

/-- Averaging the 3-coin shift predicate over `r : Fin 3 → Bool` yields `1/8 + (1/2) · 1_{b}`. -/
private theorem sum_shift_coins (b : Bool) (w : ℝ) :
    (∑ r : Fin 3 → Bool,
        if ((b && r 0) ^^ (!r 0 && (r 1 && r 2))) = true then (1 / 8 : ℝ) * w else 0) =
      (1 / 8 : ℝ) * w + if b = true then (1 / 2 : ℝ) * w else 0 := by
  let e3 : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun r => (r 0, r 1, r 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun r => funext fun i => by fin_cases i <;> rfl }
  rw [← e3.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  simp only [e3, Equiv.coe_fn_mk, Fintype.sum_bool]
  cases b
  · norm_num
  · norm_num; ring

/-- First two stages of `shiftHalfEighth V`: running `V.gates` and preparing 3 `|+⟩` coins leaves
`shiftPostCodes` acting on `ψ₁`. -/
private theorem shiftHalfEighth_eval_eq (V : UniformVerifierFamily)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    let n := x.length
    let W := V.width n
    let eW : Fin W ↪ Fin (W + 5) := blockEmb 0 (by omega)
    let φ : Qubits W :=
      Circuit.eval (Circuit.ofCodes W (V.gates n))
        (embedState (V.witnessQubits n) (inputState W x) ψ)
    let ψ₁ : Qubits (W + 5) :=
      Circuit.eval (Circuit.ofCodes (W + 5) (hadamardCodes W 3)) (embedState eW (fun _ => false) φ)
    Circuit.eval (Circuit.ofCodes (W + 5) (V.gates n ++ hadamardCodes W 3 ++ shiftPostCodes W))
      (embedState (blockEmb n (by
          have := V.add_witnessLength_le x.length
          change x.length + V.witnessLength x.length ≤ V.width x.length + 5
          omega))
        (inputState (W + 5) x) ψ) =
      Circuit.eval (Circuit.ofCodes (W + 5) (shiftPostCodes W)) ψ₁ := by
  intro n W eW φ ψ₁
  have hcodesV : Circuit.ofCodes (W + 5) (V.gates n) =
      Circuit.mapWires eW (Circuit.ofCodes W (V.gates n)) := by
    have hmap : (V.gates n).map (GateCode.shift 0) = V.gates n :=
      List.map_id'' GateCode.shift_zero (V.gates n)
    conv_lhs => rw [← hmap]
    exact Circuit.ofCodes_map_shift (o := 0) (m := W) (N := W + 5) (by omega) (V.wellFormed n)
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    embedState_shiftHalfEighth_init, hcodesV, Circuit.eval_mapWires_embedState]

private theorem acceptProb_shiftHalfEighth (V : UniformVerifierFamily)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    (shiftHalfEighth V).acceptProb x ψ =
      (1 / 8 : ℝ) * ‖ψ‖ ^ 2 + (1 / 2 : ℝ) * V.acceptProb x ψ := by
  let n := x.length
  let W := V.width n
  have hW : 0 < W := V.width_pos n
  let eW : Fin W ↪ Fin (W + 5) := blockEmb 0 (by omega)
  let φ : Qubits W :=
    Circuit.eval (Circuit.ofCodes W (V.gates n))
      (embedState (V.witnessQubits n) (inputState W x) ψ)
  have hφ_norm : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [Circuit.norm_eval, LinearIsometry.norm_map]
  let ψ₁ : Qubits (W + 5) :=
    Circuit.eval (Circuit.ofCodes (W + 5) (hadamardCodes W 3)) (embedState eW (fun _ => false) φ)
  obtain ⟨hψ₁_enc, hψ₁_zero⟩ := shiftHalfEighth_hadamard_norm φ
  change measureProb
    (Circuit.eval (Circuit.ofCodes (W + 5) (V.gates n ++ hadamardCodes W 3 ++ shiftPostCodes W))
      (embedState (blockEmb n (by
          have := V.add_witnessLength_le x.length
          change x.length + V.witnessLength x.length ≤ V.width x.length + 5
          omega))
        (inputState (W + 5) x) ψ))
    (accepting (W + 5)) = _
  rw [shiftHalfEighth_eval_eq V x ψ,
    Circuit.measureProb_eval_ofCodes (isClassical_shiftPostCodes hW)]
  let embYR : ((Fin W → Bool) × (Fin 3 → Bool)) ↪ (Fin (W + 5) → Bool) :=
    ⟨shiftEncYR, shiftEncYR_injective W⟩
  have hsub :
      (∑ X : Fin (W + 5) → Bool,
          if classicalRun (shiftPostCodes W) X ∈ accepting (W + 5) then ‖ψ₁.ofLp X‖ ^ 2 else 0) =
        ∑ X ∈ Finset.univ.image embYR,
          if classicalRun (shiftPostCodes W) X ∈ accepting (W + 5) then ‖ψ₁.ofLp X‖ ^ 2 else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_
    have h0 : ψ₁.ofLp X = 0 := hψ₁_zero X fun yr hyr =>
      hX (Finset.mem_image.mpr ⟨yr, Finset.mem_univ _, hyr⟩)
    simp [h0]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => embYR.injective h)]
  have hcongr :
      ∑ yr : (Fin W → Bool) × (Fin 3 → Bool),
          (if classicalRun (shiftPostCodes W) (embYR yr) ∈ accepting (W + 5) then
            ‖ψ₁.ofLp (embYR yr)‖ ^ 2 else 0) =
        ∑ yr : (Fin W → Bool) × (Fin 3 → Bool),
          if ((yr.1 ⟨0, hW⟩ && yr.2 0) ^^ (!yr.2 0 && (yr.2 1 && yr.2 2))) = true then
            (1 / 8 : ℝ) * ‖φ.ofLp yr.1‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun yr _ => by
      dsimp only [embYR, Function.Embedding.coeFn_mk]
      exact if_congr (shiftPostCodes_accepting_iff hW yr) (hψ₁_enc yr) rfl
  rw [hcongr, Fintype.sum_prod_type]
  simp_rw [sum_shift_coins, ← mem_accepting hW, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]
  rw [← EuclideanSpace.norm_sq_eq, hφ_norm, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum]
  rfl

/-- Exponential-moment tail bound for `2 R` tensor-power copies when each copy hits `T` with
probability at most `1 / 2 - δ` (`0 ≤ δ ≤ 1 / 2`). -/
private theorem halfSub_tensorPower_le {β κ : Type*} [Fintype β] [Fintype κ] [DecidableEq κ]
    (A : κ → β → ℂ) (T : Finset κ) {δ : ℝ}
    (hA : ∀ φ : β → ℂ, ∑ a ∈ T, ‖∑ b, A a b * φ b‖ ^ 2 ≤ (1 / 2 - δ) * ∑ b, ‖φ b‖ ^ 2)
    (hiso : ∀ φ : β → ℂ, ∑ a, ‖∑ b, A a b * φ b‖ ^ 2 = ∑ b, ‖φ b‖ ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {R : ℕ} (Φ : (Fin (2 * R) → β) → ℂ) :
    ∑ u with R ≤ (univ.filter fun j => u j ∈ T).card, ‖tensorPowerApply A Φ u‖ ^ 2 ≤
      (1 - 2 * δ ^ 2) ^ R * ∑ w, ‖Φ w‖ ^ 2 := by
  set t : ℝ := 1 + 2 * δ
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have htpos : 0 < t ^ R := pow_pos (by linarith) R
  have hmom := sum_pow_card_filter_mul_norm_tensorPowerApply_le A T (1 / 2 - δ)
    hA hiso (by linarith) Φ ht1
  rw [sum_norm_tensorPowerApply A hiso Φ] at hmom
  have hquad : (1 + (t - 1) * (1 / 2 - δ)) ^ 2 ≤ t * (1 - 2 * δ ^ 2) := by
    dsimp [t]
    have : 0 ≤ δ ^ 2 * (1 - 4 * δ ^ 2) := mul_nonneg (sq_nonneg δ) (by nlinarith)
    nlinarith
  have hpow : (1 + (t - 1) * (1 / 2 - δ)) ^ (2 * R) ≤ t ^ R * (1 - 2 * δ ^ 2) ^ R := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by dsimp [t]; nlinarith) hquad R
  have hmarkov :
      t ^ R * ∑ u with R ≤ (univ.filter fun j => u j ∈ T).card, ‖tensorPowerApply A Φ u‖ ^ 2 ≤
        ∑ u, t ^ (univ.filter fun j => u j ∈ T).card * ‖tensorPowerApply A Φ u‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht1 (Finset.mem_filter.mp hu).2) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
  have hΦ0 : 0 ≤ ∑ w, ‖Φ w‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← mul_le_mul_iff_of_pos_left htpos]
  calc t ^ R * ∑ u with R ≤ (univ.filter fun j => u j ∈ T).card, ‖tensorPowerApply A Φ u‖ ^ 2
      ≤ (1 + (t - 1) * (1 / 2 - δ)) ^ (2 * R) * ∑ w, ‖Φ w‖ ^ 2 := hmarkov.trans hmom
    _ ≤ (t ^ R * (1 - 2 * δ ^ 2) ^ R) * ∑ w, ‖Φ w‖ ^ 2 := mul_le_mul_of_nonneg_right hpow hΦ0
    _ = t ^ R * ((1 - 2 * δ ^ 2) ^ R * ∑ w, ‖Φ w‖ ^ 2) := by ring

private theorem bernoulli_third_bound {δ : ℝ} {R : ℕ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ (R : ℝ) * δ ^ 2) :
    (1 - 2 * δ ^ 2) ^ R ≤ 1 / 3 := by
  have hu : 0 ≤ 2 * δ ^ 2 := by positivity
  have hu1 : 2 * δ ^ 2 ≤ 1 / 2 := by nlinarith
  have hinv_base : 1 - 2 * δ ^ 2 ≤ (1 + 2 * δ ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * δ ^ 2)]
  have hpow : (1 - 2 * δ ^ 2) ^ R ≤ ((1 + 2 * δ ^ 2) ^ R)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by linarith) hinv_base R
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2 * δ ^ 2 by linarith) R
  have h3 : (3 : ℝ) ≤ (1 + 2 * δ ^ 2) ^ R := by linarith
  have hinv : ((1 + 2 * δ ^ 2) ^ R)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
  linarith

/-- Complement counting equivalence on `2 R` trials: at most `R` hits in `S` iff at least `R` in
`Sᶜ`. -/
private theorem card_filter_le_iff_compl {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (R : ℕ) (u : Fin (2 * R) → κ) :
    (univ.filter fun j => u j ∈ S).card ≤ R ↔ R ≤ (univ.filter fun j => u j ∈ Sᶜ).card := by
  have h := Finset.card_filter_not (univ : Finset (Fin (2 * R))) (fun j => u j ∈ S)
  simp only [← Finset.mem_compl, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Nat.le_sub_iff_add_le ((Finset.card_filter_le _ _).trans_eq (by simp))]
  simpa only [two_mul] using (Nat.add_le_add_iff_left (n := R)).symm

/-- Action of `tensorPowerApply` on a `2 R`-fold product witness factors through the 1-dimensional
isometry `A' v () = ∑ w, A v w * ψ w`. -/
private theorem tensorPowerApply_product_eq {m k R : ℕ}
    (A : (Fin m → Bool) → (Fin k → Bool) → ℂ) (ψ : Qubits k)
    (f : (Fin (2 * R) → Fin k → Bool) → ℂ) (hf : ∀ w, f w = ∏ j, ψ.ofLp (w j))
    (u : Fin (2 * R) → Fin m → Bool) :
    tensorPowerApply A f u =
      tensorPowerApply (fun v (_ : Unit) => ∑ w, A v w * ψ.ofLp w) (fun _ => (1 : ℂ)) u := by
  conv_rhs => rw [tensorPowerApply, Fintype.sum_unique, one_mul]
  rw [tensorPowerApply, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hf w, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

/-- Squared norm of a `k`-fold product witness `ψ^{⊗ k}` equals `(‖ψ‖ ^ 2) ^ k`. -/
private theorem norm_sq_productWitness {k m : ℕ} (ψ : Qubits m) :
    ‖(WithLp.toLp 2 (fun Z : Fin (k * m) → Bool => ∏ j, ψ.ofLp (BitString.blocksEquiv Z j)) :
      Qubits (k * m))‖ ^ 2 = (‖ψ‖ ^ 2) ^ k := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc ∑ Z : Fin (k * m) → Bool, ‖∏ j, ψ.ofLp (BitString.blocksEquiv Z j)‖ ^ 2
      = ∑ u : Fin k → Fin m → Bool, ∏ j, ‖ψ.ofLp (u j)‖ ^ 2 :=
        Fintype.sum_equiv BitString.blocksEquiv _ _ fun _ => by rw [prod_pow, ← norm_prod]
    _ = (∑ w, ‖ψ.ofLp w‖ ^ 2) ^ k := (Fintype.sum_pow (fun w => ‖ψ.ofLp w‖ ^ 2) k).symm

/-- Completeness step of half-centered QMA amplification on product witness `ψ^{⊗ 2 R}`. -/
private theorem amplify_halfGap_completeness (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ (r x.length : ℝ) * δ ^ 2)
    {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1) (hacc : 1 / 2 + δ ≤ V.acceptProb x ψ) :
    ∃ Ψ : Qubits ((V.amplify r hr).witnessLength x.length), ‖Ψ‖ = 1 ∧
      2 / 3 ≤ (V.amplify r hr).acceptProb x Ψ := by
  let n := x.length
  let R := r n
  let Ψ : Qubits ((V.amplify r hr).witnessLength n) :=
    WithLp.toLp 2 fun Z => ∏ j, ψ.ofLp (BitString.blocksEquiv Z j)
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hΨsq : ‖Ψ‖ ^ 2 = 1 :=
    (norm_sq_productWitness (k := 2 * R) ψ).trans (by rw [hψ, one_pow, one_pow])
  refine ⟨Ψ, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hΨsq, ?_⟩
  let A' : (Fin (V.width n) → Bool) → Unit → ℂ := fun v _ => ∑ w, V.amp x v w * ψ.ofLp w
  have hA'_norm : ∑ v, ‖A' v ()‖ ^ 2 = 1 := by have := V.amp_isometry x ψ.ofLp; rwa [hψsum] at this
  have hA'_iso (φ : Unit → ℂ) : ∑ v, ‖∑ b, A' v b * φ b‖ ^ 2 = ∑ b, ‖φ b‖ ^ 2 := by
    simp only [Fintype.sum_unique, norm_mul, mul_pow, ← Finset.sum_mul, hA'_norm, one_mul]
  have hA'_compl (φ : Unit → ℂ) :
      ∑ v ∈ (accepting (V.width n))ᶜ, ‖∑ b, A' v b * φ b‖ ^ 2 ≤ (1 / 2 - δ) * ∑ b, ‖φ b‖ ^ 2 := by
    have hqacc := V.sum_accepting_amp x ψ.ofLp
    rw [WithLp.toLp_ofLp] at hqacc
    have hsplit : ∑ v ∈ accepting (V.width n), ‖A' v ()‖ ^ 2 +
        ∑ v ∈ (accepting (V.width n))ᶜ, ‖A' v ()‖ ^ 2 = 1 := by
      rw [Finset.sum_add_sum_compl, hA'_norm]
    have hle : ∑ v ∈ (accepting (V.width n))ᶜ, ‖A' v ()‖ ^ 2 ≤ 1 / 2 - δ := by linarith
    simp only [Fintype.sum_unique, norm_mul, mul_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have htail := halfSub_tensorPower_le A' (accepting (V.width n))ᶜ
    hA'_compl hA'_iso hδ0 hδ (R := R) (fun _ => (1 : ℂ))
  have hbad : ∑ u with (univ.filter fun j => u j ∈ accepting (V.width n)).card ≤ R,
      ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2 ≤
      (1 - 2 * δ ^ 2) ^ R := by
    have hfilt : (univ.filter fun u : Fin (2 * R) → Fin (V.width n) → Bool =>
        (univ.filter fun j => u j ∈ accepting (V.width n)).card ≤ R) =
        univ.filter fun u => R ≤ (univ.filter fun j => u j ∈ (accepting (V.width n))ᶜ).card := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_filter_le_iff_compl]
    have hprod (u : Fin (2 * R) → Fin (V.width n) → Bool) :
        tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u =
          tensorPowerApply A' (fun _ => (1 : ℂ)) u :=
      tensorPowerApply_product_eq (V.amp x) ψ (Ψ.ofLp ∘ BitString.blocksEquiv.symm) (fun w => by
        change ∏ j, ψ.ofLp (BitString.blocksEquiv (BitString.blocksEquiv.symm w) j) = _
        simp only [Equiv.apply_symm_apply]) u
    rw [hfilt]
    simp_rw [hprod]
    simpa only [Fintype.sum_unique, norm_one, one_pow, mul_one] using htail
  have htot : ∑ u : Fin (2 * R) → Fin (V.width n) → Bool,
      ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2 = 1 := by
    rw [sum_norm_tensorPowerApply _ (V.amp_isometry x)]
    exact (Fintype.sum_equiv
      (BitString.blocksEquiv.symm : (Fin (2 * R) → Fin (V.witnessLength n) → Bool) ≃ _)
      (fun w => ‖(Ψ.ofLp ∘ BitString.blocksEquiv.symm) w‖ ^ 2) (fun Z => ‖Ψ.ofLp Z‖ ^ 2)
      fun _ => rfl).trans (by
        change ∑ Z : Fin ((V.amplify r hr).witnessLength n) → Bool, ‖Ψ.ofLp Z‖ ^ 2 = 1
        rw [← EuclideanSpace.norm_sq_eq, hΨsq])
  rw [V.acceptProb_amplify]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (univ : Finset (Fin (2 * R) → Fin (V.width n) → Bool))
    (fun u => R < (univ.filter fun j => u j ∈ accepting (V.width n)).card)
    (fun u => ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2)
  simp only [not_lt] at hsplit
  linarith [bernoulli_third_bound hδ0 hδ hR]

/-- Soundness step of half-centered QMA amplification against arbitrary entangled witnesses. -/
private theorem amplify_halfGap_soundness (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ (r x.length : ℝ) * δ ^ 2)
    (hsound : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ 1 / 2 - δ)
    (Ψ : Qubits ((V.amplify r hr).witnessLength x.length)) (hΨ : ‖Ψ‖ = 1) :
    (V.amplify r hr).acceptProb x Ψ ≤ 1 / 3 := by
  let n := x.length
  let R := r n
  have hA' (φ : (Fin (V.witnessLength n) → Bool) → ℂ) :
      ∑ u ∈ accepting (V.width n), ‖∑ w, V.amp x u w * φ w‖ ^ 2 ≤
        (1 / 2 - δ) * ∑ w, ‖φ w‖ ^ 2 := by
    rw [V.sum_accepting_amp x φ]
    exact (V.acceptProb_le_mul_norm_sq hsound _).trans_eq (by rw [EuclideanSpace.norm_sq_eq])
  have htail := halfSub_tensorPower_le (V.amp x) (accepting (V.width n))
    hA' (V.amp_isometry x) hδ0 hδ (R := R) (Ψ.ofLp ∘ BitString.blocksEquiv.symm)
  have hΨsum : ∑ w, ‖(Ψ.ofLp ∘ BitString.blocksEquiv.symm) w‖ ^ 2 = 1 :=
    (Fintype.sum_equiv
      (BitString.blocksEquiv.symm : (Fin (2 * R) → Fin (V.witnessLength n) → Bool) ≃ _)
      (fun w => ‖(Ψ.ofLp ∘ BitString.blocksEquiv.symm) w‖ ^ 2) (fun Z => ‖Ψ.ofLp Z‖ ^ 2)
      fun _ => rfl).trans (by
        change ∑ Z : Fin ((V.amplify r hr).witnessLength n) → Bool, ‖Ψ.ofLp Z‖ ^ 2 = 1
        rw [← EuclideanSpace.norm_sq_eq, hΨ, one_pow])
  rw [hΨsum, mul_one] at htail
  rw [V.acceptProb_amplify]
  have hle :
      ∑ u with R < (univ.filter fun j => u j ∈ accepting (V.width n)).card,
          ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2 ≤
        ∑ u with R ≤ (univ.filter fun j => u j ∈ accepting (V.width n)).card,
          ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
      rw [Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ _, hu.2.le⟩)
      fun _ _ _ => sq_nonneg _
  exact hle.trans (htail.trans (bernoulli_third_bound hδ0 hδ hR))

/-- Half-centered inverse-polynomial QMA amplification using `UniformVerifierFamily.amplify` and
the unified tensor-power bound (`halfSub_tensorPower_le`) for both soundness and completeness. -/
private theorem promiseQMA_amplify_halfGap {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) (hq_ge : ∀ n, 2 ≤ q n)
    (hQ : Q ∈ PromiseQMAAt (fun n => 1 / 2 + 1 / (q n : ℝ))
      (fun n => 1 / 2 - 1 / (q n : ℝ)) enc) :
    Q ∈ PromiseQMA enc := by
  obtain ⟨V, hV⟩ := hQ
  have hr : ComputableInPolyTime (fun n => q n * q n) encUnary encUnary := by fun_prop
  have hparams (n : ℕ) :
      let δ : ℝ := 1 / (q n : ℝ)
      0 ≤ δ ∧ δ ≤ 1 / 2 ∧ (1 : ℝ) ≤ ((q n * q n : ℕ) : ℝ) * δ ^ 2 := by
    have hqn : (2 : ℝ) ≤ (q n : ℝ) := Nat.ofNat_le_cast.mpr (hq_ge n)
    have hne : (q n : ℝ) ≠ 0 := by linarith
    refine ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith, ?_⟩
    rw [Nat.cast_mul]
    field_simp [hne]
    exact le_rfl
  refine ⟨V.amplify (fun n => q n * q n) hr, fun a => ⟨fun ha => ?_, fun ha Ψ hΨ => ?_⟩⟩
  · obtain ⟨hδ0, hδ, hR⟩ := hparams (enc a).length
    obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
    exact amplify_halfGap_completeness V hr hδ0 hδ hR hψ hacc
  · obtain ⟨hδ0, hδ, hR⟩ := hparams (enc a).length
    exact amplify_halfGap_soundness V hr hδ0 hδ hR ((hV a).2 ha) Ψ hΨ

end QMAShiftAndAmplify

/-- **`PromiseStoqMA ⊆ PromiseQMA (2/3, 1/3)`**: shifting `3 / 4 ± 1 / (4 (p(n) + 1))` to
`1 / 2 ± 1 / (8 (p(n) + 1))` via 3 fresh `|+⟩` coins and amplifying via Kitaev parallel
majority vote yields the canonical constant-gap `(2 / 3, 1 / 3)` `PromiseQMA` verifier
([BravyiBessenTerhal2006]). -/
theorem PromiseStoqMA_subset_PromiseQMA {enc : α ↪ List Bool} :
    PromiseStoqMA enc ⊆ PromiseQMA enc := by
  rintro Q ⟨V, p, hV⟩
  have hq : ComputableInPolyTime (fun n => 8 * (p.eval n + 1)) encUnary encUnary := by fun_prop
  have hdiv (n : ℕ) : (1 : ℝ) / ((8 * (p.eval n + 1) : ℕ) : ℝ) =
      (1 / 2 : ℝ) * (1 / (4 * (p.eval n + 1 : ℝ))) := by
    have hcast : ((8 * (p.eval n + 1) : ℕ) : ℝ) = 2 * (4 * (p.eval n + 1 : ℝ)) := by
      push_cast; ring
    have hpos : (0 : ℝ) < 4 * (p.eval n + 1 : ℝ) := by positivity
    rw [hcast]
    field_simp [hpos.ne']
  refine promiseQMA_amplify_halfGap hq (fun n => by omega) ?_
  refine ⟨shiftHalfEighth V.toUniformVerifierFamily, fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
    refine ⟨ψ, hψ, ?_⟩
    dsimp only
    rw [acceptProb_shiftHalfEighth, hψ, one_pow, mul_one, hdiv]
    dsimp only at hacc
    linarith
  · dsimp only
    let ψ' : Qubits (V.toUniformVerifierFamily.witnessLength (enc a).length) := ψ
    have hψ' : ‖ψ'‖ = 1 := hψ
    have hshift := acceptProb_shiftHalfEighth V.toUniformVerifierFamily (enc a) ψ'
    change (shiftHalfEighth V.toUniformVerifierFamily).acceptProb (enc a) ψ' ≤ _
    rw [hshift, hψ', one_pow, mul_one, hdiv]
    have hacc := (hV a).2 ha ψ' hψ'
    dsimp only at hacc
    linarith

/-- **`StoqMA ⊆ QMA`**: every decision problem in `StoqMA` belongs to canonical `(2/3, 1/3)`
`QMA` ([BravyiBessenTerhal2006]). -/
theorem StoqMA_subset_QMA {enc : α ↪ List Bool} : StoqMA enc ⊆ QMA enc :=
  fun _ hA => PromiseStoqMA_subset_PromiseQMA hA

/-! ### Stoquastic simulation of `PromiseMA` -/

section MASimulation

open UniformStoqVerifierFamily

private def maStoqEntangle (o qp qz : ℕ) : List GateCode :=
  [⟨false, o, []⟩, ⟨false, qz, [o, qp]⟩, ⟨false, o, []⟩]

private def maStoqSwapIfPos (qp : ℕ) : List GateCode :=
  if qp = 0 then [] else swapCodes qp

private def maStoqGates (F : UniformCircuitFamily) (q p : Polynomial ℕ) (n : ℕ) : List GateCode :=
  NPVerifier.frameCodes n (q.eval n + p.eval n) (n + q.eval n + p.eval n + 2) ++
    ((F.gates (2 * n + 1 + (q.eval n + p.eval n))).map
        (GateCode.shift (n + q.eval n + p.eval n + 2)) ++
      (maStoqEntangle (n + q.eval n + p.eval n + 2) (n + q.eval n + p.eval n)
          (n + q.eval n + p.eval n + 1) ++
        maStoqSwapIfPos (n + q.eval n + p.eval n)))

private def maStoqWidth (F : UniformCircuitFamily) (q p : Polynomial ℕ) (n : ℕ) : ℕ :=
  n + q.eval n + p.eval n + 2 + F.width (2 * n + 1 + (q.eval n + p.eval n))

private theorem isClassical_maStoqEntangle {W o qp qz : ℕ}
    (ho : o < W) (hqp : qp < W) (hqz : qz < W)
    (h1 : o ≠ qp) (h2 : o ≠ qz) (h3 : qp ≠ qz) :
    GateCode.IsClassical W (maStoqEntangle o qp qz) := by
  intro g hg
  simp only [maStoqEntangle, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed, ho]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, h2.symm, h3.symm, h1, hqz, ho, hqp]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, ho]⟩

private theorem isClassical_shift {W o m : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical m gs) (h : o + m ≤ W) :
    GateCode.IsClassical W (gs.map (GateCode.shift o)) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2⟩ := hgs g' hg'
  exact ⟨h1, h2.shift h⟩

private theorem computableInPolyTime_maStoqGates (F : UniformCircuitFamily) (q p : Polynomial ℕ) :
    ComputableInPolyTime (maStoqGates F q p) encUnary (encList encGateCode) := by
  have hFg := F.computableInPolyTime_gates
  have hfc := NPVerifier.computableInPolyTime_frameCodes (enc := encUnary)
    (n := fun n => n) (p := fun n => q.eval n + p.eval n)
    (o := fun n => n + q.eval n + p.eval n + 2) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold maStoqGates maStoqEntangle maStoqSwapIfPos swapCodes swapWireCodes
    GateCode.shift GateCode.relabel
  fun_prop

private theorem isClassical_maStoqGates
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (n : ℕ) :
    let F := UniformCircuitFamily.ofBooleanCircuits circuits hcode
    GateCode.IsClassical (maStoqWidth F q p n) (maStoqGates F q p n) := by
  intro F
  unfold maStoqGates
  let w := q.eval n
  let r := p.eval n
  let qp := n + w + r
  let qz := qp + 1
  let o := qp + 2
  let m := 2 * n + 1 + (w + r)
  let W := maStoqWidth F q p n
  have hFw_eq : F.width m = m + (circuits m).code.fst.length + 1 := rfl
  have hW_eq : W = o + F.width m := rfl
  refine IsClassical.append.mpr
    ⟨?_, IsClassical.append.mpr ⟨?_, IsClassical.append.mpr ⟨?_, ?_⟩⟩⟩
  · exact NPVerifier.isClassical_frameCodes (M := W) (by omega) (by omega)
  · exact isClassical_shift (Reversible.isClassical_circuitCodes m (circuits m).code) (by omega)
  · exact isClassical_maStoqEntangle (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · unfold maStoqSwapIfPos
    split_ifs with h0
    · intro _ hg
      simp at hg
    · exact isClassical_swapCodes (Nat.pos_of_ne_zero h0) (by omega)

private def ofMACircuits (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) : UniformStoqVerifierFamily :=
  let F := UniformCircuitFamily.ofBooleanCircuits circuits hcode
  { width := maStoqWidth F q p
    witnessLength := fun n => q.eval n
    plusAncillas := fun n => p.eval n + 1
    gates := maStoqGates F q p
    computableInPolyTime_width := by
      have hFw := F.computableInPolyTime_width
      unfold maStoqWidth
      fun_prop
    computableInPolyTime_witnessLength := by fun_prop
    computableInPolyTime_plusAncillas := by fun_prop
    computableInPolyTime_gates := computableInPolyTime_maStoqGates F q p
    width_pos := fun n => by
      have := F.width_pos (2 * n + 1 + (q.eval n + p.eval n))
      unfold maStoqWidth
      omega
    layout_le := fun n => by
      have := F.width_pos (2 * n + 1 + (q.eval n + p.eval n))
      unfold maStoqWidth
      omega
    isClassical := isClassical_maStoqGates circuits hcode q p }

/-- Initial computational-basis input string `(x, y, c, bp)` on the `W`-qubit register. -/
private def maX0 (W : ℕ) (x : List Bool) {w r : ℕ}
    (ycb : (Fin w → Bool) × (Fin r → Bool) × Bool) : Fin W → Bool :=
  let ⟨y, c, bp⟩ := ycb
  inputState W (x ++ List.ofFn y ++ List.ofFn c ++ [bp])

/-- Bit-readout and injectivity facts for `maX0`. -/
private theorem maX0_props {W w r : ℕ} (x : List Bool) (hlayout : x.length + w + (r + 1) ≤ W) :
    let qp := x.length + w + r
    (∀ ycb k, readBit (maX0 W x (w := w) (r := r) ycb) k =
      (x ++ List.ofFn ycb.fst ++ List.ofFn ycb.snd.fst ++ [ycb.snd.snd]).getD k false) ∧
    (∀ (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool), readBit (maX0 W x (y, c, bp)) qp = bp) ∧
    (∀ (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (k : ℕ),
      qp + 1 ≤ k → readBit (maX0 W x (y, c, bp)) k = false) ∧
    (∀ (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (i : Fin w),
      readBit (maX0 W x (y, c, bp)) (x.length + i.val) = y i) ∧
    (∀ (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (j : Fin r),
      readBit (maX0 W x (y, c, bp)) (x.length + w + j.val) = c j) ∧
    Function.Injective (maX0 W x (w := w) (r := r)) := by
  intro qp
  have hlen (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
      (x ++ List.ofFn y ++ List.ofFn c ++ [bp]).length = qp + 1 := by
    simp only [List.length_append, List.length_ofFn, List.length_singleton, qp]
  have hread (ycb : (Fin w → Bool) × (Fin r → Bool) × Bool) (k : ℕ) :
      readBit (maX0 W x ycb) k =
        (x ++ List.ofFn ycb.fst ++ List.ofFn ycb.snd.fst ++ [ycb.snd.snd]).getD k false :=
    readBit_inputState (by rw [hlen]; omega) k
  have hqp (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
      readBit (maX0 W x (y, c, bp)) qp = bp := by
    have hlen3 : (x ++ List.ofFn y ++ List.ofFn c).length = qp := by
      simp only [List.length_append, List.length_ofFn, qp]
    rw [hread, List.getD_append_right _ _ _ _ (by rw [hlen3]), hlen3, Nat.sub_self]
    rfl
  have hge (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (k : ℕ) (hk : qp + 1 ≤ k) :
      readBit (maX0 W x (y, c, bp)) k = false := by
    rw [hread, List.getD_eq_default _ _ (by rw [hlen]; omega)]
  have hy (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (i : Fin w) :
      readBit (maX0 W x (y, c, bp)) (x.length + i.val) = y i := by
    rw [hread, List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hc (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (j : Fin r) :
      readBit (maX0 W x (y, c, bp)) (x.length + w + j.val) = c j := by
    rw [hread, List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  refine ⟨hread, hqp, hge, hy, hc, ?_⟩
  rintro ⟨y, c, bp⟩ ⟨y', c', bp'⟩ h
  have hr (k : ℕ) :
      readBit (maX0 W x (y, c, bp)) k = readBit (maX0 W x (y', c', bp')) k := by rw [h]
  have hbp : bp = bp' := by have h1 := hr qp; rwa [hqp, hqp] at h1
  have hy' : y = y' := funext fun i => by have h1 := hr (x.length + i.val); rwa [hy, hy] at h1
  have hc' : c = c' := funext fun j => by have h1 := hr (x.length + w + j.val); rwa [hc, hc] at h1
  subst hbp hy' hc'; rfl

/-- Stage 1 (`NPVerifier.frameCodes`): preserves wires `< o` and frames `(x, y, c)` on block `o`. -/
private theorem maStage1_frameCodes {W WF w r : ℕ} (x : List Bool)
    (hbm : x.length + w + r + 2 + WF ≤ W)
    (hfr : x.length + w + r + 2 + 2 * x.length + 1 + (w + r) ≤ W)
    (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
    let qp := x.length + w + r
    let o := qp + 2
    let gs1 := NPVerifier.frameCodes x.length (w + r) o
    (∀ k < o, readBit (classicalRun gs1 (maX0 W x (y, c, bp))) k =
      readBit (maX0 W x (y, c, bp)) k) ∧
    classicalRun gs1 (maX0 W x (y, c, bp)) ∘ blockEmb o hbm =
      inputState WF (delimit x ++ (List.ofFn y ++ List.ofFn c)) := by
  intro qp o gs1
  have hgs1_cl : IsClassical W gs1 := NPVerifier.isClassical_frameCodes hfr (by omega)
  obtain ⟨hX0_read, _, hX0_ge, _, _, _⟩ := maX0_props (W := W) (w := w) (r := r) x (by omega)
  refine ⟨fun k hk => readBit_classicalRun_of_forall_ne (fun g hg => ?_) _, ?_⟩
  · rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl⟩ <;> simp <;> omega
  · let Z : Fin W → Bool := inputState W (x ++ List.ofFn (fun i : Fin (w + r) =>
      (List.ofFn y ++ List.ofFn c).getD i.val false))
    have hZ_eq : List.ofFn (fun i : Fin (w + r) => (List.ofFn y ++ List.ofFn c).getD i.val false) =
        List.ofFn y ++ List.ofFn c := List.ofFn_getD_eq_of_length false (by simp)
    have hZ_len : (x ++ (List.ofFn y ++ List.ofFn c)).length = qp := by
      simp only [List.length_append, List.length_ofFn, qp]; omega
    have hX0_lt (k : ℕ) (hk : k < qp) : readBit (maX0 W x (y, c, bp)) k = readBit Z k := by
      rw [hX0_read, readBit_inputState (by rw [hZ_eq, hZ_len]; omega), hZ_eq,
        List.append_assoc x (List.ofFn y) (List.ofFn c),
        List.getD_append _ _ _ _ (by rw [hZ_len]; exact hk)]
    have hX0_ge_o (k : ℕ) (hk : o ≤ k) : readBit (maX0 W x (y, c, bp)) k = readBit Z k := by
      rw [hX0_ge y c bp k (by omega), readBit_inputState (by rw [hZ_eq, hZ_len]; omega), hZ_eq,
        List.getD_eq_default _ _ (by rw [hZ_len]; omega)]
    have hsame (k : ℕ) (hk : o ≤ k) :
        readBit (classicalRun gs1 (maX0 W x (y, c, bp))) k = readBit (classicalRun gs1 Z) k := by
      have hread_gs1 : ∀ g ∈ gs1, ∀ g' ∈ gs1, target g ∉ controls g' := fun g hg g' hg' => by
        rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl⟩ <;>
        rcases NPVerifier.mem_frameCodes.mp hg' with ⟨i', _, rfl | rfl⟩ | ⟨j', _, rfl⟩ <;>
          simp <;> omega
      rw [readBit_classicalRun_of_forall_notMem hgs1_cl hread_gs1,
        readBit_classicalRun_of_forall_notMem hgs1_cl hread_gs1, hX0_ge_o k hk]
      refine List.foldl_ext _ _ _ fun b g hg => ?_
      congr 2
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun u => imp_congr_right fun hu => ?_
      rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩
      · simp at hu
      · simp only [List.mem_singleton] at hu; subst hu; rw [hX0_lt u (by omega)]
      · simp only [List.mem_singleton] at hu; subst hu
        rw [hX0_lt (x.length + j) (by omega)]
    funext i
    rw [Function.comp_apply, ← readBit_fin (classicalRun gs1 (maX0 W x (y, c, bp))),
      blockEmb_apply_val, Nat.add_comm i.val o, hsame (o + i.val) (by omega)]
    have hfr' := NPVerifier.readBit_classicalRun_frameCodes (M := W) hfr (by omega) rfl
      (fun j : Fin (w + r) => (List.ofFn y ++ List.ofFn c).getD j.val false) i.val
    change readBit (classicalRun gs1 Z) (o + i.val) =
      (delimit x ++ (List.ofFn y ++ List.ofFn c)).getD i.val false
    rwa [← hZ_eq]

/-- Stage 2 (shifted classical circuit): preserves `< o`, computes `f(y ++ c)` at `o`, and is
independent of `bp` on all wires `≠ qp`. -/
private theorem maStage2_circuit
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      (circuits (delimit x ++ w).length).eval Circuits.Boolean.interpretation
        (fun i => (delimit x ++ w)[i]) 0 = f w) :
    let F := UniformCircuitFamily.ofBooleanCircuits circuits hcode
    let n := x.length; let w := q.eval n; let r := p.eval n
    let qp := n + w + r; let o := qp + 2; let m := 2 * n + 1 + (w + r)
    let W := (ofMACircuits circuits hcode q p).width n
    let S2 (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :=
      classicalRun ((F.gates m).map (GateCode.shift o))
        (classicalRun (NPVerifier.frameCodes n (w + r) o) (maX0 W x (y, c, bp)))
    (∀ y c bp k, k < o → readBit (S2 y c bp) k = readBit (maX0 W x (y, c, bp)) k) ∧
    (∀ y c bp, readBit (S2 y c bp) o = f (List.ofFn y ++ List.ofFn c)) ∧
    (∀ y c bp bp' k, k ≠ qp → readBit (S2 y c bp) k = readBit (S2 y c bp') k) := by
  intro F n w r qp o m W S2
  let WF := F.width m
  have hWF_eq : WF = m + (circuits m).code.fst.length + 1 := rfl
  have hW_eq : W = o + WF := rfl
  have hbm : o + WF ≤ W := by omega
  have hfr : o + 2 * n + 1 + (w + r) ≤ W := by omega
  have hgs2_cl : IsClassical WF (F.gates m) :=
    Reversible.isClassical_circuitCodes m (circuits m).code
  obtain ⟨hX0_read, _, hX0_ge, _, _, _⟩ := maX0_props (W := W) (w := w) (r := r) x (by omega)
  have hS2_lt (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) (k : ℕ) (hk : k < o) :
      readBit (S2 y c bp) k = readBit (maX0 W x (y, c, bp)) k := by
    dsimp only [S2]
    rw [classicalRun_map_shift hbm hgs2_cl,
      readBit_glue_of_forall_ne (blockEmb o hbm) _ _ (fun i => by simp; omega),
      (maStage1_frameCodes x hbm hfr y c bp).1 k hk]
  have hS2_o (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
      readBit (S2 y c bp) o = f (List.ofFn y ++ List.ofFn c) := by
    dsimp only [S2]
    rw [classicalRun_map_shift hbm hgs2_cl, (maStage1_frameCodes x hbm hfr y c bp).2]
    have ho_eq : (⟨o, by omega⟩ : Fin W) = blockEmb o hbm ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [readBit_of_lt _ (by omega), ho_eq, glue_apply_emb]
    have hlen : (delimit x ++ (List.ofFn y ++ List.ofFn c)).length = m := by
      simp only [List.length_append, length_delimit, List.length_ofFn, m, n, w, r]
    have hacc : F.acceptProb (delimit x ++ (List.ofFn y ++ List.ofFn c)) =
        if f (List.ofFn y ++ List.ofFn c) then 1 else 0 := by
      rw [UniformCircuitFamily.acceptProb_ofBooleanCircuits,
        hf _ (by simp only [List.length_append, List.length_ofFn, w, r, n])]
    have hacc2 : Quantum.acceptProb WF (F.gates m) (delimit x ++ (List.ofFn y ++ List.ofFn c)) =
        if f (List.ofFn y ++ List.ofFn c) then 1 else 0 := by
      simpa only [UniformCircuitFamily.acceptProb, hlen] using hacc
    rw [Quantum.acceptProb, Circuit.run_ofCodes hgs2_cl, measureProb_ket] at hacc2
    simp only [mem_accepting (show 0 < WF by omega)] at hacc2
    cases hb : classicalRun (F.gates m) (inputState WF (delimit x ++ (List.ofFn y ++ List.ofFn c)))
        ⟨0, by omega⟩ <;>
    cases hf_val : f (List.ofFn y ++ List.ofFn c) <;> simp_all
  refine ⟨hS2_lt, hS2_o, fun y c bp bp' k hk => ?_⟩
  by_cases hko : k < o
  · rw [hS2_lt y c bp k hko, hS2_lt y c bp' k hko]
    by_cases hkl : k < qp
    · have hlen3 : (x ++ List.ofFn y ++ List.ofFn c).length = qp := by
        simp only [List.length_append, List.length_ofFn, n, w, r, qp]
      rw [hX0_read, hX0_read]
      dsimp only
      rw [List.getD_append (x ++ List.ofFn y ++ List.ofFn c) [bp] _ _ (by rw [hlen3]; exact hkl),
        List.getD_append (x ++ List.ofFn y ++ List.ofFn c) [bp'] _ _ (by rw [hlen3]; exact hkl)]
    · rw [hX0_ge y c bp k (by omega), hX0_ge y c bp' k (by omega)]
  · dsimp only [S2]
    rw [classicalRun_map_shift hbm hgs2_cl, classicalRun_map_shift hbm hgs2_cl,
      (maStage1_frameCodes x hbm hfr y c bp).2, (maStage1_frameCodes x hbm hfr y c bp').2]
    by_cases hkW : k < W
    · have hk_eq : (⟨k, hkW⟩ : Fin W) = blockEmb o hbm ⟨k - o, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [readBit_of_lt _ hkW, readBit_of_lt _ hkW, hk_eq, glue_apply_emb, glue_apply_emb]
    · rw [readBit_of_le _ (not_lt.mp hkW), readBit_of_le _ (not_lt.mp hkW)]

/-- Stage 3 (`maStoqEntangle o qp qz`): writes `(!readBit S2 o) && readBit S2 qp` into wire `qz`
when `readBit S2 qz = false`, leaving all other wires unchanged. -/
private theorem readBit_maStoqEntangle {W o qp qz : ℕ} (ho : o < W) (hqz : qz < W)
    (hne_o_qz : o ≠ qz) (hne_o_qp : o ≠ qp) (S2 : Fin W → Bool) (hS2_qz : readBit S2 qz = false)
    (k : ℕ) :
    readBit (classicalRun (maStoqEntangle o qp qz) S2) k =
      if k = qz then ((!readBit S2 o) && readBit S2 qp) else readBit S2 k := by
  simp only [maStoqEntangle, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    List.all_nil, List.all_cons, Bool.and_true, ho, hqz, and_true]
  by_cases hkz : k = qz
  · subst hkz
    simp only [↓reduceIte, hne_o_qz.symm, decide_false, Bool.xor_false, decide_true,
      Bool.true_and, hne_o_qp.symm, hS2_qz, Bool.false_xor, Bool.xor_true]
  · by_cases hko : k = o
    · subst hko
      simp only [hkz, ↓reduceIte, decide_true, Bool.xor_true, decide_false, Bool.false_and,
        Bool.xor_false, Bool.not_not]
    · simp only [hkz, hko, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]

/-- Reading wire `qp` after `swapCodes qp` returns wire `0`. -/
private theorem readBit_swapCodes_self {W qp : ℕ} (hW : 0 < W) (hqp0 : qp ≠ 0) (hqp : qp < W)
    (S : Fin W → Bool) :
    readBit (classicalRun (swapCodes qp) S) qp = readBit S 0 := by
  simp only [swapCodes, swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    List.all_cons, List.all_nil, Bool.and_true, hW, hqp, and_true, hqp0,
    decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.xor_false]
  cases readBit S 0 <;> cases readBit S qp <;> rfl

/-- Stage 3 (`maStoqEntangle`): bit-readout formula after entangling `qp` with `qz` on rejection. -/
private theorem maStage3_entangle_readBit
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      (circuits (delimit x ++ w).length).eval Circuits.Boolean.interpretation
        (fun i => (delimit x ++ w)[i]) 0 = f w)
    (y : Fin (q.eval x.length) → Bool) (c : Fin (p.eval x.length) → Bool) (bp : Bool) (k : ℕ) :
    let n := x.length
    let w := q.eval n
    let r := p.eval n
    let qp := n + w + r
    let qz := qp + 1
    let o := qp + 2
    let W := (ofMACircuits circuits hcode q p).width n
    let S2 := classicalRun ((UniformCircuitFamily.ofBooleanCircuits circuits hcode).gates
        (2 * n + 1 + (w + r)) |>.map (GateCode.shift o))
      (classicalRun (NPVerifier.frameCodes n (w + r) o) (maX0 W x (y, c, bp)))
    readBit (classicalRun (maStoqEntangle o qp qz) S2) k =
      if k = qz then ((!f (List.ofFn y ++ List.ofFn c)) && bp) else readBit S2 k := by
  intro n w r qp qz o W S2
  have hwn : q.eval n = q.eval x.length := rfl
  have hrn : p.eval n = p.eval x.length := rfl
  have ho_lt : o < W := by
    have := (UniformCircuitFamily.ofBooleanCircuits circuits hcode).width_pos (2 * n + 1 + (w + r))
    have hW_eq : W =
        o + (UniformCircuitFamily.ofBooleanCircuits circuits hcode).width (2 * n + 1 + (w + r)) :=
      rfl
    omega
  obtain ⟨_, hX0_qp, hX0_ge, _, _, _⟩ :=
    maX0_props (W := W) (w := w) (r := r) x ((ofMACircuits circuits hcode q p).layout_le n)
  obtain ⟨hS2_lt, hS2_o, _⟩ := maStage2_circuit circuits hcode q p x f hf
  rw [readBit_maStoqEntangle ho_lt (by omega) (by omega) (by omega) _
    (by rw [hS2_lt y c bp qz (by omega), hX0_ge _ _ _ _ le_rfl]), hS2_o,
    hS2_lt y c bp qp (by omega), hX0_qp]

/-- Stage 4 (`maStoqSwapIfPos qp`): readout of wires `0` and `qz`, plus `flipQ0` action when
`f(y ++ c) = true`. -/
private theorem maStage4_true_facts
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      (circuits (delimit x ++ w).length).eval Circuits.Boolean.interpretation
        (fun i => (delimit x ++ w)[i]) 0 = f w) :
    let V := ofMACircuits circuits hcode q p
    let n := x.length
    let w := q.eval n
    let r := p.eval n
    let qp := n + w + r
    let qz := qp + 1
    let W := V.width n
    let Y0 (ycb : (Fin w → Bool) × (Fin r → Bool) × Bool) :=
      classicalRun (V.gates n) (maX0 W x ycb)
    (∀ y c bp, readBit (Y0 (y, c, bp)) 0 = bp) ∧
    (∀ y c bp, readBit (Y0 (y, c, bp)) qz = ((!f (List.ofFn y ++ List.ofFn c)) && bp)) ∧
    (∀ y c bp, f (List.ofFn y ++ List.ofFn c) = true →
      flipQ0 (V.width_pos n) (Y0 (y, c, bp)) = Y0 (y, c, !bp)) := by
  intro V n w r qp qz W Y0
  have hwn : q.eval n = q.eval x.length := rfl
  have hrn : p.eval n = p.eval x.length := rfl
  have hqz_eq : qz = x.length + q.eval x.length + p.eval x.length + 1 := rfl
  have hW : 0 < W := V.width_pos n
  have hlayout : n + w + (r + 1) ≤ W := V.layout_le n
  have hgates : V.gates n =
      maStoqGates (UniformCircuitFamily.ofBooleanCircuits circuits hcode) q p n := rfl
  obtain ⟨_, hX0_qp, _, _, _, _⟩ := maX0_props (W := W) (w := w) (r := r) x hlayout
  obtain ⟨hS2_lt, _, hS2_indep⟩ := maStage2_circuit circuits hcode q p x f hf
  have hX3 := maStage3_entangle_readBit circuits hcode q p x f hf
  have hY0_q0 (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
      readBit (Y0 (y, c, bp)) 0 = bp := by
    simp only [Y0, hgates, maStoqGates, classicalRun_append, maStoqSwapIfPos]
    split_ifs with h0
    · rw [classicalRun_nil, hX3, ite_eq_right (by omega), hS2_lt y c bp 0 (by omega), ← h0, hX0_qp]
    · rw [readBit_classicalRun_swapCodes (Nat.pos_of_ne_zero h0) (by omega), hX3,
        ite_eq_right (by omega), hS2_lt y c bp qp (by omega), hX0_qp]
  have hY0_qz (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
      readBit (Y0 (y, c, bp)) qz = ((!f (List.ofFn y ++ List.ofFn c)) && bp) := by
    simp only [Y0, hgates, maStoqGates, classicalRun_append, maStoqSwapIfPos]
    split_ifs with h0
    · rw [classicalRun_nil, hX3, ite_eq_left rfl]
    · rw [swapCodes, readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega), hX3,
        ite_eq_left rfl]
  refine ⟨hY0_q0, hY0_qz, fun y c bp hft => funext_readBit fun k => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [readBit_of_lt _ hW, show flipQ0 hW (Y0 (y, c, bp)) ⟨0, hW⟩ = !(Y0 (y, c, bp) ⟨0, hW⟩) by
        simp [flipQ0], ← readBit_fin (Y0 (y, c, bp)), hY0_q0, hY0_q0]
  · rw [readBit_flipQ0_of_ne hW _ hk0]
    simp only [Y0, hgates, maStoqGates, classicalRun_append, maStoqSwapIfPos]
    split_ifs with hqp0
    · rw [classicalRun_nil, classicalRun_nil, hX3, hX3]
      by_cases hkz : k = qz
      · simp [hkz, hqz_eq, hft]
      · simp only [← hqz_eq, hkz, ↓reduceIte]
        exact hS2_indep y c bp (!bp) k (by omega)
    · by_cases hkqp : k = qp
      · subst hkqp
        rw [readBit_swapCodes_self hW hqp0 (by omega), readBit_swapCodes_self hW hqp0 (by omega),
          hX3, hX3, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hS2_indep y c bp (!bp) 0 (by omega)
      · rw [swapCodes, readBit_classicalRun_swapWireCodes_of_ne hk0 hkqp,
          readBit_classicalRun_swapWireCodes_of_ne hk0 hkqp, hX3, hX3]
        by_cases hkz : k = qz
        · simp [hkz, hqz_eq, hft]
        · simp only [← hqz_eq, hkz, ↓reduceIte]
          exact hS2_indep y c bp (!bp) k hkqp

/-- Recovering initial input bits `k < qp` from the post-Stage-4 string `Y0`. -/
private theorem maStage4_recover_lt
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      (circuits (delimit x ++ w).length).eval Circuits.Boolean.interpretation
        (fun i => (delimit x ++ w)[i]) 0 = f w)
    (y : Fin (q.eval x.length) → Bool) (c : Fin (p.eval x.length) → Bool) (bp : Bool)
    (k : ℕ) (hk : k < x.length + q.eval x.length + p.eval x.length) :
    let V := ofMACircuits circuits hcode q p
    let qp := x.length + q.eval x.length + p.eval x.length
    let Y0 := classicalRun (V.gates x.length) (maX0 (V.width x.length) x (y, c, bp))
    readBit (maX0 (V.width x.length) x (y, c, bp)) k =
      if k = 0 then readBit Y0 qp else readBit Y0 k := by
  intro V qp Y0
  have hW : 0 < V.width x.length := V.width_pos x.length
  have hlayout : x.length + q.eval x.length + (p.eval x.length + 1) ≤ V.width x.length :=
    V.layout_le x.length
  have hgates : V.gates x.length =
      maStoqGates (UniformCircuitFamily.ofBooleanCircuits circuits hcode) q p x.length := rfl
  have hqp_pos : qp ≠ 0 := by omega
  obtain ⟨hS2_lt, _, _⟩ := maStage2_circuit circuits hcode q p x f hf
  have hX3 := maStage3_entangle_readBit circuits hcode q p x f hf
  simp only [Y0, hgates, maStoqGates, classicalRun_append, maStoqSwapIfPos,
    show x.length + q.eval x.length + p.eval x.length ≠ 0 from hqp_pos, ↓reduceIte]
  split_ifs with hk0
  · subst hk0
    rw [readBit_swapCodes_self hW hqp_pos (by omega), hX3,
      ite_eq_right (by omega), hS2_lt y c bp 0 (by omega)]
  · rw [swapCodes, readBit_classicalRun_swapWireCodes_of_ne hk0 (by omega), hX3,
      ite_eq_right (by omega), hS2_lt y c bp k (by omega)]

/-- Stage 4 disjoinment: when `f(y ++ c) = false`, flipping qubit `0` leaves the image of `Y0`. -/
private theorem maStage4_flip_ne_of_false
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      (circuits (delimit x ++ w).length).eval Circuits.Boolean.interpretation
        (fun i => (delimit x ++ w)[i]) 0 = f w)
    (y y' : Fin (q.eval x.length) → Bool) (c c' : Fin (p.eval x.length) → Bool) (bp bp' : Bool)
    (hff : f (List.ofFn y ++ List.ofFn c) = false) :
    let V := ofMACircuits circuits hcode q p
    flipQ0 (V.width_pos x.length)
        (classicalRun (V.gates x.length) (maX0 (V.width x.length) x (y, c, bp))) ≠
      classicalRun (V.gates x.length) (maX0 (V.width x.length) x (y', c', bp')) := by
  intro V heq
  let n := x.length
  let w := q.eval n
  let r := p.eval n
  have hwn : q.eval n = q.eval x.length := rfl
  have hrn : p.eval n = p.eval x.length := rfl
  let qp := n + w + r
  let qz := qp + 1
  let W := V.width n
  have hW : 0 < W := V.width_pos n
  obtain ⟨_, _, _, hX0_y, hX0_c, _⟩ := maX0_props (W := W) (w := w) (r := r) x (V.layout_le n)
  obtain ⟨hY0_q0, hY0_qz, _⟩ := maStage4_true_facts circuits hcode q p x f hf
  let Y0 (ycb : (Fin w → Bool) × (Fin r → Bool) × Bool) := classicalRun (V.gates n) (maX0 W x ycb)
  have hbp' : bp' = !bp := by
    have h0 := congrArg (fun z => readBit z 0) heq
    rw [readBit_of_lt _ hW, show flipQ0 hW (Y0 (y, c, bp)) ⟨0, hW⟩ = !(Y0 (y, c, bp) ⟨0, hW⟩) by
        simp [flipQ0], ← readBit_fin (Y0 (y, c, bp)), hY0_q0, hY0_q0] at h0
    exact h0.symm
  have hne0 (k : ℕ) (hk : k ≠ 0) : readBit (Y0 (y, c, bp)) k = readBit (Y0 (y', c', bp')) k := by
    have h1 := congrArg (fun z => readBit z k) heq
    rwa [readBit_flipQ0_of_ne hW _ hk] at h1
  have hyc : y = y' ∧ c = c' := by
    have hXeq (k : ℕ) (hk : k < qp) :
        readBit (maX0 W x (y, c, bp)) k = readBit (maX0 W x (y', c', bp')) k := by
      rw [maStage4_recover_lt circuits hcode q p x f hf y c bp k hk,
        maStage4_recover_lt circuits hcode q p x f hf y' c' bp' k hk]
      split_ifs with hk0
      · exact hne0 qp (by omega)
      · exact hne0 k hk0
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have hi : i.val < w := i.isLt
      have h1 := hXeq (n + i.val) (by omega)
      rwa [hX0_y, hX0_y] at h1
    · have hj : j.val < r := j.isLt
      have h1 := hXeq (n + w + j.val) (by omega)
      rwa [hX0_c, hX0_c] at h1
  rcases hyc with ⟨rfl, rfl⟩
  have hqz := hne0 qz (by omega)
  rw [hY0_qz, hY0_qz, hff, hbp'] at hqz
  cases bp <;> simp at hqz

/-- Pointwise amplitudes of `(ofMACircuits ...).finalClassicalState x ψ` on `Y0` and off-image. -/
private theorem maFinalState_apply
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (ψ : Qubits (q.eval x.length)) :
    let V := ofMACircuits circuits hcode q p
    let W := V.width x.length
    let r := p.eval x.length
    let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let Y0 (ycb : (Fin (q.eval x.length) → Bool) × (Fin r → Bool) × Bool) :=
      classicalRun (V.gates x.length) (maX0 W x ycb)
    Function.Injective Y0 ∧
    (∀ ycb, (V.finalClassicalState x ψ).ofLp (Y0 ycb) = ψ.ofLp ycb.fst * s ^ (r + 1)) ∧
    (∀ z, (∀ ycb, z ≠ Y0 ycb) → (V.finalClassicalState x ψ).ofLp z = 0) := by
  intro V W r s Y0
  let n := x.length; let w := q.eval n
  obtain ⟨_, _, _, _, _, hX0_inj⟩ := maX0_props (W := W) (w := w) (r := r) x (V.layout_le n)
  have hY0_inj : Function.Injective Y0 := fun a b hab => by
    have := congrArg (classicalUnrun (V.gates n)) hab
    rw [classicalUnrun_classicalRun (V.isClassical n),
      classicalUnrun_classicalRun (V.isClassical n)] at this
    exact hX0_inj this
  have hphi_eq :
      V.finalClassicalState x ψ =
        ∑ ycb : (Fin w → Bool) × (Fin r → Bool) × Bool,
          (ψ.ofLp ycb.fst * s ^ (r + 1)) • ket (Y0 ycb) := by
    change Circuit.eval (Circuit.ofCodes W (V.gates n)) (V.plusInitState x ψ) = _
    rw [V.plusInitState_eq_sum x ψ, map_sum, Fintype.sum_prod_type]
    change ∑ y : Fin w → Bool,
        (Circuit.eval (Circuit.ofCodes W (V.gates n)))
          (∑ rc : Fin (r + 1) → Bool,
            (ψ.ofLp y * s ^ (r + 1)) • ket (inputState W (x ++ List.ofFn y ++ List.ofFn rc))) =
      ∑ y : Fin w → Bool, ∑ cb : (Fin r → Bool) × Bool,
        (ψ.ofLp y * s ^ (r + 1)) • ket (Y0 (y, cb.fst, cb.snd))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum]
    let eSnoc : (Fin r → Bool) × Bool ≃ (Fin (r + 1) → Bool) :=
      (Equiv.prodComm (Fin r → Bool) Bool).trans (Fin.snocEquiv (fun _ : Fin (r + 1) => Bool))
    rw [← eSnoc.sum_comp]
    refine Finset.sum_congr rfl fun cb _ => ?_
    rw [map_smul, Circuit.eval_ofCodes_ket (V.isClassical n)]
    congr 2
    have hsnoc : List.ofFn (eSnoc cb) = List.ofFn cb.fst ++ [cb.snd] := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [eSnoc, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
        List.getElem_ofFn, Fin.snoc, List.getElem_append, List.length_ofFn, List.getElem_singleton]
      split_ifs <;> rfl
    simp only [Y0, maX0, hsnoc, List.append_assoc, n]
  have hphi_apply (z : Fin W → Bool) :
      (V.finalClassicalState x ψ).ofLp z =
        ∑ ycb : (Fin w → Bool) × (Fin r → Bool) × Bool,
          if z = Y0 ycb then ψ.ofLp ycb.fst * s ^ (r + 1) else 0 := by
    rw [hphi_eq, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  refine ⟨hY0_inj, fun ycb => ?_, fun z hz => ?_⟩
  · rw [hphi_apply, Finset.sum_eq_single ycb]
    · simp only [↓reduceIte]
    · intro ycb' _ hne
      simp [show Y0 ycb ≠ Y0 ycb' from fun h => hne (hY0_inj h).symm]
    · intro h; exact absurd (Finset.mem_univ ycb) h
  · rw [hphi_apply]
    exact Finset.sum_eq_zero fun ycb _ => by simp [hz ycb]

/-- Exact acceptance probability of `ofMACircuits`: `(1 + p_MA) / 2` averaged over the witness
amplitudes `|ψ_y|²`. -/
private theorem acceptProb_ofMACircuits
    (circuits : (m : ℕ) → Circuits.Circuit Circuits.Boolean.signature m 1)
    (hcode : ComputableInPolyTime (fun m => (circuits m).code) encUnary Circuits.Boolean.encCode)
    (q p : Polynomial ℕ) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      (circuits (delimit x ++ w).length).eval Circuits.Boolean.interpretation
        (fun i => (delimit x ++ w)[i]) 0 = f w)
    (ψ : Qubits (q.eval x.length)) :
    (ofMACircuits circuits hcode q p).acceptProb x ψ =
      (1 / 2 : ℝ) * ‖ψ‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ y : Fin (q.eval x.length) → Bool,
          ‖ψ.ofLp y‖ ^ 2 *
            (((univ.filter fun c : Fin (p.eval x.length) → Bool =>
                f (List.ofFn y ++ List.ofFn c) = true).card : ℝ) / 2 ^ p.eval x.length) := by
  let V := ofMACircuits circuits hcode q p
  let n := x.length; let w := q.eval n; let r := p.eval n; let W := V.width n
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let Y0 (ycb : (Fin w → Bool) × (Fin r → Bool) × Bool) := classicalRun (V.gates n) (maX0 W x ycb)
  obtain ⟨hY0_inj, hphi_Y0, hphi_not_mem⟩ := maFinalState_apply circuits hcode q p x ψ
  obtain ⟨_, _, hY0_flip_true⟩ := maStage4_true_facts circuits hcode q p x f hf
  rw [V.acceptProb_eq_sum_pairs x ψ]
  congr 1; congr 1
  have hsum_img :
      ∑ z : Fin W → Bool,
          (star ((V.finalClassicalState x ψ).ofLp z) *
            (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos n) z)).re =
      ∑ ycb : (Fin w → Bool) × (Fin r → Bool) × Bool,
          (star ((V.finalClassicalState x ψ).ofLp (Y0 ycb)) *
            (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos n) (Y0 ycb))).re := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image Y0 Finset.univ))]
    · exact Finset.sum_image fun a _ b _ h => hY0_inj h
    · intro z _ hz
      have hnot : ∀ ycb, z ≠ Y0 ycb := fun ycb heq =>
        hz (Finset.mem_image.mpr ⟨ycb, Finset.mem_univ _, heq.symm⟩)
      rw [hphi_not_mem z hnot, star_zero, zero_mul, Complex.zero_re]
  change ∑ z : Fin W → Bool,
      (star ((V.finalClassicalState x ψ).ofLp z) *
        (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos n) z)).re = _
  rw [hsum_img, Fintype.sum_prod_type]
  have hs_sq : ‖s ^ (r + 1)‖ ^ 2 = (1 / 2 : ℝ) * (1 / 2 ^ r) := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow, pow_succ]
    field_simp
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner (c : Fin r → Bool) :
      ∑ bp : Bool,
          (star ((V.finalClassicalState x ψ).ofLp (Y0 (y, c, bp))) *
            (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos n) (Y0 (y, c, bp)))).re =
        if f (List.ofFn y ++ List.ofFn c) = true then ‖ψ.ofLp y‖ ^ 2 * (1 / 2 ^ r) else 0 := by
    cases hf_val : f (List.ofFn y ++ List.ofFn c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun bp _ => ?_
      have h0 : (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos n) (Y0 (y, c, bp))) = 0 :=
        hphi_not_mem _ fun ⟨y', c', bp'⟩ =>
          maStage4_flip_ne_of_false circuits hcode q p x f hf y y' c c' bp bp' hf_val
      rw [h0, mul_zero, Complex.zero_re]
    · simp only [↓reduceIte]
      have hterm_bp (bp : Bool) :
          (star ((V.finalClassicalState x ψ).ofLp (Y0 (y, c, bp))) *
            (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos n) (Y0 (y, c, bp)))).re =
          ‖ψ.ofLp y‖ ^ 2 * ((1 / 2 : ℝ) * (1 / 2 ^ r)) := by
        rw [hY0_flip_true y c bp hf_val, hphi_Y0, hphi_Y0, mul_comm, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_mul, mul_pow, hs_sq]
      rw [Fintype.sum_bool, hterm_bp false, hterm_bp true]
      ring
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

end MASimulation

/-- **Promise Merlin–Arthur simulation in `PromiseStoqMA`** ([BravyiBessenTerhal2006]): compiling a
classical Merlin–Arthur verifier `(q, p, V)` for a promise problem `Q` into a reversible classical
circuit, preparing Arthur's random bits and an extra `|+⟩` ancilla `q_plus`, and entangling `q_plus`
with a fresh `|0⟩` ancilla whenever the classical verifier rejects maps acceptance probability
`p_MA` to `(1 + p_MA) / 2`, sending `(2 / 3, 1 / 3)` to `(5 / 6, 2 / 3) = (3 / 4 ± 1 / 12)`. -/
theorem mem_PromiseStoqMA_of_merlinArthurVerifier {enc : α ↪ List Bool}
    {q p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    {Q : PromiseProblem α}
    (hQ : ∀ a,
      (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
        BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a true) ∧
      (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
        BoundedErrorAt enc p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)) :
    Q ∈ PromiseStoqMA enc := by
  obtain ⟨circuits, hcode, hcorrect⟩ := CircuitValue.exists_uniformCircuits hV
  refine ⟨ofMACircuits circuits hcode q p, Polynomial.C 2,
    fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hQ a).1 ha
    let ψy : Qubits (q.eval (enc a).length) := ket y
    refine ⟨ψy, norm_ket _, ?_⟩
    have hprob := acceptProb_ofMACircuits circuits hcode q p (enc a) (fun w => V (a, w))
      (fun w _ => hcorrect (a, w)) ψy
    have hket_sum :
        ∑ y' : Fin (q.eval (enc a).length) → Bool, ‖ψy.ofLp y'‖ ^ 2 *
            (((univ.filter fun c : Fin (p.eval (enc a).length) → Bool =>
                V (a, List.ofFn y' ++ List.ofFn c) = true).card : ℝ) /
              2 ^ p.eval (enc a).length) =
          ((univ.filter fun c : Fin (p.eval (enc a).length) → Bool =>
              V (a, List.ofFn y ++ List.ofFn c) = true).card : ℝ) / 2 ^ p.eval (enc a).length := by
      rw [Finset.sum_eq_single y (fun y' _ hne => by simp [ψy, hne]) (by simp)]
      simp [ψy]
    have h23 : (2 / 3 : ℝ) ≤
        ((univ.filter fun c : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn y ++ List.ofFn c) = true).card : ℝ) / 2 ^ p.eval (enc a).length := by
      rw [le_div_iff₀ (by positivity)]
      cast_linarith [hy]
    change (3 / 4 : ℝ) + 1 / (4 * (((Polynomial.C 2).eval (enc a).length : ℕ) + 1 : ℝ)) ≤
      (ofMACircuits circuits hcode q p).acceptProb (enc a) ψy
    rw [hprob, hket_sum, show ‖ψy‖ = 1 from norm_ket y, one_pow, mul_one, Polynomial.eval_C]
    norm_num at h23 ⊢
    linarith
  · let ψ' : Qubits (q.eval (enc a).length) := ψ
    have hψ' : ‖ψ'‖ = 1 := hψ
    have hprob := acceptProb_ofMACircuits circuits hcode q p (enc a) (fun w => V (a, w))
      (fun w _ => hcorrect (a, w)) ψ'
    have h13 (y : Fin (q.eval (enc a).length) → Bool) :
        ((univ.filter fun c : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn y ++ List.ofFn c) = true).card : ℝ) /
          2 ^ p.eval (enc a).length ≤ 1 / 3 := by
      have hsum := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin (p.eval (enc a).length) → Bool)))
        fun c => V (a, List.ofFn y ++ List.ofFn c) = true
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool] at hsum
      have hfalse := (hQ a).2 ha y
      rw [div_le_iff₀ (by positivity)]
      cast_linarith [hfalse, hsum]
    have hsum_le :
        ∑ y : Fin (q.eval (enc a).length) → Bool, ‖ψ'.ofLp y‖ ^ 2 *
            (((univ.filter fun c : Fin (p.eval (enc a).length) → Bool =>
                V (a, List.ofFn y ++ List.ofFn c) = true).card : ℝ) /
              2 ^ p.eval (enc a).length) ≤ 1 / 3 :=
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h13 y) (sq_nonneg _)).trans_eq
        (by rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hψ', one_pow, one_mul])
    change (ofMACircuits circuits hcode q p).acceptProb (enc a) ψ' ≤
      (3 / 4 : ℝ) - 1 / (4 * ((Polynomial.C 2).eval (enc a).length + 1 : ℝ))
    rw [hprob, hψ', one_pow, mul_one, Polynomial.eval_C]
    norm_num at hsum_le ⊢
    linarith

/-- **`MA ⊆ StoqMA`**: every decision problem in `MA` belongs to `StoqMA`. -/
theorem MA_subset_StoqMA {enc : α ↪ List Bool} : MA enc ⊆ StoqMA enc := by
  rintro A ⟨q, p, V, hV, hA⟩
  exact mem_PromiseStoqMA_of_merlinArthurVerifier hV hA

/-- **`promiseClass (MA enc) ⊆ PromiseStoqMA enc`**: every promise problem separated by an `MA`
language belongs to `PromiseStoqMA`. -/
theorem promiseClass_MA_subset_PromiseStoqMA {enc : α ↪ List Bool} :
    promiseClass (MA enc) ⊆ PromiseStoqMA enc := by
  rintro Q ⟨A, ⟨q, p, V, hV, hA⟩, hyes, hno⟩
  refine mem_PromiseStoqMA_of_merlinArthurVerifier hV fun a =>
    ⟨fun ha => (hA a).1 (hyes ha), fun ha => (hA a).2 (Set.disjoint_right.mp hno ha)⟩

/-! ### `StoqMA ⊆ SBP` via trace powers of the stoquastic acceptance operator -/

section SBPSimulation

open UniformStoqVerifierFamily

/-- Run a classical gate-code list on a bit-list register via `pathStep`. -/
private def stoqBitRun (gs : List GateCode) (s : List Bool) : List Bool :=
  (gs.foldl pathStep (s, [], false)).1

/-- Flip bit `0` of a bit-list register. -/
private def stoqFlip0 (s : List Bool) : List Bool :=
  s.set 0 (!s.getD 0 false)

/-- Pad `(x, u, r)` with trailing `false` bits to width `W`. -/
private def stoqReg (W : ℕ) (x u r : List Bool) : List Bool :=
  x ++ u ++ r ++ List.replicate (W - (x.length + u.length + r.length)) false

private theorem stoqBitRun_ofFn {W : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical W gs) (z : Fin W → Bool) :
    stoqBitRun gs (List.ofFn z) = List.ofFn (classicalRun gs z) := by
  unfold stoqBitRun
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨hH, hwf⟩, hrest⟩ := GateCode.IsClassical.cons.mp hgs
    have hstep :
        pathStep (List.ofFn z, [], false) g = (List.ofFn (classicalStep g z), [], false) := by
      rcases g with ⟨isH, t, cs⟩
      simp only at hH
      subst hH
      have ht : t < W := hwf.2.2 t List.mem_cons_self
      simp only [pathStep, Prod.mk.injEq, and_true]
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp only [List.length_set, List.length_ofFn] at hi₁
      rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
      dsimp only [classicalStep]
      rw [dite_eq_left ht]
      by_cases hit : t = i
      · subst hit
        simp only [↓reduceIte, Function.update_self]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi₁, Option.getD_some]
        rfl
      · simp only [hit, ↓reduceIte, Function.update_apply,
          show (⟨i, hi₁⟩ : Fin W) ≠ ⟨t, ht⟩ from fun h => hit (congrArg Fin.val h).symm]
    rw [List.foldl_cons, hstep, classicalRun_cons]
    exact ih hrest (classicalStep g z)

private theorem stoqFlip0_ofFn {W : ℕ} (hW : 0 < W) (z : Fin W → Bool) :
    stoqFlip0 (List.ofFn z) = List.ofFn (flipQ0 hW z) := by
  unfold stoqFlip0
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [List.length_set, List.length_ofFn] at hi₁
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  dsimp only [flipQ0]
  by_cases hi0 : 0 = i
  · subst hi0
    simp only [↓reduceIte, Function.update_self, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hW, ↓reduceDIte, Option.getD_some]
  · simp only [hi0, ↓reduceIte, Function.update_apply,
      show (⟨i, hi₁⟩ : Fin W) ≠ ⟨0, hW⟩ from fun h => hi0 (congrArg Fin.val h).symm]

private theorem stoqReg_ofFn {W w p : ℕ} {x : List Bool} (hlayout : x.length + w + p ≤ W)
    (u : Fin w → Bool) (r : Fin p → Bool) :
    stoqReg W x (List.ofFn u) (List.ofFn r) =
      List.ofFn (inputState W (x ++ List.ofFn u ++ List.ofFn r)) := by
  have hlen : (x ++ List.ofFn u ++ List.ofFn r).length = x.length + w + p := by
    simp only [List.length_append, List.length_ofFn]
  rw [ofFn_inputState (by rw [hlen]; exact hlayout), hlen]
  simp only [stoqReg, List.length_ofFn]

/-- Scaled `(u, v)`-entry `2^{p + 1} ⟨u | Q_x | v⟩` of the stoquastic acceptance operator, written
as a nonnegative integer sum over pairs of `|+⟩`-ancilla basis strings. -/
private def stoqEntryCount (V : UniformStoqVerifierFamily) (x u v : List Bool) : ℕ :=
  (if u = v then 2 ^ V.plusAncillas x.length else 0) +
    ∑ r : Fin (V.plusAncillas x.length) → Bool,
      ∑ r' : Fin (V.plusAncillas x.length) → Bool,
        if stoqFlip0 (stoqBitRun (V.gates x.length)
            (stoqReg (V.width x.length) x u (List.ofFn r))) =
          stoqBitRun (V.gates x.length)
            (stoqReg (V.width x.length) x v (List.ofFn r'))
        then 1 else 0

/-- Scaled `d`-th power trace `2^{(p + 1) d} tr(Q_x^d)` as a closed-walk sum of `stoqEntryCount`. -/
private def stoqTraceCount (V : UniformStoqVerifierFamily) (x : List Bool) (d : ℕ) : ℕ :=
  ∑ u : Fin (d + 1) → Fin (V.witnessLength x.length) → Bool,
    if u 0 = u (Fin.last d) then
      ∏ i : Fin d, stoqEntryCount V x (List.ofFn (u i.castSucc)) (List.ofFn (u i.succ))
    else 0

/-- `star (√2)⁻¹ * (√2)⁻¹ = 1 / 2` in `ℂ`. -/
private theorem star_inv_sqrt_two_mul_self :
    star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  push_cast
  exact (one_div (2 : ℂ)).symm

/-- Bilinear `X`-basis `|+⟩` overlap after applying `H_0` followed by `NOT_0` and restricting to
`accepting W`. -/
private theorem inner_hadamard_not_zero {W : ℕ} (hW : 0 < W) (φ ψ : Qubits W) :
    inner ℂ
        (restrictOutcomes (accepting W)
          (Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) φ))
        (restrictOutcomes (accepting W)
          (Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) ψ)) =
      (1 / 2 : ℂ) *
        (inner ℂ φ ψ + ∑ y : Fin W → Bool, star (φ.ofLp y) * ψ.ofLp (flipQ0 hW y)) := by
  have hinner_eq : inner ℂ φ ψ = ∑ y : Fin W → Bool, star (φ.ofLp y) * ψ.ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [inner_restrictOutcomes, hinner_eq,
    ← sum_accepting_add_flipQ0 hW (fun y => star (φ.ofLp y) * ψ.ofLp y),
    ← sum_accepting_add_flipQ0 hW (fun y => star (φ.ofLp y) * ψ.ofLp (flipQ0 hW y)),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [eval_hadamard_not_zero_accepting hW φ hy, eval_hadamard_not_zero_accepting hW ψ hy,
    flipQ0_involutive hW y, star_mul, mul_comm (star _), mul_mul_mul_comm,
    star_inv_sqrt_two_mul_self, star_add]
  ring

/-- Action of `finalClassicalState` on a computational-basis witness `|z⟩`. -/
private theorem finalClassicalState_ket (V : UniformStoqVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    V.finalClassicalState x (ket z) =
      ∑ r : Fin (V.plusAncillas x.length) → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ V.plusAncillas x.length •
          ket (classicalRun (V.gates x.length)
            (inputState (V.width x.length) (x ++ List.ofFn z ++ List.ofFn r))) := by
  rw [finalClassicalState, V.plusInitState_eq_sum x (ket z),
    Finset.sum_eq_single z (fun z' _ hne => by simp [ket_apply, hne])
      (fun h => absurd (Finset.mem_univ z) h)]
  simp only [ket_apply, ↓reduceIte, one_mul, map_sum, map_smul,
    Circuit.eval_ofCodes_ket (V.isClassical x.length)]

/-- Exact formula for `⟨u | Q_x | v⟩` of a stoquastic verifier as `stoqEntryCount / 2^{p + 1}`. -/
private theorem inner_ket_stoqAcceptOp_ket (V : UniformStoqVerifierFamily) (x : List Bool)
    (u v : Fin (V.witnessLength x.length) → Bool) :
    inner ℂ (ket u) (V.toUniformVerifierFamily.acceptOp x (ket v)) =
      (stoqEntryCount V x (List.ofFn u) (List.ofFn v) : ℂ) /
        (2 : ℂ) ^ (V.plusAncillas x.length + 1) := by
  let n := x.length
  let p := V.plusAncillas n
  let W := V.width n
  have hW : 0 < W := V.width_pos n
  have hlayout : n + V.witnessLength n + p ≤ W := V.layout_le n
  let φu : Qubits W := V.finalClassicalState x (ket u)
  let φv : Qubits W := V.finalClassicalState x (ket v)
  have hinner :
      inner ℂ (ket u) (V.toUniformVerifierFamily.acceptOp x (ket v)) =
        (1 / 2 : ℂ) *
          (inner ℂ φu φv + ∑ y : Fin W → Bool, star (φu.ofLp y) * φv.ofLp (flipQ0 hW y)) := by
    refine (V.toUniformVerifierFamily.inner_acceptOp x (ket u) (ket v)).trans ?_
    rw [UniformVerifierFamily.acceptMap_apply, UniformVerifierFamily.acceptMap_apply,
      show V.toUniformVerifierFamily.gates n =
        hadamardCodes (n + V.witnessLength n) p ++ V.gates n ++ [⟨true, 0, []⟩, ⟨false, 0, []⟩]
        from rfl]
    simp_rw [Circuit.ofCodes_append, Circuit.eval_append]
    exact inner_hadamard_not_zero hW φu φv
  have hdiag : inner ℂ φu φv = if u = v then (1 : ℂ) else 0 := by
    simp only [φu, φv, finalClassicalState, plusInitState, LinearIsometryEquiv.inner_map_map,
      LinearIsometry.inner_map_map]
    simp [ket, EuclideanSpace.inner_single_left]
  have hcross :
      ∑ y : Fin W → Bool, star (φu.ofLp y) * φv.ofLp (flipQ0 hW y) =
        ((2 : ℂ) ^ p)⁻¹ *
          ∑ r : Fin p → Bool, ∑ r' : Fin p → Bool,
            if stoqFlip0 (stoqBitRun (V.gates n)
                (stoqReg W x (List.ofFn u) (List.ofFn r))) =
              stoqBitRun (V.gates n) (stoqReg W x (List.ofFn v) (List.ofFn r'))
            then (1 : ℂ) else 0 := by
    have hpow_half :
        star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p =
          ((2 : ℂ) ^ p)⁻¹ := by
      rw [star_pow, ← mul_pow, star_inv_sqrt_two_mul_self, one_div, inv_pow]
    simp_rw [φu, φv, finalClassicalState_ket, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, star_sum, star_mul,
      apply_ite star, star_one, star_zero, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [mul_comm (if _ then (1 : ℂ) else 0), mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single
      (classicalRun (V.gates x.length)
        (inputState (V.width x.length) (x ++ List.ofFn u ++ List.ofFn r)))
      (fun y _ hy => by simp only [hy, ↓reduceIte, ite_self])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    refine if_congr ?_ hpow_half rfl
    rw [stoqReg_ofFn hlayout u r, stoqReg_ofFn hlayout v r',
      stoqBitRun_ofFn (V.isClassical n), stoqBitRun_ofFn (V.isClassical n),
      stoqFlip0_ofFn hW, List.ofFn_inj]
  rw [hinner, hdiag, hcross, stoqEntryCount]
  have h2p : (2 : ℂ) ^ p ≠ 0 := by positivity
  push_cast [List.ofFn_inj]
  rw [pow_succ (2 : ℂ) p]
  split_ifs <;> field_simp [h2p] <;> ring

private theorem re_trace_stoqAcceptOp_pow (V : UniformStoqVerifierFamily) (x : List Bool) (d : ℕ) :
    RCLike.re (LinearMap.trace ℂ _ (V.toUniformVerifierFamily.acceptOp x ^ d)) =
      (stoqTraceCount V x d : ℝ) / (2 : ℝ) ^ ((V.plusAncillas x.length + 1) * d) := by
  have htr :
      LinearMap.trace ℂ _ (V.toUniformVerifierFamily.acceptOp x ^ d) =
        (stoqTraceCount V x d : ℂ) / (2 : ℂ) ^ ((V.plusAncillas x.length + 1) * d) := by
    rw [LinearMap.trace_pow_eq_sum (EuclideanSpace.basisFun _ ℂ), stoqTraceCount,
      Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (if u 0 = u (Fin.last d) then _ else _) =
      ((if u 0 = u (Fin.last d) then _ else 0 : ℕ) : ℂ) / _
    split_ifs
    · rw [Nat.cast_prod, pow_mul,
        ← Fin.prod_const d ((2 : ℂ) ^ (V.plusAncillas x.length + 1)), ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
      exact inner_ket_stoqAcceptOp_ket V x _ _
    · simp
  rw [htr]
  simpa using Complex.ofReal_re
    ((stoqTraceCount V x d : ℝ) / (2 : ℝ) ^ ((V.plusAncillas x.length + 1) * d))

private theorem computableInPolyTime_stoqFlip0 {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → List Bool} (hs : ComputableInPolyTime s encIn encBits) :
    ComputableInPolyTime (fun c => stoqFlip0 (s c)) encIn encBits := by
  have hlt : ComputableInPolyTime (fun c => decide (0 < (s c).length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' (.const 0) (ComputableInPolyTime.length_bits_comp hs)
  have hbit : ComputableInPolyTime (fun c => !(s c).getD 0 false) encIn encBool :=
    (ComputableInPolyTime.of_finite Bool.not).comp
      (ComputableInPolyTime.bitsGetDWithInput hs (.const 0) false)
  have hdrop : ComputableInPolyTime (fun c => (s c).drop 1) encIn encBits :=
    ComputableInPolyTime.bitsDropWithInput hs (.const 1)
  refine (ComputableInPolyTime.ite_decide hlt
    (ComputableInPolyTime.bitsCons hbit hdrop) hs).of_enc_eq fun c => congrArg encBits ?_
  unfold stoqFlip0
  cases hsc : s c with
  | nil => simp
  | cons b bs => simp

private theorem stoqEntryCount_mem_SharpP (V : UniformStoqVerifierFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {x u v : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits)
    (hu : ComputableInPolyTime u encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    (fun c => stoqEntryCount V (x c) (u c) (v c)) ∈ SharpP encIn := by
  have _ := V.computableInPolyTime_plusAncillas
  have _ := V.computableInPolyTime_width
  have _ := V.computableInPolyTime_gates
  have hpa : ComputableInPolyTime (fun c => V.plusAncillas (x c).length) encIn encUnary := by
    polytime
  have hdiag : (fun c => if u c = v c then 2 ^ V.plusAncillas (x c).length else 0) ∈ SharpP encIn :=
    mem_SharpP_of_polyTime (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hu hv)
      ((ComputableInPolyTime.const 2).binary_pow' hpa) (.const 0))
  let encPair := encProd (encProd encIn encBits) encBits
  have hx' : ComputableInPolyTime
      (fun q : (γ × List Bool) × List Bool => x q.1.1) encPair encBits :=
    hx.comp (.fst' (.fst _ _))
  have hgs : ComputableInPolyTime (fun q : (γ × List Bool) × List Bool =>
      V.gates (x q.1.1).length) encPair (encList encGateCode) := by polytime
  have hW : ComputableInPolyTime (fun q : (γ × List Bool) × List Bool =>
      V.width (x q.1.1).length) encPair encUnary := by polytime
  have hrun {w r : (γ × List Bool) × List Bool → List Bool}
      (hw : ComputableInPolyTime w encPair encBits)
      (hr : ComputableInPolyTime r encPair encBits) :
      ComputableInPolyTime (fun q =>
        stoqBitRun (V.gates (x q.1.1).length)
          (stoqReg (V.width (x q.1.1).length) (x q.1.1) (w q) (r q))) encPair encBits :=
    (computableInPolyTime_foldl_pathStep hgs
      ((by polytime [stoqReg] : ComputableInPolyTime _ encPair encBits).prod
        ((ComputableInPolyTime.const []).prod (.const false)))).fst'
  have hterm := mem_SharpP_of_polyTime (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq'
      (computableInPolyTime_stoqFlip0 (hrun (hu.comp (.fst' (.fst _ _))) (.snd' (.fst _ _))))
      (hrun (hv.comp (.fst' (.fst _ _))) (.snd _ _)))
    (.const 1) (.const 0))
  exact SharpP.add_mem hdiag
    (SharpP.sum_bits_mem
      (SharpP.sum_bits_mem hterm
        (r := fun q : γ × List Bool => V.plusAncillas (x q.1).length) (hpa.comp (.fst _ _)))
      hpa)

private theorem stoqTraceCount_mem_SharpP {enc : α ↪ List Bool} (V : UniformStoqVerifierFamily)
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    (fun a => stoqTraceCount V (enc a) (d a)) ∈ SharpP enc := by
  have _ := V.computableInPolyTime_witnessLength
  let m : α → ℕ := fun a => V.witnessLength (enc a).length
  have hm : ComputableInPolyTime m enc encUnary := by polytime [m]
  let encStep := encProd (encProd enc encBits) encUnary
  have hblk {j : (α × List Bool) × ℕ → ℕ} (hj : ComputableInPolyTime j encStep encUnary) :
      ComputableInPolyTime
        (fun p => BitString.listBlock (m p.1.1) p.1.2 (j p)) encStep encBits := by
    polytime [BitString.listBlock]
  have hprod := SharpP.prod_range_mem
    (stoqEntryCount_mem_SharpP V (by polytime : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ => enc p.1.1) encStep encBits)
      (hblk (.snd _ _)) (hblk (by polytime : ComputableInPolyTime (fun p => p.2 + 1) _ _)))
    (r := fun q : α × List Bool => d q.1) (by polytime)
  have hsum := SharpP.sum_bits_mem
    (SharpP.ite_mem (by polytime [BitString.listBlock] : ComputableInPolyTime
        (fun q : α × List Bool =>
          decide (BitString.listBlock (m q.1) q.2 0 = BitString.listBlock (m q.1) q.2 (d q.1)))
        (encProd enc encBits) encBool)
      hprod SharpP.zero_mem)
    (r := fun a => (d a + 1) * m a) (by polytime)
  convert hsum using 2 with a
  rw [stoqTraceCount]
  refine (Fintype.sum_equiv BitString.blocksEquiv _ _ fun w => ?_).symm
  have hblock (i : ℕ) (hi : i < d a + 1) :
      BitString.listBlock (m a) (List.ofFn w) i = List.ofFn (BitString.block w ⟨i, hi⟩) :=
    BitString.listBlock_ofFn w ⟨i, hi⟩
  rw [BitString.blocksEquiv_apply]
  refine if_congr ?_ ?_ rfl
  · rw [decide_eq_true_iff, hblock 0 (by omega), hblock (d a) (by omega), List.ofFn_inj]
    rfl
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hblock i (Nat.lt_succ_of_lt i.isLt), hblock (i + 1) (Nat.succ_lt_succ i.isLt)]
    rfl

end SBPSimulation

/-- **`StoqMA ⊆ SBP`**: every decision problem in `StoqMA` belongs to `SBP`
([BravyiBessenTerhal2006]). The acceptance operator `Q_x` of a stoquastic verifier is positive
with matrix entries `stoqEntryCount / 2^{p + 1}` in `#P` (normalized by `2^{p + 1}`), so
polynomial trace powers `tr(Q_x^J)` separate completeness `3 / 4 + 1 / (4 (p(n) + 1))` from
soundness `3 / 4 - 1 / (4 (p(n) + 1))` with a strict factor-two `#P` gap. -/
theorem StoqMA_subset_SBP {enc : α ↪ List Bool} : StoqMA enc ⊆ SBP enc := by
  rintro A ⟨V, p, hV⟩
  have _ := V.computableInPolyTime_witnessLength
  have _ := V.computableInPolyTime_plusAncillas
  let m : α → ℕ := fun a => V.witnessLength (enc a).length
  let pa : α → ℕ := fun a => V.plusAncillas (enc a).length
  let B : α → ℕ := fun a => 3 * p.eval (enc a).length + 2
  let D : α → ℕ := fun a => 4 * (p.eval (enc a).length + 1)
  let J : α → ℕ := fun a => B a * (m a + 2)
  have hJ : ComputableInPolyTime J enc encUnary := by polytime [J, B, m]
  let f : α → ℕ := fun a => D a ^ J a * stoqTraceCount V (enc a) (J a)
  let k : α → ℕ := fun a => ((B a + 1) * 2 ^ (pa a + 1)) ^ J a
  refine ⟨f, SharpP.mul_mem
      (SharpP.pow_mem_polyTime (mem_SharpP_of_polyTime (by polytime [D])) hJ)
      (stoqTraceCount_mem_SharpP V hJ),
    k, by polytime [k, B, pa], fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  all_goals
    have hkr : (k a : ℝ) = ((B a : ℝ) + 1) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by
      push_cast [k]
      rw [mul_pow, ← pow_mul]
    have hfr : (f a : ℝ) = (D a : ℝ) ^ J a * (stoqTraceCount V (enc a) (J a) : ℝ) := by
      simp [f]
  · obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
    set c : ℝ := 3 / 4 + 1 / (4 * ((p.eval (enc a).length : ℕ) + 1 : ℝ))
    have htr := (V.toUniformVerifierFamily.isPositive_acceptOp (enc a)).pow_le_re_trace_pow
      hψ (by positivity) ((V.toUniformVerifierFamily.re_inner_acceptOp (enc a) ψ).symm ▸ hacc) (J a)
    rw [re_trace_stoqAcceptOp_pow, le_div_iff₀ (by positivity)] at htr
    have hBc : (B a : ℝ) + 1 ≤ c * (D a : ℝ) := by
      push_cast [B, D, c]
      field_simp
      linarith
    exact_mod_cast (show (k a : ℝ) ≤ f a from by
      rw [hkr, hfr]
      calc ((B a : ℝ) + 1) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a)
          ≤ (c * D a) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by gcongr
        _ = (D a : ℝ) ^ J a * (c ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a)) := by rw [mul_pow]; ring
        _ ≤ (D a : ℝ) ^ J a * (stoqTraceCount V (enc a) (J a) : ℝ) := by gcongr)
  · set s : ℝ := 3 / 4 - 1 / (4 * ((p.eval (enc a).length : ℕ) + 1 : ℝ))
    have htr := (V.toUniformVerifierFamily.isPositive_acceptOp (enc a)).re_trace_pow_le (s := s)
      (fun ψ hψ => (V.toUniformVerifierFamily.re_inner_acceptOp (enc a) ψ).symm ▸ (hV a).2 ha ψ hψ)
      (J a)
    rw [re_trace_stoqAcceptOp_pow, div_le_iff₀ (by positivity), finrank_euclideanSpace,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at htr
    have htr' : (stoqTraceCount V (enc a) (J a) : ℝ) ≤
        (2 : ℝ) ^ m a * s ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := htr
    have hsD : s * (D a : ℝ) = (B a : ℝ) := by
      push_cast [B, D, s]
      field_simp
      ring
    have hB1 : 1 ≤ B a := by dsimp only [B]; omega
    exact_mod_cast (show (2 : ℝ) * (f a : ℝ) < (k a : ℝ) from by
      rw [hkr, hfr]
      calc (2 : ℝ) * ((D a : ℝ) ^ J a * (stoqTraceCount V (enc a) (J a) : ℝ))
          ≤ (2 : ℝ) * ((D a : ℝ) ^ J a *
              ((2 : ℝ) ^ m a * s ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a))) := by gcongr
        _ = (2 : ℝ) ^ (m a + 1) * (B a : ℝ) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by
              rw [← hsD, mul_pow, pow_succ]; ring
        _ < (2 : ℝ) ^ (m a + 2) * (B a : ℝ) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by
              have hB0 : (0 : ℝ) < B a := by exact_mod_cast hB1
              exact mul_lt_mul_of_pos_right
                (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two (by omega)) (by positivity))
                (by positivity)
        _ ≤ ((B a : ℝ) + 1) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by
              have := Real.two_pow_mul_pow_le hB1 (m a + 1)
              gcongr)

end Cslib.Complexity

end
