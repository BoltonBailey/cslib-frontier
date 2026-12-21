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

/-! ### Local `X`-basis, amplitude-extraction, and `glue` helpers -/

/-- Flip qubit `0` of a `W`-bit basis string (`0 < W`). -/
private def flipQ0 {W : ℕ} (hW : 0 < W) (y : Fin W → Bool) : Fin W → Bool :=
  Function.update y ⟨0, hW⟩ (!y ⟨0, hW⟩)

private theorem flipQ0_involutive {W : ℕ} (hW : 0 < W) : Function.Involutive (flipQ0 hW) :=
  fun y => funext fun j => by by_cases hj : j = ⟨0, hW⟩ <;> simp [flipQ0, hj]

private theorem readBit_flipQ0 {W : ℕ} (hW : 0 < W) (z : Fin W → Bool) (k : ℕ) :
    readBit (flipQ0 hW z) k = if k = 0 then !readBit z 0 else readBit z k := by
  rw [flipQ0, readBit_update, readBit_of_lt z hW]

/-- `star (√2)⁻¹ * (√2)⁻¹ = 1 / 2` in `ℂ`. -/
private theorem star_inv_sqrt_two_mul_self :
    star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv, Complex.ofReal_ofNat, one_div]

private theorem norm_inv_sqrt_two_pow_sq (k : ℕ) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

/-- Amplitude extraction from a sum of distinct computational-basis states `∑ a, c a • |f a⟩`. -/
private theorem sum_smul_ket_ofLp {α : Type*} [Fintype α] {W : ℕ}
    {f : α → Fin W → Bool} (hf : Function.Injective f) (c : α → ℂ) :
    (∀ a, (∑ b, c b • ket (f b)).ofLp (f a) = c a) ∧
    (∀ y, (∀ a, y ≠ f a) → (∑ b, c b • ket (f b)).ofLp y = 0) := by
  have happly (y : Fin W → Bool) :
      (∑ b, c b • ket (f b)).ofLp y = ∑ b, if y = f b then c b else 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  refine ⟨fun a => ?_, fun y hy => ?_⟩
  · rw [happly, Finset.sum_eq_single a
      (fun b _ hne => by simp [show f a ≠ f b from fun h => hne (hf h).symm]) (by simp)]
    simp only [↓reduceIte]
  · rw [happly]
    exact Finset.sum_eq_zero fun b _ => by simp [hy b]

/-- Gluing two disjoint blocks sequentially is injective in the pair of block assignments. -/
private theorem glue_glue_injective {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {W : ℕ}
    {e₁ : ι₁ ↪ Fin W} {e₂ : ι₂ ↪ Fin W} (hdisj : ∀ i j, e₂ j ≠ e₁ i) (x₀ : Fin W → Bool) :
    Function.Injective fun p : (ι₁ → Bool) × (ι₂ → Bool) => glue e₂ p.2 (glue e₁ p.1 x₀) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  obtain rfl : b₁ = b₂ := by simpa using congrArg (· ∘ e₂) h
  refine Prod.ext (funext fun i => ?_) rfl
  simpa only [glue_of_not _ _ _ (hdisj i), glue_apply_emb] using congrFun h (e₁ i)

/-- Amplitude of `H_0 φ` at a basis string `y` with `y 0 = false`. -/
private theorem eval_hadamard_zero_apply_false {W : ℕ} (hW : 0 < W) {gH : PlacedGate W}
    (hgH : toPlacedGate? W ⟨true, 0, []⟩ = some gH) (φ : Qubits W)
    {y : Fin W → Bool} (hy0 : y ⟨0, hW⟩ = false) :
    (gH.eval φ).ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp y + φ.ofLp (flipQ0 hW y)) := by
  have hiff (z : Fin W → Bool) :
      y = Function.update z ⟨0, hW⟩ false ↔ z = y ∨ z = flipQ0 hW y := by
    simp only [funext_iff, flipQ0, Function.update_apply]
    refine ⟨fun h => ?_, fun h j => by rcases h with h | h <;> have := h j <;> grind⟩
    cases hz : z ⟨0, hW⟩
    · exact Or.inl fun j => by have := h j; grind
    · exact Or.inr fun j => by have := h j; grind
  have hne_t (z : Fin W → Bool) : y ≠ Function.update z ⟨0, hW⟩ true := fun h => by
    simpa [hy0] using congrFun h ⟨0, hW⟩
  have hne : y ≠ flipQ0 hW y := fun h => by simpa [flipQ0, hy0] using congrFun h ⟨0, hW⟩
  conv_lhs => rw [← sum_smul_ket φ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    eval_toPlacedGate_hadamard_ket hgH hW, Fintype.sum_bool, WithLp.ofLp_add, Pi.add_apply,
    ket_apply, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul,
    hne_t, mul_zero, zero_add, hiff]
  rw [Finset.sum_eq_add y (flipQ0 hW y) hne (fun z _ hz => by simp [hz.1, hz.2])
    (by simp) (by simp)]
  simp only [true_or, or_true, ↓reduceIte]
  ring

/-- Partitioning a cube sum into accepting strings and their `flipQ0` partners. -/
private theorem sum_accepting_add_flipQ0 {W : ℕ} {M : Type*} [AddCommMonoid M]
    (hW : 0 < W) (f : (Fin W → Bool) → M) :
    ∑ y ∈ accepting W, (f y + f (flipQ0 hW y)) = ∑ y : Fin W → Bool, f y := by
  rw [Finset.sum_add_distrib, ← Finset.sum_add_sum_compl (accepting W)]
  congr 1
  exact Finset.sum_nbij' (flipQ0 hW) (flipQ0 hW)
    (fun y hy => by simp [mem_accepting hW, flipQ0, (mem_accepting hW).mp hy])
    (fun y hy => by
      simp only [Finset.mem_compl, mem_accepting hW, flipQ0, Function.update_self] at hy ⊢
      grind)
    (fun y _ => flipQ0_involutive hW y) (fun y _ => flipQ0_involutive hW y) (fun _ _ => rfl)

/-- Amplitude of `NOT_0 ∘ H_0` on an accepting basis string `y` (`y 0 = true`). -/
private theorem eval_hadamard_not_zero_accepting {W : ℕ} (hW : 0 < W) (φ : Qubits W)
    {y : Fin W → Bool} (hy : y ∈ accepting W) :
    (Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) φ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp y + φ.ofLp (flipQ0 hW y)) := by
  obtain ⟨gH, hgH⟩ : ∃ g, toPlacedGate? W ⟨true, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨hW, rfl⟩)
  obtain ⟨gX, hgX⟩ : ∃ g, toPlacedGate? W ⟨false, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr (by simp [WellFormed, hW]))
  have hgX_apply (χ : Qubits W) (z : Fin W → Bool) :
      (gX.eval χ).ofLp z = χ.ofLp (flipQ0 hW z) :=
    gX.eval_apply_of_involutive (flipQ0_involutive hW) (fun w => by
      simpa only [List.all_nil, Bool.xor_true, flipQ0] using eval_toPlacedGate_ket hgX hW w) χ z
  rw [show Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩] = [gH, gX] by
      simp [Circuit.ofCodes, hgH, hgX],
    Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, hgX_apply,
    eval_hadamard_zero_apply_false hW hgH φ (by simp [flipQ0, (mem_accepting hW).mp hy]),
    flipQ0_involutive hW y, add_comm]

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

/-- Action of `H_0` followed by `NOT_0` on an arbitrary state `φ : Qubits W` measured on qubit `0`
in state `1`: the diagonal real part of `inner_hadamard_not_zero`. -/
private theorem measureProb_hadamard_not_zero {W : ℕ} (hW : 0 < W) (φ : Qubits W) :
    measureProb (Circuit.eval (Circuit.ofCodes W [⟨true, 0, []⟩, ⟨false, 0, []⟩]) φ)
        (accepting W) =
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 + (1 / 2 : ℝ) * ∑ y : Fin W → Bool,
        (star (φ.ofLp y) * φ.ofLp (Function.update y ⟨0, hW⟩ (!y ⟨0, hW⟩))).re := by
  have h := congrArg Complex.re (inner_hadamard_not_zero hW φ φ)
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, Complex.re_ofReal_mul, Complex.add_re, Complex.re_sum, mul_add] at h
  simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, norm_restrictOutcomes_sq,
    flipQ0] using h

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

scoped grind_pattern width_pos => self.width n
scoped grind_pattern layout_le => self.width n

variable (V : UniformStoqVerifierFamily)

/-- The witness qubits `n, …, n + witnessLength n - 1` on inputs of length `n`. -/
@[expose] def witnessQubits (n : ℕ) : Fin (V.witnessLength n) ↪ Fin (V.width n) :=
  blockEmb n (by grind)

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
    have _ := V.computableInPolyTime_witnessLength
    have _ := V.computableInPolyTime_gates
    have _ := computableInPolyTime_hadamardCodes (enc := encUnary)
      (o := fun n => n + V.witnessLength n) (p := V.plusAncillas) (by fun_prop)
      V.computableInPolyTime_plusAncillas
    fun_prop
  le_width n := by grind
  width_pos := V.width_pos
  wellFormed n g hg := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (hg | hg) | rfl | rfl
    · exact wellFormed_hadamardCodes (V.layout_le n) g hg
    · exact (V.isClassical n g hg).2
    · exact ⟨V.width_pos n, rfl⟩
    · simp [GateCode.WellFormed, V.width_pos n]
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le n := by grind

/-- The embedded quantum verifier has the same register width as `V`. -/
@[simp, scoped grind =]
theorem toUniformVerifierFamily_width (n : ℕ) :
    V.toUniformVerifierFamily.width n = V.width n := rfl

/-- The embedded quantum verifier has the same witness length as `V`. -/
@[simp, scoped grind =]
theorem toUniformVerifierFamily_witnessLength (n : ℕ) :
    V.toUniformVerifierFamily.witnessLength n = V.witnessLength n := rfl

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

/-- **Exact `X`-basis measurement formula** for a stoquastic verifier: after preparing the `|+⟩`
ancillas and running the classical reversible permutation `V.gates`, the acceptance probability is
`(1 / 2) ‖ψ‖² + (1 / 2) ∑_y Re (star (φ y) * φ (flip0 y))`. -/
theorem acceptProb_eq_sum_pairs (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ =
      (1 / 2 : ℝ) * ‖ψ‖ ^ 2 + (1 / 2 : ℝ) * ∑ y : Fin (V.width x.length) → Bool,
        (star ((V.finalClassicalState x ψ).ofLp y) *
          (V.finalClassicalState x ψ).ofLp
            (Function.update y ⟨0, V.width_pos x.length⟩
              (!y ⟨0, V.width_pos x.length⟩))).re := by
  have hnorm : ‖V.finalClassicalState x ψ‖ = ‖ψ‖ := by
    rw [finalClassicalState, plusInitState, Circuit.norm_eval, Circuit.norm_eval,
      LinearIsometry.norm_map]
  have hW : 0 < V.toUniformVerifierFamily.width x.length := by grind
  change measureProb
    (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.toUniformVerifierFamily.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
    (accepting (V.width x.length)) = _
  simp only [toUniformVerifierFamily, Circuit.ofCodes_append, Circuit.eval_append]
  rw [measureProb_hadamard_not_zero (by simpa only [toUniformVerifierFamily_width] using hW)]
  exact congrArg (fun r => (1 / 2 : ℝ) * r ^ 2 + _) hnorm

/-- Amplitude expansion of `V.plusInitState x ψ` in the computational basis: each basis string in
the support agrees with `x` on `0, …, n - 1` and is `false` on `n + w + p, …, W - 1`, with
amplitude `ψ_z * (1 / √2)^p`. -/
private theorem plusInitState_eq_sum (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.plusInitState x ψ = ∑ z : Fin (V.witnessLength x.length) → Bool,
      ∑ r : Fin (V.plusAncillas x.length) → Bool,
        (ψ.ofLp z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ V.plusAncillas x.length) •
          ket (inputState (V.width x.length) (x ++ List.ofFn z ++ List.ofFn r)) := by
  have hwp : x.length + V.witnessLength x.length + V.plusAncillas x.length ≤ V.width x.length :=
    V.layout_le x.length
  have hw : x.length + V.witnessLength x.length ≤ V.width x.length := by grind
  rw [plusInitState, witnessQubits, embedState_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, glue_blockEmb_inputState hw x rfl z,
    eval_hadamardCodes_ket hwp _ fun i => by simp [inputState, List.getD_eq_getElem?_getD],
    smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul, glue_blockEmb_inputState hwp _ (by simp) r]

/-- Replacing the witness by `absState ψ` replaces every amplitude of `finalClassicalState` by its
modulus. -/
private theorem finalClassicalState_absState_apply (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) (y : Fin (V.width x.length) → Bool) :
    (V.finalClassicalState x (absState ψ)).ofLp y =
      ((‖(V.finalClassicalState x ψ).ofLp y‖ : ℝ) : ℂ) := by
  simp only [finalClassicalState, Circuit.eval_ofCodes_apply (V.isClassical x.length)]
  set y' := classicalUnrun (V.gates x.length) y
  have hwp := V.layout_le x.length
  have hw : x.length + V.witnessLength x.length ≤ V.width x.length := by grind
  let X : (Fin (V.witnessLength x.length) → Bool) × (Fin (V.plusAncillas x.length) → Bool) →
      Fin (V.width x.length) → Bool :=
    fun zr => inputState (V.width x.length) (x ++ List.ofFn zr.1 ++ List.ofFn zr.2)
  have hXinj : Function.Injective X := by
    have hX (zr) : X zr = glue (blockEmb (x.length + V.witnessLength x.length) hwp) zr.2
        (glue (blockEmb x.length hw) zr.1 (inputState (V.width x.length) x)) := by
      rw [glue_blockEmb_inputState hw x rfl, glue_blockEmb_inputState hwp _ (by simp)]
    simpa only [← hX] using glue_glue_injective
      (e₁ := blockEmb x.length hw) (e₂ := blockEmb (x.length + V.witnessLength x.length) hwp)
      (fun i j => by fin_index [blockEmb_apply_val]) (inputState (V.width x.length) x)
  have hsum (φ : Qubits (V.witnessLength x.length)) :
      V.plusInitState x φ =
        ∑ zr, (φ.ofLp zr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ V.plusAncillas x.length) •
          ket (X zr) := by
    rw [V.plusInitState_eq_sum x φ, Fintype.sum_prod_type]
  by_cases hy : ∃ zr, y' = X zr
  · obtain ⟨zr, hy'⟩ := hy
    rw [hy', hsum (absState ψ), hsum ψ, (sum_smul_ket_ofLp hXinj _).1 zr,
      (sum_smul_ket_ofLp hXinj _).1 zr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    simp only [absState, Complex.ofReal_mul, Complex.ofReal_pow]
  · have hnot : ∀ zr, y' ≠ X zr := fun zr h => hy ⟨zr, h⟩
    rw [hsum (absState ψ), hsum ψ, (sum_smul_ket_ofLp hXinj _).2 y' hnot,
      (sum_smul_ket_ofLp hXinj _).2 y' hnot, norm_zero, Complex.ofReal_zero]

/-- **Nonnegative-witness optimality**: replacing any quantum witness `ψ` by its entrywise modulus
`absState ψ` can only increase the acceptance probability of a stoquastic verifier
([BravyiBessenTerhal2006]). -/
theorem acceptProb_le_absState (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ ≤ V.acceptProb x (absState ψ) := by
  rw [V.acceptProb_eq_sum_pairs x ψ, V.acceptProb_eq_sum_pairs x (absState ψ), norm_absState]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => ?_) (by norm_num))
  simp only [V.finalClassicalState_absState_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans_eq (by simp)

/-- **Stoquastic acceptance floor**: every normalized entrywise nonnegative real witness is
accepted with probability at least `1 / 2` ([BravyiBessenTerhal2006]). -/
theorem acceptProb_ge_half_of_nonneg (x : List Bool) (ψ : Qubits (V.witnessLength x.length))
    (hnn : IsNonnegRealState ψ) (hnorm : ‖ψ‖ = 1) :
    (1 / 2 : ℝ) ≤ V.acceptProb x ψ := by
  have habs : absState ψ = ψ := by
    ext z
    have hψz : ψ.ofLp z = ((ψ.ofLp z).re : ℂ) := Complex.ext rfl (by simp [(hnn z).1])
    simp only [absState]
    rw [hψz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn z).2]
  rw [← habs, V.acceptProb_eq_sum_pairs x (absState ψ), norm_absState, hnorm, one_pow, mul_one]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => ?_))
  simp only [V.finalClassicalState_absState_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

end UniformStoqVerifierFamily

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Finset GateCode Turing.MultiTapeTM
open scoped UniformStoqVerifierFamily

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
    PromiseStoqMAAt c s enc ⊆ PromiseQMAAt c s enc :=
  fun _ ⟨V, hV⟩ => ⟨V.toUniformVerifierFamily, hV⟩

section QMAShiftAndAmplify

/-- Classical post-processing gates implementing the 3-coin affine acceptance shift
`p ↦ 1 / 8 + (1 / 2) p`: on register `0..W-1` (verifier output at qubit `0`), three coin qubits
`W, W+1, W+2`, output ancilla `W+3`, and scratch ancilla `W+4`, sets qubit `0` to
`(y₀ ∧ c₀) ⊕ (¬c₀ ∧ c₁ ∧ c₂)`. -/
private def shiftPostCodes (W : ℕ) : List GateCode :=
  [⟨false, W + 3, [0, W]⟩, ⟨false, W, []⟩, ⟨false, W + 4, [W + 1, W + 2]⟩,
   ⟨false, W + 3, [W, W + 4]⟩] ++ swapCodes (W + 3)

private theorem isClassical_shiftPostCodes {W : ℕ} (hW : 0 < W) :
    GateCode.IsClassical (W + 5) (shiftPostCodes W) := by
  refine GateCode.IsClassical.append.mpr
    ⟨fun g hg => ?_, isClassical_swapCodes (by omega) (by omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [GateCode.WellFormed, hW.ne]⟩

private theorem readBit_classicalRun_shiftPostCodes {W : ℕ} (hW : 0 < W)
    (X : Fin (W + 5) → Bool)
    (h3 : readBit X (W + 3) = false) (h4 : readBit X (W + 4) = false) :
    readBit (classicalRun (shiftPostCodes W) X) 0 =
      ((readBit X 0 && readBit X W) ^^
        (!readBit X W && (readBit X (W + 1) && readBit X (W + 2)))) := by
  unfold shiftPostCodes
  rw [classicalRun_append, readBit_classicalRun_swapCodes (by omega) (by omega)]
  simp [readBit_classicalStep, h3, h4, show W < W + 5 by omega,
    show W + 3 < W + 5 by omega, show W + 4 < W + 5 by omega, Bool.and_comm]

/-- Transform any uniform quantum verifier `V` into a uniform quantum verifier accepting with exact
probability `(1 / 8) ‖ψ‖² + (1 / 2) V.acceptProb x ψ`, shifting `3 / 4 ± δ` to `1 / 2 ± δ / 2`. -/
private def shiftHalfEighth (V : UniformVerifierFamily) : UniformVerifierFamily where
  width n := V.width n + 5
  gates n := V.gates n ++ hadamardCodes (V.width n) 3 ++ shiftPostCodes (V.width n)
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    fun_prop
  computableInPolyTime_gates := by
    have _ := V.computableInPolyTime_width
    have _ := V.computableInPolyTime_gates
    have _ := computableInPolyTime_hadamardCodes (enc := encUnary)
      (o := V.width) (p := fun _ => 3) V.computableInPolyTime_width (.const 3)
    unfold shiftPostCodes swapCodes swapWireCodes
    fun_prop
  le_width n := by have := V.le_width n; omega
  width_pos n := by omega
  wellFormed n g hg := by
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · simpa [GateCode.shift_zero] using
        (V.wellFormed n g hg).shift (o := 0) (N := V.width n + 5) (by omega)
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
  have hle := V.add_witnessLength_le x.length
  rw [embedState_eq_sum _ _ ψ, embedState_eq_sum _ _ ψ, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, embedState_ket, glue_blockEmb_inputState (by omega) x rfl z,
    UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState hle x rfl z]
  congr 2
  ext j
  rw [glue_blockEmb_apply]
  by_cases hj : j.val < V.width x.length
  · simp [hj, inputState]
  · simp only [Nat.zero_le, Nat.zero_add, hj, and_false, ↓reduceDIte, inputState]
    exact List.getD_eq_default _ false (by simp; omega)

/-- Embedding `(y, r)` into the first `W + 3` wires of a `(W + 5)`-qubit register. -/
private noncomputable def shiftEncYR {W : ℕ}
    (yr : (Fin W → Bool) × (Fin 3 → Bool)) : Fin (W + 5) → Bool :=
  glue (blockEmb W (by omega)) yr.2 (glue (blockEmb 0 (by omega)) yr.1 (fun _ => false))

private theorem shiftEncYR_injective (W : ℕ) : Function.Injective (shiftEncYR (W := W)) :=
  glue_glue_injective (fun i j => by fin_index [blockEmb_apply_val]) (fun _ => false)

/-- Pointwise amplitudes after preparing the 3 fresh `|+⟩` coin qubits on wires `W, W+1, W+2`. -/
private theorem shiftHalfEighth_hadamard_norm {W : ℕ} (φ : Qubits W) :
    let ψ₁ := Circuit.eval (Circuit.ofCodes (W + 5) (hadamardCodes W 3))
      (embedState (blockEmb 0 (by omega)) (fun _ => false) φ)
    (∀ yr : (Fin W → Bool) × (Fin 3 → Bool),
      ‖ψ₁.ofLp (shiftEncYR yr)‖ ^ 2 = (1 / 8 : ℝ) * ‖φ.ofLp yr.1‖ ^ 2) ∧
    (∀ X : Fin (W + 5) → Bool, (∀ yr, shiftEncYR yr ≠ X) → ψ₁.ofLp X = 0) := by
  intro ψ₁
  have hψ₁ :
      ψ₁ = ∑ yr : (Fin W → Bool) × (Fin 3 → Bool),
        (φ.ofLp yr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3) • ket (shiftEncYR yr) := by
    dsimp only [ψ₁]
    rw [embedState_eq_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, eval_hadamardCodes_ket (o := W) (p := 3) (by omega) _ (fun i =>
      glue_of_not _ _ _ fun j => by fin_index [blockEmb_apply_val]), smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _
  obtain ⟨himg, hoff⟩ := sum_smul_ket_ofLp (shiftEncYR_injective W)
    (fun yr : (Fin W → Bool) × (Fin 3 → Bool) => φ.ofLp yr.1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3)
  refine ⟨fun yr => ?_, fun X hX => by rw [hψ₁]; exact hoff X fun yr => (hX yr).symm⟩
  rw [hψ₁, himg yr, norm_mul, mul_pow, norm_inv_sqrt_two_pow_sq 3]
  norm_num
  ring

/-- Acceptance criterion of `shiftPostCodes W` on an encoded basis string `shiftEncYR yr`. -/
private theorem shiftPostCodes_accepting_iff {W : ℕ} (hW : 0 < W)
    (yr : (Fin W → Bool) × (Fin 3 → Bool)) :
    classicalRun (shiftPostCodes W) (shiftEncYR yr) ∈ accepting (W + 5) ↔
      ((yr.1 ⟨0, hW⟩ && yr.2 0) ^^ (!yr.2 0 && (yr.2 1 && yr.2 2))) = true := by
  have hbit (k : ℕ) (hk : k < W + 5) :
      readBit (shiftEncYR yr) k =
        if h1 : W ≤ k ∧ k < W + 3 then yr.2 ⟨k - W, by omega⟩
        else if h2 : k < W then yr.1 ⟨k, h2⟩ else false := by
    rw [readBit_of_lt _ hk, shiftEncYR, glue_blockEmb_apply, glue_blockEmb_apply]
    simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  rw [mem_accepting (by omega), ← readBit_fin (classicalRun (shiftPostCodes W) (shiftEncYR yr)),
    show ((⟨0, by omega⟩ : Fin (W + 5)) : ℕ) = 0 from rfl,
    readBit_classicalRun_shiftPostCodes hW (shiftEncYR yr)
      (by rw [hbit (W + 3) (by omega)]; simp) (by rw [hbit (W + 4) (by omega)]; simp)]
  simp only [hbit 0 (by omega), hbit W (by omega), hbit (W + 1) (by omega),
    hbit (W + 2) (by omega), hW, Nat.not_le_of_gt hW, false_and, ↓reduceDIte,
    le_refl, lt_add_iff_pos_right, Nat.reduceLT, Nat.sub_self, Nat.le_add_right,
    Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
  rfl

/-- Averaging the 3-coin shift predicate over `r : Fin 3 → Bool` yields `1/8 + (1/2) · 1_{b}`. -/
private theorem sum_shift_coins (b : Bool) (w : ℝ) :
    (∑ r : Fin 3 → Bool,
        if ((b && r 0) ^^ (!r 0 && (r 1 && r 2))) = true then (1 / 8 : ℝ) * w else 0) =
      (1 / 8 : ℝ) * w + if b = true then (1 / 2 : ℝ) * w else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show (univ.filter fun r : Fin 3 → Bool =>
        ((b && r 0) ^^ (!r 0 && (r 1 && r 2))) = true).card = if b then 5 else 1 by
      cases b <;> decide]
  cases b
  · simp
  · simp only [↓reduceIte, Nat.cast_ofNat]
    ring

private theorem acceptProb_shiftHalfEighth (V : UniformVerifierFamily)
    (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    (shiftHalfEighth V).acceptProb x ψ =
      (1 / 8 : ℝ) * ‖ψ‖ ^ 2 + (1 / 2 : ℝ) * V.acceptProb x ψ := by
  let W := V.width x.length
  have hW : 0 < W := V.width_pos x.length
  let φ : Qubits W :=
    Circuit.eval (Circuit.ofCodes W (V.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState W x) ψ)
  obtain ⟨hψ₁_enc, hψ₁_zero⟩ := shiftHalfEighth_hadamard_norm φ
  have hcodesV : Circuit.ofCodes (W + 5) (V.gates x.length) =
      Circuit.mapWires (blockEmb 0 (by omega)) (Circuit.ofCodes W (V.gates x.length)) := by
    conv_lhs => rw [← List.map_id'' GateCode.shift_zero (V.gates x.length)]
    exact Circuit.ofCodes_map_shift (m := W) (N := W + 5) (by omega) (V.wellFormed x.length)
  dsimp only [UniformVerifierFamily.acceptProb, UniformVerifierFamily.witnessQubits,
    shiftHalfEighth]
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    embedState_shiftHalfEighth_init, hcodesV, Circuit.eval_mapWires_embedState,
    Circuit.measureProb_eval_ofCodes (isClassical_shiftPostCodes hW),
    ← Fintype.sum_of_injective (shiftEncYR (W := W)) (shiftEncYR_injective W) _ _
      (fun X hX => by
        rw [hψ₁_zero X fun yr hyr => hX ⟨yr, hyr⟩]
        simp)
      (fun yr => (if_congr (shiftPostCodes_accepting_iff hW yr) (hψ₁_enc yr) rfl).symm),
    Fintype.sum_prod_type]
  simp_rw [sum_shift_coins, ← mem_accepting hW, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]
  rw [← EuclideanSpace.norm_sq_eq,
    show ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 by rw [Circuit.norm_eval, LinearIsometry.norm_map],
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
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
  have ht1 : (1 : ℝ) ≤ 1 + 2 * δ := by linarith
  have hmom := sum_pow_card_filter_mul_norm_tensorPowerApply_le A T (1 / 2 - δ)
    hA hiso (by linarith) Φ ht1
  rw [sum_norm_tensorPowerApply A hiso Φ] at hmom
  have hpow : (1 + (1 + 2 * δ - 1) * (1 / 2 - δ)) ^ (2 * R) ≤
      (1 + 2 * δ) ^ R * (1 - 2 * δ ^ 2) ^ R := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by nlinarith)
      (by nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 1 - 4 * δ ^ 2 by nlinarith)]) R
  rw [← mul_le_mul_iff_of_pos_left (pow_pos (by linarith : (0 : ℝ) < 1 + 2 * δ) R), ← mul_assoc,
    Finset.mul_sum]
  refine ((Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht1 (Finset.mem_filter.mp hu).2) (sq_nonneg _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      by positivity)).trans (hmom.trans (mul_le_mul_of_nonneg_right hpow
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

private theorem bernoulli_third_bound {δ : ℝ} {R : ℕ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ (R : ℝ) * δ ^ 2) :
    (1 - 2 * δ ^ 2) ^ R ≤ 1 / 3 :=
  (Real.one_sub_pow_le_one_div_one_add_mul (by positivity) (by nlinarith) R).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))

/-- Squared-norm preservation under `BitString.blocksEquiv.symm`. -/
private theorem sum_norm_sq_blocksEquiv_symm {k m : ℕ} (Ψ : Qubits (k * m)) :
    ∑ w : Fin k → Fin m → Bool, ‖(Ψ.ofLp ∘ BitString.blocksEquiv.symm) w‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv BitString.blocksEquiv.symm _ _ fun _ => rfl

/-- Completeness step of half-centered QMA amplification on product witness `ψ^{⊗ 2 R}`. -/
private theorem amplify_halfGap_completeness (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ (r x.length : ℝ) * δ ^ 2)
    {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1) (hacc : 1 / 2 + δ ≤ V.acceptProb x ψ) :
    ∃ Ψ : Qubits ((V.amplify r hr).witnessLength x.length), ‖Ψ‖ = 1 ∧
      2 / 3 ≤ (V.amplify r hr).acceptProb x Ψ := by
  set R := r x.length
  let Ψ : Qubits (2 * R * V.witnessLength x.length) :=
    WithLp.toLp 2 fun Z => ∏ j, ψ.ofLp (BitString.blocksEquiv Z j)
  have hψsum : ∑ w, ‖ψ.ofLp w‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hΨsq : ‖Ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv BitString.blocksEquiv _ (fun w => ∏ j, ‖ψ.ofLp (w j)‖ ^ 2) fun _ => by
      dsimp only [Ψ]
      rw [norm_prod, ← Finset.prod_pow]).trans
      (by rw [← Fintype.sum_pow (fun w => ‖ψ.ofLp w‖ ^ 2), hψsum, one_pow])
  refine ⟨Ψ, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hΨsq, ?_⟩
  let A' : (Fin (V.width x.length) → Bool) → Unit → ℂ := fun v _ => ∑ w, V.amp x v w * ψ.ofLp w
  have hA'_norm : ∑ v, ‖A' v ()‖ ^ 2 = 1 := by simpa only [hψsum] using V.amp_isometry x ψ.ofLp
  have hA'_iso (φ : Unit → ℂ) : ∑ v, ‖∑ b, A' v b * φ b‖ ^ 2 = ∑ b, ‖φ b‖ ^ 2 := by
    simp only [Fintype.sum_unique, norm_mul, mul_pow, ← Finset.sum_mul, hA'_norm, one_mul]
  have hA'_compl (φ : Unit → ℂ) :
      ∑ v ∈ (accepting (V.width x.length))ᶜ, ‖∑ b, A' v b * φ b‖ ^ 2 ≤
        (1 / 2 - δ) * ∑ b, ‖φ b‖ ^ 2 := by
    have hqacc := V.sum_accepting_amp x ψ.ofLp
    have hsplit := Finset.sum_add_sum_compl (accepting (V.width x.length)) (fun v => ‖A' v ()‖ ^ 2)
    simp only [Fintype.sum_unique, norm_mul, mul_pow, ← Finset.sum_mul, WithLp.toLp_ofLp] at hqacc ⊢
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hprod (u : Fin (2 * R) → Fin (V.width x.length) → Bool) :
      tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u =
        tensorPowerApply A' (fun _ => (1 : ℂ)) u := by
    conv_rhs => rw [tensorPowerApply, Fintype.sum_unique, one_mul]
    rw [tensorPowerApply, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (∏ j, ψ.ofLp (BitString.blocksEquiv (BitString.blocksEquiv.symm w) j)) * _ = _
    rw [Equiv.apply_symm_apply, mul_comm, ← Finset.prod_mul_distrib]
  have hbad : ∑ u with (univ.filter fun j => u j ∈ accepting (V.width x.length)).card ≤ R,
      ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2 ≤
      (1 - 2 * δ ^ 2) ^ R := by
    have hcompl := halfSub_tensorPower_le A' (accepting (V.width x.length))ᶜ hA'_compl hA'_iso
      hδ0 hδ (R := R) (fun _ => (1 : ℂ))
    simp only [Fintype.sum_unique, norm_one, one_pow, mul_one, ← hprod] at hcompl
    refine le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun u _ => ?_) fun _ _ => rfl)
      hcompl
    have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
      (fun j => u j ∈ accepting (V.width x.length))
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    simp only [Finset.mem_compl]
    omega
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (univ : Finset (Fin (2 * R) → Fin (V.width x.length) → Bool))
    (fun u => R < (univ.filter fun j => u j ∈ accepting (V.width x.length)).card)
    (fun u => ‖tensorPowerApply (V.amp x) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2)
  rw [sum_norm_tensorPowerApply _ (V.amp_isometry x), sum_norm_sq_blocksEquiv_symm, hΨsq] at hsplit
  simp only [not_lt] at hsplit
  refine le_of_le_of_eq ?_ ((eq_sub_of_add_eq hsplit).symm.trans (V.acceptProb_amplify hr x Ψ).symm)
  linarith [bernoulli_third_bound hδ0 hδ hR]

/-- Soundness step of half-centered QMA amplification against arbitrary entangled witnesses. -/
private theorem amplify_halfGap_soundness (V : UniformVerifierFamily) {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ (r x.length : ℝ) * δ ^ 2)
    (hsound : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ 1 / 2 - δ)
    (Ψ : Qubits ((V.amplify r hr).witnessLength x.length)) (hΨ : ‖Ψ‖ = 1) :
    (V.amplify r hr).acceptProb x Ψ ≤ 1 / 3 := by
  have hA' (φ : (Fin (V.witnessLength x.length) → Bool) → ℂ) :
      ∑ u ∈ accepting (V.width x.length), ‖∑ w, V.amp x u w * φ w‖ ^ 2 ≤
        (1 / 2 - δ) * ∑ w, ‖φ w‖ ^ 2 := by
    rw [V.sum_accepting_amp x φ]
    exact (V.acceptProb_le_mul_norm_sq hsound _).trans_eq (by rw [EuclideanSpace.norm_sq_eq])
  have htail := halfSub_tensorPower_le (V.amp x) (accepting (V.width x.length))
    hA' (V.amp_isometry x) hδ0 hδ (R := r x.length) (Ψ.ofLp ∘ BitString.blocksEquiv.symm)
  have hΨsum : ∑ w, ‖(Ψ.ofLp ∘ BitString.blocksEquiv.symm) w‖ ^ 2 = 1 :=
    (sum_norm_sq_blocksEquiv_symm (k := 2 * r x.length) (m := V.witnessLength x.length) Ψ).trans
      (show ‖Ψ‖ ^ 2 = 1 by rw [hΨ, one_pow])
  rw [hΨsum, mul_one] at htail
  rw [V.acceptProb_amplify]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.le⟩)
    fun _ _ _ => sq_nonneg _).trans (htail.trans (bernoulli_third_bound hδ0 hδ hR))

end QMAShiftAndAmplify

/-- **`PromiseStoqMA ⊆ PromiseQMA (2/3, 1/3)`**: shifting `3 / 4 ± 1 / (4 (p(n) + 1))` to
`1 / 2 ± 1 / (8 (p(n) + 1))` via 3 fresh `|+⟩` coins and amplifying via Kitaev parallel
majority vote yields the canonical constant-gap `(2 / 3, 1 / 3)` `PromiseQMA` verifier
([BravyiBessenTerhal2006]). -/
theorem PromiseStoqMA_subset_PromiseQMA {enc : α ↪ List Bool} :
    PromiseStoqMA enc ⊆ PromiseQMA enc := by
  rintro Q ⟨V, p, hV⟩
  let q : ℕ → ℕ := fun n => 8 * (p.eval n + 1)
  have hr : ComputableInPolyTime (fun n => q n * q n) encUnary encUnary := by
    unfold q
    fun_prop
  have hparams (n : ℕ) :
      let δ : ℝ := 1 / (q n : ℝ)
      0 ≤ δ ∧ δ ≤ 1 / 2 ∧ (1 : ℝ) ≤ ((q n * q n : ℕ) : ℝ) * δ ^ 2 ∧
        δ = (1 / 2 : ℝ) * (1 / (4 * (p.eval n + 1 : ℝ))) := by
    have hqn : (2 : ℝ) ≤ (q n : ℝ) := Nat.ofNat_le_cast.mpr (by grind)
    refine ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith, ?_, ?_⟩
    · rw [Nat.cast_mul]
      field_simp [show (q n : ℝ) ≠ 0 by linarith]
      exact le_rfl
    · push_cast [q]
      field_simp [show (4 * (p.eval n + 1 : ℝ)) ≠ 0 by positivity]
      ring
  let Vs := shiftHalfEighth V.toUniformVerifierFamily
  refine ⟨Vs.amplify (fun n => q n * q n) hr, fun a => ?_⟩
  obtain ⟨hδ0, hδ, hR, hdiv⟩ := hparams (enc a).length
  refine ⟨fun ha => ?_, fun ha Ψ hΨ => ?_⟩
  · obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
    refine amplify_halfGap_completeness Vs hr hδ0 hδ hR hψ ?_
    have hsh := acceptProb_shiftHalfEighth V.toUniformVerifierFamily (enc a) ψ
    rw [hψ, one_pow, mul_one] at hsh
    exact (by linarith : _ ≤ (1 / 8 : ℝ) + (1 / 2 : ℝ) *
      V.toUniformVerifierFamily.acceptProb (enc a) ψ).trans_eq hsh.symm
  · refine amplify_halfGap_soundness Vs hr hδ0 hδ hR (fun ψ hψ => ?_) Ψ hΨ
    let ψ' : Qubits (V.toUniformVerifierFamily.witnessLength (enc a).length) := ψ
    have hψ' : ‖ψ'‖ = 1 := hψ
    have hacc := (hV a).2 ha ψ' hψ'
    have hsh := acceptProb_shiftHalfEighth V.toUniformVerifierFamily (enc a) ψ'
    rw [hψ', one_pow, mul_one] at hsh
    exact hsh.trans_le (by linarith)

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

private theorem isClassical_maStoqEntangle {W o qp qz : ℕ}
    (ho : o < W) (hqp : qp < W) (hqz : qz < W)
    (h1 : o ≠ qp) (h2 : o ≠ qz) (h3 : qp ≠ qz) :
    GateCode.IsClassical W (maStoqEntangle o qp qz) := by
  intro g hg
  simp only [maStoqEntangle, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [GateCode.WellFormed, ho, hqp, hqz, h1, h2.symm, h3.symm]⟩

variable (F : UniformCircuitFamily) (q p : Polynomial ℕ)

private def maStoqGates (n : ℕ) : List GateCode :=
  NPVerifier.frameCodes n (q.eval n + p.eval n) (n + q.eval n + p.eval n + 2) ++
    ((F.gates (2 * n + 1 + (q.eval n + p.eval n))).map
        (GateCode.shift (n + q.eval n + p.eval n + 2)) ++
      (maStoqEntangle (n + q.eval n + p.eval n + 2) (n + q.eval n + p.eval n)
        (n + q.eval n + p.eval n + 1) ++ maStoqSwapIfPos (n + q.eval n + p.eval n)))

private def maStoqWidth (n : ℕ) : ℕ :=
  n + q.eval n + p.eval n + 2 + F.width (2 * n + 1 + (q.eval n + p.eval n))

private theorem computableInPolyTime_maStoqGates :
    ComputableInPolyTime (maStoqGates F q p) encUnary (encList encGateCode) := by
  have hFg := F.computableInPolyTime_gates
  have hfc := NPVerifier.computableInPolyTime_frameCodes (enc := encUnary)
    (n := fun n => n) (p := fun n => q.eval n + p.eval n)
    (o := fun n => n + q.eval n + p.eval n + 2) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold maStoqGates maStoqEntangle maStoqSwapIfPos swapCodes swapWireCodes
    GateCode.shift GateCode.relabel
  fun_prop

private theorem isClassical_maStoqGates
    (hF : ∀ m, GateCode.IsClassical (F.width m) (F.gates m)) (n : ℕ) :
    GateCode.IsClassical (maStoqWidth F q p n) (maStoqGates F q p n) := by
  unfold maStoqGates
  let m := 2 * n + 1 + (q.eval n + p.eval n)
  have hle := F.le_width m
  have hpos := F.width_pos m
  have hW : maStoqWidth F q p n = n + q.eval n + p.eval n + 2 + F.width m := rfl
  refine IsClassical.append.mpr
    ⟨NPVerifier.isClassical_frameCodes (M := maStoqWidth F q p n) (by omega) (by omega),
      IsClassical.append.mpr
        ⟨isClassical_map_shift (by omega) (hF m),
          IsClassical.append.mpr
            ⟨isClassical_maStoqEntangle (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega), ?_⟩⟩⟩
  unfold maStoqSwapIfPos
  split_ifs with h0
  · exact fun _ hg => nomatch hg
  · exact isClassical_swapCodes (Nat.pos_of_ne_zero h0) (by omega)

private def ofMACircuit
    (hF : ∀ m, GateCode.IsClassical (F.width m) (F.gates m)) : UniformStoqVerifierFamily where
  width := maStoqWidth F q p
  witnessLength n := q.eval n
  plusAncillas n := p.eval n + 1
  gates := maStoqGates F q p
  computableInPolyTime_width := by
    have := F.computableInPolyTime_width
    unfold maStoqWidth
    fun_prop
  computableInPolyTime_witnessLength := by fun_prop
  computableInPolyTime_plusAncillas := by fun_prop
  computableInPolyTime_gates := computableInPolyTime_maStoqGates F q p
  width_pos n := by
    unfold maStoqWidth
    omega
  layout_le n := by
    unfold maStoqWidth
    omega
  isClassical := isClassical_maStoqGates F q p hF

/-- Initial computational-basis input string `(x, y, c, bp)` on the `W`-qubit register. -/
private def maX0 (W : ℕ) (x : List Bool) {w r : ℕ}
    (ycb : (Fin w → Bool) × (Fin r → Bool) × Bool) : Fin W → Bool :=
  let ⟨y, c, bp⟩ := ycb
  inputState W (x ++ List.ofFn y ++ List.ofFn c ++ [bp])

/-- Update decomposition and bit readout of `maX0`. -/
private theorem maX0_spec {W w r : ℕ} (x : List Bool) (hlayout : x.length + w + (r + 1) ≤ W)
    (y : Fin w → Bool) (c : Fin r → Bool) (bp : Bool) :
    let qp := x.length + w + r
    maX0 W x (y, c, bp) =
      Function.update (inputState W (x ++ List.ofFn y ++ List.ofFn c)) ⟨qp, by omega⟩ bp ∧
    readBit (maX0 W x (y, c, bp)) qp = bp ∧
    (∀ k, qp + 1 ≤ k → readBit (maX0 W x (y, c, bp)) k = false) ∧
    (∀ i : Fin w, readBit (maX0 W x (y, c, bp)) (x.length + i.val) = y i) ∧
    (∀ j : Fin r, readBit (maX0 W x (y, c, bp)) (x.length + w + j.val) = c j) := by
  intro qp
  have hlen3 : (x ++ List.ofFn y ++ List.ofFn c).length = qp := by
    simp only [List.length_append, List.length_ofFn, qp]
  have hread (k : ℕ) :
      readBit (maX0 W x (y, c, bp)) k = (x ++ List.ofFn y ++ List.ofFn c ++ [bp]).getD k false :=
    readBit_inputState (by simp only [List.length_append, List.length_singleton, hlen3]; omega) k
  have hupd : maX0 W x (y, c, bp) =
      Function.update (inputState W (x ++ List.ofFn y ++ List.ofFn c)) ⟨qp, by omega⟩ bp := by
    refine funext_readBit fun k => ?_
    rw [readBit_update, hread, readBit_inputState (by omega)]
    rcases lt_trichotomy k qp with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, List.getD_append _ _ _ _ (by omega)]
    · rw [ite_eq_left rfl, List.getD_append_right _ _ _ _ (by omega), hlen3, Nat.sub_self]
      rfl
    · have hlen4 : (x ++ List.ofFn y ++ List.ofFn c ++ [bp]).length ≤ k := by
        simp only [List.length_append, List.length_singleton, hlen3]
        omega
      rw [ite_eq_right hgt.ne', List.getD_eq_default _ _ hlen4,
        List.getD_eq_default _ _ (by omega)]
  refine ⟨hupd, by rw [hupd, readBit_update, ite_eq_left rfl], fun k hk => by
      rw [hupd, readBit_update, ite_eq_right (show k ≠ qp by omega),
        readBit_inputState_of_le (by rw [hlen3]; omega)],
    fun i => ?_, fun j => ?_⟩
  · rw [hread, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [hread, List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp)]
    simp

private theorem maX0_injective {W w r : ℕ} (x : List Bool) (hlayout : x.length + w + (r + 1) ≤ W) :
    Function.Injective (maX0 W x (w := w) (r := r)) := by
  rintro ⟨y, c, bp⟩ ⟨y', c', bp'⟩ h
  have hr (k : ℕ) := congrArg (fun z => readBit z k) h
  have hs := maX0_spec x hlayout
  exact Prod.ext
    (funext fun i => by
      simpa only [(hs y c bp).2.2.2.1, (hs y' c' bp').2.2.2.1] using hr (x.length + i.val))
    (Prod.ext
      (funext fun j => by
        simpa only [(hs y c bp).2.2.2.2, (hs y' c' bp').2.2.2.2] using hr (x.length + w + j.val))
      (by simpa only [(hs y c bp).2.1, (hs y' c' bp').2.1] using hr (x.length + w + r)))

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
    simp [hne_o_qz.symm, hne_o_qp.symm, hS2_qz]
  · by_cases hko : k = o
    · subst hko
      simp [hkz]
    · simp [hkz, hko]

/-- Stage 4 (`maStoqSwapIfPos qp`): swaps wires `0` and `qp` uniformly (even when `qp = 0`). -/
private theorem readBit_maStoqSwapIfPos {W qp : ℕ} (hqp : qp < W) (S : Fin W → Bool) (k : ℕ) :
    readBit (classicalRun (maStoqSwapIfPos qp) S) k =
      if k = 0 then readBit S qp else if k = qp then readBit S 0 else readBit S k := by
  unfold maStoqSwapIfPos
  by_cases h0 : qp = 0
  · subst h0
    simp only [↓reduceIte, classicalRun_nil]
    split_ifs with hk <;> simp [hk]
  · simp only [h0, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simpa only [↓reduceIte] using readBit_classicalRun_swapCodes (Nat.pos_of_ne_zero h0) hqp S
    · by_cases hkqp : k = qp
      · subst hkqp
        simpa only [swapCodes, hk0, ↓reduceIte] using
          readBit_classicalRun_swapWireCodes_right (Ne.symm h0) (by omega) hqp S
      · simpa only [swapCodes, hk0, hkqp, ↓reduceIte] using
          readBit_classicalRun_swapWireCodes_of_ne hk0 hkqp S

/-- State after Stages 1–2 (input framing and shifted classical verifier circuit). -/
private def maS2 (x : List Bool) (y : Fin (q.eval x.length) → Bool)
    (c : Fin (p.eval x.length) → Bool) (bp : Bool) : Fin (maStoqWidth F q p x.length) → Bool :=
  let qp := x.length + q.eval x.length + p.eval x.length
  classicalRun
    ((F.gates (2 * x.length + 1 + (q.eval x.length + p.eval x.length))).map
      (GateCode.shift (qp + 2)))
    (classicalRun (NPVerifier.frameCodes x.length (q.eval x.length + p.eval x.length) (qp + 2))
      (maX0 (maStoqWidth F q p x.length) x (y, c, bp)))

/-- Stages 1–2 (framing + shifted classical circuit): preserves wires `< o`, computes `f(y ++ c)`
at `o`, and commutes with updating the `|+⟩` coin bit `bp` on wire `qp`. -/
private theorem maStage2_circuit
    (hF : ∀ m, GateCode.IsClassical (F.width m) (F.gates m)) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      F.acceptProb (delimit x ++ w) = if f w then 1 else 0) :
    let qp := x.length + q.eval x.length + p.eval x.length
    (∀ y c bp k, k < qp + 2 →
      readBit (maS2 F q p x y c bp) k =
        readBit (maX0 (maStoqWidth F q p x.length) x (y, c, bp)) k) ∧
    (∀ y c bp, readBit (maS2 F q p x y c bp) (qp + 2) = f (List.ofFn y ++ List.ofFn c)) ∧
    (∀ y c bp bp' k, k ≠ qp →
      readBit (maS2 F q p x y c bp) k = readBit (maS2 F q p x y c bp') k) := by
  intro qp
  let w := q.eval x.length
  let r := p.eval x.length
  let o := qp + 2
  let m := 2 * x.length + 1 + (w + r)
  let W := maStoqWidth F q p x.length
  have hle := F.le_width m
  have hpos := F.width_pos m
  have hbm : o + F.width m ≤ W := le_rfl
  have hX0 := maX0_spec (W := W) (w := w) (r := r) x (by omega)
  have hav1 : ∀ g ∈ NPVerifier.frameCodes x.length (w + r) o, g.target ≠ qp ∧ qp ∉ g.controls :=
    fun g hg => by
      rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;>
        simp <;> omega
  have hav2 : ∀ g ∈ (F.gates m).map (GateCode.shift o), g.target ≠ qp ∧ qp ∉ g.controls :=
    fun g hg => by
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      simp only [GateCode.shift, GateCode.relabel, List.mem_map]
      exact ⟨by omega, fun ⟨_, _, h⟩ => by omega⟩
  refine ⟨fun y c bp k hk => ?_, fun y c bp => ?_, fun y c bp bp' k hk => ?_⟩
  · dsimp only [maS2]
    rw [classicalRun_map_shift hbm (hF m),
      readBit_glue_of_forall_ne (blockEmb o hbm) _ _ (fun i => by simp; omega),
      readBit_classicalRun_of_forall_ne fun g hg => by
        rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl⟩ <;>
          simp <;> omega]
  · have hblk : classicalRun (NPVerifier.frameCodes x.length (w + r) o) (maX0 W x (y, c, bp)) ∘
        blockEmb o hbm = inputState (F.width m) (delimit x ++ (List.ofFn y ++ List.ofFn c)) := by
      funext i
      rw [Function.comp_apply, (hX0 y c bp).1, classicalRun_update_of_avoid hav1,
        Function.update_of_ne (by fin_index [blockEmb_apply_val]),
        ← readBit_fin (classicalRun _ _), blockEmb_apply_val, Nat.add_comm i.val o,
        List.append_assoc x (List.ofFn y) (List.ofFn c),
        ← List.ofFn_getD_eq_of_length (n := w + r) (l := List.ofFn y ++ List.ofFn c)
          false (by simp [w, r])]
      exact NPVerifier.readBit_classicalRun_frameCodes (M := W) (by omega) (by omega) rfl _ i.val
    dsimp only [maS2]
    rw [classicalRun_map_shift hbm (hF m), hblk, readBit_of_lt _ (by omega),
      show (⟨o, by omega⟩ : Fin W) = blockEmb o hbm ⟨0, hpos⟩ by fin_index [blockEmb_apply_val],
      glue_apply_emb]
    have hacc := hf (List.ofFn y ++ List.ofFn c) (by simp)
    rw [UniformCircuitFamily.acceptProb,
      show (delimit x ++ (List.ofFn y ++ List.ofFn c)).length = m by simp [length_delimit, m, w, r],
      Quantum.acceptProb, Circuit.run_ofCodes (hF m), measureProb_ket] at hacc
    simp only [mem_accepting hpos] at hacc
    cases h1 : classicalRun (F.gates m)
        (inputState (F.width m) (delimit x ++ (List.ofFn y ++ List.ofFn c))) ⟨0, hpos⟩ <;>
      cases h2 : f (List.ofFn y ++ List.ofFn c) <;> simp_all
  · dsimp only [maS2]
    rw [(hX0 y c bp).1, (hX0 y c bp').1, classicalRun_update_of_avoid hav1,
      classicalRun_update_of_avoid hav2, classicalRun_update_of_avoid hav1,
      classicalRun_update_of_avoid hav2, readBit_update, readBit_update,
      ite_eq_right hk, ite_eq_right hk]

/-- Unified Stage 3–4 `flipQ0` behavior for `ofMACircuit`: flipping qubit `0` maps
`Y0 (y, c, bp)` to `Y0 (y, c, !bp)` when `f(y ++ c) = true`, and leaves the image of `Y0`
when `f(y ++ c) = false`. -/
private theorem maStage4_flip_facts
    (hF : ∀ m, GateCode.IsClassical (F.width m) (F.gates m)) (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      F.acceptProb (delimit x ++ w) = if f w then 1 else 0) :
    let V := ofMACircuit F q p hF
    let Y0 (ycb : (Fin (q.eval x.length) → Bool) × (Fin (p.eval x.length) → Bool) × Bool) :=
      classicalRun (V.gates x.length) (maX0 (V.width x.length) x ycb)
    (∀ y c bp, f (List.ofFn y ++ List.ofFn c) = true →
      flipQ0 (V.width_pos x.length) (Y0 (y, c, bp)) = Y0 (y, c, !bp)) ∧
    (∀ y y' c c' bp bp', f (List.ofFn y ++ List.ofFn c) = false →
      flipQ0 (V.width_pos x.length) (Y0 (y, c, bp)) ≠ Y0 (y', c', bp')) := by
  intro V Y0
  let qp := x.length + q.eval x.length + p.eval x.length
  let W := maStoqWidth F q p x.length
  have ho_lt : qp + 2 < W := Nat.lt_add_of_pos_right (F.width_pos _)
  have hX0 :=
    maX0_spec (W := W) (w := q.eval x.length) (r := p.eval x.length) x (V.layout_le x.length)
  obtain ⟨hS2_lt, hS2_o, hS2_indep⟩ := maStage2_circuit F q p hF x f hf
  have hY0_read (y : Fin (q.eval x.length) → Bool) (c : Fin (p.eval x.length) → Bool) (bp : Bool)
      (k : ℕ) :
      readBit (Y0 (y, c, bp)) k =
        if k = 0 then bp
        else if k = qp then readBit (maX0 W x (y, c, bp)) 0
        else if k = qp + 1 then ((!f (List.ofFn y ++ List.ofFn c)) && bp)
        else readBit (maS2 F q p x y c bp) k := by
    have hS3 (k' : ℕ) := readBit_maStoqEntangle (qp := qp) (qz := qp + 1) ho_lt (by omega)
      (by omega) (by omega) (maS2 F q p x y c bp)
      (by rw [hS2_lt y c bp (qp + 1) (by omega), (hX0 y c bp).2.2.1 _ le_rfl]) k'
    rw [hS2_o, hS2_lt y c bp qp (by omega), (hX0 y c bp).2.1] at hS3
    dsimp only [Y0, V, ofMACircuit, maStoqGates]
    rw [classicalRun_append, classicalRun_append, classicalRun_append]
    change readBit (classicalRun (maStoqSwapIfPos qp)
      (classicalRun (maStoqEntangle (qp + 2) qp (qp + 1)) (maS2 F q p x y c bp))) k = _
    rw [readBit_maStoqSwapIfPos (by omega), hS3, hS3, hS3,
      ite_eq_right (show qp ≠ qp + 1 by omega), ite_eq_right (show (0 : ℕ) ≠ qp + 1 by omega),
      hS2_lt y c bp qp (by omega), (hX0 y c bp).2.1, hS2_lt y c bp 0 (by omega)]
  refine ⟨fun y c bp hft => funext_readBit fun k => ?_, fun y y' c c' bp bp' hff heq => ?_⟩
  · rw [readBit_flipQ0 (V.width_pos x.length)]
    by_cases hk0 : k = 0
    · simp [hk0, hY0_read]
    · by_cases hkqp : k = qp
      · subst hkqp
        simp [hk0, hY0_read, (hX0 y c bp).1, (hX0 y c (!bp)).1, readBit_update,
          show 0 ≠ x.length + q.eval x.length + p.eval x.length by omega]
      · by_cases hkqz : k = qp + 1
        · subst hkqz
          simp [hY0_read, hft]
        · simp only [hk0, hkqp, hkqz, ↓reduceIte, hY0_read]
          exact hS2_indep y c bp (!bp) k hkqp
  · have hr (k : ℕ) := congrArg (fun z => readBit z k) heq
    simp only [readBit_flipQ0 (V.width_pos x.length)] at hr
    have hbp' : (!bp) = bp' := by simpa only [↓reduceIte, hY0_read] using hr 0
    have hXeq (k : ℕ) (hk : k < qp) :
        readBit (maX0 W x (y, c, bp)) k = readBit (maX0 W x (y', c', bp')) k := by
      by_cases hk0 : k = 0
      · subst hk0
        simpa only [show qp ≠ 0 by omega, ↓reduceIte, hY0_read] using hr qp
      · simpa only [hk0, ↓reduceIte, hY0_read, show k ≠ qp by omega, show k ≠ qp + 1 by omega,
          hS2_lt y c bp k (by omega), hS2_lt y' c' bp' k (by omega)] using hr k
    obtain rfl : y = y' := funext fun i => by
      simpa only [(hX0 y c bp).2.2.2.1, (hX0 y' c' bp').2.2.2.1] using
        hXeq (x.length + i.val) (by omega)
    obtain rfl : c = c' := funext fun j => by
      simpa only [(hX0 y c bp).2.2.2.2, (hX0 y c' bp').2.2.2.2] using
        hXeq (x.length + q.eval x.length + j.val) (by omega)
    have hqz := hr (qp + 1)
    simp only [show qp + 1 ≠ 0 by omega, show qp + 1 ≠ qp by omega, ↓reduceIte, hY0_read, hff,
      Bool.not_false, Bool.true_and] at hqz
    grind

/-- Pointwise amplitudes of `(ofMACircuit ...).finalClassicalState x ψ` on `Y0` and off-image. -/
private theorem maFinalState_apply
    (hF : ∀ m, GateCode.IsClassical (F.width m) (F.gates m))
    (x : List Bool) (ψ : Qubits (q.eval x.length)) :
    let V := ofMACircuit F q p hF
    let W := V.width x.length
    let r := p.eval x.length
    let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let Y0 (ycb : (Fin (q.eval x.length) → Bool) × (Fin r → Bool) × Bool) :=
      classicalRun (V.gates x.length) (maX0 W x ycb)
    Function.Injective Y0 ∧
    (∀ ycb, (V.finalClassicalState x ψ).ofLp (Y0 ycb) = ψ.ofLp ycb.fst * s ^ (r + 1)) ∧
    (∀ z, (∀ ycb, z ≠ Y0 ycb) → (V.finalClassicalState x ψ).ofLp z = 0) := by
  intro V W r s Y0
  have hY0_inj : Function.Injective Y0 :=
    (Function.LeftInverse.injective (classicalUnrun_classicalRun (V.isClassical x.length))).comp
      (maX0_injective (W := W) (w := q.eval x.length) (r := r) x (V.layout_le x.length))
  have hphi_eq :
      V.finalClassicalState x ψ = ∑ ycb : (Fin (q.eval x.length) → Bool) × (Fin r → Bool) × Bool,
        (ψ.ofLp ycb.fst * s ^ (r + 1)) • ket (Y0 ycb) := by
    change Circuit.eval (Circuit.ofCodes W (V.gates x.length)) (V.plusInitState x ψ) = _
    rw [V.plusInitState_eq_sum x ψ, map_sum, Fintype.sum_prod_type]
    change ∑ y : Fin (q.eval x.length) → Bool,
        (Circuit.eval (Circuit.ofCodes W (V.gates x.length)))
          (∑ rc : Fin (r + 1) → Bool,
            (ψ.ofLp y * s ^ (r + 1)) • ket (inputState W (x ++ List.ofFn y ++ List.ofFn rc))) = _
    refine Finset.sum_congr rfl fun y _ => ?_
    let eSnoc : (Fin r → Bool) × Bool ≃ (Fin (r + 1) → Bool) :=
      (Equiv.prodComm (Fin r → Bool) Bool).trans (Fin.snocEquiv (fun _ : Fin (r + 1) => Bool))
    rw [map_sum, ← eSnoc.sum_comp]
    refine Finset.sum_congr rfl fun cb _ => ?_
    rw [map_smul, Circuit.eval_ofCodes_ket (V.isClassical x.length)]
    congr 2
    have hsnoc : List.ofFn (eSnoc cb) = List.ofFn cb.fst ++ [cb.snd] :=
      List.ext_getElem (by simp) fun i _ _ => by
        simp only [eSnoc, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
          List.getElem_ofFn, Fin.snoc, List.getElem_append, List.length_ofFn,
          List.getElem_singleton]
        split_ifs <;> rfl
    simp only [Y0, maX0, hsnoc, List.append_assoc]
  exact ⟨hY0_inj, by
    rw [hphi_eq]
    exact sum_smul_ket_ofLp hY0_inj _⟩

/-- Exact acceptance probability of `ofMACircuit`: `(1 + p_MA) / 2` averaged over the witness
amplitudes `|ψ_y|²`. -/
private theorem acceptProb_ofMACircuit
    (hF : ∀ m, GateCode.IsClassical (F.width m) (F.gates m))
    (x : List Bool) (f : List Bool → Bool)
    (hf : ∀ w : List Bool, w.length = q.eval x.length + p.eval x.length →
      F.acceptProb (delimit x ++ w) = if f w then 1 else 0)
    (ψ : Qubits (q.eval x.length)) :
    (ofMACircuit F q p hF).acceptProb x ψ =
      (1 / 2 : ℝ) * ‖ψ‖ ^ 2 + (1 / 2 : ℝ) * ∑ y : Fin (q.eval x.length) → Bool,
        ‖ψ.ofLp y‖ ^ 2 *
          (((univ.filter fun c : Fin (p.eval x.length) → Bool =>
              f (List.ofFn y ++ List.ofFn c) = true).card : ℝ) / 2 ^ p.eval x.length) := by
  let V := ofMACircuit F q p hF
  let r := p.eval x.length
  let Y0 (ycb : (Fin (q.eval x.length) → Bool) × (Fin r → Bool) × Bool) :=
    classicalRun (V.gates x.length) (maX0 (V.width x.length) x ycb)
  obtain ⟨hY0_inj, hphi_Y0, hphi_not_mem⟩ := maFinalState_apply F q p hF x ψ
  obtain ⟨hY0_flip_true, hY0_flip_false⟩ := maStage4_flip_facts F q p hF x f hf
  rw [V.acceptProb_eq_sum_pairs x ψ]
  congr 2
  change ∑ z : Fin (V.width x.length) → Bool,
      (star ((V.finalClassicalState x ψ).ofLp z) *
        (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos x.length) z)).re = _
  rw [← Fintype.sum_of_injective Y0 hY0_inj _ _ (fun z hz => by
        rw [hphi_not_mem z fun ycb heq => hz ⟨ycb, heq.symm⟩, star_zero, zero_mul, Complex.zero_re])
      (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner (c : Fin r → Bool) :
      ∑ bp : Bool,
          (star ((V.finalClassicalState x ψ).ofLp (Y0 (y, c, bp))) *
            (V.finalClassicalState x ψ).ofLp (flipQ0 (V.width_pos x.length) (Y0 (y, c, bp)))).re =
        if f (List.ofFn y ++ List.ofFn c) = true then ‖ψ.ofLp y‖ ^ 2 * (1 / 2 ^ r) else 0 := by
    cases hf_val : f (List.ofFn y ++ List.ofFn c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_eq_zero fun bp _ => by
        rw [hphi_not_mem _ fun ⟨y', c', bp'⟩ => hY0_flip_false y y' c c' bp bp' hf_val,
          mul_zero, Complex.zero_re]
    · simp only [↓reduceIte, Fintype.sum_bool]
      rw [hY0_flip_true y c false hf_val, hY0_flip_true y c true hf_val, Bool.not_false,
        Bool.not_true, hphi_Y0 (y, c, false), hphi_Y0 (y, c, true), mul_comm (star _),
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        norm_mul, mul_pow, norm_inv_sqrt_two_pow_sq, pow_succ]
      field_simp
      ring
  rw [Finset.sum_congr rfl fun c _ => hinner c, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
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
  let F := UniformCircuitFamily.ofBooleanCircuits circuits hcode
  have hF (m : ℕ) : GateCode.IsClassical (F.width m) (F.gates m) :=
    Reversible.isClassical_circuitCodes m (circuits m).code
  refine ⟨ofMACircuit F q p hF, Polynomial.C 2, fun a => ?_⟩
  let accRate (y : Fin (q.eval (enc a).length) → Bool) : ℝ :=
    ((univ.filter fun c : Fin (p.eval (enc a).length) → Bool =>
        V (a, List.ofFn y ++ List.ofFn c) = true).card : ℝ) / 2 ^ p.eval (enc a).length
  have hprob (ψ : Qubits (q.eval (enc a).length)) :
      (ofMACircuit F q p hF).acceptProb (enc a) ψ =
        (1 / 2 : ℝ) * ‖ψ‖ ^ 2 + (1 / 2 : ℝ) * ∑ y, ‖ψ.ofLp y‖ ^ 2 * accRate y :=
    acceptProb_ofMACircuit F q p hF (enc a) (fun w => V (a, w)) (fun w _ => by
      rw [UniformCircuitFamily.acceptProb_ofBooleanCircuits]
      exact congrArg (fun b => if b = true then (1 : ℝ) else 0) (hcorrect (a, w))) ψ
  refine ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩
  · obtain ⟨y, hy⟩ := (hQ a).1 ha
    let ψy : Qubits (q.eval (enc a).length) := ket y
    have hψy : ‖ψy‖ = 1 := norm_ket y
    refine ⟨ψy, hψy, ?_⟩
    have hket : ∑ y', ‖ψy.ofLp y'‖ ^ 2 * accRate y' = accRate y := by
      rw [Finset.sum_eq_single y (fun y' _ hne => by simp [ψy, hne]) (by simp)]
      simp [ψy]
    have h23 : (2 / 3 : ℝ) ≤ accRate y := (le_div_iff₀ (by positivity)).mpr (by cast_linarith [hy])
    have hp := hprob ψy
    rw [hket, hψy, one_pow, mul_one] at hp
    refine (show _ ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * accRate y by
      dsimp only
      rw [Polynomial.eval_C]
      norm_num at h23 ⊢
      linarith).trans_eq hp.symm
  · let ψ' : Qubits (q.eval (enc a).length) := ψ
    have hψ' : ‖ψ'‖ = 1 := hψ
    have h13 (y : Fin (q.eval (enc a).length) → Bool) : accRate y ≤ 1 / 3 := by
      have hsum := card_filter_add_card_filter_not (s := univ)
        (fun c : Fin (p.eval (enc a).length) → Bool => V (a, List.ofFn y ++ List.ofFn c) = true)
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool] at hsum
      exact (div_le_iff₀ (by positivity)).mpr (by cast_linarith [(hQ a).2 ha y, hsum])
    have hsum_le : ∑ y, ‖ψ'.ofLp y‖ ^ 2 * accRate y ≤ 1 / 3 :=
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h13 y) (sq_nonneg _)).trans_eq
        (by rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hψ', one_pow, one_mul])
    refine (hprob ψ').trans_le ?_
    dsimp only
    rw [hψ', one_pow, mul_one, Polynomial.eval_C]
    norm_num at hsum_le ⊢
    linarith

/-- **`MA ⊆ StoqMA`**: every decision problem in `MA` belongs to `StoqMA`. -/
theorem MA_subset_StoqMA {enc : α ↪ List Bool} : MA enc ⊆ StoqMA enc :=
  fun _ ⟨_, _, _, hV, hA⟩ => mem_PromiseStoqMA_of_merlinArthurVerifier hV hA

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
    rcases g with ⟨isH, t, cs⟩
    obtain rfl : isH = false := hH
    have ht : t < W := hwf.2.2 t List.mem_cons_self
    have hstep : pathStep (List.ofFn z, [], false) ⟨false, t, cs⟩ =
        (List.ofFn (classicalStep ⟨false, t, cs⟩ z), [], false) := by
      simp only [pathStep, Prod.mk.injEq, and_true]
      refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
      simp only [List.length_set, List.length_ofFn] at hi₁
      rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
      by_cases hit : t = i
      · subst hit
        simp only [↓reduceIte, classicalStep, ht, ↓reduceDIte, Function.update_self]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi₁, Option.getD_some]
        rfl
      · simp [classicalStep, ht, hit, Fin.ext_iff, Ne.symm hit]
    rw [List.foldl_cons, hstep, classicalRun_cons, ih hrest]

private theorem stoqFlip0_ofFn {W : ℕ} (hW : 0 < W) (z : Fin W → Bool) :
    stoqFlip0 (List.ofFn z) = List.ofFn (flipQ0 hW z) := by
  refine List.ext_getElem (by simp [stoqFlip0]) fun i hi₁ _ => ?_
  simp only [stoqFlip0, List.length_set, List.length_ofFn] at hi₁ ⊢
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  by_cases hi0 : 0 = i
  · subst hi0
    simp [flipQ0, List.getD_eq_getElem?_getD, hW]
  · simp [flipQ0, hi0, Fin.ext_iff, Ne.symm hi0]

private theorem stoqReg_ofFn {W w p : ℕ} {x : List Bool} (hlayout : x.length + w + p ≤ W)
    (u : Fin w → Bool) (r : Fin p → Bool) :
    stoqReg W x (List.ofFn u) (List.ofFn r) =
      List.ofFn (inputState W (x ++ List.ofFn u ++ List.ofFn r)) := by
  rw [ofFn_inputState (by simp only [List.length_append, List.length_ofFn]; exact hlayout)]
  simp only [stoqReg, List.length_append, List.length_ofFn]

/-- Scaled `(u, v)`-entry `2^{p + 1} ⟨u | Q_x | v⟩` of the stoquastic acceptance operator, written
as a nonnegative integer sum over pairs of `|+⟩`-ancilla basis strings. -/
private def stoqEntryCount (V : UniformStoqVerifierFamily) (x u v : List Bool) : ℕ :=
  (if u = v then 2 ^ V.plusAncillas x.length else 0) +
    ∑ r : Fin (V.plusAncillas x.length) → Bool, ∑ r' : Fin (V.plusAncillas x.length) → Bool,
      if stoqFlip0 (stoqBitRun (V.gates x.length) (stoqReg (V.width x.length) x u (List.ofFn r))) =
          stoqBitRun (V.gates x.length) (stoqReg (V.width x.length) x v (List.ofFn r'))
      then 1 else 0

/-- Scaled `d`-th power trace `2^{(p + 1) d} tr(Q_x^d)` as a closed-walk sum of `stoqEntryCount`. -/
private def stoqTraceCount (V : UniformStoqVerifierFamily) (x : List Bool) (d : ℕ) : ℕ :=
  ∑ u : Fin (d + 1) → Fin (V.witnessLength x.length) → Bool,
    if u 0 = u (Fin.last d) then
      ∏ i : Fin d, stoqEntryCount V x (List.ofFn (u i.castSucc)) (List.ofFn (u i.succ))
    else 0

/-- Action of `finalClassicalState` on a computational-basis witness `|z⟩`. -/
private theorem finalClassicalState_ket (V : UniformStoqVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    V.finalClassicalState x (ket z) = ∑ r : Fin (V.plusAncillas x.length) → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ V.plusAncillas x.length •
        ket (classicalRun (V.gates x.length)
          (inputState (V.width x.length) (x ++ List.ofFn z ++ List.ofFn r))) := by
  rw [finalClassicalState, V.plusInitState_eq_sum x (ket z),
    Finset.sum_eq_single z (fun _ _ hne => by simp [ket_apply, hne]) (by simp)]
  simp only [ket_apply, ↓reduceIte, one_mul, map_sum, map_smul,
    Circuit.eval_ofCodes_ket (V.isClassical x.length)]

/-- Exact formula for `⟨u | Q_x | v⟩` of a stoquastic verifier as `stoqEntryCount / 2^{p + 1}`. -/
private theorem inner_ket_stoqAcceptOp_ket (V : UniformStoqVerifierFamily) (x : List Bool)
    (u v : Fin (V.witnessLength x.length) → Bool) :
    inner ℂ (ket u) (V.toUniformVerifierFamily.acceptOp x (ket v)) =
      (stoqEntryCount V x (List.ofFn u) (List.ofFn v) : ℂ) /
        (2 : ℂ) ^ (V.plusAncillas x.length + 1) := by
  let p := V.plusAncillas x.length; let W := V.width x.length
  have hW : 0 < W := V.width_pos x.length
  let φu : Qubits W := V.finalClassicalState x (ket u)
  let φv : Qubits W := V.finalClassicalState x (ket v)
  have hinner :
      inner ℂ (ket u) (V.toUniformVerifierFamily.acceptOp x (ket v)) =
        (1 / 2 : ℂ) *
          (inner ℂ φu φv + ∑ y : Fin W → Bool, star (φu.ofLp y) * φv.ofLp (flipQ0 hW y)) := by
    refine (V.toUniformVerifierFamily.inner_acceptOp x (ket u) (ket v)).trans ?_
    rw [UniformVerifierFamily.acceptMap_apply, UniformVerifierFamily.acceptMap_apply,
      show V.toUniformVerifierFamily.gates x.length =
        hadamardCodes (x.length + V.witnessLength x.length) p ++ V.gates x.length ++
          [⟨true, 0, []⟩, ⟨false, 0, []⟩] from rfl]
    simp_rw [Circuit.ofCodes_append, Circuit.eval_append]
    exact inner_hadamard_not_zero hW φu φv
  have hdiag : inner ℂ φu φv = if u = v then (1 : ℂ) else 0 := by
    simp [φu, φv, finalClassicalState, plusInitState, LinearIsometryEquiv.inner_map_map,
      LinearIsometry.inner_map_map, ket, EuclideanSpace.inner_single_left]
  have hcross :
      ∑ y : Fin W → Bool, star (φu.ofLp y) * φv.ofLp (flipQ0 hW y) =
        ((2 : ℂ) ^ p)⁻¹ * ∑ r : Fin p → Bool, ∑ r' : Fin p → Bool,
          if stoqFlip0 (stoqBitRun (V.gates x.length)
              (stoqReg W x (List.ofFn u) (List.ofFn r))) =
            stoqBitRun (V.gates x.length) (stoqReg W x (List.ofFn v) (List.ofFn r'))
          then (1 : ℂ) else 0 := by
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
      (fun _ _ hy => by simp only [hy, ↓reduceIte, ite_self]) (by simp)]
    simp only [↓reduceIte]
    refine if_congr ?_
      (by rw [star_pow, ← mul_pow, star_inv_sqrt_two_mul_self, one_div, inv_pow]) rfl
    rw [stoqReg_ofFn (V.layout_le x.length) u r, stoqReg_ofFn (V.layout_le x.length) v r',
      stoqBitRun_ofFn (V.isClassical x.length), stoqBitRun_ofFn (V.isClassical x.length),
      stoqFlip0_ofFn hW, List.ofFn_inj]
  rw [hinner, hdiag, hcross, stoqEntryCount]
  push_cast [List.ofFn_inj]
  rw [pow_succ (2 : ℂ) p]
  split_ifs <;> field_simp [show (2 : ℂ) ^ p ≠ 0 by positivity] <;> ring

private theorem re_trace_stoqAcceptOp_pow (V : UniformStoqVerifierFamily) (x : List Bool) (d : ℕ) :
    RCLike.re (LinearMap.trace ℂ _ (V.toUniformVerifierFamily.acceptOp x ^ d)) =
      (stoqTraceCount V x d : ℝ) / (2 : ℝ) ^ ((V.plusAncillas x.length + 1) * d) := by
  have htr : LinearMap.trace ℂ _ (V.toUniformVerifierFamily.acceptOp x ^ d) =
      (((stoqTraceCount V x d : ℝ) / (2 : ℝ) ^ ((V.plusAncillas x.length + 1) * d) : ℝ) : ℂ) := by
    push_cast
    rw [LinearMap.trace_pow_eq_sum (EuclideanSpace.basisFun _ ℂ), stoqTraceCount,
      Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (if u 0 = u (Fin.last d) then _ else _) =
      ((if u 0 = u (Fin.last d) then _ else 0 : ℕ) : ℂ) / _
    split_ifs
    · rw [Nat.cast_prod, pow_mul,
        ← Fin.prod_const d ((2 : ℂ) ^ (V.plusAncillas x.length + 1)), ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
        exact inner_ket_stoqAcceptOp_ket V x _ _
    · simp
  rw [htr, RCLike.re_eq_complex_re, Complex.ofReal_re]

private theorem computableInPolyTime_stoqFlip0 {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → List Bool} (hs : ComputableInPolyTime s encIn encBits) :
    ComputableInPolyTime (fun c => stoqFlip0 (s c)) encIn encBits := by
  refine (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_lt' (.const 0) (ComputableInPolyTime.length_bits_comp hs))
    (ComputableInPolyTime.bitsCons
      ((ComputableInPolyTime.of_finite Bool.not).comp
        (ComputableInPolyTime.bitsGetDWithInput hs (.const 0) false))
      (ComputableInPolyTime.bitsDropWithInput hs (.const 1)))
    hs).of_enc_eq fun c => congrArg encBits ?_
  unfold stoqFlip0
  cases hsc : s c <;> simp [hsc]

private theorem stoqEntryCount_mem_SharpP (V : UniformStoqVerifierFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {x u v : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits)
    (hu : ComputableInPolyTime u encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    (fun c => stoqEntryCount V (x c) (u c) (v c)) ∈ SharpP encIn := by
  have hpa : ComputableInPolyTime (fun c => V.plusAncillas (x c).length) encIn encUnary := by
    polytime
  let encPair := encProd (encProd encIn encBits) encBits
  have hx' : ComputableInPolyTime
      (fun q : (γ × List Bool) × List Bool => x q.1.1) encPair encBits :=
    hx.comp (.fst' (.fst _ _))
  have hrun {w r : (γ × List Bool) × List Bool → List Bool}
      (hw : ComputableInPolyTime w encPair encBits)
      (hr : ComputableInPolyTime r encPair encBits) :
      ComputableInPolyTime (fun q =>
        stoqBitRun (V.gates (x q.1.1).length)
          (stoqReg (V.width (x q.1.1).length) (x q.1.1) (w q) (r q))) encPair encBits :=
    (computableInPolyTime_foldl_pathStep (by polytime)
      ((by polytime [stoqReg] : ComputableInPolyTime _ encPair encBits).prod
        ((ComputableInPolyTime.const []).prod (.const false)))).fst'
  exact SharpP.add_mem
    (mem_SharpP_of_polyTime (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hu hv)
      ((ComputableInPolyTime.const 2).binary_pow' hpa) (.const 0)))
    (SharpP.sum_bits_mem
      (SharpP.sum_bits_mem
        (mem_SharpP_of_polyTime (ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.decide_eq'
            (computableInPolyTime_stoqFlip0 (hrun (hu.comp (.fst' (.fst _ _))) (.snd' (.fst _ _))))
            (hrun (hv.comp (.fst' (.fst _ _))) (.snd _ _)))
          (.const 1) (.const 0)))
        (r := fun q : γ × List Bool => V.plusAncillas (x q.1).length) (hpa.comp (.fst _ _)))
      hpa)

private theorem stoqTraceCount_mem_SharpP {enc : α ↪ List Bool} (V : UniformStoqVerifierFamily)
    {d : α → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    (fun a => stoqTraceCount V (enc a) (d a)) ∈ SharpP enc := by
  let m : α → ℕ := fun a => V.witnessLength (enc a).length
  have hm : ComputableInPolyTime m enc encUnary := by polytime [m]
  let encStep := encProd (encProd enc encBits) encUnary
  have hblk {j : (α × List Bool) × ℕ → ℕ} (hj : ComputableInPolyTime j encStep encUnary) :
      ComputableInPolyTime
        (fun p => BitString.listBlock (m p.1.1) p.1.2 (j p)) encStep encBits := by
    polytime [BitString.listBlock]
  have hsum := SharpP.sum_bits_mem
    (SharpP.ite_mem (by polytime [BitString.listBlock] : ComputableInPolyTime
        (fun q : α × List Bool =>
          decide (BitString.listBlock (m q.1) q.2 0 = BitString.listBlock (m q.1) q.2 (d q.1)))
        (encProd enc encBits) encBool)
      (SharpP.prod_range_mem (stoqEntryCount_mem_SharpP V (by polytime : ComputableInPolyTime
            (fun p : (α × List Bool) × ℕ => enc p.1.1) encStep encBits)
          (hblk (.snd _ _)) (hblk (by polytime : ComputableInPolyTime (fun p => p.2 + 1) _ _)))
        (r := fun q : α × List Bool => d q.1) (by polytime))
      SharpP.zero_mem)
    (r := fun a => (d a + 1) * m a) (by polytime)
  convert hsum using 2 with a
  rw [stoqTraceCount]
  refine (Fintype.sum_equiv BitString.blocksEquiv _ _ fun w => ?_).symm
  rw [BitString.blocksEquiv_apply]
  refine if_congr ?_ ?_ rfl
  · dsimp only [m]
    rw [decide_eq_true_iff, BitString.listBlock_ofFn w ⟨0, by omega⟩,
      BitString.listBlock_ofFn w ⟨d a, by omega⟩, List.ofFn_inj]
    rfl
  · rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by
      dsimp only [m]
      rw [show (i : ℕ) + 1 = i.succ.val from rfl, show (i : ℕ) = i.castSucc.val from rfl,
        BitString.listBlock_ofFn, BitString.listBlock_ofFn]

end SBPSimulation

/-- **`StoqMA ⊆ SBP`**: every decision problem in `StoqMA` belongs to `SBP`
([BravyiBessenTerhal2006]). The acceptance operator `Q_x` of a stoquastic verifier is positive
with matrix entries `stoqEntryCount / 2^{p + 1}` in `#P` (normalized by `2^{p + 1}`), so
polynomial trace powers `tr(Q_x^J)` separate completeness `3 / 4 + 1 / (4 (p(n) + 1))` from
soundness `3 / 4 - 1 / (4 (p(n) + 1))` with a strict factor-two `#P` gap. -/
theorem StoqMA_subset_SBP {enc : α ↪ List Bool} : StoqMA enc ⊆ SBP enc := by
  rintro A ⟨V, p, hV⟩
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
    k, by polytime [k, B, pa], fun a => ?_⟩
  have hkr : (k a : ℝ) = ((B a : ℝ) + 1) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by
    push_cast [k]
    rw [mul_pow, ← pow_mul]
  have hfr : (f a : ℝ) = (D a : ℝ) ^ J a * (stoqTraceCount V (enc a) (J a) : ℝ) := by simp [f]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨ψ, hψ, hacc⟩ := (hV a).1 ha
    set c : ℝ := 3 / 4 + 1 / (4 * ((p.eval (enc a).length : ℕ) + 1 : ℝ))
    have htr := (V.toUniformVerifierFamily.isPositive_acceptOp (enc a)).pow_le_re_trace_pow
      hψ (by positivity) ((V.toUniformVerifierFamily.re_inner_acceptOp (enc a) ψ).symm ▸ hacc) (J a)
    rw [re_trace_stoqAcceptOp_pow, le_div_iff₀ (by positivity)] at htr
    have hBc : (B a : ℝ) + 1 ≤ c * (D a : ℝ) := by
      push_cast [B, D, c]
      field_simp
      linarith
    exact_mod_cast (show (k a : ℝ) ≤ f a by
      rw [hkr, hfr]
      calc ((B a : ℝ) + 1) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a)
          ≤ (D a : ℝ) ^ J a * (c ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a)) := by
            rw [← mul_assoc ((D a : ℝ) ^ J a), ← mul_pow, mul_comm (D a : ℝ)]
            gcongr
        _ ≤ (D a : ℝ) ^ J a * (stoqTraceCount V (enc a) (J a) : ℝ) := by gcongr)
  · set s : ℝ := 3 / 4 - 1 / (4 * ((p.eval (enc a).length : ℕ) + 1 : ℝ))
    have htr := (V.toUniformVerifierFamily.isPositive_acceptOp (enc a)).re_trace_pow_le (s := s)
      (fun ψ hψ => (V.toUniformVerifierFamily.re_inner_acceptOp (enc a) ψ).symm ▸ (hV a).2 ha ψ hψ)
      (J a)
    rw [re_trace_stoqAcceptOp_pow, div_le_iff₀ (by positivity), finrank_euclideanSpace,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      UniformStoqVerifierFamily.toUniformVerifierFamily_witnessLength] at htr
    have hsD : s * (D a : ℝ) = (B a : ℝ) := by
      push_cast [B, D, s]
      field_simp
      ring
    have hB1 : 1 ≤ B a := Nat.le_add_left 1 _
    have hB0 : (0 : ℝ) < B a := by exact_mod_cast hB1
    have h2lt : (2 : ℝ) ^ (m a + 1) < (2 : ℝ) ^ (m a + 2) := by gcongr <;> norm_num
    exact_mod_cast (show (2 : ℝ) * (f a : ℝ) < (k a : ℝ) by
      rw [hkr, hfr]
      calc (2 : ℝ) * ((D a : ℝ) ^ J a * (stoqTraceCount V (enc a) (J a) : ℝ))
          ≤ (2 : ℝ) ^ (m a + 1) * (B a : ℝ) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) := by
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (by positivity))
              (by norm_num)).trans_eq ?_
            rw [← hsD, mul_pow, pow_succ]
            ring
        _ < ((B a : ℝ) + 1) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a) :=
            (by gcongr : _ <
              (2 : ℝ) ^ (m a + 2) * (B a : ℝ) ^ J a * (2 : ℝ) ^ ((pa a + 1) * J a)).trans_le
              (by gcongr; exact Real.two_pow_mul_pow_le hB1 (m a + 1)))

end Cslib.Complexity

end
