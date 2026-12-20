/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Ring

/-!
# Classical-oracle polynomial barrier for `QMA`

The polynomial method of [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001]
shows that the acceptance probability of any `T`-query quantum algorithm accessing a
classical Boolean oracle `x : Fin N → Bool` is a real multilinear polynomial of degree at most
`2T` in `x`. Applied to a `QMA` verifier with a fixed quantum witness `ψ`, this yields a real
polynomial `x ↦ p_ψ(x)` of degree at most `2T` bounded in `[0, 1]`, and acceptance is the
Hermitian quadratic form `⟨ψ, M_x ψ⟩` of a `2^m × 2^m` acceptance POVM matrix `M_x` whose entries
all lie in `lowDegree ℂ (Fin N) (2 * T)`. Every yes-instance of a classical-oracle promise problem
decided by a `T`-query `QMA` verifier therefore admits a real degree-`2T`, `[0, 1]`-valued
certificate polynomial separating it from all no-instances.

We prove this barrier in both the canonical query model (`Cslib.Quantum.run`) and the uniform
unitary-oracle verifier model (`Cslib.Quantum.UnitaryOracleCircuit`,
`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) via `Cslib.Quantum.bitTableUnitaryOracle`.
Whether there exists a classical language oracle `A` separating `QCMA^{U_A} ⊂ QMA^{U_A}` remains
open [Aaronson and Kuperberg][AaronsonKuperberg2007].

## Main definitions

* `Cslib.Quantum.classicalOracleQmaAcceptMatrix`: Hermitian acceptance POVM matrix `M_x`.
* `Cslib.Quantum.bitTablePerm`, `Cslib.Quantum.bitTableUnitaryOracle`: involutive `(n + 1)`-qubit
  coherent XOR embedding of `f : (Fin n → Bool) → Bool` into `UnitaryOracle`.

## Main results

* `Cslib.Quantum.classicalOracleQmaAcceptMatrix_entry_mem_lowDegree`,
  `Cslib.Quantum.classicalOracle_qma_acceptProb_eq_quadForm`,
  `Cslib.Quantum.classicalOracle_qma_yes_certificate_poly`.
* `Cslib.Quantum.bitTableUnitaryOracle_inv`,
  `Cslib.Quantum.bitTableUnitaryOracle_eq_languageUnitaryOracle`,
  `Cslib.Quantum.bitTableUnitaryOracle_amplitude_mem_lowDegree`,
  `Cslib.Quantum.bitTableUnitaryOracle_measureProb_mem_lowDegree`,
  `Cslib.Quantum.bitTableUnitaryOracle_qma_witness_poly_degree_le`,
  `Cslib.Quantum.bitTableUnitaryOracle_qma_yes_certificate_poly`.
* `Cslib.Quantum.bitTableUnitaryOracle_approxDegree_le_two_mul`,
  `Cslib.Quantum.bitTableUnitaryOracle_blockSensitivity_le_sixteen_mul_sq`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
  (open classical-oracle `QMA` vs `QCMA` problem)
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
  polynomials*][BealsBuhrmanCleveMoscaDeWolf2001]
-/

public section

open scoped NNReal

namespace Cslib

/-! ### Branching helper for `lowDegree` -/

namespace BitString

open Finset

variable {ι : Type*} {D : ℕ}

/-- Branching on a single coordinate `x i` raises polynomial degree by at most `1`. -/
private theorem ite_bit_mem_lowDegree {R : Type*} [CommRing R] (i : ι) {g h : (ι → Bool) → R}
    (hg : g ∈ lowDegree R ι D) (hh : h ∈ lowDegree R ι D) :
    (fun x => if x i then g x else h x) ∈ lowDegree R ι (D + 1) := by
  have hEq : (fun x => if x i then g x else h x) =
      (fun x => bitVal R (x i)) * g + (1 - fun x => bitVal R (x i)) * h :=
    funext fun x => by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      cases x i <;> simp [bitVal]
  rw [hEq, Nat.add_comm D 1]
  exact Submodule.add_mem _
    (mul_mem_lowDegree (bitVal_mem_lowDegree (R := R) i) hg)
    (mul_mem_lowDegree (one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := R) i)) hh)

end BitString

/-! ### Canonical query-model `QMA` polynomial barrier -/

namespace Quantum

open Finset BitString Matrix QueryComplexity

section QueryModelQMA

variable {N m : ℕ} {W : Type*} [Fintype W]

private theorem run_add (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₁ ψ₂ : State N W)
    (x : Fin N → Bool) (t : ℕ) :
    run U (ψ₁ + ψ₂) x t = run U ψ₁ x t + run U ψ₂ x t := by
  induction t with
  | zero => exact map_add (U 0) ψ₁ ψ₂
  | succ t ih => simp only [run, ih, map_add]

private theorem run_smul (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (c : ℂ) (ψ : State N W)
    (x : Fin N → Bool) (t : ℕ) :
    run U (c • ψ) x t = c • run U ψ x t := by
  induction t with
  | zero => exact map_smul (U 0) c ψ
  | succ t ih => simp only [run, ih, map_smul]

private theorem run_sum {α : Type*} (s : Finset α) (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (f : α → State N W) (x : Fin N → Bool) (t : ℕ) :
    run U (∑ a ∈ s, f a) x t = ∑ a ∈ s, run U (f a) x t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    induction t with
    | zero => exact map_zero (U 0)
    | succ t ih => simp only [run, ih, map_zero]
  | insert a s ha ih => rw [sum_insert ha, run_add, ih, sum_insert ha]

private theorem inner_projOutcomes_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ (projOutcomes (· ∈ S) φ) (projOutcomes (· ∈ S) ψ) =
      ∑ p ∈ S, star (φ.ofLp p) * ψ.ofLp p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun p hp => by
      simp only [Pi.star_apply, projOutcomes_apply, hp, ↓reduceIte, mul_comm]
  · exact fun p _ hp => by simp only [Pi.star_apply, projOutcomes_apply, hp, ↓reduceIte, zero_mul]

/-- For any unit quantum witness `ψ`, the query-model acceptance probability lies in `[0, 1]`. -/
private theorem classicalOracle_qma_witness_acceptProb_mem_Icc
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) {ψ : Qubits m} (hψ : ‖ψ‖ = 1) (x : Fin N → Bool) :
    0 ≤ measureProb (run U (init ψ) x T) S ∧ measureProb (run U (init ψ) x T) S ≤ 1 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  have hle := measureProb_le_measureProb_univ (run U (init ψ) x T) S
  rwa [measureProb_univ, norm_run, init.norm_map, hψ, one_pow] at hle

/-- **Acceptance POVM matrix of a classical-oracle `QMA` verifier** in the canonical query model:
its `(a, b)` entry is `⟪P_S (run U (init |a⟩) x T), P_S (run U (init |b⟩) x T)⟫`. -/
@[expose] noncomputable def classicalOracleQmaAcceptMatrix [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (x : Fin N → Bool) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun a b =>
    inner ℂ (projOutcomes (· ∈ S) (run U (init (ket a)) x T))
      (projOutcomes (· ∈ S) (run U (init (ket b)) x T))

/-- Entry formula for `classicalOracleQmaAcceptMatrix` as a sum over `S`. -/
theorem classicalOracleQmaAcceptMatrix_apply [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (x : Fin N → Bool) (a b : Fin m → Bool) :
    classicalOracleQmaAcceptMatrix U init T S x a b =
      ∑ p ∈ S, star ((run U (init (ket a)) x T).ofLp p) *
        (run U (init (ket b)) x T).ofLp p :=
  inner_projOutcomes_mem S _ _

/-- The acceptance POVM matrix `M_x` is Hermitian for every oracle `x`. -/
theorem classicalOracleQmaAcceptMatrix_isHermitian [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (x : Fin N → Bool) :
    (classicalOracleQmaAcceptMatrix U init T S x).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, classicalOracleQmaAcceptMatrix]
  exact inner_conj_symm _ _

/-- **Every entry of the acceptance POVM matrix `M_x` has degree at most `2T`** in the classical
oracle `x` (following [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001],
applied entrywise on the basis runs `run U (init |a⟩) x T`). -/
theorem classicalOracleQmaAcceptMatrix_entry_mem_lowDegree [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (a b : Fin m → Bool) :
    (fun x => classicalOracleQmaAcceptMatrix U init T S x a b) ∈
      lowDegree ℂ (Fin N) (2 * T) := by
  have hEq : (fun x => classicalOracleQmaAcceptMatrix U init T S x a b) =
      ∑ p ∈ S,
        (fun x => star ((run U (init (ket a)) x T).ofLp p)) *
          (fun x => (run U (init (ket b)) x T).ofLp p) :=
    funext fun x => by rw [classicalOracleQmaAcceptMatrix_apply, Finset.sum_apply]; rfl
  rw [hEq]
  refine sum_mem_lowDegree S fun p _ => ?_
  have hprod := mul_mem_lowDegree
    (conj_mem_lowDegree (amplitude_mem_lowDegree U (init (ket a)) T p))
    (amplitude_mem_lowDegree U (init (ket b)) T p)
  rwa [← two_mul T] at hprod

/-- **Quadratic-form representation of acceptance probability**: `measureProb (run U (init ψ) x T)`
equals the real part of `∑ a, ∑ b, star (ψ a) * M_x a b * ψ b`. -/
theorem classicalOracle_qma_acceptProb_eq_quadForm [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (ψ : Qubits m) (x : Fin N → Bool) :
    measureProb (run U (init ψ) x T) S =
      (∑ a, ∑ b, star (ψ.ofLp a) * classicalOracleQmaAcceptMatrix U init T S x a b *
        ψ.ofLp b).re := by
  have hexpand : projOutcomes (· ∈ S) (run U (init ψ) x T) =
      ∑ a : Fin m → Bool, ψ.ofLp a • projOutcomes (· ∈ S) (run U (init (ket a)) x T) := by
    conv_lhs => rw [← sum_smul_ket ψ]
    rw [map_sum, run_sum, map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, run_smul, map_smul]
  have hcomplex : (measureProb (run U (init ψ) x T) S : ℂ) =
      ∑ a, ∑ b, star (ψ.ofLp a) * classicalOracleQmaAcceptMatrix U init T S x a b *
        ψ.ofLp b := by
    have hnorm : (measureProb (run U (init ψ) x T) S : ℂ) =
        inner ℂ (projOutcomes (· ∈ S) (run U (init ψ) x T))
          (projOutcomes (· ∈ S) (run U (init ψ) x T)) := by
      rw [inner_self_eq_norm_sq_to_K, ← norm_projOutcomes_sq_mem, Complex.ofReal_pow]
      rfl
    rw [hnorm, hexpand, sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [classicalOracleQmaAcceptMatrix, starRingEnd_apply]
    ring
  rw [← hcomplex, Complex.ofReal_re]

/-- **Query-model yes-instance certificate polynomial**: if a `T`-query `QMA` verifier decides a
promise `(Yes, No)` on `Fin N → Bool` with completeness `c` and soundness `s`, then every `x ∈ Yes`
admits a real polynomial `p ∈ lowDegree ℝ (Fin N) (2 * T)` bounded in `[0, 1]` with `c ≤ p x` and
`p y ≤ s` for all `y ∈ No`. -/
theorem classicalOracle_qma_yes_certificate_poly
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) {Yes No : Set (Fin N → Bool)} {c s : ℝ}
    (hYes : ∀ x ∈ Yes, ∃ ψ : Qubits m, ‖ψ‖ = 1 ∧ c ≤ measureProb (run U (init ψ) x T) S)
    (hNo : ∀ y ∈ No, ∀ ψ : Qubits m, ‖ψ‖ = 1 → measureProb (run U (init ψ) y T) S ≤ s)
    {x : Fin N → Bool} (hx : x ∈ Yes) :
    ∃ p : (Fin N → Bool) → ℝ,
      p ∈ lowDegree ℝ (Fin N) (2 * T) ∧ (∀ y, 0 ≤ p y ∧ p y ≤ 1) ∧ c ≤ p x ∧
        ∀ y ∈ No, p y ≤ s := by
  obtain ⟨ψ, hψ, hc⟩ := hYes x hx
  exact ⟨fun y => measureProb (run U (init ψ) y T) S,
    measureProb_run_mem_lowDegree U (init ψ) T S,
    fun y => classicalOracle_qma_witness_acceptProb_mem_Icc U init T S hψ y,
    hc, fun y hy => hNo y hy ψ hψ⟩

end QueryModelQMA

/-! ### Classical truth tables as involutive unitary oracles -/

section BitTableUnitaryOracle

/-- The `(n + 1)`-qubit coherent XOR permutation `|q, b⟩ ↦ |q, b ^^ f q⟩` induced by a Boolean
truth table `f : (Fin n → Bool) → Bool`. -/
@[expose] def bitTablePerm (n : ℕ) (f : (Fin n → Bool) → Bool) :
    Equiv.Perm (Fin (n + 1) → Bool) :=
  let step : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) := fun z =>
    Function.update z (Fin.last n) (z (Fin.last n) ^^ f (Fin.init z))
  have hinv : Function.Involutive step := fun z => by
    have hinit : Fin.init (step z) = Fin.init z := funext fun i => by
      simp only [Fin.init, step, Function.update_of_ne (Fin.castSucc_ne_last i)]
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [step, Function.update_self, hinit]
      cases z (Fin.last n) <;> cases f (Fin.init z) <;> rfl
    · simp only [step, Function.update_of_ne hj]
  ⟨step, step, hinv, hinv⟩

@[simp] theorem bitTablePerm_apply (n : ℕ) (f : (Fin n → Bool) → Bool) (z : Fin (n + 1) → Bool) :
    bitTablePerm n f z = Function.update z (Fin.last n) (z (Fin.last n) ^^ f (Fin.init z)) :=
  rfl

theorem bitTablePerm_involutive (n : ℕ) (f : (Fin n → Bool) → Bool) :
    Function.Involutive (bitTablePerm n f) :=
  (bitTablePerm n f).left_inv

/-- Embed a Boolean truth table `f : (Fin n → Bool) → Bool` into `UnitaryOracle`: at arity `n + 1`
it applies `Gate.ofPerm (bitTablePerm n f)`, and at every other arity it acts as `1`. -/
@[expose] noncomputable def bitTableUnitaryOracle (n : ℕ) (f : (Fin n → Bool) → Bool) :
    UnitaryOracle := fun k =>
  if h : k = n + 1 then h ▸ Gate.ofPerm (bitTablePerm n f) else 1

@[simp] theorem bitTableUnitaryOracle_self (n : ℕ) (f : (Fin n → Bool) → Bool) :
    bitTableUnitaryOracle n f (n + 1) = Gate.ofPerm (bitTablePerm n f) := by
  simp only [bitTableUnitaryOracle, ↓reduceDIte]

@[simp] theorem bitTableUnitaryOracle_ne (n : ℕ) (f : (Fin n → Bool) → Bool) {k : ℕ}
    (hk : k ≠ n + 1) :
    bitTableUnitaryOracle n f k = 1 := by
  simp only [bitTableUnitaryOracle, hk, ↓reduceDIte]

/-- Every gate in `bitTableUnitaryOracle n f` is its own inverse. -/
theorem bitTableUnitaryOracle_inv (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) :
    (bitTableUnitaryOracle n f k)⁻¹ = bitTableUnitaryOracle n f k := by
  by_cases hk : k = n + 1
  · subst hk
    rw [bitTableUnitaryOracle_self, Gate.ofPerm_inv]
    rfl
  · rw [bitTableUnitaryOracle_ne n f hk, inv_one]

/-- On positive query width `0 < n`, `bitTableUnitaryOracle n f` agrees with
`languageUnitaryOracle A` at arity `n + 1` whenever `f` agrees with `languageOracleBit A`. -/
theorem bitTableUnitaryOracle_eq_languageUnitaryOracle {n : ℕ} (hn : 0 < n)
    (A : Set (List Bool)) {f : (Fin n → Bool) → Bool}
    (hf : ∀ q, f q = languageOracleBit A q) :
    bitTableUnitaryOracle n f (n + 1) = languageUnitaryOracle A (n + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [bitTableUnitaryOracle_self, languageUnitaryOracle_apply]
  congr 1; ext z j
  simp only [bitTablePerm_apply, languageUnitaryPerm, Equiv.coe_fn_mk, hf]

end BitTableUnitaryOracle

/-! ### Polynomial degree barrier for `UnitaryOracleCircuit` and uniform `QMA` verifiers -/

section UnitaryOraclePolynomialBarrier

private theorem eval_const_placedGate_mem_lowDegree {n W d : ℕ} (pg : PlacedGate W)
    (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f => (pg.eval (ψ f)).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d := by
  have hEq : (fun f => (pg.eval (ψ f)).ofLp y) =
      ∑ x : Fin W → Bool, (pg.matrix : Matrix _ _ ℂ) y x • fun f => (ψ f).ofLp x :=
    funext fun f => by
      simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
  rw [hEq]
  exact sum_mem_lowDegree univ fun x _ => Submodule.smul_mem _ _ (hψ x)

private theorem splitEquiv_symm_bitTablePerm {n W : ℕ} (f : (Fin n → Bool) → Bool)
    (A : Fin (n + 1) ↪ Fin W) (y : Fin W → Bool) :
    (splitEquiv A).symm ((bitTablePerm n f).symm (y ∘ A), (splitEquiv A y).2) =
      if f (Fin.init (y ∘ A)) then
        Function.update y (A (Fin.last n)) (!y (A (Fin.last n)))
      else y := by
  change (splitEquiv A).symm
    (Function.update (y ∘ A) (Fin.last n) (y (A (Fin.last n)) ^^ f (Fin.init (y ∘ A))),
      (splitEquiv A y).2) = _
  cases f (Fin.init (y ∘ A))
  · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    rw [show Function.update (y ∘ A) (Fin.last n) (y (A (Fin.last n))) = y ∘ A from
      Function.update_eq_self _ _]
    exact (splitEquiv A).symm_apply_apply y
  · simp only [Bool.xor_true, ↓reduceIte]
    exact splitEquiv_symm_update A y (Fin.last n) (!y (A (Fin.last n)))

private theorem eval_bitTableUnitaryOracle_mem_lowDegree {n W d : ℕ}
    (A : Fin (n + 1) ↪ Fin W) (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f => (unitaryEquiv (place A (bitTableUnitaryOracle n f (n + 1))) (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + 1) := by
  have hEq :
      (fun f => (unitaryEquiv (place A (bitTableUnitaryOracle n f (n + 1))) (ψ f)).ofLp y) =
      fun f => if f (Fin.init (y ∘ A)) then
        (ψ f).ofLp (Function.update y (A (Fin.last n)) (!y (A (Fin.last n))))
      else (ψ f).ofLp y :=
    funext fun f => by
      rw [bitTableUnitaryOracle_self, eval_place_ofPerm_apply, splitEquiv_symm_bitTablePerm]
      exact apply_ite (ψ f).ofLp _ _ _
  exact hEq ▸ ite_bit_mem_lowDegree (Fin.init (y ∘ A)) (hψ _) (hψ y)

private theorem eval_queryCode_bitTableUnitaryOracle_mem_lowDegree {n W d : ℕ}
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed W)
    (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f => ((q.toPlacedGate (bitTableUnitaryOracle n f) hq).eval (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + if q.wires.length = n + 1 then 1 else 0) := by
  by_cases hlen : q.wires.length = n + 1
  · rw [ite_eq_left hlen]
    rcases q with ⟨inv, ctrl, wires⟩
    dsimp only at hlen
    have hcore (f : (Fin n → Bool) → Bool) :
        (bif inv then (bitTableUnitaryOracle n f wires.length)⁻¹
          else bitTableUnitaryOracle n f wires.length) =
        bitTableUnitaryOracle n f wires.length := by
      rw [bitTableUnitaryOracle_inv, Bool.cond_self]
    have haux : ∀ (k : ℕ) (hk : k = n + 1) (A : Fin k ↪ Fin W),
        (fun f => (unitaryEquiv (place A (bitTableUnitaryOracle n f k)) (ψ f)).ofLp y) ∈
          lowDegree ℂ (Fin n → Bool) (d + 1) := by
      rintro _ rfl A
      exact eval_bitTableUnitaryOracle_mem_lowDegree A ψ hψ y
    cases ctrl with
    | none =>
      change (fun f => (unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hq)
          (bif inv then (bitTableUnitaryOracle n f wires.length)⁻¹
            else bitTableUnitaryOracle n f wires.length)) (ψ f)).ofLp y) ∈ _
      simp_rw [hcore]
      exact haux wires.length hlen (UnitaryOracleQueryCode.targetEmb hq)
    | some c =>
      have hEq :
          (fun f => ((UnitaryOracleQueryCode.toPlacedGate (bitTableUnitaryOracle n f)
              ⟨inv, some c, wires⟩ hq).eval (ψ f)).ofLp y) =
          if y ⟨c, (hq.2.2 c rfl).1⟩ = false then fun f => (ψ f).ofLp y
          else fun f => (unitaryEquiv
            (place (UnitaryOracleQueryCode.targetEmb hq) (bitTableUnitaryOracle n f wires.length))
            (ψ f)).ofLp y := by
        funext f
        change (unitaryEquiv (place (UnitaryOracleQueryCode.controlledEmb hq rfl)
            (Gate.controlledGate (bif inv then (bitTableUnitaryOracle n f wires.length)⁻¹
              else bitTableUnitaryOracle n f wires.length))) (ψ f)).ofLp y = _
        rw [hcore, eval_place_controlledGate_apply (UnitaryOracleQueryCode.targetEmb hq)
          ⟨c, (hq.2.2 c rfl).1⟩ (UnitaryOracleQueryCode.controlledEmb hq rfl)
          (Fin.ext rfl) (fun _ => Fin.ext rfl)]
        split_ifs <;> rfl
      rw [hEq]
      split_ifs
      · exact lowDegree_mono (Nat.le_succ d) (hψ y)
      · exact haux wires.length hlen (UnitaryOracleQueryCode.targetEmb hq)
  · rw [ite_eq_right hlen, Nat.add_zero]
    have hconst (f : (Fin n → Bool) → Bool) :
        q.toPlacedGate (bitTableUnitaryOracle n f) hq = q.toPlacedGate (fun _ => 1) hq := by
      simp only [UnitaryOracleQueryCode.toPlacedGate, bitTableUnitaryOracle_ne n f hlen]
    simpa only [hconst] using
      eval_const_placedGate_mem_lowDegree (q.toPlacedGate (fun _ => 1) hq) ψ hψ y

private theorem bitTableUnitaryOracle_amplitude_mem_lowDegree_of_state {n W d : ℕ}
    (codes : UnitaryOracleCircuit)
    (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f =>
      ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval
        (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + UnitaryOracleCircuit.queryCountAt (n + 1) codes) := by
  induction codes generalizing d ψ y with
  | nil =>
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil,
      UnitaryOracleCircuit.queryCountAt, List.countP_nil, Nat.add_zero]
    exact hψ y
  | cons g gs ih =>
    cases g with
    | gate c =>
      have hcnt : UnitaryOracleCircuit.queryCountAt (n + 1) (UnitaryOracleGateCode.gate c :: gs) =
          UnitaryOracleCircuit.queryCountAt (n + 1) gs := by
        simp only [UnitaryOracleCircuit.queryCountAt, List.countP_cons,
          UnitaryOracleGateCode.isQueryAt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hcnt]
      cases hc : c.toPlacedGate? W with
      | none =>
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hc]
        exact ih ψ hψ y
      | some pg =>
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hc, Circuit.eval_cons]
        exact ih (fun f => pg.eval (ψ f))
          (fun z => eval_const_placedGate_mem_lowDegree pg ψ hψ z) y
    | query q =>
      have hcnt :
          UnitaryOracleCircuit.queryCountAt (n + 1) (UnitaryOracleGateCode.query q :: gs) =
          UnitaryOracleCircuit.queryCountAt (n + 1) gs +
            if q.wires.length = n + 1 then 1 else 0 := by
        simp only [UnitaryOracleCircuit.queryCountAt, List.countP_cons,
          UnitaryOracleGateCode.isQueryAt, decide_eq_true_eq]
      rw [hcnt, show d + (UnitaryOracleCircuit.queryCountAt (n + 1) gs +
          if q.wires.length = n + 1 then 1 else 0) =
        (d + if q.wires.length = n + 1 then 1 else 0) +
          UnitaryOracleCircuit.queryCountAt (n + 1) gs by omega]
      by_cases hq : q.WellFormed W
      · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hq, ↓reduceDIte, Circuit.eval_cons]
        exact ih (fun f => (q.toPlacedGate (bitTableUnitaryOracle n f) hq).eval (ψ f))
          (fun z => eval_queryCode_bitTableUnitaryOracle_mem_lowDegree q hq ψ hψ z) y
      · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hq, ↓reduceDIte]
        exact ih ψ (fun z => lowDegree_mono (Nat.le_add_right d _) (hψ z)) y

/-- **Amplitude degree bound for `UnitaryOracleCircuit` against `bitTableUnitaryOracle`**:
for every circuit `codes` (uncontrolled or controlled, forward or inverse queries), initial state
`ψ`, and basis outcome `y`, the final amplitude lies in
`lowDegree ℂ (Fin n → Bool) (codes.queryCountAt (n + 1))`. -/
theorem bitTableUnitaryOracle_amplitude_mem_lowDegree (n W : ℕ)
    (codes : UnitaryOracleCircuit) (ψ : Qubits W) (y : Fin W → Bool) :
    (fun f : (Fin n → Bool) → Bool =>
      ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (codes.queryCountAt (n + 1)) := by
  simpa only [Nat.zero_add] using bitTableUnitaryOracle_amplitude_mem_lowDegree_of_state
    (n := n) (d := 0) codes (fun _ => ψ) (fun z => const_mem_lowDegree 0 (ψ.ofLp z)) y

/-- **Measurement-probability degree bound for `UnitaryOracleCircuit`**: for any outcome set `S`,
the probability of measuring an outcome in `S` lies in
`lowDegree ℝ (Fin n → Bool) (2 * codes.queryCountAt (n + 1))`. -/
theorem bitTableUnitaryOracle_measureProb_mem_lowDegree (n W : ℕ)
    (codes : UnitaryOracleCircuit) (ψ : Qubits W) (S : Finset (Fin W → Bool)) :
    (fun f : (Fin n → Bool) → Bool =>
      measureProb ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ)
        S) ∈
      lowDegree ℝ (Fin n → Bool) (2 * codes.queryCountAt (n + 1)) := by
  rw [show (fun f : (Fin n → Bool) → Bool =>
      measureProb ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ)
        S) =
      ∑ y ∈ S, fun f =>
        ‖((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ).ofLp y‖ ^
          2 from funext fun f => by simp only [measureProb, Finset.sum_apply]]
  exact sum_mem_lowDegree S fun y _ =>
    norm_sq_mem_lowDegree (bitTableUnitaryOracle_amplitude_mem_lowDegree n W codes ψ y)

/-- **Uniform `QMA` verifier witness polynomial degree bound**: for every uniform verifier family
`V`, input `x`, and quantum witness `ψ`, the acceptance probability as a function of `f` lies in
`lowDegree ℝ (Fin n → Bool) (2 * (V.description x.length).instructions.queryCountAt (n + 1))`. -/
theorem bitTableUnitaryOracle_qma_witness_poly_degree_le
    (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    (fun f : (Fin n → Bool) → Bool => V.acceptProb (bitTableUnitaryOracle n f) x ψ) ∈
      lowDegree ℝ (Fin n → Bool)
        (2 * (V.description x.length).instructions.queryCountAt (n + 1)) :=
  bitTableUnitaryOracle_measureProb_mem_lowDegree n (V.description x.length).width
    (V.description x.length).instructions (V.initialState x ψ) (accepting _)

/-- For a unit witness `ψ`, the acceptance probability of `V` lies in `[0, 1]`. -/
private theorem bitTableUnitaryOracle_qma_acceptProb_mem_Icc
    (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) (x : List Bool)
    {ψ : Qubits (V.description x.length).witnessLength} (hψ : ‖ψ‖ = 1)
    (f : (Fin n → Bool) → Bool) :
    0 ≤ V.acceptProb (bitTableUnitaryOracle n f) x ψ ∧
      V.acceptProb (bitTableUnitaryOracle n f) x ψ ≤ 1 := by
  refine ⟨V.acceptProb_nonneg _ x ψ, (measureProb_le_measureProb_univ _ _).trans_eq ?_⟩
  rw [measureProb_univ, UniformUnitaryOracleVerifierFamily.run, Circuit.norm_eval,
    LinearIsometry.norm_map, hψ, one_pow]

/-- **Yes-instance certificate polynomial for a uniform `QMA` verifier**
(following [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001],
applied to an accepting witness against `bitTableUnitaryOracle`): if `V` verifies a promise
`(Yes, No)` of Boolean truth tables `f : (Fin n → Bool) → Bool` with completeness `c` and
soundness `s`, then every `f ∈ Yes` admits a real polynomial
`p ∈ lowDegree ℝ (Fin n → Bool) (2 * T)` bounded in `[0, 1]` with `c ≤ p f` and `p g ≤ s` for all
`g ∈ No`, where `T = (V.description x.length).instructions.queryCountAt (n + 1)`. -/
theorem bitTableUnitaryOracle_qma_yes_certificate_poly
    (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) (x : List Bool)
    {Yes No : Set ((Fin n → Bool) → Bool)} {c s : ℝ}
    (hYes : ∀ f ∈ Yes, ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb (bitTableUnitaryOracle n f) x ψ)
    (hNo : ∀ g ∈ No, ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb (bitTableUnitaryOracle n g) x ψ ≤ s)
    {f : (Fin n → Bool) → Bool} (hf : f ∈ Yes) :
    ∃ p : ((Fin n → Bool) → Bool) → ℝ,
      p ∈ lowDegree ℝ (Fin n → Bool)
        (2 * (V.description x.length).instructions.queryCountAt (n + 1)) ∧
      (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧ c ≤ p f ∧ ∀ g ∈ No, p g ≤ s := by
  obtain ⟨ψ, hψ, hc⟩ := hYes f hf
  exact ⟨fun g => V.acceptProb (bitTableUnitaryOracle n g) x ψ,
    bitTableUnitaryOracle_qma_witness_poly_degree_le V n x ψ,
    fun g => bitTableUnitaryOracle_qma_acceptProb_mem_Icc V n x hψ g,
    hc, fun g hg => hNo g hg ψ hψ⟩

/-! ### Fixed-witness approximate-degree and block-sensitivity bounds -/

/-- **Approximate-degree lower bound for `UnitaryOracleCircuit` against `bitTableUnitaryOracle`**:
if a circuit `codes` with a fixed initial state `ψ` approximates a total Boolean property
`F : BooleanFunction (2 ^ n)` within `ε`, then `adeg_ε(F) ≤ 2 * codes.queryCountAt (n + 1)`. -/
theorem bitTableUnitaryOracle_approxDegree_le_two_mul {n W : ℕ} {F : BooleanFunction (2 ^ n)}
    {ε : ℝ≥0} (codes : UnitaryOracleCircuit) (ψ : Qubits W)
    (h : ∀ x : BitString (2 ^ n),
      |measureProb ((UnitaryOracleCircuit.toCircuit W
          (bitTableUnitaryOracle n (x ∘ BitString.equivFin n)) codes).eval ψ) (accepting W) -
        bitVal ℝ (F x)| ≤ ε) :
    approxDegree ε F ≤ 2 * codes.queryCountAt (n + 1) :=
  approxDegree_le_of_mem_lowDegree
    (comp_mem_lowDegree (φ := fun x : BitString (2 ^ n) => x ∘ BitString.equivFin n)
      (fun i => bitVal_mem_lowDegree (BitString.equivFin n i))
      (bitTableUnitaryOracle_measureProb_mem_lowDegree n W codes ψ (accepting W))) h

/-- **Nisan–Szegedy block-sensitivity bound for `UnitaryOracleCircuit`**: if a circuit `codes`
with a unit initial state `ψ` computes a total Boolean property `F : BooleanFunction (2 ^ n)` with
error at most `1 / 3`, then `bs(F) ≤ 16 * (codes.queryCountAt (n + 1)) ^ 2`. -/
theorem bitTableUnitaryOracle_blockSensitivity_le_sixteen_mul_sq {n W : ℕ}
    {F : BooleanFunction (2 ^ n)} (codes : UnitaryOracleCircuit) {ψ : Qubits W} (hψ : ‖ψ‖ = 1)
    (h : ∀ x : BitString (2 ^ n),
      |measureProb ((UnitaryOracleCircuit.toCircuit W
          (bitTableUnitaryOracle n (x ∘ BitString.equivFin n)) codes).eval ψ) (accepting W) -
        bitVal ℝ (F x)| ≤ 1 / 3) :
    blockSensitivity F ≤ 16 * codes.queryCountAt (n + 1) ^ 2 := by
  have hns := one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc
    (comp_mem_lowDegree (φ := fun x : BitString (2 ^ n) => x ∘ BitString.equivFin n)
      (fun i => bitVal_mem_lowDegree (BitString.equivFin n i))
      (bitTableUnitaryOracle_measureProb_mem_lowDegree n W codes ψ (accepting W))) h
    (δ := 0) (fun x => ⟨by simpa only [neg_zero] using measureProb_nonneg _ _, by
      simpa only [add_zero, measureProb_univ, Circuit.norm_eval, hψ, one_pow] using
        measureProb_le_measureProb_univ
          ((UnitaryOracleCircuit.toCircuit W
            (bitTableUnitaryOracle n (x ∘ BitString.equivFin n)) codes).eval ψ) (accepting W)⟩)
    (by norm_num)
  cast_linarith

end UnitaryOraclePolynomialBarrier

end Quantum

end Cslib
