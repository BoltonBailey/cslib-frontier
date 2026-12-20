/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Tableau
public import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Soundness
public import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Tactic.LinarithCast
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer measurement dichotomy, CHP Born-rule simulation, and `T |+⟩` impossibility

This module establishes exact computable CHP stabilizer–destabilizer tableau soundness and
Born-rule measurement simulation — the algebraic/simulation half of the Gottesman–Knill
theorem ([Gottesman1998]; [AaronsonGottesman2004]) — on the canonical
pure-unitary quantum circuit model `Cslib.Quantum.Circuit` (circuits started on a
computational basis state `|x⟩` with a single final
computational-basis measurement; single-step post-measurement state updates are formalized in
`measureUpdateRandom` and `tableauStabilizes_measureUpdateRandom`):

1. **Single-qubit computational-basis measurement dichotomy:** for any normalized stabilizer state
   `ψ` stabilized by a valid tableau `T`, measuring qubit `a` in the computational basis yields
   either a deterministic outcome `{0, 1}` (determined by `deterministicSign T a`) or a uniform
   random outcome `1 / 2` (whenever some stabilizer row anticommutes with `Z_a`), and in the random
   branch `measureUpdateRandom` tracks the exact normalized post-measurement stabilizer state.
2. **Multi-qubit outcome probabilities:** iterating single-qubit tableau measurement updates over
   qubits `0, ..., n - 1` (`multiMeasureAux`, `tableauOutcomeProb`) computes exact Born-rule
   probabilities `measureProb ψ {y} = tableauOutcomeProb T y` and proves the dyadic support theorem
   `measureProb (C.run x) {y} ∈ {0} ∪ {2^{-r} | r ≤ n}`.
3. **Headline CHP Born-rule simulation theorems:** lossless compilation and exact computable CHP
   tableau evaluation of single-qubit marginals (`gottesman_knill_single_qubit_simulation`), exact
   full outcome probabilities (`gottesman_knill_outcome_prob_exact`,
   `gottesman_knill_circuit_measure_eq`), and the dyadic outcome law
   (`gottesman_knill_outcome_prob_dyadic`).
4. **Non-Clifford impossibility corollaries:** measuring `H (T |+⟩)` in the computational basis
   yields probability `(2 + √2) / 4 ∉ ℚ`, proving that no Clifford circuit can prepare `T |+⟩` up
   to global phase (`tPlus_not_clifford_preparable`) or realize its `X`-basis marginal on any wire
   of an `n`-qubit Clifford circuit (`tPlus_marginal_not_clifford_preparable`).

## Main definitions

* `Cslib.Quantum.GottesmanKnill.bitOutcome`, `Cslib.Quantum.GottesmanKnill.singleMeasureProb`,
  `Cslib.Quantum.GottesmanKnill.postMeasureStateRandom`: single-qubit measurement event,
  tableau probability formula, and post-measurement state.
* `Cslib.Quantum.GottesmanKnill.multiMeasureAux`,
  `Cslib.Quantum.GottesmanKnill.tableauOutcomeProb`: multi-qubit sequential tableau measurement
  and exact outcome probability algorithm.
* `Cslib.Quantum.GottesmanKnill.tPlusCircuit`: canonical 1-qubit non-Clifford circuit preparing
  `T |+⟩`.

## Main results

* `Cslib.Quantum.GottesmanKnill.measureProb_single_deterministic`,
  `Cslib.Quantum.GottesmanKnill.measureProb_single_random`,
  `Cslib.Quantum.GottesmanKnill.norm_postMeasureStateRandom`,
  `Cslib.Quantum.GottesmanKnill.tableauStabilizes_measureUpdateRandom`,
  `Cslib.Quantum.GottesmanKnill.measureProb_single_eq_singleMeasureProb`,
  `Cslib.Quantum.GottesmanKnill.singleMeasureProb_mem_zero_half_one`:
  single-qubit measurement dichotomy and post-measurement stabilizer soundness.
* `Cslib.Quantum.GottesmanKnill.measureProb_singleton_eq_tableauOutcomeProb`,
  `Cslib.Quantum.GottesmanKnill.tableauOutcomeProb_dyadic`:
  exact multi-qubit outcome probability formula and dyadic support theorem.
* `Cslib.Quantum.GottesmanKnill.gottesman_knill_single_qubit_simulation`,
  `Cslib.Quantum.GottesmanKnill.gottesman_knill_outcome_prob_exact`,
  `Cslib.Quantum.GottesmanKnill.gottesman_knill_outcome_prob_dyadic`,
  `Cslib.Quantum.GottesmanKnill.gottesman_knill_circuit_measure_eq`:
  headline CHP Born-rule simulation theorems on `Cslib.Quantum.Circuit`.
* `Cslib.Quantum.GottesmanKnill.measureProb_hadamard_tPlus_zero`,
  `Cslib.Quantum.GottesmanKnill.tPlus_not_clifford_preparable`,
  `Cslib.Quantum.GottesmanKnill.tPlus_marginal_not_clifford_preparable`:
  exact `H (T |+⟩)` outcome probability `(2 + √2) / 4` and impossibility of preparing `T |+⟩` with
  Clifford circuits.

## References

* [D. Gottesman, *The Heisenberg Representation of Quantum Computers*][Gottesman1998]
* [S. Aaronson and D. Gottesman, *Improved Simulation of Stabilizer Circuits*,
  Phys. Rev. A 70, 052328 (2004)][AaronsonGottesman2004]
-/

public section

open Matrix

namespace Cslib.Quantum.GottesmanKnill

variable {n : ℕ}

/-! ### Single-qubit computational-basis measurement dichotomy -/

/-- The subset of `n`-qubit computational basis outcomes where qubit `a` equals `b`. -/
@[expose] def bitOutcome (a : Fin n) (b : Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun y => y a = b)

@[simp] theorem mem_bitOutcome (a : Fin n) (b : Bool) (y : Fin n → Bool) :
    y ∈ bitOutcome a b ↔ y a = b := by
  simp only [bitOutcome, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Single-qubit computational-basis measurement probability computed purely from a tableau `T`. -/
@[expose] noncomputable def singleMeasureProb (T : Tableau n) (a : Fin n) (b : Bool) : ℝ :=
  match firstAnticommutingStab T a with
  | none => if b = deterministicSign T a then 1 else 0
  | some _ => 1 / 2

/-- Normalized post-measurement state after observing a random-branch outcome `b` on qubit `a`. -/
@[expose] noncomputable def postMeasureStateRandom (a : Fin n) (b : Bool) (ψ : Qubits n) :
    Qubits n :=
  WithLp.toLp 2 (fun y => if y a = b then ((Real.sqrt 2 : ℝ) : ℂ) * ψ.ofLp y else 0)

@[simp] theorem postMeasureStateRandom_apply (a : Fin n) (b : Bool) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (postMeasureStateRandom a b ψ).ofLp y =
      if y a = b then ((Real.sqrt 2 : ℝ) : ℂ) * ψ.ofLp y else 0 :=
  rfl

private theorem ofLp_eq_zero_of_stabilizes_singleZSign {a : Fin n} {r : Bool} {ψ : Qubits n}
    (h : Stabilizes (PauliRow.singleZSign a r) ψ) {y : Fin n → Bool} (hy : y a ≠ r) :
    ψ.ofLp y = 0 := by
  have hmul := congrFun h y
  rw [PauliRow.toMatrix_singleZSign_mulVec, ite_eq_right hy, neg_one_mul] at hmul
  have h2 : (2 : ℂ) * ψ.ofLp y = 0 := by linear_combination -hmul
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem measureProb_eq_one_of_support {ψ : Qubits n} {S : Finset (Fin n → Bool)}
    (hψ : ‖ψ‖ = 1) (hout : ∀ y, y ∉ S → ψ.ofLp y = 0) :
    measureProb ψ S = 1 := by
  have hsub : measureProb ψ S = measureProb ψ Finset.univ :=
    Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by simp [hout y hy]
  rw [hsub, measureProb_univ, hψ, one_pow]

/-- Deterministic branch of single-qubit measurement: when every stabilizer commutes with `Z_a`,
the outcome on qubit `a` equals `deterministicSign T a` with certainty. -/
theorem measureProb_single_deterministic {T : Tableau n} {ψ : Qubits n}
    (hV : T.IsValid) (hS : TableauStabilizes T ψ) (hψ : ‖ψ‖ = 1)
    {a : Fin n} (hnone : firstAnticommutingStab T a = none) (b : Bool) :
    measureProb ψ (bitOutcome a b) = if b = deterministicSign T a then 1 else 0 := by
  have hZ : Stabilizes (PauliRow.singleZSign a (deterministicSign T a)) ψ := by
    rw [← deterministicAcc_eq_singleZSign hV a ((firstAnticommutingStab_eq_none_iff T a).mp hnone)]
    exact stabilizes_deterministicAcc hV hS a
  split_ifs with hb
  · exact measureProb_eq_one_of_support hψ fun y hy =>
      ofLp_eq_zero_of_stabilizes_singleZSign hZ (by simpa [hb] using hy)
  · exact Finset.sum_eq_zero fun y hy => by
      have hne : y a ≠ deterministicSign T a := by simpa [(mem_bitOutcome ..).mp hy] using hb
      simp [ofLp_eq_zero_of_stabilizes_singleZSign hZ hne]

private theorem bitOutcome_disjoint (a : Fin n) :
    Disjoint (bitOutcome a false) (bitOutcome a true) :=
  Finset.disjoint_left.mpr fun _ h0 h1 => by simp_all [mem_bitOutcome]

private theorem bitOutcome_union (a : Fin n) :
    bitOutcome a false ∪ bitOutcome a true = Finset.univ := by
  ext y
  cases h : y a <;> simp [h]

private theorem measureProb_bitOutcome_add (ψ : Qubits n) (a : Fin n) :
    measureProb ψ (bitOutcome a false) + measureProb ψ (bitOutcome a true) = ‖ψ‖ ^ 2 := by
  rw [measureProb, measureProb, ← Finset.sum_union (bitOutcome_disjoint a), bitOutcome_union,
    ← measureProb, measureProb_univ]

private theorem star_dotProduct_singleZ_mulVec (ψ : Qubits n) (a : Fin n) :
    star ψ.ofLp ⬝ᵥ ((PauliRow.singleZ a).toMatrix *ᵥ ψ.ofLp) =
      ((measureProb ψ (bitOutcome a false) - measureProb ψ (bitOutcome a true) : ℝ) : ℂ) := by
  have hterm (y : Fin n → Bool) :
      star ψ.ofLp y * ((PauliRow.singleZ a).toMatrix *ᵥ ψ.ofLp) y =
        (if y a = false then (1 : ℂ) else -1) * ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Pi.star_apply, show ((PauliRow.singleZ a).toMatrix *ᵥ ψ.ofLp) y = _ from
      PauliRow.toMatrix_singleZSign_mulVec a false ψ.ofLp y,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    ring
  rw [dotProduct, ← bitOutcome_union a, Finset.sum_union (bitOutcome_disjoint a),
    Complex.ofReal_sub, sub_eq_add_neg, measureProb, measureProb,
    Complex.ofReal_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun y hy => ?_ <;>
    · rw [hterm]
      simp [(mem_bitOutcome ..).mp hy]

/-- Random branch of single-qubit measurement: when some stabilizer row `p` anticommutes with
`Z_a`, measuring qubit `a` gives each outcome `b ∈ {false, true}` with probability `1 / 2`. -/
theorem measureProb_single_random {T : Tableau n} {ψ : Qubits n}
    (hS : TableauStabilizes T ψ) (hψ : ‖ψ‖ = 1)
    {a p : Fin n} (hsome : firstAnticommutingStab T a = some p) (b : Bool) :
    measureProb ψ (bitOutcome a b) = 1 / 2 := by
  let P := (T.stab p).toMatrix
  let Z := (PauliRow.singleZ a).toMatrix
  have hanti : P * Z = -(Z * P) := by
    simpa [P, Z, firstAnticommutingStab_eq_some_x hsome] using
      PauliRow.toMatrix_comm_sign (T.stab p) (PauliRow.singleZ a)
  have hexp_neg : star ψ.ofLp ⬝ᵥ (Z *ᵥ ψ.ofLp) = -(star ψ.ofLp ⬝ᵥ (Z *ᵥ ψ.ofLp)) := by
    calc star ψ.ofLp ⬝ᵥ (Z *ᵥ ψ.ofLp)
        = star (P *ᵥ ψ.ofLp) ⬝ᵥ (Z *ᵥ ψ.ofLp) := by rw [hS p]
      _ = star ψ.ofLp ⬝ᵥ ((P * Z) *ᵥ ψ.ofLp) := by
          rw [Matrix.star_mulVec, (T.stab p).toMatrix_isHermitian.eq,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = -(star ψ.ofLp ⬝ᵥ (Z *ᵥ ψ.ofLp)) := by
          rw [hanti, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, hS p]
  have hdiff : measureProb ψ (bitOutcome a false) - measureProb ψ (bitOutcome a true) = 0 :=
    Complex.ofReal_eq_zero.mp <| by
      rw [← star_dotProduct_singleZ_mulVec ψ a]
      linear_combination (1 / 2 : ℂ) * hexp_neg
  have hsum : measureProb ψ (bitOutcome a false) + measureProb ψ (bitOutcome a true) = 1 := by
    rw [measureProb_bitOutcome_add, hψ, one_pow]
  cases b <;> linarith

private theorem norm_sq_postMeasureStateRandom_apply (a : Fin n) (b : Bool)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ‖(postMeasureStateRandom a b ψ).ofLp y‖ ^ 2 =
      if y a = b then 2 * ‖ψ.ofLp y‖ ^ 2 else 0 := by
  split_ifs with hy
  · simp [postMeasureStateRandom_apply, hy, mul_pow]
  · simp [postMeasureStateRandom_apply, hy]

private theorem norm_sq_postMeasureStateRandom (a : Fin n) (b : Bool) (ψ : Qubits n) :
    ‖postMeasureStateRandom a b ψ‖ ^ 2 = 2 * measureProb ψ (bitOutcome a b) := by
  simp only [EuclideanSpace.norm_sq_eq, norm_sq_postMeasureStateRandom_apply, measureProb,
    Finset.mul_sum, bitOutcome, Finset.sum_filter, mul_ite, mul_zero]

/-- The post-measurement state in a random measurement branch is a unit vector. -/
theorem norm_postMeasureStateRandom {T : Tableau n} {ψ : Qubits n}
    (hS : TableauStabilizes T ψ) (hψ : ‖ψ‖ = 1)
    {a p : Fin n} (hsome : firstAnticommutingStab T a = some p) (b : Bool) :
    ‖postMeasureStateRandom a b ψ‖ = 1 := by
  have hsq : ‖postMeasureStateRandom a b ψ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_postMeasureStateRandom, measureProb_single_random hS hψ hsome b]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem postMeasureStateRandom_eq_proj (a : Fin n) (b : Bool) (ψ : Qubits n) :
    (postMeasureStateRandom a b ψ).ofLp =
      (((Real.sqrt 2 : ℝ) : ℂ) / 2) •
        ((1 + (PauliRow.singleZSign a b).toMatrix) *ᵥ ψ.ofLp) := by
  ext y
  simp only [postMeasureStateRandom_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
    Matrix.one_mulVec, Pi.add_apply, PauliRow.toMatrix_singleZSign_mulVec]
  split_ifs <;> ring

private theorem stabilizes_postMeasureStateRandom_of_x_false {q : PauliRow n} {ψ : Qubits n}
    {a : Fin n} (b : Bool) (hq : q.x a = false) (hS : Stabilizes q ψ) :
    Stabilizes q (postMeasureStateRandom a b ψ) := by
  have hcomm : q.toMatrix * (PauliRow.singleZSign a b).toMatrix =
      (PauliRow.singleZSign a b).toMatrix * q.toMatrix := by
    simpa [hq] using PauliRow.toMatrix_comm_sign q (PauliRow.singleZSign a b)
  rw [Stabilizes, postMeasureStateRandom_eq_proj, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mul_add, mul_one, hcomm,
    show q.toMatrix + (PauliRow.singleZSign a b).toMatrix * q.toMatrix =
      (1 + (PauliRow.singleZSign a b).toMatrix) * q.toMatrix by rw [add_mul, one_mul],
    ← Matrix.mulVec_mulVec, hS]

/-- The random-branch tableau update `measureUpdateRandom` stabilizes the normalized
post-measurement state `postMeasureStateRandom`. -/
theorem tableauStabilizes_measureUpdateRandom {T : Tableau n} {ψ : Qubits n}
    {a p : Fin n} (b : Bool) (hV : T.IsValid) (hS : TableauStabilizes T ψ)
    (hp : (T.stab p).x a = true) :
    TableauStabilizes (measureUpdateRandom T a p b) (postMeasureStateRandom a b ψ) := by
  intro i
  simp only [measureUpdateRandom]
  split_ifs with hip hix
  · rw [Stabilizes, postMeasureStateRandom_eq_proj, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      mul_add, mul_one, PauliRow.toMatrix_mul_self, add_comm]
  · exact stabilizes_postMeasureStateRandom_of_x_false b
      (by simp [hix, hp, show (true + true : Bool) = false from rfl])
      (stabilizes_rowsum_of_commute (hV.stab_comm i p) (hS i) (hS p))
  · exact stabilizes_postMeasureStateRandom_of_x_false b (Bool.eq_false_iff.mpr hix) (hS i)

/-- Single-qubit computational-basis measurement probabilities of any normalized stabilizer state
match `singleMeasureProb` exactly. -/
theorem measureProb_single_eq_singleMeasureProb {T : Tableau n} {ψ : Qubits n}
    (hV : T.IsValid) (hS : TableauStabilizes T ψ) (hψ : ‖ψ‖ = 1) (a : Fin n) (b : Bool) :
    measureProb ψ (bitOutcome a b) = singleMeasureProb T a b := by
  rw [singleMeasureProb]
  cases h : firstAnticommutingStab T a with
  | none => exact measureProb_single_deterministic hV hS hψ h b
  | some p => exact measureProb_single_random hS hψ h b

/-- Every single-qubit tableau measurement probability lies in `{0, 1/2, 1}`. -/
theorem singleMeasureProb_mem_zero_half_one (T : Tableau n) (a : Fin n) (b : Bool) :
    singleMeasureProb T a b = 0 ∨
      singleMeasureProb T a b = 1 / 2 ∨
      singleMeasureProb T a b = 1 := by
  rw [singleMeasureProb]
  cases firstAnticommutingStab T a <;> split_ifs <;> simp

/-! ### Multi-qubit outcome probability algorithm and dyadic support theorem -/

/-- Recursively measure qubits `0, ..., k - 1` against target bit string `y`, returning `none` if
any deterministic branch has probability `0`, and `some (T', r)` with the updated tableau `T'` and
count `r` of random (probability `1 / 2`) branches otherwise. -/
@[expose] def multiMeasureAux :
    (k : ℕ) → k ≤ n → Tableau n → (Fin n → Bool) → Option (Tableau n × ℕ)
  | 0, _, T, _ => some (T, 0)
  | k + 1, hk, T, y =>
    match multiMeasureAux k (Nat.le_of_succ_le hk) T y with
    | none => none
    | some (T', r) =>
      match firstAnticommutingStab T' ⟨k, hk⟩ with
      | none =>
        if y ⟨k, hk⟩ = deterministicSign T' ⟨k, hk⟩ then some (T', r) else none
      | some p =>
        some (measureUpdateRandom T' ⟨k, hk⟩ p (y ⟨k, hk⟩), r + 1)

/-- Exact outcome probability `|⟨y|ψ⟩|²` computed from a stabilizer tableau `T` by sequential
single-qubit computational-basis measurement updates. -/
noncomputable def tableauOutcomeProb (T : Tableau n) (y : Fin n → Bool) : ℝ :=
  match multiMeasureAux n le_rfl T y with
  | none => 0
  | some (_, r) => ((2 : ℝ)⁻¹) ^ r

private def prefixOutcome (k : ℕ) (y : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun z => ∀ j : Fin n, j.val < k → z j = y j)

private theorem mem_prefixOutcome_succ {k : ℕ} (hk : k + 1 ≤ n) (y z : Fin n → Bool) :
    z ∈ prefixOutcome (k + 1) y ↔ z ∈ prefixOutcome k y ∧ z ⟨k, hk⟩ = y ⟨k, hk⟩ := by
  simp only [prefixOutcome, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨fun j hj => h j (by omega), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ j hj => ?_⟩
  rcases j with ⟨jv, hjv⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact h1 ⟨jv, hjv⟩ hlt
  · exact h2

private theorem prefixOutcome_succ_subset (k : ℕ) (y : Fin n → Bool) :
    prefixOutcome (k + 1) y ⊆ prefixOutcome k y := fun z hz => by
  simp only [prefixOutcome, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact fun j hj => hz j (Nat.lt_succ_of_lt hj)

private theorem prefixOutcome_n_eq_singleton (y : Fin n → Bool) :
    prefixOutcome n y = {y} := by
  ext z
  simp [prefixOutcome, funext_iff]

private theorem multiMeasureAux_count_le :
    ∀ (k : ℕ) (hk : k ≤ n) (T : Tableau n) (y : Fin n → Bool) (T' : Tableau n) (r : ℕ),
      multiMeasureAux k hk T y = some (T', r) → r ≤ k
  | 0, _, _, _, _, _, h => by
    simp only [multiMeasureAux, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | k + 1, hk, T, y, T', r, h => by
    simp only [multiMeasureAux] at h
    split at h
    · cases h
    · rename_i T₀ r₀ hprev
      have hr₀ := multiMeasureAux_count_le k (Nat.le_of_succ_le hk) T y T₀ r₀ hprev
      split at h
      · split_ifs at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega

private theorem multiMeasureAux_invariant {T : Tableau n} {ψ : Qubits n}
    (hV : T.IsValid) (hS : TableauStabilizes T ψ) (hψ : ‖ψ‖ = 1) (y : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n),
      match multiMeasureAux k hk T y with
      | none => measureProb ψ (prefixOutcome k y) = 0
      | some (T', r) =>
        T'.IsValid ∧
        ∃ φ : Qubits n,
          ‖φ‖ = 1 ∧
          TableauStabilizes T' φ ∧
          (∀ z ∈ prefixOutcome k y, ‖φ.ofLp z‖ ^ 2 = (2 : ℝ) ^ r * ‖ψ.ofLp z‖ ^ 2) ∧
          (∀ z, z ∉ prefixOutcome k y → φ.ofLp z = 0)
  | 0, _ =>
    ⟨hV, ψ, hψ, hS, fun _ _ => by simp, fun z hz => absurd (by simp [prefixOutcome]) hz⟩
  | k + 1, hk => by
    have ih := multiMeasureAux_invariant hV hS hψ y k (Nat.le_of_succ_le hk)
    simp only [multiMeasureAux]
    cases hprev : multiMeasureAux k (Nat.le_of_succ_le hk) T y with
    | none =>
      rw [hprev] at ih
      exact le_antisymm (le_trans (measureProb_mono ψ (prefixOutcome_succ_subset k y)) ih.le)
        (measureProb_nonneg ψ _)
    | some prev =>
      rcases prev with ⟨T', r⟩
      rw [hprev] at ih
      dsimp only at ih ⊢
      obtain ⟨hV', φ, hφ, hS', hin, hout⟩ := ih
      cases hfa : firstAnticommutingStab T' ⟨k, hk⟩ with
      | none =>
        dsimp only
        have hprob := measureProb_single_deterministic hV' hS' hφ hfa (y ⟨k, hk⟩)
        split_ifs with hb
        · rw [ite_eq_left hb] at hprob
          refine ⟨hV', φ, hφ, hS', fun z hz => hin z (prefixOutcome_succ_subset k y hz),
            fun z hz => ?_⟩
          by_cases hzprev : z ∈ prefixOutcome k y
          · exact ofLp_eq_zero_of_measureProb_eq_one hφ hprob fun hbit =>
              hz ((mem_prefixOutcome_succ hk y z).mpr ⟨hzprev, (mem_bitOutcome ..).mp hbit⟩)
          · exact hout z hzprev
        · rw [ite_eq_right hb] at hprob
          refine Finset.sum_eq_zero fun z hz => ?_
          obtain ⟨hzprev, hza⟩ := (mem_prefixOutcome_succ hk y z).mp hz
          have hφz := ofLp_eq_zero_of_measureProb_eq_zero hprob ((mem_bitOutcome ..).mpr hza)
          have heq := hin z hzprev
          rw [hφz, norm_zero, zero_pow two_ne_zero] at heq
          exact (mul_eq_zero.mp heq.symm).resolve_left (by positivity)
      | some pivot =>
        dsimp only
        have hpivot := firstAnticommutingStab_eq_some_x hfa
        refine ⟨measureUpdateRandom_isValid _ hV' hpivot,
          postMeasureStateRandom ⟨k, hk⟩ (y ⟨k, hk⟩) φ,
          norm_postMeasureStateRandom hS' hφ hfa _,
          tableauStabilizes_measureUpdateRandom _ hV' hS' hpivot, fun z hz => ?_, fun z hz => ?_⟩
        · obtain ⟨hzprev, hza⟩ := (mem_prefixOutcome_succ hk y z).mp hz
          rw [norm_sq_postMeasureStateRandom_apply, ite_eq_left hza, hin z hzprev,
            pow_succ' (2 : ℝ), mul_assoc]
        · by_cases hza : z ⟨k, hk⟩ = y ⟨k, hk⟩
          · have hzprev : z ∉ prefixOutcome k y :=
              fun hmem => hz ((mem_prefixOutcome_succ hk y z).mpr ⟨hmem, hza⟩)
            simp [hza, hout z hzprev]
          · simp [hza]

/-- Exact multi-qubit outcome probability theorem: for any normalized stabilizer state `ψ`
stabilized by a valid tableau `T`, `measureProb ψ {y}` equals `tableauOutcomeProb T y`. -/
theorem measureProb_singleton_eq_tableauOutcomeProb {T : Tableau n} {ψ : Qubits n}
    (hV : T.IsValid) (hS : TableauStabilizes T ψ) (hψ : ‖ψ‖ = 1) (y : Fin n → Bool) :
    measureProb ψ {y} = tableauOutcomeProb T y := by
  have hinv := multiMeasureAux_invariant hV hS hψ y n le_rfl
  rw [tableauOutcomeProb]
  cases h : multiMeasureAux n le_rfl T y with
  | none => simpa [h, prefixOutcome_n_eq_singleton] using hinv
  | some res =>
    rcases res with ⟨T', r⟩
    rw [h, prefixOutcome_n_eq_singleton] at hinv
    dsimp only at hinv ⊢
    obtain ⟨_, φ, hφ, _, hin, hout⟩ := hinv
    have hφy : ‖φ.ofLp y‖ ^ 2 = 1 := by
      simpa [measureProb] using measureProb_eq_one_of_support hφ hout
    have heq := hin y (Finset.mem_singleton_self y)
    rw [hφy] at heq
    rw [measureProb, Finset.sum_singleton, inv_pow]
    exact eq_inv_of_mul_eq_one_right heq.symm

/-- Every multi-qubit tableau outcome probability is either `0` or `2^{-r}` for some `r ≤ n`. -/
theorem tableauOutcomeProb_dyadic (T : Tableau n) (y : Fin n → Bool) :
    tableauOutcomeProb T y = 0 ∨ ∃ r ≤ n, tableauOutcomeProb T y = ((2 : ℝ)⁻¹) ^ r := by
  rw [tableauOutcomeProb]
  cases h : multiMeasureAux n le_rfl T y with
  | none => exact Or.inl rfl
  | some res => exact Or.inr ⟨res.2, multiMeasureAux_count_le n le_rfl T y res.1 res.2 h, rfl⟩

/-- `tableauOutcomeProb` depends only on the random-branch count returned by `multiMeasureAux`. -/
theorem tableauOutcomeProb_eq_of_map_snd (T : Tableau n) (y : Fin n → Bool) :
    tableauOutcomeProb T y =
      match (multiMeasureAux n le_rfl T y).map Prod.snd with
      | none => 0
      | some r => ((2 : ℝ)⁻¹) ^ r := by
  rw [tableauOutcomeProb]
  cases multiMeasureAux n le_rfl T y <;> rfl

/-- Exact single-qubit measurement probability for a compiled Clifford gate list `ops`. -/
theorem measureProb_opsToCircuit_single (ops : List (CliffordOp n)) (x : Fin n → Bool)
    (a : Fin n) (b : Bool) :
    measureProb ((opsToCircuit ops).run x) (bitOutcome a b) =
      singleMeasureProb (applyOps ops (Tableau.initBasis x)) a b :=
  measureProb_single_eq_singleMeasureProb
    (applyOps_isValid ops (Tableau.initBasis_isValid x))
    (tableauStabilizes_applyOps ops (initBasis_tableauStabilizes_ket x))
    (Circuit.norm_run (opsToCircuit ops) x) a b

/-- Exact computational-basis outcome probability for a compiled Clifford gate list `ops`. -/
theorem measureProb_opsToCircuit_singleton (ops : List (CliffordOp n)) (x y : Fin n → Bool) :
    measureProb ((opsToCircuit ops).run x) {y} =
      tableauOutcomeProb (applyOps ops (Tableau.initBasis x)) y :=
  measureProb_singleton_eq_tableauOutcomeProb
    (applyOps_isValid ops (Tableau.initBasis_isValid x))
    (tableauStabilizes_applyOps ops (initBasis_tableauStabilizes_ket x))
    (Circuit.norm_run (opsToCircuit ops) x) y

/-! ### Headline CHP Born-rule simulation theorems on canonical `Cslib.Quantum.Circuit` -/

/-- **Exact CHP single-qubit marginal simulation** (the algebraic/simulation half of
Gottesman–Knill): any canonical `n`-qubit Clifford circuit `C` of length `m` compiles losslessly
to `ops` of length `m` whose computable CHP tableau matches the exact single-qubit
computational-basis measurement probability on every basis input `|x⟩`. -/
theorem gottesman_knill_single_qubit_simulation {C : Circuit n}
    (hC : C.IsOver cliffordGateSet) :
    ∃ ops : List (CliffordOp n),
      ops.length = C.length ∧
      opsToCircuit ops = C ∧
      ∀ (x : Fin n → Bool) (a : Fin n) (b : Bool),
        measureProb (C.run x) (bitOutcome a b) =
          singleMeasureProb (applyOps ops (Tableau.initBasis x)) a b := by
  obtain ⟨ops, hlen, hcirc, hsound⟩ := clifford_circuit_tableau_soundness hC
  refine ⟨ops, hlen, hcirc, fun x a b => ?_⟩
  obtain ⟨hV, hS⟩ := hsound x
  exact measureProb_single_eq_singleMeasureProb hV hS (Circuit.norm_run C x) a b

/-- **Exact CHP full outcome-probability simulation** (the algebraic/simulation half of
Gottesman–Knill): any canonical `n`-qubit Clifford circuit `C` of length `m` compiles losslessly
to `ops` of length `m` whose computable CHP tableau matches the exact Born-rule outcome probability
`|⟨y|C|x⟩|²` for every input `x` and outcome `y`. -/
theorem gottesman_knill_outcome_prob_exact {C : Circuit n}
    (hC : C.IsOver cliffordGateSet) :
    ∃ ops : List (CliffordOp n),
      ops.length = C.length ∧
      opsToCircuit ops = C ∧
      ∀ x y : Fin n → Bool,
        measureProb (C.run x) {y} =
          tableauOutcomeProb (applyOps ops (Tableau.initBasis x)) y := by
  obtain ⟨ops, hlen, hcirc, hsound⟩ := clifford_circuit_tableau_soundness hC
  refine ⟨ops, hlen, hcirc, fun x y => ?_⟩
  obtain ⟨hV, hS⟩ := hsound x
  exact measureProb_singleton_eq_tableauOutcomeProb hV hS (Circuit.norm_run C x) y

/-- **Clifford dyadic outcome-probability support:** every computational-basis outcome probability
of a canonical `n`-qubit Clifford circuit started on a basis state `|x⟩` belongs to
`{0} ∪ {2^{-r} | r ≤ n}`. -/
theorem gottesman_knill_outcome_prob_dyadic {C : Circuit n}
    (hC : C.IsOver cliffordGateSet) (x y : Fin n → Bool) :
    measureProb (C.run x) {y} = 0 ∨
      ∃ r ≤ n, measureProb (C.run x) {y} = ((2 : ℝ)⁻¹) ^ r := by
  obtain ⟨ops, _, _, hprob⟩ := gottesman_knill_outcome_prob_exact hC
  rw [hprob x y]
  exact tableauOutcomeProb_dyadic _ y

/-- **Exact CHP PMF characterization:** the canonical `Circuit.measure` PMF of any Clifford
circuit agrees pointwise with `ENNReal.ofReal` of `tableauOutcomeProb`. -/
theorem gottesman_knill_circuit_measure_eq {C : Circuit n}
    (hC : C.IsOver cliffordGateSet) :
    ∃ ops : List (CliffordOp n),
      ops.length = C.length ∧
      opsToCircuit ops = C ∧
      ∀ x y : Fin n → Bool,
        Circuit.measure C x y =
          ENNReal.ofReal (tableauOutcomeProb (applyOps ops (Tableau.initBasis x)) y) := by
  obtain ⟨ops, hlen, hcirc, hprob⟩ := gottesman_knill_outcome_prob_exact hC
  refine ⟨ops, hlen, hcirc, fun x y => ?_⟩
  rw [Circuit.measure_apply, ← hprob x y, measureProb, Finset.sum_singleton]

/-! ### Non-Clifford impossibility corollaries (`T |+⟩`) -/

/-- Canonical 1-qubit non-Clifford circuit preparing the magic state
`T |+⟩ = (|0⟩ + e^{i π / 4} |1⟩) / √2`. -/
@[expose] noncomputable def tPlusCircuit : Circuit 1 :=
  [⟨1, Gate.hadamard, wire1 0⟩, ⟨1, Gate.phaseT, wire1 0⟩]

private theorem placedGate_wire1_fin1_matrix (U : Gate 1) (y x : Fin 1 → Bool) :
    ((⟨1, U, wire1 (n := 1) 0⟩ : PlacedGate 1).matrix :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x := by
  have hcomp (v : Fin 1 → Bool) : v ∘ wire1 (0 : Fin 1) = v :=
    funext fun i => by simp [Fin.eq_zero i]
  rw [PlacedGate.matrix_apply, ite_eq_left (fun j hj => absurd ⟨0, (Fin.eq_zero j).symm⟩ hj),
    hcomp, hcomp]

private theorem eval_wire1_fin1_apply (U : Gate 1) (ψ : Qubits 1) (y : Fin 1 → Bool) :
    ((⟨1, U, wire1 (n := 1) 0⟩ : PlacedGate 1).eval ψ).ofLp y =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => true) * ψ.ofLp (fun _ => true) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => false) *
          ψ.ofLp (fun _ => false) := by
  change (((⟨1, U, wire1 (n := 1) 0⟩ : PlacedGate 1).matrix :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *ᵥ ψ.ofLp) y = _
  rw [Matrix.mulVec, dotProduct,
    ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ fun _ => rfl, Fintype.sum_bool]
  simp [placedGate_wire1_fin1_matrix, show ∀ b : Bool, uniqueElim b = fun _ : Fin 1 => b from
    fun _ => funext fun _ => rfl]

/-- Running `tPlusCircuit` on `|0⟩` produces the magic state `(|0⟩ + e^{i π / 4} |1⟩) / √2`. -/
private theorem tPlusCircuit_run_apply (y : Fin 1 → Bool) :
    (tPlusCircuit.run (fun _ => false)).ofLp y =
      (if y 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hH (w : Fin 1 → Bool) :
      ((⟨1, Gate.hadamard, wire1 0⟩ : PlacedGate 1).eval (ket (fun _ => false))).ofLp w =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [PlacedGate.eval_ket_apply, placedGate_wire1_fin1_matrix, Gate.hadamard_apply]
  simp only [tPlusCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
    eval_wire1_fin1_apply, Gate.phaseT_apply, hH]
  cases y 0 <;> simp

/-- Measuring `H (T |+⟩)` in the computational basis yields `0` with probability `(2 + √2) / 4`. -/
theorem measureProb_hadamard_tPlus_zero :
    measureProb ((tPlusCircuit ++ [PlacedGate.mk 1 Gate.hadamard (wire1 0)]).run (fun _ => false))
      {fun _ => false} = (2 + Real.sqrt 2) / 4 := by
  have hamp :
      ((tPlusCircuit ++ [PlacedGate.mk 1 Gate.hadamard (wire1 0)]).run (fun _ => false)).ofLp
          (fun _ => false) =
        (1 + Complex.exp (Complex.I * (Real.pi / 4))) / 2 := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Circuit.run, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, ← Circuit.run,
      eval_wire1_fin1_apply, tPlusCircuit_run_apply, tPlusCircuit_run_apply, Gate.hadamard_apply,
      Gate.hadamard_apply]
    simp only [Bool.false_and, Bool.false_eq_true, ite_true, ite_false, one_mul]
    linear_combination (1 + Complex.exp (Complex.I * (Real.pi / 4))) * hsq
  have hexp :
      Complex.exp (Complex.I * (Real.pi / 4)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    have hcomm : Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hcomm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [measureProb, Finset.sum_singleton, hamp, hexp, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `(2 + √2) / 4` is irrational. -/
private theorem two_add_sqrt_two_div_four_irrational : Irrational ((2 + Real.sqrt 2) / 4) := by
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨4 * q - 2, by
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_ofNat, hq]
    ring⟩

/-- `(2 + √2) / 4` is never a negative power of `2`. -/
private theorem two_add_sqrt_two_div_four_not_dyadic (r : ℕ) :
    (2 + Real.sqrt 2) / 4 ≠ ((2 : ℝ)⁻¹) ^ r := fun h =>
  two_add_sqrt_two_div_four_irrational ⟨((2 : ℚ)⁻¹) ^ r, by simpa using h.symm⟩

private theorem isOver_append_hadamard {C : Circuit n} (hC : C.IsOver cliffordGateSet)
    (a : Fin n) :
    (C ++ [PlacedGate.mk 1 Gate.hadamard (wire1 a)]).IsOver cliffordGateSet := fun g hg => by
  rcases List.mem_append.mp hg with hgC | hgH
  · exact hC g hgC
  · rw [List.mem_singleton.mp hgH]
    simp [cliffordGateSet]

/-- **Non-Clifford impossibility corollary:** no 1-qubit Clifford circuit started in any
computational basis state can prepare `T |+⟩`, even up to an arbitrary scalar multiple / global
phase. -/
theorem tPlus_not_clifford_preparable {C : Circuit 1} (hC : C.IsOver cliffordGateSet)
    (x : Fin 1 → Bool) (c : ℂ) :
    C.run x ≠ c • tPlusCircuit.run (fun _ => false) := by
  intro hprep
  have hc : ‖c‖ = 1 := by
    simpa [Circuit.norm_run, norm_smul] using (congrArg norm hprep).symm
  let gH : PlacedGate 1 := ⟨1, Gate.hadamard, wire1 0⟩
  have hstate : (C ++ [gH]).run x = c • (tPlusCircuit ++ [gH]).run (fun _ => false) := by
    simp only [Circuit.run, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    exact (congrArg gH.eval hprep).trans (map_smul ..)
  have hprob : measureProb ((C ++ [gH]).run x) {fun _ => false} = (2 + Real.sqrt 2) / 4 := by
    rw [hstate, measureProb_smul, hc, one_pow, one_mul, measureProb_hadamard_tPlus_zero]
  rcases gottesman_knill_outcome_prob_dyadic (isOver_append_hadamard hC 0) x (fun _ => false) with
    h0 | ⟨r, _, hr⟩
  · have hpos : (0 : ℝ) < (2 + Real.sqrt 2) / 4 := by positivity
    linarith
  · exact two_add_sqrt_two_div_four_not_dyadic r (hprob.symm.trans hr)

/-- **Multi-qubit marginal impossibility corollary:** no wire `a` of an `n`-qubit Clifford circuit
followed by a Hadamard gate can exhibit the `T |+⟩` `X`-basis measurement probability
`(2 + √2) / 4`. -/
theorem tPlus_marginal_not_clifford_preparable {C : Circuit n}
    (hC : C.IsOver cliffordGateSet) (x : Fin n → Bool) (a : Fin n) :
    measureProb ((C ++ [PlacedGate.mk 1 Gate.hadamard (wire1 a)]).run x) (bitOutcome a false) ≠
      (2 + Real.sqrt 2) / 4 := by
  intro hprob
  obtain ⟨ops, _, _, hsim⟩ := gottesman_knill_single_qubit_simulation (isOver_append_hadamard hC a)
  have hsim' := hsim x a false
  rcases singleMeasureProb_mem_zero_half_one (applyOps ops (Tableau.initBasis x)) a false with
    h0 | hhalf | h1
  · exact two_add_sqrt_two_div_four_irrational ⟨0, by cast_linarith⟩
  · exact two_add_sqrt_two_div_four_irrational ⟨1 / 2, by cast_linarith⟩
  · exact two_add_sqrt_two_div_four_irrational ⟨1, by cast_linarith⟩

end Cslib.Quantum.GottesmanKnill
