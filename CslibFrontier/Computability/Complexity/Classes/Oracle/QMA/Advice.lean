/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration

/-!
# Nonuniform Advice Classes Relative to a Unitary Oracle

Defines polynomial-size classical and quantum advice complexity classes relative to a unitary
oracle `U : Cslib.Quantum.UnitaryOracle`, following
[Aaronson and Kuperberg][AaronsonKuperberg2007]:

* `Cslib.Complexity.BQPWithUnitaryOraclePoly U enc` (`BQP^U/poly`): polynomial-time uniform
  unitary-oracle verifiers supplied with a classical advice string `adv n` depending **only** on
  the input length `n = (enc a).length`.
* `Cslib.Complexity.BQPWithUnitaryOracleQPoly U enc` (`BQP^U/qpoly`): polynomial-time uniform
  unitary-oracle verifiers supplied with a unit quantum advice state `ψ n` depending **only** on
  the input length `n`.
* `Cslib.Complexity.QCMAWithUnitaryOraclePoly U enc` (`QCMA^U/poly`): polynomial-time uniform
  unitary-oracle verifiers receiving a length-dependent classical advice string `adv n` of length
  `advLen n` concatenated with an input-dependent classical witness `y` of length
  `witnessLength - advLen n`.
* `Cslib.Complexity.QMAWithUnitaryOracleQPoly U enc` (`QMA^U/qpoly`): polynomial-time uniform
  unitary-oracle verifiers receiving a length-dependent unit quantum advice state `ψ n` tensored
  with an input-dependent unit quantum witness `φ`.

The module establishes:
1. All six canonical inclusions among `BQP^U`, `BQP^U/poly`, `BQP^U/qpoly`, `QCMA^U`,
   `QCMA^U/poly`, `QMA^U`, and `QMA^U/qpoly`.
2. The unconditional Aaronson–Kuperberg query–witness lower bound
   `ε ^ 2 * 2 ^ n ≤ 32 * T ^ 2 * (a + m + 1)` for two classical registers of lengths `a` and `m`
   where the same `(s, y)` pair is evaluated against both `R_{ψ_f}` and `V`
   (`Cslib.Quantum.aaronson_kuperberg_query_advice_tradeoff`), derived directly from
   `Cslib.Quantum.exists_phaseState_forall_witness_acceptProb_close`. Because `s` may depend on `f`
   but not on the choice between `V` and `R_{ψ_f}`, this is mathematically equivalent to an
   `(a + m)`-bit untrusted classical witness (unlike the trusted oracle-dependent advice in
   `BQPWithUnitaryOraclePoly` and `QCMAWithUnitaryOraclePoly`).
3. Membership of the unary marked-state language `unitaryMarkedLanguage U` in `BQP^U/qpoly`
   relative to any reflection oracle `U`
   (`Cslib.Complexity.unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly`). This theorem states
   only bounded-error `BQP^U/qpoly` membership (its proof reuses `markedStateVerifier`, while every
   tally language already lies in `P/1 ⊆ BQP^U/poly ⊆ BQP^U/qpoly` with `0` queries as noted in
   `AdviceSeparation.lean`); the explicit 1-query exact `(1, 0)` `QMA^U` upper-bound theorems live
   in `MarkedVerifier.lean`.

## Main definitions

* `Cslib.Quantum.concatBits`, `Cslib.Quantum.combineAdviceWitness`: classical and quantum tensor
  combination of advice and witness registers.
* `Cslib.Complexity.BQPWithUnitaryOraclePoly`, `Cslib.Complexity.BQPWithUnitaryOracleQPoly`,
  `Cslib.Complexity.QCMAWithUnitaryOraclePoly`, `Cslib.Complexity.QMAWithUnitaryOracleQPoly`:
  nonuniform unitary-oracle complexity classes.

## Main results

* `Cslib.Complexity.BQPWithUnitaryOracle_subset_Poly`,
  `Cslib.Complexity.BQPWithUnitaryOraclePoly_subset_QPoly`,
  `Cslib.Complexity.BQPWithUnitaryOraclePoly_subset_QCMAWithUnitaryOraclePoly`,
  `Cslib.Complexity.QCMAWithUnitaryOracle_subset_Poly`,
  `Cslib.Complexity.BQPWithUnitaryOracleQPoly_subset_QMAWithUnitaryOracleQPoly`,
  `Cslib.Complexity.QMAWithUnitaryOracle_subset_QPoly`: canonical class inclusions.
* `Cslib.Quantum.aaronson_kuperberg_query_advice_tradeoff`: exponential query–witness tradeoff
  with `(a + m)` classical bits split across two registers evaluated identically against both
  oracles [Aaronson and Kuperberg][AaronsonKuperberg2007], Theorem 3.3.
* `Cslib.Complexity.unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly`:
  `IsReflectionOracle U → unitaryMarkedLanguage U ∈ BQPWithUnitaryOracleQPoly U encBits`
  (`BQP^U/qpoly` membership via `markedStateVerifier`; see `MarkedVerifier.lean` for the explicit
  1-query exact `(1, 0)` `QMA^U` upper-bound theorems).

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Classical and quantum advice–witness combination -/

/-- Concatenate an `a`-bit advice string `s` and a `(w - a)`-bit witness string `y` into a `w`-bit
string when `a ≤ w`. -/
@[expose] def concatBits {a w : ℕ} (h : a ≤ w) (s : Fin a → Bool)
    (y : Fin (w - a) → Bool) : Fin w → Bool :=
  Fin.append s y ∘ Fin.cast (Nat.add_sub_of_le h).symm

/-- Equivalence splitting `Fin w → Bool` into a left `a`-bit register and a right `(w - a)`-bit
register when `a ≤ w`. -/
private def splitBitsEquiv {a w : ℕ} (h : a ≤ w) :
    (Fin a → Bool) × (Fin (w - a) → Bool) ≃ (Fin w → Bool) :=
  (Fin.appendEquiv (α := Bool) a (w - a)).trans
    (Equiv.arrowCongr (Fin.castOrderIso (Nat.add_sub_of_le h)).toEquiv (Equiv.refl Bool))

private theorem splitBitsEquiv_apply {a w : ℕ} (h : a ≤ w) (s : Fin a → Bool)
    (y : Fin (w - a) → Bool) :
    splitBitsEquiv h (s, y) = concatBits h s y :=
  rfl

private theorem concatBits_left {a w : ℕ} (h : a ≤ w) (s : Fin a → Bool)
    (y : Fin (w - a) → Bool) (i : Fin a) :
    concatBits h s y ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ = s i := by
  have hcast :
      Fin.cast (Nat.add_sub_of_le h).symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ =
        Fin.castAdd (w - a) i :=
    Fin.ext rfl
  simp only [concatBits, Function.comp_apply, hcast, Fin.append_left]

private theorem concatBits_right {a w : ℕ} (h : a ≤ w) (s : Fin a → Bool)
    (y : Fin (w - a) → Bool) (j : Fin (w - a)) :
    concatBits h s y ⟨a + j.val, by omega⟩ = y j := by
  have hcast :
      Fin.cast (Nat.add_sub_of_le h).symm ⟨a + j.val, by omega⟩ = Fin.natAdd a j :=
    Fin.ext rfl
  simp only [concatBits, Function.comp_apply, hcast, Fin.append_right]

private theorem concatBits_eq_iff {a w : ℕ} (h : a ≤ w) (s : Fin a → Bool)
    (y : Fin (w - a) → Bool) (z : Fin w → Bool) :
    z = concatBits h s y ↔
      (fun i : Fin a => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) = s ∧
      (fun j : Fin (w - a) => z ⟨a + j.val, by omega⟩) = y := by
  constructor
  · rintro rfl
    exact ⟨funext (concatBits_left h s y), funext (concatBits_right h s y)⟩
  · rintro ⟨hl, hr⟩
    funext k
    by_cases hk : k.val < a
    · have h1 := congrFun hl ⟨k.val, hk⟩
      have h2 := concatBits_left h s y ⟨k.val, hk⟩
      simpa only [Fin.eta] using h1.trans h2.symm
    · have hj : k.val - a < w - a := by omega
      have h1 := congrFun hr ⟨k.val - a, hj⟩
      have h2 := concatBits_right h s y ⟨k.val - a, hj⟩
      have hidx : (⟨a + (k.val - a), by omega⟩ : Fin w) = k := Fin.ext (by dsimp only; omega)
      rw [hidx] at h1 h2
      exact h1.trans h2.symm

@[simp] theorem concatBits_self {w : ℕ} (s : Fin w → Bool) (y : Fin (w - w) → Bool) :
    concatBits le_rfl s y = s := by
  funext i
  exact concatBits_left le_rfl s y i

/-- Tensor product of an `a`-qubit advice state `ψ` and a `(w - a)`-qubit witness state `φ` into a
`w`-qubit state when `a ≤ w`. -/
@[expose] noncomputable def combineAdviceWitness {a w : ℕ} (h : a ≤ w)
    (ψ : Qubits a) (φ : Qubits (w - a)) : Qubits w :=
  WithLp.toLp 2 fun z =>
    ψ.ofLp (fun i : Fin a => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) *
      φ.ofLp (fun j : Fin (w - a) => z ⟨a + j.val, by omega⟩)

@[simp] theorem combineAdviceWitness_apply {a w : ℕ} (h : a ≤ w)
    (ψ : Qubits a) (φ : Qubits (w - a)) (z : Fin w → Bool) :
    (combineAdviceWitness h ψ φ).ofLp z =
      ψ.ofLp (fun i : Fin a => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) *
        φ.ofLp (fun j : Fin (w - a) => z ⟨a + j.val, by omega⟩) :=
  rfl

/-- Norm of a combined advice–witness tensor state: `‖ψ ⊗ φ‖ = ‖ψ‖ * ‖φ‖`. -/
theorem norm_combineAdviceWitness {a w : ℕ} (h : a ≤ w) (ψ : Qubits a) (φ : Qubits (w - a)) :
    ‖combineAdviceWitness h ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖combineAdviceWitness h ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hre := (Fintype.sum_equiv (splitBitsEquiv h)
      (fun p : (Fin a → Bool) × (Fin (w - a) → Bool) =>
        ‖(combineAdviceWitness h ψ φ).ofLp (splitBitsEquiv h p)‖ ^ 2)
      (fun z : Fin w → Bool => ‖(combineAdviceWitness h ψ φ).ofLp z‖ ^ 2)
      (fun _ => rfl)).symm
    rw [hre, Fintype.sum_prod_type]
    have hterm (s : Fin a → Bool) (y : Fin (w - a) → Bool) :
        ‖(combineAdviceWitness h ψ φ).ofLp (splitBitsEquiv h (s, y))‖ ^ 2 =
          ‖ψ.ofLp s‖ ^ 2 * ‖φ.ofLp y‖ ^ 2 := by
      rw [splitBitsEquiv_apply, combineAdviceWitness_apply]
      have hl : (fun i : Fin a => concatBits h s y ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) = s :=
        funext (concatBits_left h s y)
      have hr : (fun j : Fin (w - a) => concatBits h s y ⟨a + j.val, by omega⟩) = y :=
        funext (concatBits_right h s y)
      rw [hl, hr, norm_mul, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [norm_nonneg (combineAdviceWitness h ψ φ),
    mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

/-- Combining computational basis states `ket s` and `ket y` produces `ket (concatBits h s y)`. -/
theorem combineAdviceWitness_ket {a w : ℕ} (h : a ≤ w) (s : Fin a → Bool)
    (y : Fin (w - a) → Bool) :
    combineAdviceWitness h (ket s) (ket y) = ket (concatBits h s y) := by
  ext z
  rw [combineAdviceWitness_apply, ket_apply, ket_apply, ket_apply]
  by_cases hl : (fun i : Fin a => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) = s <;>
    by_cases hr : (fun j : Fin (w - a) => z ⟨a + j.val, by omega⟩) = y <;>
    simp [concatBits_eq_iff, hl, hr]

private theorem acceptProb_smul_of_norm_eq_one (V : UniformUnitaryOracleVerifierFamily)
    (U : UnitaryOracle) (x : List Bool) {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x (c • ψ) = V.acceptProb U x ψ := by
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
  rw [map_smul, map_smul, measureProb_smul, hc, one_pow, one_mul]

/-! ### Aaronson–Kuperberg query–witness tradeoff (two classical registers) -/

/-- **Existence of an indistinguishable phase-state reflection oracle against all `(a + m)`-bit
classical register pairs**: given a base oracle `V` with `V n = 1`, a well-formed unitary-oracle
circuit `codes` on `W` qubits making `T = codes.queryCountAt n` queries at arity `n`, and an
arbitrary family of `2 ^ a * 2 ^ m` unit initial states `init s y`, whenever `ε > 0` and
`32 * T ^ 2 * (a + m + 1) < ε ^ 2 * 2 ^ n`, there exists `f : (Fin n → Bool) → Bool` such that
planting `reflectGate (phaseState f)` shifts the acceptance probability by strictly less than `ε`
when evaluated on the same `(s, y)` pair for **every** `s : Fin a → Bool` and `y : Fin m → Bool`
(mathematically equivalent to an `(a + m)`-bit untrusted classical witness). -/
private theorem exists_phaseState_forall_advice_witness_acceptProb_close {W n a m : ℕ}
    {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (init : (Fin a → Bool) → (Fin m → Bool) → Qubits W) (hinit : ∀ s y, ‖init s y‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hparam :
      32 * (codes.queryCountAt n : ℝ) ^ 2 * (a + m + 1 : ℝ) < ε ^ 2 * (2 : ℝ) ^ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (s : Fin a → Bool) (y : Fin m → Bool),
        |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantReflection V n (phaseState f) (norm_phaseState f)) codes).eval (init s y))
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval (init s y)) (accepting W)| <
          ε := by
  let eqv := Fin.appendEquiv (α := Bool) a m
  let init' : (Fin (a + m) → Bool) → Qubits W := fun z =>
    init (eqv.symm z).1 (eqv.symm z).2
  have hparam' :
      32 * (codes.queryCountAt n : ℝ) ^ 2 * ((a + m : ℕ) + 1 : ℝ) < ε ^ 2 * (2 : ℝ) ^ n := by
    push_cast
    exact hparam
  obtain ⟨f, hf⟩ := exists_phaseState_forall_witness_acceptProb_close hVn codes hcodes init'
    (fun z => hinit _ _) hε hparam'
  refine ⟨f, fun s y => ?_⟩
  have h := hf (eqv (s, y))
  have heq : init' (eqv (s, y)) = init s y := by
    simp only [init', Equiv.symm_apply_apply]
  rwa [heq] at h

/-- **Aaronson–Kuperberg Unconditional Query–Witness Lower Bound (Two Classical Registers)**
[Aaronson and Kuperberg][AaronsonKuperberg2007], Theorem 3.3: if a well-formed unitary-oracle
circuit `codes` making `T = codes.queryCountAt n` queries at arity `n` satisfies that for every
`f : (Fin n → Bool) → Bool` there exist an `a`-bit string `s` and an `m`-bit string `y` such that
evaluating `codes` on the **same** initial state `init s y` against both `R_{ψ_f}` and `V`
(`V n = 1`) separates acceptance probabilities by at least `ε > 0`, then
`ε ^ 2 * 2 ^ n ≤ 32 * T ^ 2 * (a + m + 1)`.

Because `hdist` evaluates the same `(s, y)` pair under both `R_{ψ_f}` and `V`, `s` may depend on
`f` but not on the choice between `V` and `R_{ψ_f}`; mathematically this is equivalent to an
`(a + m)`-bit untrusted classical witness (unlike the trusted oracle-dependent advice in
`BQPWithUnitaryOraclePoly` and `QCMAWithUnitaryOraclePoly`, where allowing distinct `s_f ≠ s_V`
distinguishes `R_{ψ_f}` from `1` with `T = 0`, `a = 1`, `ε = 1`). -/
theorem aaronson_kuperberg_query_advice_tradeoff {W n a m : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (init : (Fin a → Bool) → (Fin m → Bool) → Qubits W) (hinit : ∀ s y, ‖init s y‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ f : (Fin n → Bool) → Bool, ∃ s : Fin a → Bool, ∃ y : Fin m → Bool,
      ε ≤ |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantReflection V n (phaseState f) (norm_phaseState f)) codes).eval (init s y))
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval (init s y))
            (accepting W)|) :
    ε ^ 2 * (2 : ℝ) ^ n ≤ 32 * (codes.queryCountAt n : ℝ) ^ 2 * (a + m + 1 : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨f, hf⟩ :=
    exists_phaseState_forall_advice_witness_acceptProb_close hVn codes hcodes init hinit hε hlt
  obtain ⟨s, y, hsy⟩ := hdist f
  exact (not_le_of_gt (hf s y)) hsy

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {U : UnitaryOracle}

/-! ### Nonuniform classical and quantum advice classes relative to a unitary oracle -/

/-- **`BQP^U/poly`**: decision problems decided by a polynomial-time uniform unitary-oracle
quantum verifier supplied with a polynomial-length classical advice string `adv n` depending
only on the input length `n = (enc a).length`, with bounded two-sided error `(2 / 3, 1 / 3)`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. -/
@[expose] def BQPWithUnitaryOraclePoly (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (V : UniformUnitaryOracleVerifierFamily)
      (adv : (n : ℕ) → (Fin (V.description n).witnessLength → Bool)),
    ∀ a,
      (a ∈ L → 2 / 3 ≤ V.acceptProb U (enc a) (ket (adv (enc a).length))) ∧
      (a ∉ L → V.acceptProb U (enc a) (ket (adv (enc a).length)) ≤ 1 / 3)}

/-- **`BQP^U/qpoly`**: decision problems decided by a polynomial-time uniform unitary-oracle
quantum verifier supplied with a polynomial-qubit unit quantum advice state `ψ n` depending
only on the input length `n = (enc a).length`, with bounded two-sided error `(2 / 3, 1 / 3)`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. -/
@[expose] def BQPWithUnitaryOracleQPoly (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (V : UniformUnitaryOracleVerifierFamily)
      (ψ : (n : ℕ) → Qubits (V.description n).witnessLength),
    (∀ n, ‖ψ n‖ = 1) ∧
    ∀ a,
      (a ∈ L → 2 / 3 ≤ V.acceptProb U (enc a) (ψ (enc a).length)) ∧
      (a ∉ L → V.acceptProb U (enc a) (ψ (enc a).length) ≤ 1 / 3)}

/-- **`QCMA^U/poly`**: decision problems verified by a polynomial-time uniform unitary-oracle
quantum verifier receiving a length-dependent classical advice string `adv n` of length `advLen n`
concatenated with an input-dependent classical witness `y` of length `witnessLength - advLen n`,
with completeness `2 / 3` and soundness `1 / 3`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. -/
@[expose] def QCMAWithUnitaryOraclePoly (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (V : UniformUnitaryOracleVerifierFamily)
      (advLen : ℕ → ℕ) (hlen : ∀ n, advLen n ≤ (V.description n).witnessLength)
      (adv : (n : ℕ) → (Fin (advLen n) → Bool)),
    ∀ a,
      let n := (enc a).length
      (a ∈ L →
        ∃ y : Fin ((V.description n).witnessLength - advLen n) → Bool,
          2 / 3 ≤ V.acceptProb U (enc a) (ket (concatBits (hlen n) (adv n) y))) ∧
      (a ∉ L →
        ∀ y : Fin ((V.description n).witnessLength - advLen n) → Bool,
          V.acceptProb U (enc a) (ket (concatBits (hlen n) (adv n) y)) ≤ 1 / 3)}

/-- **`QMA^U/qpoly`**: decision problems verified by a polynomial-time uniform unitary-oracle
quantum verifier receiving a length-dependent unit quantum advice state `ψ n` of `advLen n`
qubits tensored with an input-dependent unit quantum witness `φ` of `witnessLength - advLen n`
qubits, with completeness `2 / 3` and soundness `1 / 3`
[Aaronson and Kuperberg][AaronsonKuperberg2007]. -/
@[expose] def QMAWithUnitaryOracleQPoly (U : UnitaryOracle) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (V : UniformUnitaryOracleVerifierFamily)
      (advLen : ℕ → ℕ) (hlen : ∀ n, advLen n ≤ (V.description n).witnessLength)
      (ψ : (n : ℕ) → Qubits (advLen n)),
    (∀ n, ‖ψ n‖ = 1) ∧
    ∀ a,
      let n := (enc a).length
      (a ∈ L →
        ∃ φ : Qubits ((V.description n).witnessLength - advLen n),
          ‖φ‖ = 1 ∧
          2 / 3 ≤ V.acceptProb U (enc a) (combineAdviceWitness (hlen n) (ψ n) φ)) ∧
      (a ∉ L →
        ∀ φ : Qubits ((V.description n).witnessLength - advLen n),
          ‖φ‖ = 1 →
          V.acceptProb U (enc a) (combineAdviceWitness (hlen n) (ψ n) φ) ≤ 1 / 3)}

/-! ### Canonical inclusions -/

/-- **`BQP^U ⊆ BQP^U/poly`**: a witness-free verifier ignores its (zero-bit) classical advice. -/
theorem BQPWithUnitaryOracle_subset_Poly (U : UnitaryOracle) (enc : α ↪ List Bool) :
    BQPWithUnitaryOracle U enc ⊆ BQPWithUnitaryOraclePoly U enc := by
  rintro L ⟨V, _, hV⟩
  exact ⟨V, fun _ _ => false, hV⟩

/-- **`BQP^U/poly ⊆ BQP^U/qpoly`**: classical advice embeds as computational basis states. -/
theorem BQPWithUnitaryOraclePoly_subset_QPoly (U : UnitaryOracle) (enc : α ↪ List Bool) :
    BQPWithUnitaryOraclePoly U enc ⊆ BQPWithUnitaryOracleQPoly U enc := by
  rintro L ⟨V, adv, hV⟩
  exact ⟨V, fun n => ket (adv n), fun n => norm_ket (adv n), hV⟩

/-- **`BQP^U/poly ⊆ QCMA^U/poly`**: a `BQP^U/poly` verifier is a `QCMA^U/poly` verifier with `0`
witness bits (`advLen n = witnessLength`). -/
theorem BQPWithUnitaryOraclePoly_subset_QCMAWithUnitaryOraclePoly (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    BQPWithUnitaryOraclePoly U enc ⊆ QCMAWithUnitaryOraclePoly U enc := by
  rintro L ⟨V, adv, hV⟩
  refine ⟨V, fun n => (V.description n).witnessLength, fun _ => le_rfl, adv, fun a => ?_⟩
  refine ⟨fun ha => ⟨fun _ => false, ?_⟩, fun ha y => ?_⟩
  · simpa only [concatBits_self] using (hV a).1 ha
  · simpa only [concatBits_self] using (hV a).2 ha

/-- **`QCMA^U ⊆ QCMA^U/poly`**: a `QCMA^U` verifier is a `QCMA^U/poly` verifier with `0` advice
bits (`advLen n = 0`). -/
theorem QCMAWithUnitaryOracle_subset_Poly (U : UnitaryOracle) (enc : α ↪ List Bool) :
    QCMAWithUnitaryOracle U enc ⊆ QCMAWithUnitaryOraclePoly U enc := by
  rintro L ⟨V, hV⟩
  refine ⟨V, fun _ => 0, fun _ => Nat.zero_le _, fun _ i => Fin.elim0 i, fun a => ?_⟩
  refine ⟨fun ha => ?_, fun ha y => (hV a).2 ha _⟩
  obtain ⟨y, hy⟩ := (hV a).1 ha
  refine ⟨y ∘ Fin.cast (Nat.sub_zero _), ?_⟩
  have hcb : concatBits (Nat.zero_le (V.description (enc a).length).witnessLength)
      (fun i => Fin.elim0 i) (y ∘ Fin.cast (Nat.sub_zero _)) = y := by
    funext i
    have h := concatBits_right (Nat.zero_le (V.description (enc a).length).witnessLength)
      (fun j => Fin.elim0 j) (y ∘ Fin.cast (Nat.sub_zero _)) ⟨i.val, by omega⟩
    have hidx : (⟨0 + i.val, by omega⟩ : Fin (V.description (enc a).length).witnessLength) = i :=
      Fin.ext (by simp)
    have hcast : Fin.cast (Nat.sub_zero _) ⟨i.val, by omega⟩ = i := Fin.ext rfl
    simpa only [hidx, Function.comp_apply, hcast] using h
  rwa [hcb]

/-- **`BQP^U/qpoly ⊆ QMA^U/qpoly`**: a `BQP^U/qpoly` verifier is a `QMA^U/qpoly` verifier with `0`
witness qubits (`advLen n = witnessLength`), up to a unit global phase on the `0`-qubit witness. -/
theorem BQPWithUnitaryOracleQPoly_subset_QMAWithUnitaryOracleQPoly (U : UnitaryOracle)
    (enc : α ↪ List Bool) :
    BQPWithUnitaryOracleQPoly U enc ⊆ QMAWithUnitaryOracleQPoly U enc := by
  rintro L ⟨V, ψ, hψ, hV⟩
  refine ⟨V, fun n => (V.description n).witnessLength, fun _ => le_rfl, ψ, hψ, fun a => ?_⟩
  let u₀ : Fin ((V.description (enc a).length).witnessLength -
      (V.description (enc a).length).witnessLength) → Bool :=
    fun j => False.elim (by have := j.isLt; omega)
  have hcomb_eq (φ : Qubits ((V.description (enc a).length).witnessLength -
      (V.description (enc a).length).witnessLength)) :
      combineAdviceWitness le_rfl (ψ (enc a).length) φ = φ.ofLp u₀ • ψ (enc a).length := by
    ext z
    rw [combineAdviceWitness_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    refine congrArg₂ (· * ·) ?_ rfl
    exact congrArg φ.ofLp (funext fun j => False.elim (by have := j.isLt; omega))
  have hnorm_zero (φ : Qubits ((V.description (enc a).length).witnessLength -
      (V.description (enc a).length).witnessLength)) (hφ : ‖φ‖ = 1) :
      ‖φ.ofLp u₀‖ = 1 := by
    have hsq : ‖φ.ofLp u₀‖ ^ 2 = 1 := by
      have h1 : ∑ u : Fin ((V.description (enc a).length).witnessLength -
          (V.description (enc a).length).witnessLength) → Bool, ‖φ.ofLp u‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      rw [Finset.sum_eq_single u₀] at h1
      · exact h1
      · intro u _ hu
        exact absurd (funext fun j => False.elim (by have := j.isLt; omega)) hu
      · intro hm; exact absurd (Finset.mem_univ u₀) hm
    nlinarith [norm_nonneg (φ.ofLp u₀)]
  refine ⟨fun ha => ?_, fun ha φ hφ => ?_⟩
  · refine ⟨ket (fun _ => false), norm_ket _, ?_⟩
    rw [hcomb_eq, acceptProb_smul_of_norm_eq_one V U (enc a) (hnorm_zero _ (norm_ket _))]
    exact (hV a).1 ha
  · rw [hcomb_eq, acceptProb_smul_of_norm_eq_one V U (enc a) (hnorm_zero φ hφ)]
    exact (hV a).2 ha

/-- **`QMA^U ⊆ QMA^U/qpoly`**: a `QMA^U` verifier is a `QMA^U/qpoly` verifier with `0` advice
qubits (`advLen n = 0`). -/
theorem QMAWithUnitaryOracle_subset_QPoly (U : UnitaryOracle) (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle U enc ⊆ QMAWithUnitaryOracleQPoly U enc := by
  rintro L ⟨V, hV⟩
  let adv0 : (n : ℕ) → Qubits 0 := fun _ => ket (fun i => Fin.elim0 i)
  refine ⟨V, fun _ => 0, fun _ => Nat.zero_le _, adv0, fun _ => norm_ket _, fun a => ?_⟩
  refine ⟨fun ha => ?_, fun ha φ hφ => ?_⟩
  · obtain ⟨φ, hφ, hacc⟩ := (hV a).1 ha
    let φ' : Qubits ((V.description (enc a).length).witnessLength - 0) :=
      WithLp.toLp 2 fun u => φ.ofLp (u ∘ Fin.cast (Nat.sub_zero _).symm)
    have hφ'_norm : ‖φ'‖ = 1 := by
      have hsq : ‖φ'‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv
          (Equiv.arrowCongr (Fin.castOrderIso (Nat.sub_zero _)).toEquiv (Equiv.refl Bool))
          (fun u => ‖φ'.ofLp u‖ ^ 2) (fun u => ‖φ.ofLp u‖ ^ 2) (fun _ => rfl)
      nlinarith [norm_nonneg φ', hφ]
    have hcomb :
        combineAdviceWitness (Nat.zero_le (V.description (enc a).length).witnessLength)
          (adv0 (enc a).length) φ' = φ := by
      ext z
      rw [combineAdviceWitness_apply]
      have hket1 : (adv0 (enc a).length).ofLp (fun i : Fin 0 => z ⟨i.val, by omega⟩) = 1 := by
        rw [ket_apply, ite_eq_left (funext fun i => Fin.elim0 i)]
      rw [hket1, one_mul]
      exact congrArg φ.ofLp (funext fun i => by
        simp only [Nat.zero_add, Fin.eta])
    exact ⟨φ', hφ'_norm, hcomb.symm ▸ hacc⟩
  · have hnorm : ‖combineAdviceWitness (Nat.zero_le _) (adv0 (enc a).length) φ‖ = 1 := by
      rw [norm_combineAdviceWitness, norm_ket, hφ, mul_one]
    exact (hV a).2 ha _ hnorm

/-! ### Unary marked-state `BQP^U/qpoly` membership -/

/-- **`BQP^U/qpoly` membership for the unary marked-state language**: for every reflection oracle
`U` (`IsReflectionOracle U`), `unitaryMarkedLanguage U` lies in
`BQPWithUnitaryOracleQPoly U encBits`.

This statement asserts only bounded-error `BQP^U/qpoly` membership (the proof reuses
`markedStateVerifier` with the marked state as advice, while as a tally language
`unitaryMarkedLanguage U` already lies in `P/1 ⊆ BQP^U/poly ⊆ BQP^U/qpoly` with `0` queries and
`1` classical advice bit, as noted in `AdviceSeparation.lean`). For the explicit 1-query exact
`(1, 0)` `QMA^U` upper-bound theorems of [Aaronson and Kuperberg][AaronsonKuperberg2007],
Section 3 (Proof of Theorem 1.1), see `markedStateVerifier_queryCount`,
`markedStateVerifier_acceptProb_yes`, `markedStateVerifier_acceptProb_no_of_one`,
`markedStateVerifier_acceptProb_no_of_not_mem`, and
`unitaryMarkedLanguage_mem_QMAWithUnitaryOracle` in `MarkedVerifier.lean`. -/
theorem unitaryMarkedLanguage_mem_BQPWithUnitaryOracleQPoly {U : UnitaryOracle}
    (hU : IsReflectionOracle U) :
    unitaryMarkedLanguage U ∈ BQPWithUnitaryOracleQPoly U encBits := by
  classical
  have hcast_witness (n : ℕ) :
      (markedStateVerifier.description (List.replicate n true).length).witnessLength =
        (markedStateVerifier.description n).witnessLength := by
    rw [List.length_replicate]
  let hasMarked (n : ℕ) : Prop :=
    1 ≤ n ∧ ∃ ψ : Qubits n, ∃ hψ : ‖ψ‖ = 1, U n = reflectGate ψ hψ
  let adv : (n : ℕ) → Qubits (markedStateVerifier.description n).witnessLength := fun n =>
    if h : hasMarked n then
      let ψ := Classical.choose h.2
      let hψ := Classical.choose (Classical.choose_spec h.2)
      let hrefl := Classical.choose_spec (Classical.choose_spec h.2)
      let w := Classical.choose (markedStateVerifier_acceptProb_yes h.1 hψ hrefl)
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (hcast_witness n))
    else
      ket (fun _ => false)
  have hadv_norm : ∀ n, ‖adv n‖ = 1 := by
    intro n
    dsimp only [adv]
    split_ifs with h
    · set ψ := Classical.choose h.2
      set hψ := Classical.choose (Classical.choose_spec h.2)
      set hrefl := Classical.choose_spec (Classical.choose_spec h.2)
      set w := Classical.choose (markedStateVerifier_acceptProb_yes h.1 hψ hrefl)
      have hw : ‖w‖ = 1 :=
        (Classical.choose_spec (markedStateVerifier_acceptProb_yes h.1 hψ hrefl)).1
      have hsq :
          ‖(WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (hcast_witness n)) :
              Qubits (markedStateVerifier.description n).witnessLength)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv
          (Equiv.arrowCongr (Fin.castOrderIso (hcast_witness n)).symm.toEquiv (Equiv.refl Bool))
          (fun z => ‖w.ofLp (z ∘ Fin.cast (hcast_witness n))‖ ^ 2)
          (fun z => ‖w.ofLp z‖ ^ 2) (fun _ => rfl)
      nlinarith [norm_nonneg (WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (hcast_witness n)) :
        Qubits (markedStateVerifier.description n).witnessLength), hw]
    · exact norm_ket _
  refine ⟨markedStateVerifier, adv, hadv_norm, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨n, hn, rfl, hne⟩ := hx
    rcases hU n with h1 | hmarked
    · exact absurd h1 hne
    · have h : hasMarked n := ⟨hn, hmarked⟩
      set ψ := Classical.choose h.2
      set hψ := Classical.choose (Classical.choose_spec h.2)
      set hrefl := Classical.choose_spec (Classical.choose_spec h.2)
      set w := Classical.choose (markedStateVerifier_acceptProb_yes h.1 hψ hrefl)
      have hacc : markedStateVerifier.acceptProb U (List.replicate n true) w = 1 :=
        (Classical.choose_spec (markedStateVerifier_acceptProb_yes h.1 hψ hrefl)).2
      have hrep_len : (List.replicate n true).length = n := List.length_replicate
      have hcast_eq :
          ∀ (m : ℕ) (hm : m = n) (u : Qubits (markedStateVerifier.description m).witnessLength),
            (∀ z : Fin (markedStateVerifier.description n).witnessLength → Bool,
              (adv n).ofLp z = u.ofLp (z ∘ Fin.cast (by rw [hm]))) →
            adv m = u := by
        intro m hm u hu
        subst hm
        ext z
        exact hu z
      change 2 / 3 ≤ markedStateVerifier.acceptProb U (List.replicate n true)
        (adv (List.replicate n true).length)
      have hadv_w :
          ∀ z : Fin (markedStateVerifier.description n).witnessLength → Bool,
            (adv n).ofLp z = w.ofLp (z ∘ Fin.cast (hcast_witness n)) := fun z => by
        simp only [adv, dite_eq_left h]
        rfl
      rw [hcast_eq (List.replicate n true).length hrep_len w hadv_w, hacc]
      norm_num
  · change markedStateVerifier.acceptProb U x (adv x.length) ≤ 1 / 3
    rw [markedStateVerifier_acceptProb_no_of_not_mem hx (adv x.length)]
    norm_num

end Cslib.Complexity
