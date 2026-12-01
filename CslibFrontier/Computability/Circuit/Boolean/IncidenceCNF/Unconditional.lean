/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Hamiltonian
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
public import CslibFrontier.Computability.Circuit.Boolean.DeterministicDecomposableArithmetic
public import CslibFrontier.Computability.BranchingProgram.ReadOnceParityArithmetic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# An unconditional lower bound for the incidence-graph 2-CNF

Over every field, the Hamiltonian cycle polynomial `HC_m` needs more than
`m ^ ((log₂ m)^{1/3} / 1600²)` nodes (`Cslib.Circuits.Arithmetic.size_gt_of_charP`). The
incidence-graph 2-CNF on `64 m²` vertices specializes to a multiple of `HC_m` over an infinite
extension field (`Cslib.Circuits.IncidenceCNF.computedWithin_hc_of_P`), so every arithmetic circuit
computing its multilinear representative `P` has more than about a twenty-fifth as many nodes
(`Cslib.Circuits.IncidenceCNF.rpow_logb_lt_of_computedWithin_P`). On `N = n + n (n - 1) / 2`
inputs this is `exp(Ω((log N)^{4/3}))`.

This is a weaker form of the unconditional part of Proposition 9 of the manuscript of #8623
[Anonymous, Proposition 9][Anonymous2026MonotoneCNF], which projects sparse Hamiltonian cycle
polynomials and obtains `log s = Ω((log N)² / (log log N)²)` from the bound of
[OpenAI2026HamiltonianPermanent, Theorem 1.1] for them. Here the projection is from the complete
directed graph, for which the library has an unconditional bound.

Deterministic decomposable circuits and read-once parity branching programs computing the 2-CNF
convert to syntactically multilinear circuits computing `P` with linear overhead, so the same bound
holds for them (`Cslib.Circuits.IncidenceCNF.rpow_logb_lt_size_of_isDeterministicDecomposable`,
`Cslib.Circuits.IncidenceCNF.rpow_logb_lt_wireCount_of_isReadOnce`).

## Main results

* `Cslib.Circuits.IncidenceCNF.rpow_logb_lt_of_computedWithin_P`: arithmetic circuits, every field.
* `Cslib.Circuits.IncidenceCNF.rpow_logb_lt_size_of_isDeterministicDecomposable`: d-Ds.
* `Cslib.Circuits.IncidenceCNF.rpow_logb_lt_wireCount_of_isReadOnce`: read-once parity branching
  programs.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Proposition 9 and Corollaries 2 and 3][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open MvPolynomial CycleCover

/-- The realization of `HC_m` has at most `64 m²` vertices: `3` bits and `7` selectors for each arc,
and `12 m + 1` selectors for each of the `3 m + 1` vertex equations. -/
theorem card_HCV_le {m : ℕ} (hm : 1 ≤ m) : Fintype.card (HC.HCV m) ≤ 64 * m ^ 2 := by
  have harc : Fintype.card (Arc m) ≤ m * m := by
    simp
  have hsel : Fintype.card (HC.Sel m) = Fintype.card (Arc m) * 7 + (3 * m + 1) * (12 * m + 1) := by
    have h (q : Eqn m) : Fintype.card (Fin (2 * eqnRange m q + 1)) = 2 * eqnRange m q + 1 :=
      Fintype.card_fin _
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun q _ => h q]
    simp only [Fintype.sum_sum_type, eqnRange, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    ring
  have : Fintype.card (HC.HCV m) = 1 + (Fintype.card (Arc m) * 3 + Fintype.card (HC.Sel m)) := by
    simp only [HC.HCV, Fintype.card_option, Fintype.card_sum, Bit, Fintype.card_prod,
      Fintype.card_fin]
    ring
  rw [this, hsel]
  nlinarith

/-- The inputs of the incidence-graph 2-CNF on `Fin n`, numbered. -/
@[expose] noncomputable def inputEquiv (n : ℕ) : Fin (n + n.choose 2) ≃ Var (Fin n) :=
  (Fintype.equivFinOfCardEq (card_var n)).symm

/-- The incidence-graph 2-CNF on `Fin n` as a function of its numbered inputs. -/
@[expose] noncomputable def fn (n : ℕ) (z : Fin (n + n.choose 2) → Bool) : Bool :=
  H (Fin n) (z ∘ (inputEquiv n).symm)

/-- A circuit computing the multilinear representative of the 2-CNF computes `P`, within its
inputs and gates. -/
theorem computedWithin_P_of_computesMultilinear {F : Type*} [Field F] {n : ℕ}
    {A : Circuit (arithSignature F) (n + n.choose 2) 1} (hA : A.ComputesMultilinear (fn n)) :
    Arithmetic.ComputedWithin (P (Fin n) F) (n + n.choose 2 + A.size) := by
  refine ⟨_, inputEquiv n, A, le_rfl, ?_⟩
  change rename (inputEquiv n) (A.eval (arithInterpretationWith F C) X 0) = _
  rw [hA, BitString.rename_multilinearExtension]
  simp [fn, Function.comp_assoc, P]

/-- **An unconditional lower bound for the incidence-graph 2-CNF.** Over every field of
characteristic `p`, for every large `m` and `n ≥ 64 m²`, an arithmetic circuit computing the
multilinear representative `P` of the 2-CNF on `n` vertices with `s` nodes has
`m ^ ((log₂ m)^{1/3} / 1600²) < 25 s + 2`. This is a weaker form of the unconditional part of
[Anonymous, Proposition 9][Anonymous2026MonotoneCNF], which uses sparse Hamiltonian cycle
polynomials and [OpenAI2026HamiltonianPermanent, Theorem 1.1]. -/
theorem rpow_logb_lt_of_computedWithin_P (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ m₀ : ℕ, ∀ (F : Type) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ n, 64 * m ^ 2 ≤ n → ∀ s,
      Arithmetic.ComputedWithin (P (Fin n) F) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < 25 * s + 2 := by
  obtain ⟨m₀, h⟩ := Arithmetic.size_gt_of_charP p hp
  refine ⟨max m₀ 2, fun F _ _ m hm n hn s hs => ?_⟩
  have hm2 : 2 ≤ m := le_of_max_le_right hm
  have hK : Arithmetic.ComputedWithin (P (Fin n) (AlgebraicClosure F)) s := by
    have := hs.map (algebraMap F (AlgebraicClosure F))
    rwa [map_P] at this
  have hcard := card_HCV_le (by omega : 1 ≤ m)
  let g : HC.HCV m ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hcard.trans hn))
  have := (h (AlgebraicClosure F) m (le_of_max_le_left hm) (25 * s + 2)).1
    (computedWithin_hc_of_P hm2 g hK)
  exact_mod_cast this

/-- **Deterministic decomposable circuits** [Anonymous, Corollary 2][Anonymous2026MonotoneCNF], in
the weaker unconditional form: for every large `m` and `n ≥ 64 m²`, a deterministic decomposable
circuit computing the 2-CNF on `n` vertices with `s` gates has
`m ^ ((log₂ m)^{1/3} / 1600²) < 25 (N + 4 s) + 2`, where `N = n + n (n - 1) / 2`. -/
theorem rpow_logb_lt_size_of_isDeterministicDecomposable :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n, 64 * m ^ 2 ≤ n →
      ∀ c : Circuit Boolean.signature (n + n.choose 2) 1, c.IsDeterministicDecomposable →
        (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
          (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) <
            25 * ((n + n.choose 2 + 4 * c.size : ℕ) : ℝ) + 2 := by
  obtain ⟨m₀, h⟩ := rpow_logb_lt_of_computedWithin_P 0 (.inl rfl)
  refine ⟨m₀, fun m hm n hn c hc hf => ?_⟩
  obtain ⟨A, -, hAf, hs⟩ := hc.exists_syntacticallyMultilinear (R := ℚ)
  rw [show (fun z => c.eval Boolean.interpretation z 0) = fn n from funext hf] at hAf
  exact h ℚ m hm n hn _ ((computedWithin_P_of_computesMultilinear hAf).mono (by omega))

/-- **Read-once parity branching programs** [Anonymous, Corollary 3][Anonymous2026MonotoneCNF], in
the weaker unconditional form: for every large `m` and `n ≥ 64 m²`, a syntactic read-once parity
branching program computing the 2-CNF on `n` vertices with `w` wires has
`m ^ ((log₂ m)^{1/3} / 1600²) < 25 (N + 2 + 5 w) + 2`, where `N = n + n (n - 1) / 2`. -/
theorem rpow_logb_lt_wireCount_of_isReadOnce :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n, 64 * m ^ 2 ≤ n → ∀ {k : ℕ}
      (B : BranchingPrograms.NBP (Fin (n + n.choose 2)) Bool k), B.IsReadOnce →
        (∀ z, B.AcceptsParity z ↔ fn n z = true) →
          (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) <
            25 * ((n + n.choose 2 + (2 + 5 * B.wireCount) : ℕ) : ℝ) + 2 := by
  obtain ⟨m₀, h⟩ := rpow_logb_lt_of_computedWithin_P 2 (.inr Nat.prime_two)
  refine ⟨m₀, fun m hm n hn k B hB hf => ?_⟩
  obtain ⟨A, -, hAf, hs⟩ := B.exists_syntacticallyMultilinear (R := GaloisField 2 1) hB
  rw [show (fun z => decide (B.AcceptsParity z)) = fn n from
    funext fun z => by
      by_cases ha : B.AcceptsParity z
      · rw [decide_eq_true ha, (hf z).mp ha]
      · rw [decide_eq_false ha]
        exact ((Bool.not_eq_true _).mp fun h' => ha ((hf z).mpr h')).symm] at hAf
  exact h (GaloisField 2 1) m hm n hn _
    ((computedWithin_P_of_computesMultilinear hAf).mono (by omega))

end Cslib.Circuits.IncidenceCNF
