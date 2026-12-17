/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.LinearSystem
import CslibFrontier.Computability.PCP.TwoProverGame.LinearSystemConverse
import CslibFrontier.Computability.PCP.TwoProverGame.MagicSquare

/-! # Linear constraint system games: non-vacuity and incidence-support regressions

Provides concrete instances of `LinearSystem` (`evenPair`, `contradictorySystem`,
`inconsistentPair`, `magicSquareSystem`), `AlgState ℂ` (`complexState`),
`OperatorSolution` (`ofAssignment`, both scalar and `1 × 1` `maxEntangledStrategy`, and the
`4 × 4` Mermin–Peres Pauli solution), negative vacuity regressions for `0 = 1` and off-incidence
distributions, and the round-trip `StateSolution` from a satisfying assignment.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearSystem

open Cslib Cslib.Quantum Cslib.PCP
open scoped ComplexOrder MatrixOrder IsMulCommutative Cslib.PCP.LinearSystem

private noncomputable def complexState : AlgState ℂ where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ h := h
  map_one' := rfl

private def evenPair : LinearSystem (Fin 2) Unit where
  support _ := Finset.univ
  parity _ := false

private theorem evenPair_satisfies : ∀ e, evenPair.Satisfies e (fun _ => false) := by
  intro e; cases e; decide

/-- Concrete `1 × 1` matrix `OperatorSolution` instance winning via `maxEntangledStrategy`. -/
example (μ : PMF (Unit × Fin 2)) :
    (evenPair.game μ).commutingWinProb
      (((LinearSystem.OperatorSolution.ofAssignment (fun _ => false) evenPair_satisfies).map
        (StarAlgHom.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ))).maxEntangledStrategy) = 1 :=
  LinearSystem.OperatorSolution.commutingWinProb_maxEntangledStrategy _ μ

/-- The uniform distribution on `Unit × Fin 2` has full incidence support for `evenPair`. -/
example :
    evenPair.IsFullIncidenceSupported (Cslib.Probability.PMF.uniformOfFintype (Unit × Fin 2)) ∧
      evenPair.IsIncidenceSupported (Cslib.Probability.PMF.uniformOfFintype (Unit × Fin 2)) := by
  constructor <;> simp [evenPair]

/-- Round trip from a satisfying assignment of `evenPair` to a `StateSolution` in `ℂ`. -/
noncomputable example (μ : PMF (Unit × Fin 2)) (hμ : ∀ q, μ q ≠ 0) :
    evenPair.StateSolution complexState :=
  let X := LinearSystem.OperatorSolution.ofAssignment (fun _ => false) evenPair_satisfies
  CommutingStrategy.stateSolution (μ := μ) evenPair
    (X.strategy X.op X.isSelfAdjoint X.mul_self complexState fun _ _ => Commute.all _ _)
    (fun _ => ⟨0, hμ _⟩) (fun _ _ _ => hμ _)
    X.isProjective_eqMeasurement
    (fun v => Measurement.isProjective_ofInvolution (X.isSelfAdjoint v) (X.mul_self v))
    (X.commutingWinProb_strategy_of_agreement _ _ _ _ _ (fun _ => AlgState.approx_self _ _) _)

/-! ### Negative vacuity regression: `0 = 1` admits no operator solution -/

/-- The classically unsatisfiable empty equation `0 = 1`. -/
private def contradictorySystem : LinearSystem Unit Unit where
  support _ := ∅
  parity _ := true

/-- Negative vacuity regression: requiring `[Nontrivial 𝒜]` rules out the zero-algebra vacuity,
so the contradictory system `0 = 1` admits no `OperatorSolution` in any nontrivial complex
star-algebra `𝒜`. -/
example (𝒜 : Type*) [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜] :
    IsEmpty (contradictorySystem.OperatorSolution 𝒜) :=
  contradictorySystem.isEmpty_operatorSolution_of_empty_odd (e := ()) rfl rfl

/-! ### Incidence-support boundary regression -/

/-- Two contradictory equations `x₀ = 0` and `x₀ = 1` with a second unused variable `x₁`. -/
private def inconsistentPair : LinearSystem (Fin 2) Bool where
  support _ := {0}
  parity e := e

private theorem inconsistentPair_support_nonempty (e : Bool) :
    (inconsistentPair.support e).Nonempty :=
  ⟨0, Finset.mem_singleton_self 0⟩

private theorem inconsistentPair_unsat (s : Fin 2 → Bool) :
    ¬ ∀ e, inconsistentPair.Satisfies e s := by
  intro h
  have h0 : s 0 = false := by simpa [LinearSystem.Satisfies, inconsistentPair] using h false
  have h1 : s 0 = true := by simpa [LinearSystem.Satisfies, inconsistentPair] using h true
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- Without `IsIncidenceSupported`, a distribution supported on the non-incident pair `(false, 1)`
leaves the consistency check vacuous and lets a deterministic strategy win an unsatisfiable linear
system with probability `1`. -/
example :
    ¬ inconsistentPair.IsIncidenceSupported (PMF.pure (false, (1 : Fin 2))) ∧
      (inconsistentPair.game (PMF.pure (false, (1 : Fin 2)))).winProb
        (fun e _ => e) (fun _ => false) = 1 := by
  refine ⟨by simp [inconsistentPair], ?_⟩
  rw [TwoProverGame.winProb]
  have h : (inconsistentPair.game (PMF.pure (false, (1 : Fin 2)))).questions.toOuterMeasure
      {q | (inconsistentPair.game (PMF.pure (false, (1 : Fin 2)))).accepts q.1 q.2
        (fun _ => q.1) false} = 1 := by
    refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_
    rintro ⟨e, v⟩ hp
    change (e, v) ∈ (PMF.pure (false, (1 : Fin 2))).support at hp
    rw [PMF.mem_support_pure_iff] at hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    refine ⟨?_, fun hv => absurd hv (by decide)⟩
    simp [LinearSystem.Satisfies, inconsistentPair]
  rw [h, ENNReal.toReal_one]

/-- Under the Cleve–Mittal full-incidence-supported distribution, `inconsistentPair` has no
perfect deterministic strategy. -/
example :
    let μ := inconsistentPair.uniformQuestions inconsistentPair_support_nonempty
    inconsistentPair.IsFullIncidenceSupported μ ∧
      inconsistentPair.IsIncidenceSupported μ ∧
      ∀ ha hb, (inconsistentPair.game μ).winProb ha hb ≠ 1 := by
  intro μ
  have hfull : inconsistentPair.IsFullIncidenceSupported μ :=
    inconsistentPair.isFullIncidenceSupported_uniformQuestions inconsistentPair_support_nonempty
  refine ⟨hfull, hfull.isIncidenceSupported, fun ha hb hwin => ?_⟩
  exact inconsistentPair_unsat hb (inconsistentPair.satisfies_of_winProb_eq_one
    (hfull.exists_ne_zero inconsistentPair_support_nonempty)
    (fun _ _ hv => hfull.apply_ne_zero hv) hwin)

/-! ### Mermin–Peres magic square as a `LinearSystem` -/

/-- The Mermin–Peres magic square as a binary linear constraint system: 9 variables `(r, c)` and 6
equations (3 even-parity rows `Sum.inl r`, 3 odd-parity columns `Sum.inr c`). -/
private def magicSquareSystem : LinearSystem (Fin 3 × Fin 3) (Fin 3 ⊕ Fin 3) where
  support
    | Sum.inl r => Finset.univ.image (r, ·)
    | Sum.inr c => Finset.univ.image (·, c)
  parity
    | Sum.inl _ => false
    | Sum.inr _ => true

private theorem magicSquareSystem_support_nonempty (e : Fin 3 ⊕ Fin 3) :
    (magicSquareSystem.support e).Nonempty := by
  cases e with
  | inl r => exact ⟨(r, 0), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  | inr c => exact ⟨(0, c), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

private theorem magicSquareSystem_unsat (s : Fin 3 × Fin 3 → Bool) :
    ¬ ∀ e, magicSquareSystem.Satisfies e s := by
  intro h
  have hrow (r : Fin 3) : ((s (r, 0) ^^ s (r, 1)) ^^ s (r, 2)) = false := by
    have hr := h (Sum.inl r)
    rw [LinearSystem.Satisfies, parityOn_eq_sum] at hr
    have hinj : Function.Injective (fun c : Fin 3 => (r, c)) := fun _ _ h' => (Prod.mk.inj h').2
    rw [magicSquareSystem, Finset.sum_image (fun _ _ _ _ h' => hinj h'), Fin.sum_univ_three] at hr
    simpa [Bool.add_eq_xor] using hr
  have hcol (c : Fin 3) : ((s (0, c) ^^ s (1, c)) ^^ s (2, c)) = true := by
    have hc := h (Sum.inr c)
    rw [LinearSystem.Satisfies, parityOn_eq_sum] at hc
    have hinj : Function.Injective (fun r : Fin 3 => (r, c)) := fun _ _ h' => (Prod.mk.inj h').1
    rw [magicSquareSystem, Finset.sum_image (fun _ _ _ _ h' => hinj h'), Fin.sum_univ_three] at hc
    simpa [Bool.add_eq_xor] using hc
  have htot :
      ((((s (0, 0) ^^ s (0, 1)) ^^ s (0, 2)) ^^ ((s (1, 0) ^^ s (1, 1)) ^^ s (1, 2))) ^^
        ((s (2, 0) ^^ s (2, 1)) ^^ s (2, 2))) =
      ((((s (0, 0) ^^ s (1, 0)) ^^ s (2, 0)) ^^ ((s (0, 1) ^^ s (1, 1)) ^^ s (2, 1))) ^^
        ((s (0, 2) ^^ s (1, 2)) ^^ s (2, 2))) := by
    have : Std.Commutative xor := ⟨Bool.xor_comm⟩
    ac_rfl
  simp only [hrow, hcol, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
    Bool.false_eq_true] at htot

/-- The two-qubit Pauli square yields a nontrivial `4 × 4` `OperatorSolution` of
`magicSquareSystem`. -/
private noncomputable def magicSquareOpSolution :
    magicSquareSystem.OperatorSolution (Matrix (Bool × Bool) (Bool × Bool) ℂ) where
  op v := TwoProverGame.pauliSolution.op v.1 v.2
  isSelfAdjoint v := TwoProverGame.pauliSolution.isSelfAdjoint v.1 v.2
  mul_self v := TwoProverGame.pauliSolution.mul_self v.1 v.2
  commute e u hu w hw := by
    cases e with
    | inl r =>
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hw
      exact TwoProverGame.pauliSolution.commute_row r c c'
    | inr c =>
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hw
      exact TwoProverGame.pauliSolution.commute_col r r' c
  prod_eq e := by
    cases e with
    | inl r =>
      have := isMulCommutative_jointAlg
        (fun v : magicSquareSystem.support (Sum.inl r) =>
          TwoProverGame.pauliSolution.op v.val.1 v.val.2)
        (fun u w => by
          obtain ⟨c, -, hc⟩ := Finset.mem_image.mp u.property
          obtain ⟨c', -, hc'⟩ := Finset.mem_image.mp w.property
          rw [← hc, ← hc']
          exact TwoProverGame.pauliSolution.commute_row r c c')
      have hmem (c : Fin 3) : (r, c) ∈ magicSquareSystem.support (Sum.inl r) :=
        Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
      let eFin : Fin 3 ≃ magicSquareSystem.support (Sum.inl r) :=
        Equiv.ofBijective (fun c => ⟨(r, c), hmem c⟩)
          ⟨fun _ _ h => (Prod.mk.inj (congrArg Subtype.val h)).2,
           fun ⟨_, hv⟩ => by
             obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
             exact ⟨c, rfl⟩⟩
      rw [jointProd, ← Equiv.prod_comp eFin, Fin.prod_univ_three, map_mul, map_mul]
      change TwoProverGame.pauliSolution.op r 0 * TwoProverGame.pauliSolution.op r 1 *
        TwoProverGame.pauliSolution.op r 2 = (BitString.signVal false : ℂ) • 1
      rw [TwoProverGame.pauliSolution.row_mul, BitString.signVal_false, Complex.ofReal_one,
        one_smul]
    | inr c =>
      have := isMulCommutative_jointAlg
        (fun v : magicSquareSystem.support (Sum.inr c) =>
          TwoProverGame.pauliSolution.op v.val.1 v.val.2)
        (fun u w => by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp u.property
          obtain ⟨r', -, hr'⟩ := Finset.mem_image.mp w.property
          rw [← hr, ← hr']
          exact TwoProverGame.pauliSolution.commute_col r r' c)
      have hmem (r : Fin 3) : (r, c) ∈ magicSquareSystem.support (Sum.inr c) :=
        Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
      let eFin : Fin 3 ≃ magicSquareSystem.support (Sum.inr c) :=
        Equiv.ofBijective (fun r => ⟨(r, c), hmem r⟩)
          ⟨fun _ _ h => (Prod.mk.inj (congrArg Subtype.val h)).1,
           fun ⟨_, hv⟩ => by
             obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hv
             exact ⟨r, rfl⟩⟩
      rw [jointProd, ← Equiv.prod_comp eFin, Fin.prod_univ_three, map_mul, map_mul]
      change TwoProverGame.pauliSolution.op 0 c * TwoProverGame.pauliSolution.op 1 c *
        TwoProverGame.pauliSolution.op 2 c = (BitString.signVal true : ℂ) • 1
      rw [TwoProverGame.pauliSolution.col_mul, BitString.signVal_true, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_smul]

/-- Positive non-vacuous witness and incidence-support check on the Mermin–Peres magic square
`LinearSystem`: its Cleve–Mittal distribution has full incidence support, no classical strategy
wins with probability `1`, and `magicSquareOpSolution.maxEntangledStrategy` wins with certainty. -/
example :
    let μ := magicSquareSystem.uniformQuestions magicSquareSystem_support_nonempty
    magicSquareSystem.IsFullIncidenceSupported μ ∧
      magicSquareSystem.IsIncidenceSupported μ ∧
      (∀ ha hb, (magicSquareSystem.game μ).winProb ha hb ≠ 1) ∧
      (magicSquareSystem.game μ).commutingWinProb magicSquareOpSolution.maxEntangledStrategy = 1 :=
by
  intro μ
  have hfull : magicSquareSystem.IsFullIncidenceSupported μ :=
    magicSquareSystem.isFullIncidenceSupported_uniformQuestions magicSquareSystem_support_nonempty
  refine ⟨hfull, hfull.isIncidenceSupported, fun ha hb hwin => ?_,
    magicSquareOpSolution.commutingWinProb_maxEntangledStrategy μ⟩
  exact magicSquareSystem_unsat hb (magicSquareSystem.satisfies_of_winProb_eq_one
    (hfull.exists_ne_zero magicSquareSystem_support_nonempty)
    (fun _ _ hv => hfull.apply_ne_zero hv) hwin)

end CslibFrontierTests.LinearSystem
