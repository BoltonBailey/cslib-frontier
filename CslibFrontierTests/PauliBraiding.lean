/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.CHSH
import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingAnticommutation
import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingCompleteness
import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingEPR
import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingZero
import CslibFrontier.Foundations.Data.BitString.OddPairs
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.Quantum.Algebra.Expect
import CslibFrontier.Foundations.Quantum.PauliCompression
import CslibFrontier.Foundations.Quantum.PauliGroup

/-!
# Tests for odd pairs, Pauli compression, and the Pauli braiding game

Covers odd-pair densities and half-average tightness, Pauli compression on exact two-qubit Pauli
strings and identity-family intertwining error, Pauli braiding game round semantics, malformed
strategy rejection in CHSH extraction, and honest-score EPR certification.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PauliBraiding

section OddPairs

open Cslib Cslib.BitString Finset
open scoped BigOperators

example : oddExpect (ι := Unit) (fun _ _ => (1 : ℝ)) = 1 / 4 := by
  have hcard : ∀ a : Unit → Bool, ((#{b : Unit → Bool | a ⬝ᵥ b = true} : ℕ) : ℝ) =
      if a () then 1 else 0 := fun a => by
    have : ∀ a : Unit → Bool, #{b : Unit → Bool | a ⬝ᵥ b = true} = if a () then 1 else 0 := by
      decide
    rw [this a]; split_ifs <;> simp
  have hsum : ∑ a : Unit → Bool, (if a () then (1 : ℝ) else 0) = 1 := by
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp]
    simp
  rw [oddExpect_def, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    hcard, Fintype.card_fun, Fintype.card_unit, Fintype.card_bool]
  rw [div_eq_mul_inv _ ((2 ^ 1 : ℕ) : ℝ)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum]
  norm_num

example : (1 : ℝ) ≤ 2 * 𝔼 c : Unit → Bool, if (fun _ => true) ⬝ᵥ c = true then 1 else 0 :=
  le_two_mul_expect_ite_of_forall (a := fun _ : Unit => true) (fun h => by
    simpa using congrFun h ()) (h := fun _ => (1 : ℝ)) fun _ _ => le_rfl

example (f : (Empty → Bool) → (Empty → Bool) → ℝ) :
    ((oddPairs Unit).dens : ℝ) = 1 / 4 ∧ oddExpect f = 0 :=
  ⟨by rw [dens_oddPairs, Fintype.card_unit]; norm_num,
    by rw [oddExpect_eq_dens_smul, dens_oddPairs, Fintype.card_empty]; norm_num⟩

end OddPairs

section Compression

open Matrix Cslib Cslib.Quantum Cslib.Quantum.PauliGroup Cslib.BitString
open scoped Kronecker MatrixOrder ComplexOrder BigOperators

-- Exact recovery on two-qubit Pauli strings (zero defect).
example : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (W : Matrix ((Fin 2 → Bool) × J) (Fin 2 → Bool) ℂ), Wᴴ * W = 1 ∧
      ∀ φ : AlgState (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ), ∀ a b,
        φ.norm (pauliXPow a * pauliZPow b -
          Wᴴ * ((pauliXPow a * pauliZPow b) ⊗ₖ (1 : Matrix J J ℂ)) * W) = 0 := by
  have hX : ∀ a : Fin 2 → Bool, (pauliXPow a)ᴴ * pauliXPow a = 1 := fun a => by
    rw [(pauliXPow_isHermitian a).eq, pauliXPow_mul_self]
  have hZ : ∀ b : Fin 2 → Bool, (pauliZPow b)ᴴ * pauliZPow b = 1 := fun b => by
    rw [(pauliZPow_isHermitian b).eq, pauliZPow_mul_self]
  obtain ⟨J, _, _, W, hW, h⟩ := exists_isometry_compress_pauliFamily pauliXPow pauliZPow hX hZ
  refine ⟨J, inferInstance, inferInstance, W, hW, fun φ a b => ?_⟩
  have h := h φ
  simp only [pauliFamily_pauliXPow_mul, sub_self, AlgState.norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.expect_const_zero] at h
  have h0 := (Fintype.expect_eq_zero_iff_of_nonneg
    (fun a => Finset.expect_nonneg fun b _ => sq_nonneg _)).mp
    (le_antisymm h (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  have h1 := (Fintype.expect_eq_zero_iff_of_nonneg (fun b => sq_nonneg _)).mp (congrFun h0 a)
  exact pow_eq_zero_iff two_ne_zero |>.mp (congrFun h1 b)

-- Identity families on 1-bit inputs: exact Z intertwining and unit X intertwining error.
example : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (W : Matrix ((Fin 1 → Bool) × J) (Fin 1) ℂ), Wᴴ * W = 1 ∧
    (∀ z, W = (pauliZPow z ⊗ₖ (1 : Matrix J J ℂ)) * W) ∧
    ∀ φ : AlgState (Matrix (Fin 1) (Fin 1) ℂ),
      (𝔼 x, let D := W - (pauliXPow x ⊗ₖ (1 : Matrix J J ℂ)) * W
        (φ (Dᴴ * D)).re) = 1 := by
  let O (_ : Fin 1 → Bool) : Matrix (Fin 1) (Fin 1) ℂ := 1
  obtain ⟨J, _, _, W, hW, hZ, _, h⟩ := exists_isometry_compress_intertwine_pauliFamily O O
    (fun _ => by simp [O]) (fun _ => by simp [O])
    (fun _ _ => one_mul 1) (fun _ _ => one_mul 1)
  refine ⟨J, inferInstance, inferInstance, W, hW, ?_, fun φ => ?_⟩
  · simpa only [O, Matrix.mul_one] using hZ
  simp only [O, Matrix.mul_one] at h
  simp_rw [h, φ.re_apply_expect, ← Matrix.star_eq_conjTranspose, ← AlgState.norm_sq]
  have hvalue (x z : Fin 1 → Bool) :
      φ.norm (1 - (signVal (x ⬝ᵥ z) : ℂ) • 1) ^ 2 =
        if x 0 && z 0 then (4 : ℝ) else 0 := by
    have hd : x ⬝ᵥ z = (x 0 && z 0) := by
      rw [dotProduct, Fin.sum_univ_one, Bool.mul_eq_and]
    rw [hd]
    cases hbit : x 0 && z 0
    · simp [signVal]
    · have htwo : (1 : Matrix (Fin 1) (Fin 1) ℂ) - (signVal true : ℂ) • 1 =
          (2 : ℂ) • 1 := by
        simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
          sub_neg_eq_add, two_smul]
      rw [htwo, φ.norm_smul, φ.norm_one]
      norm_num
  simp only [hvalue]
  let f (a : Fin 1 → Bool) := 𝔼 b : Fin 1 → Bool, if a 0 && b 0 then (4 : ℝ) else 0
  change (𝔼 a, f a) = 1
  erw [Fintype.expect_unique_bool f]
  dsimp only [f]
  erw [Fintype.expect_unique_bool (fun b : Fin 1 → Bool => if false && b 0 then (4 : ℝ) else 0),
    Fintype.expect_unique_bool (fun b : Fin 1 → Bool => if true && b 0 then (4 : ℝ) else 0)]
  norm_num

end Compression

section GameAndAnticommutation

open Cslib Cslib.PCP Cslib.Quantum Cslib.BitString Finset
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real

private def xString : Fin 2 → Bool := fun _ => true
private def zString : Fin 2 → Bool := fun i => decide (i = 0)
private def dummy : Fin 2 → Bool := fun _ => false
private def odd2 : ↥(oddPairs (Fin 2)) := ⟨(xString, zString), mem_oddPairs.mpr (by decide)⟩
private noncomputable def game2 := pauliBraidingGame 2 TwoProverGame.chsh id (fun _ => id)

example (r : SymmetricLinearitySeed 2) (a b : Bool × Bool) (x y c d : Bool) :
    let q := (symmetricLinearityGame 2).query r
    game2.query (.linearity true r) = (.basis true q.1, .basis true q.2) ∧
      (game2.accepts (.linearity true r) (.inl a) (.inl b) ↔
        (symmetricLinearityGame 2).accepts r a b) ∧
    game2.query (.anticommutation true odd2 x y) =
        (.anticommutation true y odd2, .anticommutation false x odd2) ∧
      (game2.accepts (.anticommutation true odd2 x y) (.inr d) (.inr c) ↔
        TwoProverGame.chsh.accepts x y c d) :=
  ⟨rfl, Iff.rfl, rfl, Iff.rfl⟩

example :
    let q := game2.query (.anticommutation false odd2 true true)
    q.1 ≠ q.2 ∧ (game2.query (.special false true odd2 true)).2 = q.2 ∧
    game2.accepts (.special true true odd2 true) (.inr true) (.inl (true, false)) ∧
      ¬ game2.accepts (.special true true odd2 true) (.inr true) (.inl (false, true)) ∧
      game2.accepts (.special true true odd2 false) (.inr true) (.inl (false, true)) ∧
      ¬ game2.accepts (.special true true odd2 false) (.inl (true, false)) (.inl (false, true)) ∧
    game2.query (.sameBasis false true odd2 dummy) =
        (.basis true (zString, xString), .basis true (dummy, zString)) ∧
      game2.accepts (.sameBasis false true odd2 dummy) (.inl (true, false)) (.inl (false, true)) ∧
      ¬ game2.accepts (.sameBasis false true odd2 dummy)
        (.inl (true, false)) (.inl (true, false)) := by
  refine ⟨(fun h => by cases h), rfl, ?_, ?_, ?_, ?_, rfl, rfl, Bool.noConfusion⟩
  · change true = true → true = true; decide
  · change ¬ (true = true → false = true); decide
  · change false = true → false = true; decide
  · change ¬ False; decide

example (answer : PauliBraidingQuestion 2 Bool → PauliBraidingQuestion 2 Bool →
    PMF (((Bool × Bool) ⊕ Bool) × ((Bool × Bool) ⊕ Bool))) :
    let matched := pauliBraidingMatchedGame 2 TwoProverGame.chsh id (fun _ => id) true true
    let branch := pauliBraidingBranchGame 2 TwoProverGame.chsh id (fun _ => id) 2
    1 - matched.answersWinProb answer ≤ 16 * (1 - branch.answersWinProb answer) := by
  dsimp only
  have h := weighted_rejection_pauliBraidingMatchedGame_le
    TwoProverGame.chsh id (fun _ => id) true true answer
  change ((TwoProverGame.chsh.questions.map Prod.snd) true).toReal * _ ≤ _ at h
  rw [TwoProverGame.chsh_questions_snd_toReal] at h
  linarith

example :
    let diagonal := pauliBraidingDiagonalGame 1 TwoProverGame.chsh id (fun _ => id) false true
    let tie : PauliConsistencyQuestion (Fin 1) := .ofChecked true 0 0
    pauliBraidingZeroBit (.inl (false, true) : (Bool × Bool) ⊕ Bool) = false ∧
      tie.braidingCheckedBit (false, true) = true ∧
      diagonal.accepts (0, 0, 0) (.inl (false, true)) (.inl (false, false)) ∧
      ¬ diagonal.accepts (2, 0, 0) (.inl (false, true)) (.inl (false, false)) :=
  ⟨rfl, rfl, rfl, Bool.noConfusion⟩

private abbrev Strategy1 :=
  CommutingStrategy (PauliBraidingQuestion 1 Bool) (PauliBraidingQuestion 1 Bool)
    ((Bool × Bool) ⊕ Bool) ((Bool × Bool) ⊕ Bool) (Matrix Bool Bool ℂ)

private def odd1 : ↥(oddPairs (Fin 1)) :=
  ⟨(fun _ => true, fun _ => true), mem_oddPairs.mpr (by decide)⟩

private noncomputable def malformed (φ : AlgState (Matrix Bool Bool ℂ)) : Strategy1 where
  state := φ
  alice _ := Measurement.const (.inl (false, false))
  bob _ := Measurement.const (.inl (false, false))
  commute _ _ a b := by
    simp only [Measurement.const]
    split_ifs <;> simp [Commute, SemiconjBy]

example (S : Strategy1) (roles : Bool) :
    let measure := cond roles S.bob S.alice
    let X (x : Fin 1 → Bool) := 𝔼 d, pauliBraidingBasisObservable measure false x d
    let Z (z : Fin 1 → Bool) := 𝔼 d, pauliBraidingBasisObservable measure true z d
    let branch := pauliBraidingBranchGame 1 TwoProverGame.chsh id (fun _ => id)
    S.state.norm (X odd1.val.1 * Z odd1.val.2 + Z odd1.val.2 * X odd1.val.1) ^ 2 ≤
      9 * (4096 * (1 - (branch 2).commutingWinProb S) +
        2 * chshAnticommConst * (Real.cos (π / 8) ^ 2 - (branch 1).commutingWinProb S)) := by
  have h := expect_norm_pauliBraidingBasis_anticomm_sq_le S roles
  let : Unique ↥(oddPairs (Fin 1)) := ⟨⟨odd1⟩, fun p => by
    obtain ⟨⟨a, b⟩, hp⟩ := p
    have h := mem_oddPairs.mp hp
    have hbits : a 0 = true ∧ b 0 = true := by
      simpa [dotProduct, Fintype.sum_unique, Bool.mul_eq_and] using h
    apply Subtype.ext
    exact Prod.ext (funext fun i => Subsingleton.elim i (0 : Fin 1) ▸ hbits.1)
      (funext fun i => Subsingleton.elim i (0 : Fin 1) ▸ hbits.2)⟩
  dsimp only at h ⊢
  rwa [Fintype.expect_unique] at h

-- Wrong-tag answers lose in the verifier, while CHSH postprocessing gives `3 / 4`.
example (φ : AlgState (Matrix Bool Bool ℂ)) (roles : Bool) :
    (pauliBraidingCHSHGame 1 roles odd1).commutingWinProb (malformed φ) = 0 ∧
      TwoProverGame.chsh.commutingWinProb
        (pauliBraidingCHSHStrategy (malformed φ) roles odd1) = 3 / 4 := by
  classical
  constructor
  · rw [SeededGame.commutingWinProb_eq_sum]
    refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ (sum_eq_zero fun a _ =>
      sum_eq_zero fun b _ => ?_)
    by_cases h : (pauliBraidingCHSHGame 1 roles odd1).accepts r a b
    · have ha : a ≠ .inl (false, false) := by
        intro ha; subst a; cases roles <;> cases b <;> exact h
      simp [h, CommutingStrategy.prob, malformed, Measurement.const, ha]
    · simp [h]
  · have hprob (x y a b : Bool) :
        (pauliBraidingCHSHStrategy (malformed φ) roles odd1).prob x y a b =
          if a = false ∧ b = false then 1 else 0 := by
      cases roles <;> cases a <;> cases b <;>
        simp [pauliBraidingCHSHStrategy, CommutingStrategy.swap, CommutingStrategy.map,
          CommutingStrategy.prob, malformed, Measurement.const, Measurement.map_effect,
          φ.map_one]
    rw [TwoProverGame.commutingWinProb_eq_sum]
    simp only [hprob, TwoProverGame.chsh_questions_apply, Fintype.sum_bool]
    norm_num [TwoProverGame.chsh]

end GameAndAnticommutation

section Completeness

open Cslib.PCP Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Real

private theorem eq_zero_of_expect_sq_norm_le_zero {L : Type*} [Fintype L]
    (f : (Fin 1 → Bool) → L → ℂ)
    (h : (𝔼 x, ‖(WithLp.toLp 2 (f x) : EuclideanSpace ℂ L)‖ ^ 2) ≤ 0) (x : Fin 1 → Bool) :
    f x = 0 := by
  let g (y : Fin 1 → Bool) := ‖(WithLp.toLp 2 (f y) : EuclideanSpace ℂ L)‖ ^ 2
  have hg : ∀ y, 0 ≤ g y := fun _ => sq_nonneg _
  have hm : (𝔼 y, g y) = 0 := le_antisymm h (expect_nonneg fun y _ => hg y)
  have hz := congrFun ((Fintype.expect_eq_zero_iff_of_nonneg hg).mp hm) x
  have he := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
  simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp he

example :
    let S := pauliBraidingHonestStrategy 1
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (V : Matrix ((Fin 1 → Bool) × J) (Fin 1 → Bool) ℂ)
      (W : Matrix ((Fin 1 → Bool) × L) (Fin 1 → Bool) ℂ),
      Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      let T := V ⊗ₖ W
      let ψ := T *ᵥ S.state.ofLp
      let E := extractedEprProjection (Q := Fin 1 → Bool) (J := J) (K := L)
      ‖(WithLp.toLp 2 (((E - 1) * T) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (((Fin 1 → Bool) × J) × (Fin 1 → Bool) × L))‖ ^ 2 ≤ 0 ∧
      (∀ (b : Bool) (x : Fin 1 → Bool),
        let A := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.alice b x d
        let C := kroneckerOne ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J J ℂ))
        (T * A) *ᵥ S.state.ofLp = C *ᵥ ψ) ∧
      (∀ (b : Bool) (x : Fin 1 → Bool),
        let B := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.bob b x d
        let C := oneKronecker ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix L L ℂ))
        (T * B) *ᵥ S.state.ofLp = C *ᵥ ψ) := by
  intro S
  obtain ⟨J, _, _, L, _, _, V, W, h⟩ :=
    exists_pauliBraidingExtraction S (ε := 0)
      (by rw [sub_zero, quantumWinProb_pauliBraidingHonestStrategy])
  refine ⟨J, inferInstance, inferInstance, L, inferInstance, inferInstance, V, W,
    h.alice_isometry, h.bob_isometry, ?_, ?_, ?_⟩
  · simpa only [mul_zero, pauliBraidingTwistedCommutationError_zero,
      pauliBraidingRoundedConsistencyError_zero, add_zero] using h.epr
  · intro b x A C
    rw [mulVec_mulVec, ← sub_eq_zero, ← sub_mulVec]
    refine eq_zero_of_expect_sq_norm_le_zero (fun y =>
      let A' := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.alice b y d
      let C' := kroneckerOne ((cond b (pauliZPow y) (pauliXPow y)) ⊗ₖ (1 : Matrix J J ℂ))
      ((V ⊗ₖ W) * A' - C' * (V ⊗ₖ W)) *ᵥ S.state.ofLp) ?_ x
    simpa only [mul_zero, pauliBraidingRoundingError_zero,
      pauliBraidingRoundedConsistencyError_zero, pauliBraidingTwistedCommutationError_zero,
      ite_self, add_zero] using h.alice b
  · intro b x B C
    rw [mulVec_mulVec, ← sub_eq_zero, ← sub_mulVec]
    refine eq_zero_of_expect_sq_norm_le_zero (fun y =>
      let B' := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.bob b y d
      let C' := oneKronecker ((cond b (pauliZPow y) (pauliXPow y)) ⊗ₖ (1 : Matrix L L ℂ))
      ((V ⊗ₖ W) * B' - C' * (V ⊗ₖ W)) *ᵥ S.state.ofLp) ?_ x
    simpa only [mul_zero, pauliBraidingRoundingError_zero,
      pauliBraidingRoundedConsistencyError_zero, pauliBraidingTwistedCommutationError_zero,
      ite_self, add_zero] using h.bob b

end Completeness

end CslibFrontierTests.PauliBraiding
