/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete Decision-LWE bridges and noiseless refutations

Provides the shared finite-control admissibility predicate `LWE.WithinLWEControl` over
`LWE.encInput`, word-to-typed finite-control lifts (`LWE.withinLWEControl_ofWords`,
`LWE.withinControlProfileUpTo_lwe_ofWords`), asymptotic recovery of `DecisionLWEWithErrors` and
`DecisionLWE` (`decisionLWEWithErrors_of_controlWithin`, `decisionLWE_of_controlWithin`), and
explicit noiseless (`η = 0`) LWE sharpness/refutation witnesses (`LWE.lweZeroNoiseRangeDist`,
`LWE.lweZeroNoiseFixedDist`,
`LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`,
`not_decisionLWE_fixedZeroNoise`, `LWE.lweParityOneDistinguisher`,
`LWE.not_decisionLWEWithin_of_noiseless`, and `not_decisionLWE_of_noiseless`, `#4088`, `#5285`).

## Scope

* All concrete admissibility predicates here use fixed finite-control profiles (`ControlProfile` /
  `WithinControlProfile`, `#5285`) rather than unbounded-control halting-time predicates.
* `LWE.lweZeroNoiseRangeDist` is a `noncomputable` information-theoretic range-membership
  distinguisher, whereas `LWE.lweZeroNoiseFixedDist` and `LWE.lweParityOneDistinguisher` are
  computable uniform strict-PPT distinguishers (`LWE.isPPT_lweZeroNoiseFixedDist`,
  `LWE.isPPT_lweParityOneDistinguisher`) refuting concrete `Game.IndistinguishableWithin` LWE
  bounds (`LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`,
  `LWE.not_decisionLWEWithin_of_noiseless`), and `not_decisionLWE_of_noiseless` refutes asymptotic
  `DecisionLWE` for any `n k = 1, 0 < w k, η k = 0` schedule without computability assumptions on
  `m` or `w` and including `m k = 0`.

## Main definitions

* `Cslib.Crypto.LWE.lweEncInputLen`: exact bit length of `LWE.encInput n m w x`.
* `Cslib.Crypto.LWE.WithinLWEControl`: finite-control admissibility predicate for
  `LWE.Distinguisher n m w` over `LWE.encInput`.
* `Cslib.Crypto.LWE.lweZeroNoiseRangeDist`: parameterized noiseless-LWE range distinguisher.
* `Cslib.Crypto.LWE.lweZeroNoiseFixedDist`: computable strict-PPT noiseless-LWE distinguisher at
  `(n, m, w) = (1, 2, 2)`.
* `Cslib.Crypto.LWE.lweParityOneDistinguisher`: computable strict-PPT `n = 1` mod-`2` parity
  distinguisher on `(m + 1)`-sample `DecisionLWE`.

## Main results

* `Cslib.Crypto.LWE.length_lweEncInput_eq`: exact length formula for `LWE.encInput n m w x`.
* `Cslib.Crypto.LWE.withinLWEControl_ofWords`,
  `Cslib.Crypto.LWE.withinControlProfileUpTo_lwe_ofWords`: word-level to typed `LWE` finite-control
  lifts.
* `Cslib.Crypto.decisionLWEWithErrors_of_controlWithin`,
  `Cslib.Crypto.decisionLWE_of_controlWithin`: asymptotic `DecisionLWEWithErrors` / `DecisionLWE`
  recovery from finite-control `LWE.WithinLWEControl` bounds.
* `Cslib.Crypto.LWE.one_sub_le_advantage_lweZeroNoiseRangeDist`: noiseless advantage lower bound
  `1 - 2 ^ (w κ * n κ) / 2 ^ (w κ * m κ)`.
* `Cslib.Crypto.LWE.isPPT_lweZeroNoiseFixedDist`,
  `Cslib.Crypto.LWE.three_quarters_le_advantage_lweZeroNoiseFixedDist`,
  `Cslib.Crypto.LWE.exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise`,
  `Cslib.Crypto.not_decisionLWE_fixedZeroNoise`: certified uniform strict-PPT and finite-control
  noiseless-LWE refutations at `(1, 2, 2)`.
* `Cslib.Crypto.LWE.isPPT_lweParityOneDistinguisher`,
  `Cslib.Crypto.LWE.succProbability_realEnsemble_lweParityOne`,
  `Cslib.Crypto.LWE.succProbability_uniformEnsemble_lweParityOne_le`,
  `Cslib.Crypto.LWE.advantage_lweParityOne_ge`,
  `Cslib.Crypto.LWE.not_decisionLWEWithin_of_noiseless`,
  `Cslib.Crypto.not_decisionLWE_of_noiseless`: parameterized noiseless `n = 1` parity attacks and
  unconditional asymptotic `DecisionLWE` refutation.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*]
  [Regev2009]
* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Section 2][GentrySahaiWaters2013]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

namespace LWE

/-! ### Finite-control Decision-LWE admissibility -/

/-- Exact encoded bit length of `LWE.encInput n m w x` at security parameter `κ = x.secParam`:
framed `encUnary κ` (`2 * κ + 1`) followed by row-major `[b | A]` (`m κ * (n κ + 1) * w κ`). -/
@[expose] def lweEncInputLen (n m w : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * κ + 1 + m κ * (n κ + 1) * w κ

/-- Exact length formula for `LWE.encInput n m w x`. -/
theorem length_lweEncInput_eq {n m w : ℕ → ℕ} (x : LWE.Input n m w) :
    (LWE.encInput n m w x).length = lweEncInputLen n m w x.secParam := by
  enc_len [LWE.encInput_apply, lweEncInputLen, Matrix.length_toBinary]

/-- Finite-control admissibility predicate for `LWE.Distinguisher n m w` over `LWE.encInput`. -/
abbrev WithinLWEControl (n m w : ℕ → ℕ) (κ : ℕ) (B : ControlProfile)
    (D : LWE.Distinguisher n m w) : Prop :=
  WithinControlProfile (LWE.encInput n m w) encBool κ B fun x => D x.secParam x.matrix x.target

/-- Any word-level finite-control distinguisher `W` yields a typed `LWE.Distinguisher.ofWords W`
within the same finite-control profile `B`. -/
theorem withinLWEControl_ofWords {n m w : ℕ → ℕ} {κ : ℕ}
    {B : ControlProfile} {W : Crypto.Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinLWEControl n m w κ B (LWE.Distinguisher.ofWords W) := by
  rcases hW with ⟨k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨k, State, hfin, machine, hk, hs, fun x => hrun (LWE.Input.words x)⟩

/-- Scalar length-capped variant of `withinLWEControl_ofWords`. -/
theorem withinControlProfileUpTo_lwe_ofWords {n m w maxLen : ℕ → ℕ} {κ : ℕ}
    {b : Probability.StageControlBudget} {W : Crypto.Distinguisher}
    (hW : WithinControlProfileUpTo (encProd encUnary encBits) encBool
      maxLen κ b fun x => W x.1 x.2) :
    WithinControlProfileUpTo (LWE.encInput n m w) encBool maxLen κ
      b fun x => (LWE.Distinguisher.ofWords W) x.secParam x.matrix x.target := by
  rcases hW with ⟨T, hT, k, State, hfin, machine, hk, hs, hrun⟩
  exact ⟨T, hT, k, State, hfin, machine, hk, hs, fun x => hrun (LWE.Input.words x)⟩

end LWE

/-- Recover asymptotic `DecisionLWEWithErrors` from finite-control `LWE.WithinLWEControl` bounds
that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionLWEWithErrors_of_controlWithin {n m w : ℕ → ℕ}
    {errors : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ))) (errors κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (LWE.WithinLWEControl n m w) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionLWEWithErrors n m w errors := by
  intro D hD
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg B hB) fun κ => hconc κ B D (hw κ)

/-- Recover asymptotic `DecisionLWE` from finite-control `LWE.WithinLWEControl` bounds that are
negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionLWE_of_controlWithin {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n m w) κ =>
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ))
      (fun (D : LWE.Distinguisher n m w) κ => LWE.randomGame (D κ))
      (LWE.WithinLWEControl n m w) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionLWE n m w noise :=
  decisionLWEWithErrors_of_controlWithin hconc hneg

namespace LWE

/-! ### Noiseless-LWE range and fixed-control refutations -/

open Classical in
/-- Parameterized `0`-query noiseless-LWE distinguisher checking `∃ s, A *ᵥ s = b`. -/
@[expose] noncomputable def lweZeroNoiseRangeDist (n m w : ℕ → ℕ) : LWE.Distinguisher n m w :=
  fun κ A b => pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ), A *ᵥ s = b))

/-- Exact noiseless-LWE advantage lower bound `1 - 2 ^ (w κ * n κ) / 2 ^ (w κ * m κ)` for
`lweZeroNoiseRangeDist`. -/
theorem one_sub_le_advantage_lweZeroNoiseRangeDist {n m w : ℕ → ℕ} (κ : ℕ) :
    (1 : ℝ≥0) - (2 : ℝ≥0) ^ (w κ * n κ) / (2 : ℝ≥0) ^ (w κ * m κ) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (lweZeroNoiseRangeDist n m w κ) := by
  classical
  rw [LWE.advantage,
    show LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => LWE.noiseLaw (w κ) 0) (lweZeroNoiseRangeDist n m w κ) =
        PMF.pure true by
      simp only [LWE.realGame, LWE.eval_realExperiment, LWE.pi_noiseLaw_zero,
        lweZeroNoiseRangeDist, pmf_norm, add_zero]
      simp [show ∀ (A : _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))) s,
        ∃ s', A *ᵥ s' = A *ᵥ s from fun _ s => ⟨s, rfl⟩],
    Game.advantage_pure_true_left, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_div (by positivity), ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.coe_ofNat]
  simp only [LWE.randomGame, LWE.eval_randomExperiment, lweZeroNoiseRangeDist, pmf_norm]
  refine Probability.PMF.bind_apply_le_on_support _ fun A _ => ?_
  rw [← Function.comp_def PMF.pure, PMF.bind_pure_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  have hcard : (Finset.univ.filter (· ∈ (fun b => decide (∃ s, A *ᵥ s = b)) ⁻¹' {true})).card ≤
      2 ^ (w κ * n κ) :=
    (Finset.card_le_card (t := Finset.univ.image (A *ᵥ ·)) fun b hb => by simpa using hb).trans <|
      Finset.card_image_le.trans (by simp [ZMod.card, pow_mul])
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ≥0∞)).mpr hcard) zero_le).trans_eq ?_
  simp [ZMod.card, pow_mul]

/-- Computable finite-control noiseless-LWE distinguisher for `(n, m, w) = (1, 2, 2)` checking
whether any `s : Fin 4` satisfies `A *ᵥ s = b` modulo `4`. -/
@[expose] def lweZeroNoiseFixedDist :
    LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2) := fun _ A b =>
  let hit (s : Fin 4) : Bool :=
    decide ((A 0 0).val * s.val % 4 = (b 0).val % 4 ∧ (A 1 0).val * s.val % 4 = (b 1).val % 4)
  pure (hit 0 || hit 1 || hit 2 || hit 3)

private theorem binaryEntry_toBinary_val {rows cols w : ℕ}
    (M : _root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) {i j : ℕ}
    (hi : i < rows) (hj : j < cols) :
    Cslib.Matrix.binaryEntry cols w (Cslib.Matrix.toBinary M) i j = (M ⟨i, hi⟩ ⟨j, hj⟩).val := by
  rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt cols w _ i j)]
  exact congrArg ZMod.val (Cslib.Matrix.binaryEntry_toBinary M ⟨i, hi⟩ ⟨j, hj⟩)

/-- `lweZeroNoiseFixedDist` is uniform strict PPT (`LWE.Distinguisher.IsPPT`) on `LWE.encInput`. -/
theorem isPPT_lweZeroNoiseFixedDist : lweZeroNoiseFixedDist.IsPPT := by
  have hword := LWE.computableInPolyTime_augmentedWord
    (n := fun _ => 1) (m := fun _ => 2) (w := fun _ => 2)
  refine (show IsPPTOn (LWE.encInput (fun _ => 1) (fun _ => 2) (fun _ => 2)) encBool fun x =>
      let w := Cslib.Matrix.toBinary (LWE.augmentedMatrix x.matrix x.target)
      let hit (s : ℕ) : Bool :=
        decide (Cslib.Matrix.binaryEntry 2 2 w 0 1 * s % 4 =
            Cslib.Matrix.binaryEntry 2 2 w 0 0 % 4 ∧
          Cslib.Matrix.binaryEntry 2 2 w 1 1 * s % 4 =
            Cslib.Matrix.binaryEntry 2 2 w 1 0 % 4)
      pure (hit 0 || hit 1 || hit 2 || hit 3) by realize_ppt).congr fun x => ?_
  simp (disch := omega) only [lweZeroNoiseFixedDist, binaryEntry_toBinary_val, LWE.augmentedMatrix]
  rfl

/-- Exact `3 / 4` advantage lower bound for `lweZeroNoiseFixedDist` under noiseless `η = 0`. -/
theorem three_quarters_le_advantage_lweZeroNoiseFixedDist (κ : ℕ) :
    (3 / 4 : ℝ≥0) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (lweZeroNoiseFixedDist κ) := by
  classical
  have hmul (x y : ZMod (2 ^ 2)) (s : Fin 4) :
      x.val * s.val % 4 = y.val % 4 ↔ x * (s.val : ZMod (2 ^ 2)) = y := by
    rw [← (ZMod.val_injective (n := 4)).eq_iff, ZMod.val_mul, ZMod.val_natCast_of_lt s.isLt,
      Nat.mod_eq_of_lt (show y.val < 4 from ZMod.val_lt y)]
  rw [show lweZeroNoiseFixedDist κ =
      lweZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) κ from funext₂ fun A b => by
    dsimp only [lweZeroNoiseFixedDist, lweZeroNoiseRangeDist] at A b ⊢
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    have hsol : (∃ s : Fin 1 → ZMod (2 ^ 2), A *ᵥ s = b) ↔
        ∃ s : Fin 4, A 0 0 * (s.val : ZMod (2 ^ 2)) = b 0 ∧
          A 1 0 * (s.val : ZMod (2 ^ 2)) = b 1 :=
      ⟨fun ⟨s, hs⟩ => ⟨⟨(s 0).val, ZMod.val_lt _⟩, by simp [← hs, Matrix.mulVec, dotProduct]⟩,
        fun ⟨s, h0, h1⟩ => ⟨fun _ => s.val, by
          simp [funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, h0, h1]⟩⟩
    refine Iff.trans ?_ hsol.symm
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← hmul, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false, or_assoc]
    rfl]
  exact (le_tsub_of_add_le_right (by norm_num)).trans
    (one_sub_le_advantage_lweZeroNoiseRangeDist (n := fun _ => 1) (m := fun _ => 2)
      (w := fun _ => 2) κ)

/-- There exists a single polynomially bounded finite-control profile `B` refuting concrete
`WithinLWEControl` security at `(1, 2, 2)` under noiseless `LWE.noiseLaw 2 0` at every `κ`
whenever `ε κ B < 3 / 4`. -/
theorem exists_controlProfile_not_lwe_indistinguishableWithin_fixedZeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < 3 / 4 →
        ¬ Game.IndistinguishableWithin
          (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
            LWE.realGame (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
              (PMF.pi fun _ : Fin 2 => LWE.noiseLaw 2 0) (D κ))
          (fun (D : LWE.Distinguisher (fun _ => 1) (fun _ => 2) (fun _ => 2)) κ =>
            LWE.randomGame (D κ))
          (WithinLWEControl (fun _ => 1) (fun _ => 2) (fun _ => 2)) ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lweZeroNoiseFixedDist
  exact ⟨B, hBpoly, fun κ hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hB κ)
    (lt_of_lt_of_le hlt (three_quarters_le_advantage_lweZeroNoiseFixedDist κ))⟩

/-! ### Parameterized strict-PPT parity break for noiseless `DecisionLWE` -/

/-- Uniform strict-PPT `n = 1` parity distinguisher checking whether `[b | A]` satisfies
`b_i ≡ A_{i,0} * s₀ (mod 2)` for either `s₀ = 0` or `s₀ = 1` across all `m + 1` rows. -/
@[expose] def lweParityOneDistinguisher (m w : ℕ → ℕ) : Crypto.Distinguisher :=
  fun security lweWord =>
    let allZero := (List.range (m security + 1)).all fun i =>
      Cslib.Matrix.binaryEntry 2 (w security) lweWord i 0 % 2 == 0
    let allEq := (List.range (m security + 1)).all fun i =>
      Cslib.Matrix.binaryEntry 2 (w security) lweWord i 0 % 2 ==
        Cslib.Matrix.binaryEntry 2 (w security) lweWord i 1 % 2
    pure (allZero || allEq)

/-- Whenever `m` and `w` are unary polynomial-time computable, `lweParityOneDistinguisher m w` is
uniform strict PPT. -/
theorem isPPT_lweParityOneDistinguisher {m w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (lweParityOneDistinguisher m w) := by
  realize_ppt [lweParityOneDistinguisher]

private theorem val_mul_mod_two {w : ℕ} (hw : 0 < w) (x y : ZMod (2 ^ w)) :
    (x * y).val % 2 = (x.val % 2) * (y.val % 2) % 2 := by
  rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hw.ne'), Nat.mul_mod]

private theorem mulVec_apply_of_eq_one {n m : ℕ} {R : Type*} [CommRing R] (hn : n = 1)
    (A : _root_.Matrix (Fin m) (Fin n) R) (s : Fin n → R) (i : Fin m) :
    (A *ᵥ s) i = A i ⟨0, by omega⟩ * s ⟨0, by omega⟩ := by
  subst hn
  simp [_root_.Matrix.mulVec, dotProduct]

private theorem lweParityOne_ofWords_eq {n : ℕ} (m w : ℕ → ℕ) (security : ℕ) (hn : n = 1)
    (A : _root_.Matrix (Fin (m security + 1)) (Fin n) (ZMod (2 ^ w security)))
    (b : Fin (m security + 1) → ZMod (2 ^ w security)) :
    lweParityOneDistinguisher m w security
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      pure (decide (∀ i : Fin (m security + 1), (b i).val % 2 = 0) ||
        decide (∀ i : Fin (m security + 1),
          (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2)) := by
  subst hn
  simp only [lweParityOneDistinguisher]
  congr 1
  refine congrArg₂ (· || ·) ?_ ?_ <;>
    rw [Bool.eq_iff_iff] <;>
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Fin.forall_iff] <;>
    exact forall_congr' fun i => forall_congr' fun hi => by
      simp [binaryEntry_toBinary_val (LWE.augmentedMatrix A b) hi, LWE.augmentedMatrix]

/-- At `n security = 1` and `η security = 0`, `lweParityOneDistinguisher` accepts the real LWE
ensemble with probability `1`. -/
theorem succProbability_realEnsemble_lweParityOne {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hη : η security = 0) :
    Game.succProbability (distinguishingGame
      (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
      (lweParityOneDistinguisher m w security)) = 1 := by
  rw [Game.succProbability_eq_one_iff, LWE.distinguishingGame_realEnsemble, LWE.realGame,
    hη, LWE.pi_noiseLaw_zero]
  simp only [pmf_norm, LWE.eval_realExperiment, LWE.Distinguisher.ofWords,
    lweParityOne_ofWords_eq m w security hn, add_zero]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ => congrArg PMF.pure ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq, mulVec_apply_of_eq_one hn]
  rcases Nat.eq_zero_or_pos (w security) with hw0 | hw
  · exact Or.inl fun i => by
      have hlt : (A i ⟨0, by omega⟩ * s ⟨0, by omega⟩).val < 1 := by
        simpa [hw0] using ZMod.val_lt (A i ⟨0, by omega⟩ * s ⟨0, by omega⟩)
      omega
  · rcases Nat.mod_two_eq_zero_or_one (s ⟨0, by omega⟩).val with hs | hs
    · exact Or.inl fun i => by simp [val_mul_mod_two hw, hs]
    · exact Or.inr fun i => by simp [val_mul_mod_two hw, hs]

private theorem map_parity_zmod_two_pow {w : ℕ} (hw : 0 < w) :
    (PMF.uniformOfFintype (ZMod (2 ^ w))).map (fun x => decide (x.val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [show (fun x : ZMod (2 ^ (k + 1)) => decide (x.val % 2 = 0)) =
        (fun l : List Bool => !(l.headD true)) ∘ fun x => Cslib.BitString.lowBits (k + 1) x.val
      from funext fun x => by
        simp only [Function.comp_def, Cslib.BitString.lowBits, List.range_succ_eq_map,
          List.map_cons, List.headD_cons, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h],
    ← PMF.map_comp, Cslib.BitString.uniformOfFintype_map_lowBits, Cslib.BitString.uniformList_succ]
  simp only [pmf_norm, List.headD_cons]
  ext b
  cases b <;> simp [PMF.map_apply, PMF.uniformOfFintype_apply]

/-- At `n security = 1` and `0 < w security`, `lweParityOneDistinguisher` accepts the uniform
ensemble with probability at most `1 / 2 ^ (m security)`. -/
theorem succProbability_uniformEnsemble_lweParityOne_le {n m w : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) :
    Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweParityOneDistinguisher m w security)) ≤ (1 : ℝ≥0) / 2 ^ m security := by
  classical
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat,
    LWE.distinguishingGame_uniformEnsemble, LWE.randomGame, LWE.eval_randomExperiment]
  have hpi : (PMF.uniformOfFintype (Fin (m security + 1) → ZMod (2 ^ w security))).map
      (fun b i => decide ((b i).val % 2 = 0)) =
      PMF.uniformOfFintype (Fin (m security + 1) → Bool) := by
    rw [← Probability.PMF.pi_uniformOfFintype,
      ← Probability.PMF.pi_map (fun _ => PMF.uniformOfFintype (ZMod (2 ^ w security)))
        (fun _ (x : ZMod (2 ^ w security)) => decide (x.val % 2 = 0))]
    simp only [map_parity_zmod_two_pow hw, Probability.PMF.pi_uniformOfFintype]
  refine Probability.PMF.bind_apply_le_on_support _ fun A _ => ?_
  let t₀ : Fin (m security + 1) → Bool := fun _ => true
  let t₁ : Fin (m security + 1) → Bool := fun i => decide ((A i ⟨0, by omega⟩).val % 2 = 0)
  simp only [LWE.Distinguisher.ofWords, lweParityOne_ofWords_eq m w security hn, ProbComp.eval_pure]
  rw [show (fun b : Fin (m security + 1) → ZMod (2 ^ w security) =>
        PMF.pure (decide (∀ i, (b i).val % 2 = 0) ||
          decide (∀ i, (b i).val % 2 = (A i ⟨0, by omega⟩).val % 2))) =
      PMF.pure ∘ (fun v => decide (v = t₀) || decide (v = t₁)) ∘
        fun b i => decide ((b i).val % 2 = 0) from funext fun b => by
    congr 1
    refine congrArg₂ (· || ·) ?_ ?_ <;> rw [Bool.eq_iff_iff] <;>
      simp only [decide_eq_true_eq, funext_iff, t₀, t₁, decide_eq_decide]
    exact forall_congr' fun _ => by omega,
    PMF.bind_pure_comp, ← PMF.map_comp, hpi, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter
      (· ∈ (fun v => decide (v = t₀) || decide (v = t₁)) ⁻¹' {true})).card ≤ 2 :=
    (Finset.card_le_card (t := {t₀, t₁}) fun v hv => by simpa using hv).trans Finset.card_le_two
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ≥0∞)).mpr hcard) zero_le).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ', Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

/-- Advantage lower bound `1 - 1 / 2 ^ (m security)` for `lweParityOneDistinguisher` on noiseless
`(m + 1)`-sample LWE at `n security = 1`, `0 < w security`, `η security = 0`. -/
theorem advantage_lweParityOne_ge {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0) :
    1 - (1 : ℝ≥0) / 2 ^ m security ≤
      Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweParityOneDistinguisher m w security))
        (distinguishingGame
          (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweParityOneDistinguisher m w security)) := by
  rw [Game.succProbability_eq_one_iff.mp (succProbability_realEnsemble_lweParityOne hn hη),
    Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left (succProbability_uniformEnsemble_lweParityOne_le hn hw) 1

/-- Concrete refutation for any resource predicate `Within` admitting
`lweParityOneDistinguisher m w` at `(security, r)` with budget
`ε security r < 1 - 1 / 2 ^ m security` when `n security = 1`, `0 < w security`, and
`η security = 0`. -/
theorem not_decisionLWEWithin_of_noiseless {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Crypto.Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (lweParityOneDistinguisher m w))
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0)
    (hε : ε security r < 1 - (1 : ℝ≥0) / 2 ^ m security) :
    ¬ Game.IndistinguishableWithin
      (fun D k => distinguishingGame
        (LWE.realEnsemble n (fun j => m j + 1) w (fun j => LWE.noiseLaw (w j) (η j)) k) (D k))
      (fun D k => distinguishingGame (LWE.uniformEnsemble n (fun j => m j + 1) w k) (D k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (lweParityOneDistinguisher m w) hwWithin
    (hε.trans_le (advantage_lweParityOne_ge hn hw hη))

end LWE

/-- Unconditional refutation of asymptotic `DecisionLWE` at `(1, 2, 2)` under noiseless
`LWE.noiseLaw 2 0`. -/
theorem not_decisionLWE_fixedZeroNoise :
    ¬ DecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => LWE.noiseLaw 2 0) :=
  fun hdec => not_negligible_const (c := (3 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le (hdec LWE.lweZeroNoiseFixedDist LWE.isPPT_lweZeroNoiseFixedDist)
      LWE.three_quarters_le_advantage_lweZeroNoiseFixedDist)

private def lweFirstBitFalse : Crypto.Distinguisher :=
  fun _ word => pure !(word.headD true)

private theorem isPPT_lweFirstBitFalse : IsPPT encBool lweFirstBitFalse := by
  unfold lweFirstBitFalse
  realize_ppt

private theorem headD_toBinary_augmentedMatrix {n m w : ℕ} (hw : 0 < w)
    (A : _root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (m + 1) → ZMod (2 ^ w)) :
    (!(Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)).headD true) =
      decide ((b 0).val % 2 = 0) := by
  rw [Cslib.Matrix.toBinary_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.headD_cons, Fin.val_zero,
    LWE.augmentedMatrix, Fin.cons_zero, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (b 0).val with h | h <;> simp [h]

private theorem map_parity_pi_coord {ι : Type*} [DecidableEq ι] [Fintype ι] {w : ℕ}
    (hw : 0 < w) (i₀ : ι) :
    (PMF.uniformOfFintype (ι → ZMod (2 ^ w))).map (fun f => decide ((f i₀).val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
  rw [← Function.comp_def (fun x : ZMod (2 ^ w) => decide (x.val % 2 = 0)), ← PMF.map_comp,
    Probability.PMF.uniformOfFintype_pi_map_eval, LWE.map_parity_zmod_two_pow hw]

private theorem succProbability_uniformEnsemble_lweFirstBitFalse {n m w : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security) :
    Game.succProbability (distinguishingGame
      (LWE.uniformEnsemble n (fun k => m k + 1) w security)
      (lweFirstBitFalse security)) = 1 / 2 := by
  rw [LWE.distinguishingGame_uniformEnsemble, LWE.randomGame, LWE.eval_randomExperiment]
  simp_rw [LWE.Distinguisher.ofWords, lweFirstBitFalse, ProbComp.eval_pure,
    headD_toBinary_augmentedMatrix hw, ← Function.comp_def PMF.pure, PMF.bind_pure_comp,
    map_parity_pi_coord hw (0 : Fin (m security + 1)), PMF.bind_const]
  exact Game.succProbability_eq_iff_apply_true_eq.mpr (by simp [PMF.uniformOfFintype_apply])

private theorem succProbability_realEnsemble_lweFirstBitFalse {n m w η : ℕ → ℕ} {security : ℕ}
    (hn : n security = 1) (hw : 0 < w security) (hη : η security = 0) :
    Game.succProbability (distinguishingGame
      (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
      (lweFirstBitFalse security)) = 3 / 4 := by
  rw [LWE.distinguishingGame_realEnsemble, LWE.realGame, hη, LWE.pi_noiseLaw_zero]
  simp only [pmf_norm, LWE.eval_realExperiment, LWE.Distinguisher.ofWords, lweFirstBitFalse,
    headD_toBinary_augmentedMatrix hw, add_zero, LWE.mulVec_apply_of_eq_one hn]
  have hmul (x y : ZMod (2 ^ w security)) :
      decide ((x * y).val % 2 = 0) = (decide (x.val % 2 = 0) || decide (y.val % 2 = 0)) := by
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with hy | hy <;>
      simp [LWE.val_mul_mod_two hw, hx, hy]
  have hA : (PMF.uniformOfFintype (_root_.Matrix (Fin (m security + 1)) (Fin (n security))
        (ZMod (2 ^ w security)))).map (fun A => decide ((A 0 ⟨0, by omega⟩).val % 2 = 0)) =
      PMF.uniformOfFintype Bool := by
    change (PMF.uniformOfFintype (Fin (m security + 1) → Fin (n security) → _)).map
      ((fun r : Fin (n security) → ZMod (2 ^ w security) =>
        decide ((r ⟨0, by omega⟩).val % 2 = 0)) ∘ fun A => A 0) = _
    rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_eval, map_parity_pi_coord hw]
  have hbool : Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bs =>
      (PMF.uniformOfFintype Bool).bind fun ba => PMF.pure (ba || bs)) = 3 / 4 := by
    have htrue : ((PMF.uniformOfFintype Bool).bind fun bs =>
        (PMF.uniformOfFintype Bool).bind fun ba => PMF.pure (ba || bs)) true =
        2⁻¹ * (2⁻¹ + 2⁻¹) + 2⁻¹ * 2⁻¹ := by
      simp [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, mul_add]
    ennreal_to_nnreal at htrue
    rw [Game.succProbability, htrue]
    norm_num
  refine (congrArg Game.succProbability ?_).trans hbool
  nth_rw 1 [← map_parity_pi_coord hw (⟨0, by omega⟩ : Fin (n security))]
  rw [← hA]
  simp only [pmf_norm, hmul]

/-- Asymptotic refutation of `(m + 1)`-sample `DecisionLWE` whenever
`n k = 1 ∧ 0 < w k ∧ η k = 0` holds infinitely often (for arbitrary `m, w : ℕ → ℕ`, including
`m k = 0` and uncomputable schedules). -/
theorem not_decisionLWE_of_noiseless {n m w η : ℕ → ℕ}
    (hfreq : ∃ᶠ security in Filter.atTop,
      n security = 1 ∧ 0 < w security ∧ η security = 0) :
    ¬ DecisionLWE n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) := fun hLWE =>
  not_negligible_of_frequently_ge (c := (1 / 4 : ℝ≥0)) (by norm_num)
    (hfreq.mono fun _ ⟨hn, hwPos, hη⟩ => by
      rw [← NNReal.coe_le_coe, Game.coe_advantage,
        succProbability_realEnsemble_lweFirstBitFalse hn hwPos hη,
        succProbability_uniformEnsemble_lweFirstBitFalse hwPos]
      norm_num)
    (hLWE.encoded lweFirstBitFalse isPPT_lweFirstBitFalse)

end Cslib.Crypto
