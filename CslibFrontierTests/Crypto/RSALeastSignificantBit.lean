/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RSAHalfPredicate
import CslibFrontier.Crypto.Computational.RSAUnitInversion
import CslibFrontier.Crypto.Computational.UnitSampling
import Mathlib.Tactic.NormNum.Prime
meta import CslibFrontier.Crypto.Computational.RSATrapdoor

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for RSA Hard-Core Predicates and Unit Inversion

Consolidates concrete and boundary witnesses for `RSALeastSignificantBit`, `RSAHalfPredicate`,
and `RSAUnitInversion`:
1. LSB and half-predicate recovery on `N = 33`, oddness (`N = 6`) and `N ≤ 2 ^ m` (`N = 7, m = 2`)
   boundary counterexamples, and non-vacuity (`not_rsaOneWay_desc33`).
2. `rsaNonUnitRoot` on `N = 33` and `N = 10` (`p = 2`), failing hypotheses on unit `2`, `y = 33`,
   and the `y = 0` branch.
3. Exact unit-vs-uniform statistical distance (`13 / 33` at `N = 33`) and prime bit-length
   counterexamples (`N = 6`, `N = 10` at `ℓ = 3`).
4. Large-exponent compiled `#guard` witnesses for `rsaEval`, `RSAPublicKey.eval`, and `rsaInvert`
   on a 62-bit semiprime modulus (`e = 10000019`, `d > 2 ^ 61`, and `d = 8000000`) plus zero/unit
   modulus and zero-exponent boundaries.
-/

namespace CslibFrontierTests.Crypto.RSALeastSignificantBit

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

private def desc33 : RSADesc :=
  { p := 3, q := 11, e := 3, d := 7, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

private def desc6 : RSADesc :=
  { p := 2, q := 3, e := 1, d := 1, hp := by decide, hq := by decide, hpq := by decide,
    he := by decide, hed := by decide }

/-! ### 1. LSB and half-predicate recovery, boundaries, and `RSAOneWay` non-vacuity -/

example :
    rsaEval 33 3 5 = 26 ∧
    lsbQueries 33 3 26 6 = [10, 14, 13, 5, 7, 23] ∧
    (lsbQueries 33 3 26 6).map (fun q => (rsaInvert 33 7 q).testBit 0) =
      [false, false, true, false, false, true] ∧
    lsbRecover 33 6 ((lsbQueries 33 3 26 6).map fun q => (rsaInvert 33 7 q).testBit 0) = 5 ∧
    lsbRecover 33 6 ((List.range 6).map fun k => decide (33 < 2 * (5 * 2 ^ k % 33))) = 5 ∧
    (∀ r < 6, decide (6 < 2 * (0 * r % 6)) = decide (6 < 2 * (3 * r % 6))) ∧
    (List.range 2).map (fun k => decide (7 < 2 * (0 * 2 ^ k % 7))) =
      (List.range 2).map (fun k => decide (7 < 2 * (1 * 2 ^ k % 7))) ∧
    (List.range (Nat.size 33)).map (fun k => 2 ^ (k * 3) * 26 % 33) =
      (List.range 6).map fun k => rsaEval 33 3 (5 * 2 ^ k % 33) := by
  decide

private def perfectPredictor : RSAPredictor :=
  fun _ _ y => pure ((rsaInvert 33 7 y).testBit 0)

private theorem perfectPredictor_correct (n : ℕ) (z : Fin desc33.modulus) :
    ProbComp.eval (perfectPredictor n desc33.publicKey (desc33.publicKey.eval z)) =
      PMF.pure ((z : ℕ).testBit 0) := by
  simp only [perfectPredictor, ProbComp.eval_pure, RSAPublicKey.val_eval]
  exact congrArg (fun x => PMF.pure (x.testBit 0)) (rsaInvert_rsaEval desc33 z.isLt)

private theorem perfectPredictor_isPPT : perfectPredictor.IsPPT := by
  have hinv : ComputableInPolyTime
      (fun x : RSAInput => rsaInvert 33 7 x.challenge) encRSAInput encNat :=
    computableInPolyTime_rsaInvert (ComputableInPolyTime.const 33)
      (ComputableInPolyTime.const 7)
      (RSAInput.computableInPolyTime_challenge_val (by fun_prop))
      (fun _ => by decide)
  have hbit : ComputableInPolyTime
      (fun x : RSAInput => (rsaInvert 33 7 x.challenge).testBit 0) encRSAInput encBool :=
    ComputableInPolyTime.binary_testBit hinv (ComputableInPolyTime.const 0)
  exact hbit.isPPTOn

/-- Non-vacuity of `RSAOneWay`: the constant generator `desc33` is broken by `perfectPredictor`. -/
private theorem not_rsaOneWay_desc33 : ¬ RSAOneWay (fun _ => PMF.pure desc33) := by
  intro hRSA
  refine hRSA.not_frequently_alwaysCorrect_lsbPredictor
    (Filter.Eventually.of_forall fun _ desc hdesc => ?_) perfectPredictor_isPPT ?_
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hdesc
    subst hdesc
    decide
  · exact (Filter.Eventually.of_forall fun n desc hdesc => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hdesc
      subst hdesc
      exact perfectPredictor_correct n).frequently

/-! ### 2. `rsaNonUnitRoot` evaluation and boundary checks -/

example :
    rsaEval 33 3 6 = 18 ∧
    rsaNonUnitRoot 33 3 18 = 6 ∧
    rsaNonUnitRoot 33 3 2 = 1 ∧ rsaInvert 33 7 2 = 29 ∧
    rsaNonUnitRoot 33 3 33 = 1 ∧ rsaInvert 33 7 33 = 0 ∧
    rsaNonUnitRoot 10 3 4 = 4 ∧ rsaNonUnitRoot 10 3 5 = 5 ∧
    BinaryGcd.modInv 3 ((Nat.gcd 0 33 - 1) * (33 / Nat.gcd 0 33 - 1)) = 0 ∧
    rsaInvert 33 0 0 = 1 ∧
    rsaNonUnitRoot 33 3 0 = 0 := by
  unfold rsaNonUnitRoot BinaryGcd.modInv
  decide

/-! ### 3. Unit-vs-uniform statistical distance and prime bit-length counterexamples -/

private def nonUnitInverter6 : RSAInverter :=
  fun _ _ y => pure (if y.val = 1 ∨ y.val = 5 then ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt⟩
    else y)

private theorem heval6 (x : Fin desc6.modulus) : desc6.publicKey.eval x = x := by
  ext
  change x.val ^ 1 % 6 = x.val
  rw [pow_one]
  exact Nat.mod_eq_of_lt x.isLt

private theorem zmod6_unit_val (u : (ZMod 6)ˣ) :
    (u : ZMod 6).val = 1 ∨ (u : ZMod 6).val = 5 := by
  have hcop : Nat.Coprime (u : ZMod 6).val 6 := ZMod.val_coe_unit_coprime u
  have hlt : (u : ZMod 6).val < 6 := ZMod.val_lt _
  interval_cases h : (u : ZMod 6).val <;>
    first
    | exact absurd hcop (by decide)
    | exact Or.inl rfl
    | exact Or.inr rfl

private theorem succProbability_unit_nonUnitInverter6 (n : ℕ) :
    (rsaUnitInversionGame (fun _ => PMF.pure desc6) nonUnitInverter6 n).succProbability = 0 := by
  rw [rsaUnitInversionGame_eq]
  simp only [Game.succProbability, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, ProbComp.eval_pure, nonUnitInverter6, heval6, ENNReal.toNNReal_eq_zero_iff]
  left
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro u
  have hval15 : (desc6.unitResidue u).val = 1 ∨ (desc6.unitResidue u).val = 5 :=
    zmod6_unit_val u
  have hne0 : (0 : Fin desc6.modulus) ≠ desc6.unitResidue u := by
    intro h0
    have hv : (desc6.unitResidue u).val = 0 := by rw [← h0]; rfl
    rcases hval15 with h | h <;> omega
  simp [hval15, hne0]

private theorem succProbability_rsa_nonUnitInverter6 (n : ℕ) :
    (rsaInversionGame (fun _ => PMF.pure desc6) nonUnitInverter6 n).succProbability = 2 / 3 := by
  rw [rsaInversionGame_eq]
  simp only [Game.succProbability, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, ProbComp.eval_pure, nonUnitInverter6, heval6]
  rw [PMF.bind_apply, tsum_fintype]
  have hsum : (∑ x : Fin desc6.modulus,
      (PMF.uniformOfFintype (Fin desc6.modulus)) x *
        (PMF.pure (decide ((if x.val = 1 ∨ x.val = 5 then
          (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩ : Fin desc6.modulus)
          else x) = x))) true) =
      (4 : ℝ≥0∞) / 6 := by
    change (∑ x : Fin 6,
      (PMF.uniformOfFintype (Fin 6)) x *
        (PMF.pure (decide ((if x.val = 1 ∨ x.val = 5 then (0 : Fin 6) else x) = x))) true) =
      (4 : ℝ≥0∞) / 6
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, PMF.pure_apply]
    trans (6 : ℝ≥0∞)⁻¹ + 6⁻¹ + 6⁻¹ + 6⁻¹
    · rw [Fin.sum_univ_six]
      simp [Fin.ext_iff]
    rw [div_eq_mul_inv]
    ring
  rw [hsum, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_ofNat]
  norm_num

-- Exact distance at `N = 33` and prime bit-length counterexamples at `N = 6` and `N = 10`.
example :
    dist (PMF.uniformOfFintype (ZMod 33))
      ((PMF.uniformOfFintype (ZMod 33)ˣ).map Units.val) = 13 / 33 ∧
    ¬ ((rsaInversionGame (fun _ => PMF.pure desc6) nonUnitInverter6 0).succProbability ≤
      (rsaUnitInversionGame (fun _ => PMF.pure desc6) nonUnitInverter6 0).succProbability +
        (4 : ℝ≥0) / 2 ^ 3) ∧
    ¬ (dist (PMF.uniformOfFintype (ZMod (2 * 3)))
      ((PMF.uniformOfFintype (ZMod (2 * 3))ˣ).map Units.val) ≤ (4 : ℝ) / 2 ^ 3) ∧
    ¬ (dist (PMF.uniformOfFintype (ZMod (2 * 5)))
      ((PMF.uniformOfFintype (ZMod (2 * 5))ˣ).map Units.val) < (4 : ℝ) / 2 ^ 3) := by
  have h33 : Nat.totient 33 = 20 := by decide
  have h6 : Nat.totient (2 * 3) = 2 := by decide
  have h10 : Nat.totient (2 * 5) = 4 := by decide
  rw [dist_uniformOfFintype_zmod_units 33, h33,
    succProbability_rsa_nonUnitInverter6, succProbability_unit_nonUnitInverter6,
    dist_uniformOfFintype_zmod_units (2 * 3), h6,
    dist_uniformOfFintype_zmod_units (2 * 5), h10]
  norm_num

/-! ### 4. Module exposure for `halfToLSBPredictor` -/

-- `halfToLSBPredictor` unfolds transparently across `module` boundaries (plain `import`),
-- fixing its behavior on even moduli such as `pk.N = 2` and `desc6.publicKey` (`N = 6`):
example (H : RSAPredictor) (n : ℕ) (pk : RSAPublicKey) (y : Fin pk.N) :
    halfToLSBPredictor H n pk y =
      H n pk ⟨y * ((pk.N + 1) / 2) ^ pk.e % pk.N, Nat.mod_lt _ y.pos⟩ :=
  rfl

example :
    halfToLSBPredictor (fun _ _ _ => pure true) 0 ⟨2, 1⟩ ⟨1, by decide⟩ = pure true ∧
      halfToLSBPredictor (fun _ _ y => pure (decide (y.val = 0))) 0 desc6.publicKey
        ⟨4, by decide⟩ = pure true :=
  ⟨rfl, rfl⟩

/-! ### 5. Large-exponent compiled `rsaEval`, `RSAPublicKey.eval`, and `rsaInvert` checks -/

set_option linter.hashCommand false in
#guard
  let p := 2147483647
  let q := 2147483629
  let nMod := p * q
  let phi := (p - 1) * (q - 1)
  let eExp := 10000019
  let dExp := 2334244691434557371
  let pk : RSAPublicKey := ⟨nMod, eExp⟩
  let x : Fin pk.N := ⟨123456789, by decide⟩
  let ct := rsaEval nMod eExp x.val
  (eExp * dExp) % phi == 1 &&
    ct == 169439925871559504 &&
    (pk.eval x).val == ct &&
    rsaInvert nMod dExp ct == x.val &&
    rsaInvert nMod 8000000 123456789 == 2583294304919867259

set_option linter.hashCommand false in
#guard
  let nMod := 2147483647 * 2147483629
  rsaEval 0 5 3 == 243 &&
    rsaInvert 0 4 3 == 81 &&
    rsaEval 1 8000000 123456789 == 0 &&
    rsaInvert 1 8000000 123456789 == 0 &&
    rsaEval nMod 0 123456789 == 1 &&
    rsaInvert nMod 0 123456789 == 1

end CslibFrontierTests.Crypto.RSALeastSignificantBit
