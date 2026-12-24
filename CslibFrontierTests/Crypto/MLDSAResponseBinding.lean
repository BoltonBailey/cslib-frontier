/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.MLDSA.ResponseBinding
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Tests for word-level ML-DSA response binding and `HermiteModuleSIS`

Exercises:
1. Nonvacuity of `HermiteModuleSIS` (both zero-rank and modulus-bound instances).
2. External `module` usability (without `import all`) of the exposed `ResponsePair.decode` on
   non-`encode` words (empty, malformed, out-of-range residues, and truncated lists).
3. Concrete closed input-reading witnesses on `growingFamily` in the non-degenerate MSIS regime
   (`growingFamily_nontrivialMSIS`, using the local test helper `NontrivialMSIS`) for both
   `ResponseBindingFamily.Finder.IsPPT` (via `Finder.ofWord` and directly as a typed
   matrix-reading finder using exposed `ResponsePair.encode`) and
   `ModuleSISParams.HermiteSolver.IsPPT` (via `isPPT_responseCollisionSolver`), plus a sharp
   negative regime witness refuting `HermiteModuleSIS F.msisParams` whenever `0 < ℓ`, `0 < n`, and
   `q / 2 ≤ msisParams.β` (`not_hermiteModuleSIS_of_half_q_le_β`, instantiated on
   `halfModulusFamily` where `msisParams.β κ = msisParams.q κ / 2 < msisParams.q κ`) and headline
   nonvacuity on a zero-row family where response-collision finding succeeds with probability `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLDSAResponseBinding

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Nonvacuity of `HermiteModuleSIS` -/

/-- Degenerate `ModuleSISParams` with zero rows (`d = 0, k = 1, n = 1, q = 5, β = 1`). -/
private def zeroRankParams : ModuleSISParams where
  n _ := 1
  d _ := 0
  k _ := 1
  q _ := 5
  β _ := 1
  hq _ := inferInstance

/-- Constant solver returning the all-ones vector for `zeroRankParams`. -/
private def zeroRankSolver : zeroRankParams.HermiteSolver := fun _ _ => pure 1

/-- With zero rows, `zeroRankSolver` wins `hermiteExperiment` with probability `1` in constant
time, witnessing that `HermiteModuleSIS` is not vacuous. -/
theorem not_hermiteModuleSIS_zeroRank : ¬HermiteModuleSIS zeroRankParams := fun h => by
  have hwin (κ : ℕ) : ModuleSIS.hermiteAdvantage (zeroRankParams.β κ) (zeroRankSolver κ) = 1 := by
    have hsol (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 5)) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) 1 1 :=
      ⟨by decide, by decide, funext fun i => i.elim0⟩
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment zeroRankSolver zeroRankParams
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h zeroRankSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const (ModuleSIS.encodeVec (1 : Fin 1 → Fin 1 → ℤ))).isPPTOn.congr
    fun _ => rfl

/-- Positive-rank `ModuleSISParams` whose norm bound equals the modulus
(`d = k = n = 1, q = β = 5`). -/
private def boundAtModulusParams : ModuleSISParams where
  n _ := 1
  d _ := 1
  k _ := 1
  q _ := 5
  β _ := 5
  hq _ := inferInstance

/-- Constant solver returning `(5, 0)`, in the kernel of `[I | A]` modulo `5` for every `A`. -/
private def modulusSolver : boundAtModulusParams.HermiteSolver :=
  fun _ _ => pure ![![5], ![0]]

/-- With `β = q = 5` and positive rank `d = 1`, `modulusSolver` always succeeds. -/
theorem not_hermiteModuleSIS_boundAtModulus : ¬HermiteModuleSIS boundAtModulusParams := fun h => by
  have hwin (κ : ℕ) :
      ModuleSIS.hermiteAdvantage (boundAtModulusParams.β κ) (modulusSolver κ) = 1 := by
    have hsol (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 5)) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) 5 ![![5], ![0]] := by
      refine ⟨by decide, by decide, ?_⟩
      have hzero : (fun j s => ((![![5], ![0]] : Fin 2 → Fin 1 → ℤ) j s : ZMod 5)) = 0 := by
        funext a b; fin_cases a <;> fin_cases b <;> decide
      rw [hzero, moduleSISMap_zero]
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment modulusSolver boundAtModulusParams
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h modulusSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const
    (ModuleSIS.encodeVec (![![5], ![0]] : Fin 2 → Fin 1 → ℤ))).isPPTOn.congr fun _ => rfl

/-! ### 2. Executable `ResponsePair.decode` checks on non-`encode` words -/

private abbrev decodeTestParams : Params where
  n := 2
  q := 17
  k := 1
  ℓ := 1
  η := 1
  γ₁ := 8
  γ₂ := 2
  τ := 1
  β := 1

-- Empty, malformed, and truncated/unreduced non-`encode` words decode totally without `import all`.
example :
    (ResponsePair.decode decodeTestParams []).t = 0 ∧
    (ResponsePair.decode decodeTestParams []).first.z = 0 ∧
    (ResponsePair.decode decodeTestParams []).first.h = (fun _ _ => false) ∧
    (ResponsePair.decode decodeTestParams []).first.c = 0 ∧
    (ResponsePair.decode decodeTestParams [true, false, true]).second.z = 0 := by
  decide +kernel

example :
    let w := encProd encPolyVecResidues encBits ([[19]], [])
    (ResponsePair.decode decodeTestParams w).t 0 0 = (2 : ZMod 17) ∧
    (ResponsePair.decode decodeTestParams w).t 0 1 = 0 ∧
    (ResponsePair.decode decodeTestParams w).first.h 0 0 = false := by
  decide +kernel

/-! ### 3. Growing-parameter input-reading PPT witnesses and headline nonvacuity -/

private abbrev growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 4 * (κ + 4) ^ 3 + 1
  k := κ + 1
  ℓ := κ + 1
  η := 1
  γ₁ := κ + 3
  γ₂ := 2
  τ := 1
  β := 1

/-- A growing-parameter family in the non-trivial MSIS regime with `n = k = ℓ = κ + 1`,
`q = 4 (κ + 4) ^ 3 + 1`, `γ₁ = κ + 3`, `γ₂ = 2`, `β = 1`, `d = 2`. -/
private def growingFamily : ResponseBindingFamily where
  params := growingParams
  d _ := 2
  valid κ :=
    have hcube : κ + 4 ≤ (κ + 4) ^ 3 := Nat.le_self_pow (by decide) _
    { one_lt_q := by dsimp [growingParams]; omega
      γ₂_pos := by dsimp [growingParams]; omega
      two_mul_γ₂_dvd := ⟨(κ + 4) ^ 3, rfl⟩
      τ_mul_η_le_β := by dsimp [growingParams]; omega
      two_mul_β_lt_q := by dsimp [growingParams]; omega }
  four_mul_γ₂_lt_q κ := by
    have hcube : κ + 4 ≤ (κ + 4) ^ 3 := Nat.le_self_pow (by decide) _
    dsimp [growingParams]; omega

private theorem growingFamily_isPolyTime : growingFamily.IsPolyTime where
  n := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  k := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  ℓ := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  q := by
    change ComputableInPolyTime (fun κ : ℕ => 4 * (κ + 4) ^ 3 + 1) encUnary encNat
    have hκ : ComputableInPolyTime (fun κ : ℕ => κ + 4) encUnary encUnary :=
      ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 4)
    have hcube : ComputableInPolyTime (fun κ : ℕ => (κ + 4) ^ 3) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.unary_pow 3).comp hκ)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hcube)
      (ComputableInPolyTime.const 1)
  γ₂ := ComputableInPolyTime.const 2
  d := ComputableInPolyTime.const 2

/-- Necessary non-degeneracy conditions for `HermiteModuleSIS F.msisParams` (not sufficient for
asymptotic hardness): at every security parameter `κ`, the dimensions `k, ℓ, n` are positive, the
response margin `γ₁ - β` is positive, and equation (8)'s radius is strictly below `q / 2`
(equivalently `2 * F.msisParams.β κ + 1 < F.msisParams.q κ`). Outside this regime:
* `k = 0` or `q / 2 ≤ F.msisParams.β κ` (with `0 < ℓ`, `0 < n`) breaks `HermiteModuleSIS`
  trivially;
* `ℓ = 0` or `n = 0` makes `HermiteModuleSIS` vacuously solution-free;
* `(F.params κ).γ₁ ≤ (F.params κ).β` truncates `γ₁ - β` to `0` under `Nat.sub`. -/
private def NontrivialMSIS (F : ResponseBindingFamily) : Prop :=
  ∀ κ, 0 < (F.params κ).k ∧ 0 < (F.params κ).ℓ ∧ 0 < (F.params κ).n ∧
    (F.params κ).β < (F.params κ).γ₁ ∧ F.msisParams.β κ < F.msisParams.q κ / 2

/-- Positive regime witness: `growingFamily` satisfies `NontrivialMSIS`, with equation (8) radius
`max (2 * κ + 4) 10 < 2 * (κ + 4) ^ 3 = q / 2` at every `κ`. -/
theorem growingFamily_nontrivialMSIS : NontrivialMSIS growingFamily := fun κ => by
  have hcube : 16 * (κ + 4) ≤ (κ + 4) ^ 3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 4 ≤ κ + 4) 2)
  dsimp only [ResponseBindingFamily.msisParams, growingFamily, growingParams]
  omega

/-- Concrete input-reading word finder on `growingFamily` that echoes the encoded matrix word back
through `ResponsePair.decode`. -/
private def growingWordFinder : growingFamily.Finder :=
  ResponseBindingFamily.Finder.ofWord growingFamily fun _ w => pure w

/-- Concrete closed input-reading witness for `ResponseBindingFamily.Finder.IsPPT` across growing
parameters (`n = k = ℓ = κ + 1`, `q = 4 (κ + 4) ^ 3 + 1`). -/
theorem growingWordFinder_isPPT : growingWordFinder.IsPPT :=
  ResponseBindingFamily.Finder.isPPT_ofWord growingFamily_isPolyTime
    (ComputableInPolyTime.snd encUnary encBits).isPPTOn

/-- Concrete closed input-reading witness for `ModuleSISParams.HermiteSolver.IsPPT` across growing
parameters, certified through `isPPT_responseCollisionSolver`. -/
theorem growingHermiteSolver_isPPT :
    ModuleSISParams.HermiteSolver.IsPPT (M := growingFamily.msisParams)
      (fun κ => responseCollisionSolver (growingWordFinder κ) (growingFamily.d κ)) :=
  isPPT_responseCollisionSolver growingFamily_isPolyTime growingWordFinder_isPPT

/-- Concrete input-reading typed finder on `growingFamily`: copies column `0` of the challenge
matrix `A` into the public vector `t` across growing dimensions, constructed directly as a typed
`ResponsePair` without routing through `Finder.ofWord`. -/
private def growingTypedFinder : growingFamily.Finder := fun κ A =>
  pure
    { t := fun i => A i ⟨0, Nat.succ_pos κ⟩
      first := { z := 0, h := fun _ _ => false, c := 0 }
      second := { z := 0, h := fun _ _ => false, c := 0 } }

/-- External `module` clients without `import all` can directly certify `Finder.IsPPT` for a
non-constant matrix-reading typed finder across growing parameters using exposed
`ResponsePair.encode`. -/
theorem growingTypedFinder_isPPT : growingTypedFinder.IsPPT := by
  have hwords : ComputableInPolyTime (ModuleSISParams.Input.words (M := growingFamily.msisParams))
      growingFamily.msisParams.encInput (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hκ : ComputableInPolyTime (fun x : growingFamily.msisParams.Input => x.secParam + 1)
      growingFamily.msisParams.encInput encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.fst encUnary encBits).comp hwords)
      (ComputableInPolyTime.const 1)
  have hrows : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
          ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix)))
      growingFamily.msisParams.encInput (encList encPolyVecResidues) :=
    ComputableInPolyTime.entryResidues hκ hκ hκ
      ((Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp hwords))
  have ht : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        (ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
          ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix))).map
          fun row => row.getD 0 [])
      growingFamily.msisParams.encInput encPolyVecResidues :=
    ComputableInPolyTime.mapWithInput hrows
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) [])
  have hzeroPoly : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input => List.replicate (x.secParam + 1) (0 : ℕ))
      growingFamily.msisParams.encInput (encList encNat) :=
    ComputableInPolyTime.replicate hκ (ComputableInPolyTime.const 0)
  have hzeroVec : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) (0 : ℕ)))
      growingFamily.msisParams.encInput encPolyVecResidues :=
    ComputableInPolyTime.replicate hκ hzeroPoly
  have hfalseHint : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) false))
      growingFamily.msisParams.encInput ResponsePair.encHint :=
    ComputableInPolyTime.replicate hκ
      (ComputableInPolyTime.replicate hκ (ComputableInPolyTime.const false))
  have hsig := hzeroVec.prod (hfalseHint.prod hzeroPoly)
  refine (ht.prod (hsig.prod hsig)).encoding_comp.isPPTOn.congr fun x => ?_
  have hcol :
      (ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
        ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix))).map
        (fun row => row.getD 0 []) =
      polyVecResidues (fun i => x.matrix i ⟨0, Nat.succ_pos x.secParam⟩) := by
    have hent := ModuleLWE.entryResidues_encodeMatrix x.matrix
    change ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
      ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix)) = _
      at hent
    rw [hent, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    dsimp only [Function.comp_apply]
    simp [polyVecResidues, List.getD_eq_getElem?_getD, ResponseBindingFamily.msisParams,
      growingFamily]
  have hzp : List.replicate (x.secParam + 1) (0 : ℕ) =
      polyResidues (0 : Fin (x.secParam + 1) → ZMod (growingParams x.secParam).q) := by
    simp [polyResidues, List.replicate_succ]
  have hzv : List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) (0 : ℕ)) =
      polyVecResidues (0 : Fin (x.secParam + 1) → Fin (x.secParam + 1) →
        ZMod (growingParams x.secParam).q) := by
    rw [hzp]; simp [polyVecResidues, List.replicate_succ]
  have hfh : List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) false) =
      List.ofFn fun (_ : Fin (x.secParam + 1)) =>
        List.ofFn fun (_ : Fin (x.secParam + 1)) => false := by
    simp only [List.ofFn_const]
  simp only [growingTypedFinder, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
    ResponsePair.encode, Function.comp_apply]
  rw [hcol, hzv, hfh, hzp]
  rfl

private abbrev zeroRowParam : Params where
  n := 1
  q := 17
  k := 0
  ℓ := 1
  η := 1
  γ₁ := 4
  γ₂ := 2
  τ := 1
  β := 1

/-- Constant zero-row `ResponseBindingFamily` where every matrix admits a trivial collision. -/
private abbrev zeroRowFamily : ResponseBindingFamily where
  params _ := zeroRowParam
  d _ := 2
  valid _ := ⟨by decide, by decide, by decide, by decide, by decide⟩
  four_mul_γ₂_lt_q _ := by decide

private theorem zeroRowFamily_isPolyTime : zeroRowFamily.IsPolyTime where
  n := ComputableInPolyTime.const 1
  k := ComputableInPolyTime.const 0
  ℓ := ComputableInPolyTime.const 1
  q := ComputableInPolyTime.const 17
  γ₂ := ComputableInPolyTime.const 2
  d := ComputableInPolyTime.const 2

private def zeroRowPair : ResponsePair zeroRowParam where
  t := Fin.elim0
  first := { z := 0, h := Fin.elim0, c := 0 }
  second := { z := fun _ _ => 1, h := Fin.elim0, c := 0 }

private def zeroRowFinder : zeroRowFamily.Finder := fun _ _ => pure zeroRowPair

/-- The asymptotic headline refutes `HermiteModuleSIS zeroRowFamily.msisParams`, showing that both
the hypotheses of `negligible_responseCollisionGame_of_hermiteModuleSIS` and its conclusion are
non-vacuous. -/
theorem not_hermiteModuleSIS_zeroRowFamily : ¬HermiteModuleSIS zeroRowFamily.msisParams :=
  fun hMSIS => by
    have hwin (κ : ℕ) :
        (responseCollisionGame (zeroRowFinder κ) (zeroRowFamily.d κ)).succProbability = 1 := by
      have hcond (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 17)) :
          zeroRowPair.first ≠ zeroRowPair.second ∧
            zeroRowPair.first.c = zeroRowPair.second.c ∧
            zeroRowPair.first.recover 2 ⟨A, zeroRowPair.t⟩ =
              zeroRowPair.second.recover 2 ⟨A, zeroRowPair.t⟩ ∧
            ResponseShort zeroRowParam zeroRowPair.first.z ∧
            ResponseShort zeroRowParam zeroRowPair.second.z := by
        refine ⟨?_, rfl, funext fun i => i.elim0, ?_, ?_⟩
        · intro heq
          exact (by decide : (0 : ZMod 17) ≠ 1)
            (congrArg (fun σ : CompressedSignature zeroRowParam => σ.z 0 0) heq)
        · intro i j; fin_cases i; fin_cases j; decide
        · intro i j; fin_cases i; fin_cases j; decide
      simp only [responseCollisionGame, zeroRowFinder, ProbComp.eval_pure,
        PMF.map, PMF.pure_bind, Function.comp_apply, Game.succProbability]
      trans (((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 17))).bind
        fun _ => PMF.pure true) true).toNNReal
      · refine congrArg (fun g : PMF Bool => (g true).toNNReal) ?_
        refine congrArg ((PMF.uniformOfFintype _).bind) (funext fun A => ?_)
        refine congrArg PMF.pure ?_
        exact (fun {p} {s : Decidable p} => @decide_eq_true p s) (hcond A)
      · simp [PMF.bind_const]
    have hfind : zeroRowFinder.IsPPT :=
      (ComputableInPolyTime.const (ResponsePair.encode zeroRowPair)).isPPTOn.congr fun _ => rfl
    exact not_negligible_const one_ne_zero
      ((negligible_responseCollisionGame_of_hermiteModuleSIS zeroRowFamily_isPolyTime hMSIS
        hfind).congr hwin)

/-- `zeroRowFamily` fails `NontrivialMSIS` because `k = 0`. -/
theorem not_nontrivialMSIS_zeroRowFamily : ¬NontrivialMSIS zeroRowFamily :=
  fun h => absurd (h 0).1 (by decide)

/-- Deterministic witness vector `(v₁, v₂)` for the sharp `q / 2 ≤ β` Hermite Module-SIS attack:
`v₂ 0 0 = 1` (zero elsewhere) and `v₁ i j = (-(A i 0 j)).valMinAbs`. -/
private def halfModulusVec {d k n q : ℕ} (hk : 0 < k)
    (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) : Fin (d + k) → Fin n → ℤ :=
  Fin.append (fun i j => (-(A i ⟨0, hk⟩ j)).valMinAbs)
    (fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0)

private theorem isSolution_halfModulusVec {d k n q β : ℕ} [NeZero q]
    (hk : 0 < k) (hn : 0 < n) (hq1 : 1 < q) (hqβ : q / 2 ≤ β)
    (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) :
    ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) β (halfModulusVec hk A) := by
  refine ⟨fun h0 => one_ne_zero (by
    simpa only [halfModulusVec, Fin.append_right, and_self, ↓reduceIte, Pi.zero_apply] using
      congrFun (congrFun h0 (Fin.natAdd d ⟨0, hk⟩)) ⟨0, hn⟩),
    Fin.addCases
      (fun i j => by
        simp only [halfModulusVec, Fin.append_left]
        exact (Int.natCast_natAbs _).symm.trans_le
          (Nat.cast_le.mpr ((ZMod.natAbs_valMinAbs_le _).trans hqβ)))
      (fun i j => by
        simp only [halfModulusVec, Fin.append_right]
        split_ifs <;> simp only [abs_one, abs_zero] <;> omega), ?_⟩
  have hcast : (fun a s => ((halfModulusVec hk A a s : ℤ) : ZMod q)) =
      Fin.append (fun i j => -(A i ⟨0, hk⟩ j))
        (fun i j => if i = ⟨0, hk⟩ ∧ j = ⟨0, hn⟩ then (1 : ZMod q) else 0) :=
    funext fun a => Fin.addCases
      (fun _ => funext fun _ => by simp only [halfModulusVec, Fin.append_left, ZMod.coe_valMinAbs])
      (fun _ => funext fun _ => by
        simp only [halfModulusVec, Fin.append_right, Fin.ext_iff]
        split_ifs <;> simp) a
  rw [hcast, ModuleSIS.moduleSISMap_hermiteMatrix]
  funext i r
  simp only [Pi.add_apply, Pi.zero_apply, moduleSISMap, Finset.sum_apply, negacyclicMul,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => by simp [hj]) (by simp),
    Finset.sum_eq_single ⟨0, hn⟩ (fun s _ hs => by simp [hs]) (by simp)]
  simp only [rotMatrix, Matrix.of_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta,
    and_self, ↓reduceIte, mul_one, neg_add_cancel]

private theorem encodeVec_halfModulusVec {d k n q : ℕ} [NeZero q] (hk : 0 < k) (hn : 0 < n)
    (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) :
    List.ofFn (flattenPolyVec (halfModulusVec hk A)) =
      (((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix A)).map
        fun row => valMinAbsResidue q (q - row.getD 0 0)) ++
        ((1 : ℤ) :: List.replicate (k * n - 1) 0) := by
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  have hkn : 0 < k * n := Nat.mul_pos hk hn
  refine List.ext_getElem
    (by simp only [List.length_ofFn, List.length_append, List.length_map, List.length_cons,
          List.length_replicate, Nat.add_mul]; omega)
    fun c hc _ => ?_
  simp only [List.length_ofFn] at hc
  by_cases hcd : c < d * n
  · rw [List.getElem_append_left (by simpa only [List.length_map, List.length_ofFn])]
    obtain ⟨⟨i, s⟩, his⟩ := finProdFinEquiv.surjective (⟨c, hcd⟩ : Fin (d * n))
    have hp : (⟨c, hc⟩ : Fin ((d + k) * n)) = finProdFinEquiv (Fin.castAdd k i, s) :=
      Fin.ext (by
        simpa only [finProdFinEquiv_apply_val, Fin.val_castAdd] using congrArg Fin.val his.symm)
    have h0 : (⟨0, hkn⟩ : Fin (k * n)) = finProdFinEquiv (⟨0, hk⟩, ⟨0, hn⟩) :=
      Fin.ext (by simp only [finProdFinEquiv_apply_val, mul_zero, add_zero])
    simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hkn, Option.getD_some, hp, flattenPolyVec_apply,
      halfModulusVec, Fin.append_left, ← his, h0, expandModuleMatrix_apply, rotMatrix,
      Matrix.of_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta, valMinAbsResidue_eq,
      Int.cast_natCast, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub]
  · rw [List.getElem_append_right (by simp only [List.length_map, List.length_ofFn]; omega)]
    have hsub : c - d * n < k * n :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hcd) (by rwa [← Nat.add_mul])
    obtain ⟨⟨i, s⟩, his⟩ := finProdFinEquiv.surjective (⟨c - d * n, hsub⟩ : Fin (k * n))
    have hsub_eq : c - d * n = s.val + n * i.val := by
      simpa only [finProdFinEquiv_apply_val] using congrArg Fin.val his.symm
    have hp : (⟨c, hc⟩ : Fin ((d + k) * n)) = finProdFinEquiv (Fin.natAdd d i, s) :=
      Fin.ext (by
        simp only [finProdFinEquiv_apply_val, Fin.val_natAdd, Nat.mul_add, Nat.mul_comm n d]
        omega)
    simp only [List.length_map, List.length_ofFn, List.getElem_ofFn, hp, flattenPolyVec_apply,
      halfModulusVec, Fin.append_right]
    by_cases h0 : c - d * n = 0
    · have hi0 : i.val = 0 := (mul_eq_zero.mp (by omega : n * i.val = 0)).resolve_left hn.ne'
      simp only [hi0, (by omega : s.val = 0), and_self, ↓reduceIte, List.getElem_cons, h0,
        ↓reduceDIte]
    · have hne : ¬(i.val = 0 ∧ s.val = 0) := fun ⟨hi, hs⟩ => by
        simp only [hi, hs, mul_zero, add_zero] at hsub_eq
        omega
      simp only [hne, ↓reduceIte, List.getElem_cons, h0, ↓reduceDIte, List.getElem_replicate]

/-- Sharp negative regime witness: for any polynomial-time `ResponseBindingFamily` with `0 < ℓ`,
`0 < n`, and `q / 2 ≤ msisParams.β` at every `κ`, the deterministic uniform strict-PPT solver
setting `v₂ 0 0 = 1` (zero elsewhere) and `v₁ i j = (-(A i 0 j)).valMinAbs` wins
`hermiteExperiment` with probability `1`, refuting `HermiteModuleSIS F.msisParams`. -/
theorem not_hermiteModuleSIS_of_half_q_le_β {F : ResponseBindingFamily} (hF : F.IsPolyTime)
    (hℓ : ∀ κ, 0 < (F.params κ).ℓ) (hn : ∀ κ, 0 < (F.params κ).n)
    (hqβ : ∀ κ, F.msisParams.q κ / 2 ≤ F.msisParams.β κ) :
    ¬HermiteModuleSIS F.msisParams := fun hMSIS => by
  let M := F.msisParams
  let S : M.HermiteSolver := fun κ A => pure (halfModulusVec (hℓ κ) A)
  have hwin (κ : ℕ) : ModuleSIS.hermiteAdvantage (M.β κ) (S κ) = 1 := by
    have hsol (A : Matrix (Fin (M.d κ)) (Fin (M.k κ)) (Fin (M.n κ) → ZMod (M.q κ))) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) (M.β κ) (halfModulusVec (hℓ κ) A) :=
      isSolution_halfModulusVec (hℓ κ) (hn κ) (F.valid κ).one_lt_q (hqβ κ) A
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment S
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  have hS : S.IsPPT := open ComputableInPolyTime in by
    have hκ := ModuleSISParams.computableInPolyTime_secParam (M := M)
    have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp
      ((snd encUnary encBits).comp (of_eq (encIn := M.encInput)
        (f := ModuleSISParams.Input.words (M := M)) fun _ => rfl))
    have hq' : ComputableInPolyTime (fun p : M.Input × List ℕ => (F.params p.1.secParam).q)
        (encProd M.encInput (encList encNat)) encNat :=
      (hF.q.comp hκ).comp (fst M.encInput (encList encNat))
    have hrow0 := listGetDWithInput (snd M.encInput (encList encNat)) (const 0) 0
    have hleft := mapWithInput (f := fun x (row : List ℕ) =>
        valMinAbsResidue (F.params x.secParam).q ((F.params x.secParam).q - row.getD 0 0))
      hrows (valMinAbsResidue hq' (binary_sub' hq' hrow0))
    have hlen := unary_sub' (unary_mul' (hF.ℓ.comp hκ) (hF.n.comp hκ)) (const 1)
    have hright := (cons encIntBin).comp ((const (1 : ℤ)).prod (replicate hlen (const (0 : ℤ))))
    refine ((listAppend encIntBin).comp (hleft.prod hright)).encoding_comp.isPPTOn.congr fun x => ?_
    simp only [S, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
      Function.comp_apply, ModuleSIS.encodeVec, SIS.encodeVec]
    exact congrArg PMF.pure (congrArg (encList encIntBin)
      (encodeVec_halfModulusVec (hℓ x.secParam) (hn x.secParam) x.matrix).symm)
  exact not_negligible_const one_ne_zero ((hMSIS S hS).congr hwin)

private abbrev halfModulusParams (κ : ℕ) : Params :=
  { growingParams κ with γ₁ := (κ + 4) ^ 3 + 1 }

/-- Boundary family obtained from `growingFamily` by raising `γ₁` to `(κ + 4) ^ 3 + 1`, so that
`msisParams.β κ = 2 * (κ + 4) ^ 3 = msisParams.q κ / 2 < msisParams.q κ` at every `κ`. -/
private def halfModulusFamily : ResponseBindingFamily where
  params := halfModulusParams
  d := growingFamily.d
  valid κ :=
    { one_lt_q := (growingFamily.valid κ).one_lt_q
      γ₂_pos := (growingFamily.valid κ).γ₂_pos
      two_mul_γ₂_dvd := (growingFamily.valid κ).two_mul_γ₂_dvd
      τ_mul_η_le_β := (growingFamily.valid κ).τ_mul_η_le_β
      two_mul_β_lt_q := (growingFamily.valid κ).two_mul_β_lt_q }
  four_mul_γ₂_lt_q := growingFamily.four_mul_γ₂_lt_q

private theorem halfModulusFamily_isPolyTime : halfModulusFamily.IsPolyTime where
  n := growingFamily_isPolyTime.n
  k := growingFamily_isPolyTime.k
  ℓ := growingFamily_isPolyTime.ℓ
  q := growingFamily_isPolyTime.q
  γ₂ := growingFamily_isPolyTime.γ₂
  d := growingFamily_isPolyTime.d

/-- `halfModulusFamily` sits strictly below `q` yet right on the sharp `q / 2` boundary:
`msisParams.β κ = msisParams.q κ / 2 < msisParams.q κ` for every `κ`. -/
theorem halfModulusFamily_β_eq_half_q (κ : ℕ) :
    halfModulusFamily.msisParams.β κ = halfModulusFamily.msisParams.q κ / 2 ∧
      halfModulusFamily.msisParams.β κ < halfModulusFamily.msisParams.q κ := by
  have hcube : 16 * (κ + 4) ≤ (κ + 4) ^ 3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 4 ≤ κ + 4) 2)
  dsimp only [ResponseBindingFamily.msisParams, halfModulusFamily, halfModulusParams, growingParams]
  omega

/-- `halfModulusFamily` violates `NontrivialMSIS` at the sharp `q / 2` boundary. -/
theorem not_nontrivialMSIS_halfModulusFamily : ¬NontrivialMSIS halfModulusFamily := fun h => by
  have hlt := (h 0).2.2.2.2
  have heq := (halfModulusFamily_β_eq_half_q 0).1
  omega

/-- Concrete sharp-boundary negative witness: `HermiteModuleSIS halfModulusFamily.msisParams` is
false even though `msisParams.β κ = msisParams.q κ / 2 < msisParams.q κ` at every `κ`. -/
theorem not_hermiteModuleSIS_halfModulusFamily :
    ¬HermiteModuleSIS halfModulusFamily.msisParams :=
  not_hermiteModuleSIS_of_half_q_le_β halfModulusFamily_isPolyTime
    (fun κ => Nat.succ_pos κ) (fun κ => Nat.succ_pos κ) fun κ =>
      (halfModulusFamily_β_eq_half_q κ).1.ge

end CslibFrontierTests.Crypto.MLDSAResponseBinding
