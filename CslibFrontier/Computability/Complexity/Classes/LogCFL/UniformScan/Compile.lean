/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.OuterLoop
import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.StateBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Polynomial Clock, `O(log n)` State Bound, and Native `CountingAuxPDA` Compilation

Combines the exact-count specification (`UniformScan.OuterLoop`) and the reachable-state invariant
(`UniformScan.StateBound`) to establish a uniform polynomial abstract clock, an `O(log n)` binary
state-encoding bound across all reachable configurations, and final compilation via
`Turing.CountingStackMachine.exists_countingAuxPDA_logSpace` into a native
`Turing.CountingAuxPDA`.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.exists_unambiguous_countingAuxPDA`: compiles any
  logarithmic-space, polynomial-time `AuxPDA` deciding `A` into a single native `CountingAuxPDA`
  over `BitStackSym` running in logarithmic work space and a polynomial all-branches clock with
  exact accepting count `1` iff `(a ∈ A ↔ targetAccept = true)` and `0` otherwise.

## Implementation notes

The five asymptotic polynomial bounds on the balanced-circuit parameters (`roundsN`, `gatesN`,
`2 ^ (2 * roundsN + 5)`, `generatedGateWeightBound`, and `2 ^ codeLength`) are grouped into the
private structure `CircuitParamBounds`, reused by both `polyBounded_totalAbsTime` and
`reachable_encLength_le`.

## References

* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM

section Compile

variable {α : Type} {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

private noncomputable abbrev surfN (k : ℕ) (StackSym State : Type)
    [Fintype StackSym] [Fintype State] (cSpace n : ℕ) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (cSpace * (Nat.log2 n + 1))

private abbrev roundsN (At Dt n : ℕ) : ℕ :=
  roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)

private noncomputable abbrev gatesN (k : ℕ) (StackSym State : Type)
    [Fintype StackSym] [Fintype State] (cSpace At Dt n : ℕ) : ℕ :=
  balancedGateCount (surfN k StackSym State cSpace n) (roundsN At Dt n)

/-- Polynomial bounds on the five balanced-circuit size and weight parameters as functions of input
length `n`. -/
private structure CircuitParamBounds (k : ℕ) (StackSym State : Type)
    [Fintype StackSym] [Fintype State] (cSpace At Dt : ℕ) : Prop where
  polyR : PolynomiallyBounded (roundsN At Dt)
  polyN : PolynomiallyBounded (gatesN k StackSym State cSpace At Dt)
  polyTwoPowR : PolynomiallyBounded (fun n => 2 ^ (2 * roundsN At Dt n + 5))
  polyGateWeight :
    PolynomiallyBounded (fun n =>
      generatedGateWeightBound (gatesN k StackSym State cSpace At Dt n) (roundsN At Dt n + 2))
  polySeedCount :
    PolynomiallyBounded (fun n => 2 ^ codeLength (gatesN k StackSym State cSpace At Dt n) 0)

private theorem polynomiallyBounded_circuit_params (cSpace At Dt : ℕ) :
    CircuitParamBounds k StackSym State cSpace At Dt := by
  let R := roundsN At Dt
  let N := gatesN k StackSym State cSpace At Dt
  obtain ⟨KR, hKR⟩ := rounds_le_mul_log At Dt
  have hpolyS : PolynomiallyBounded (surfN k StackSym State cSpace) :=
    polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace
  have hpolyR : PolynomiallyBounded R :=
    (by fun_prop : PolynomiallyBounded fun n => KR * (Nat.log 2 n + 1)).mono_of_le hKR
  have hpolyN : PolynomiallyBounded N :=
    (by fun_prop : PolynomiallyBounded fun n =>
      6 * (R n + 1) * (surfN k StackSym State cSpace n + 1) ^ 6).mono_of_le
      fun n => balancedGateCount_le _ _
  have hpoly2R : PolynomiallyBounded (fun n => 2 ^ (2 * R n + 5)) :=
    ((PolynomiallyBounded.const 32).mul
      (polynomiallyBounded_two_pow_mul_log (2 * KR))).mono_of_le fun n => by
      rw [pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith [hKR n]))
  obtain ⟨KN, hKN⟩ := hpolyN.exists_clog_le_mul_log
  have hpolySeed : PolynomiallyBounded (fun n => 2 ^ codeLength (N n) 0) :=
    (polynomiallyBounded_two_pow_mul_log (268435456 * (KN + 1))).mono_of_le fun n =>
      Nat.pow_le_pow_right Nat.zero_lt_two <| (codeLength_bounds (N n) 0).2.trans <| by
        simp only [zero_add, mul_one]
        nlinarith [Nat.log_le_clog 2 (N n), hKN n, Nat.succ_pos (Nat.log 2 n)]
  obtain ⟨Dw, hDw⟩ := generatedGateWeightBound_le_poly (KR + 2)
  have hpolyW : PolynomiallyBounded (fun n => generatedGateWeightBound (N n) (R n + 2)) :=
    (by fun_prop : PolynomiallyBounded fun n => (2 * (N n + 1)) ^ Dw).mono_of_le fun n =>
      hDw (N n) (R n + 2) <| by
        have hle : n ≤ N n := (Nat.le_add_right n 2).trans <|
          (input_add_two_le_surfBound k (Fintype.card (Option State))
            (Fintype.card StackSym) n (cSpace * (Nat.log2 n + 1))).trans <|
            (Nat.le_add_right _ 3).trans (le_balancedGateCount _ _)
        nlinarith [hKR n, Nat.log_mono_right (b := 2) hle, Nat.succ_pos (Nat.log 2 (N n))]
  exact ⟨hpolyR, hpolyN, hpoly2R, hpolyW, hpolySeed⟩

private theorem polyBounded_totalAbsTime (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) :
    PolyBounded (fun a => (enc a).length)
      (fun a => totalAbsTime M cSpace At Dt (enc a)) := by
  have ⟨hR, hN, h2R, _, hSeed⟩ := polynomiallyBounded_circuit_params (k := k)
    (StackSym := StackSym) (State := State) cSpace At Dt
  let R := roundsN At Dt
  let N := gatesN k StackSym State cSpace At Dt
  have hBits : PolynomiallyBounded fun n => Nat.size (N n) :=
    hN.mono_of_le fun n => Nat.size_le.mpr Nat.lt_two_pow_self
  have hpolyDom : PolynomiallyBounded fun n =>
      (2 ^ codeLength (N n) 0) * ((R n + 2) * (2 * (N n * (2 * (N n *
        (2 ^ (2 * R n + 5) * (2 * Nat.size (N n) + 10) + 6) + 2) + 6) + 4)) + 4) + 4 :=
    (hSeed.mul (((hR.add (.const 2)).mul ((PolynomiallyBounded.const 2).mul
      ((hN.mul (((PolynomiallyBounded.const 2).mul ((hN.mul ((h2R.mul
        (((PolynomiallyBounded.const 2).mul hBits).add (.const 10))).add (.const 6))).add
        (.const 2))).add (.const 6))).add (.const 4)))).add (.const 4))).add (.const 4)
  refine (PolyBounded.of_polynomiallyBounded (fun a => (enc a).length) hpolyDom).mono fun a => ?_
  have h3 : dfsTime (Nat.size (N (enc a).length)) (2 * R (enc a).length + 3) ≤
      2 ^ (2 * R (enc a).length + 5) * (2 * Nat.size (N (enc a).length) + 10) :=
    (dfsTime_le ..).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  dsimp only [totalAbsTime, oneSeedTime, oneLayerTime, sweepStepTime, scanTotalTime,
    scanOneCandTime, cfgW, scanStartConfig, N, R, gatesN, roundsN, surfN]
  gcongr

private theorem reachable_encLength_le (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (targetAccept : Bool) :
    ∃ C, ∀ a st stk,
      (scanMachine M cSpace targetAccept).Reachable (enc a)
        (scanStart enc M cSpace At Dt a) st stk →
      (encScanState st).length ≤ C * (Nat.log2 (enc a).length + 1) := by
  obtain ⟨_, C0, _, hStartLen⟩ := scanStart_inSpace enc M cSpace At Dt
  have ⟨hR, hN, h2R, hW, hSeed⟩ := polynomiallyBounded_circuit_params (k := k)
    (StackSym := StackSym) (State := State) cSpace At Dt
  let R := roundsN At Dt
  let N := gatesN k StackSym State cSpace At Dt
  let polyMax (n : ℕ) : ℕ :=
    3 * N n * (2 ^ (2 * R n + 5) * generatedGateWeightBound (N n) (R n + 2)) +
      2 ^ codeLength (N n) 0 + 2 * (N n + 1) + R n + 10
  have hpolyMax : PolynomiallyBounded polyMax :=
    (((((PolynomiallyBounded.const 3).mul hN).mul (h2R.mul hW)).add hSeed).add
      ((PolynomiallyBounded.const 2).mul (hN.add (.const 1)))).add (hR.add (.const 10))
  obtain ⟨KV, hKV⟩ := size_poly_le_mul_log hpolyMax
  refine ⟨4 * C0 + 150 * KV + 150, fun a st stk hreach => ?_⟩
  have hb := reachable_stateBound M cSpace At Dt targetAccept (enc a) hreach
  set n := (enc a).length
  set L := Nat.log2 n + 1
  let M0 := 3 * gatesW M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) +
    2 ^ seedLenW M cSpace At Dt (enc a) + 2 * (gatesW M cSpace At Dt (enc a) + 1) +
    roundsW At Dt (enc a) + 10
  have hLpos : 1 ≤ L := Nat.succ_pos _
  have hcfgLen : (encScanConfig st.cfg).length ≤ 2 * (C0 * L) := by
    have := (show st.cfg = (scanStart enc M cSpace At Dt a).cfg from hb.cfg_eq) ▸
      encScanState_cfg_length_le (scanStart enc M cSpace At Dt a)
    have : (encScanState (scanStart enc M cSpace At Dt a)).length ≤ C0 * (L + 1) := hStartLen a
    nlinarith
  have hP (x : ℕ) (hx : x ≤ M0) : (encNat x).length ≤ KV * L := by
    rw [length_encNat_eq_size, show L = Nat.log 2 n + 1 from congrArg (· + 1) Nat.log2_eq_log_two]
    exact (Nat.size_le_size hx).trans (hKV n)
  have hphLen : (encScanPhase st.phase).length ≤ 5 :=
    (length_encNat_eq_size (phaseCode st.phase) ▸ Nat.size_le_size
      (by cases st.phase <;> decide : phaseCode st.phase ≤ 16)).trans (by decide)
  have hNpos : 0 < gatesW M cSpace At Dt (enc a) :=
    Nat.lt_of_lt_of_le (by omega) (le_balancedGateCount _ _)
  have h2BitsLe : 2 ^ (cfgW M cSpace At Dt (enc a)).gateBits ≤
      2 * (gatesW M cSpace At Dt (enc a) + 1) := by
    refine (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two _))).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 _)
  have hqPos : 1 ≤ 2 ^ seedLenW M cSpace At Dt (enc a) := Nat.one_le_two_pow
  have hPN (x : ℕ) (hx : x ≤ gatesW M cSpace At Dt (enc a)) := hP x (by omega)
  have hPD (x : ℕ) (hx : x ≤ maxDfsW M cSpace At Dt (enc a)) :=
    hP x (hx.trans ((Nat.le_mul_of_pos_left _
      (by omega : 0 < 3 * gatesW M cSpace At Dt (enc a))).trans (by omega)))
  simp only [encScanState_apply, encScanStateFields, encOuterState_apply, encOuterStateFields,
    encScanAcc_apply, encScanAccFields, encDfsState_apply, encDfsStateFields, length_encProd,
    encBool_apply, List.length_singleton]
  linarith [hP _ (hb.seed_lt.le.trans (by omega)), hP _ (hb.layerM_le.trans (by omega)),
    hPN _ hb.curCount_le, hP _ (hb.curSum_le.trans (by omega)),
    hP _ (hb.outerMode_le.trans (by omega)), hPN _ hb.outerGate_le,
    hPN _ (hb.nextCount_le.trans hb.outerGate_le),
    hP _ ((hb.nextSum_le.trans (Nat.mul_le_mul_right _ hb.outerGate_le)).trans (by grind)),
    hPD _ hb.andLeftW_le, hPN _ hb.targetOr_le, hP _ (hb.scanSlot_le.trans (by omega)),
    hPN _ hb.candU_le, hPN _ hb.seenCount_le, hP _ (hb.seenSum_le.trans (by grind)),
    hPD _ hb.gMinW_le, hPN _ hb.dfsCur_le, hPD _ hb.dfsW_le, hPN _ hb.pushVal_le,
    hPN _ hb.popAcc_le,
    hP _ ((hb.guessRem_le.trans (Nat.lt_two_pow_self.le.trans h2BitsLe)).trans (by omega)),
    hP _ ((hb.guessVal_lt.le.trans
      ((Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _)).trans h2BitsLe)).trans (by omega))]

open scoped Classical in
/-- **Uniform min-isolation double-counting compilation to a native `CountingAuxPDA`**
([Hoza2026NLUL]; [PavanVinodchandran2026], building on the non-uniform double-counting framework
of [ReinhardtAllender2000]): any logarithmic-space, polynomial-time `AuxPDA` deciding `A` compiles
into a single finite-state `CountingAuxPDA` over `BitStackSym` running in logarithmic work space
and a polynomial all-branches clock with exact accepting branch count `1` when
`(a ∈ A ↔ targetAccept = true)` and `0` otherwise. -/
theorem exists_unambiguous_countingAuxPDA {α : Type} {k : ℕ} {StackSym State : Type}
    [Finite StackSym] [Finite State] (enc : α ↪ List Bool)
    (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool)
    {A : Set α}
    (hdec : M.DecidesInTimeAndSpace enc A
      (fun a => cSpace * (Nat.log2 (enc a).length + 1))
      (fun a => At * ((enc a).length + 1) ^ Dt)) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State')
      (A_cnt : CountingAuxPDA k' Bool BitStackSym State') (c' : ℕ) (tNat : α → ℕ),
      PolyBounded (fun a => (enc a).length) tNat ∧
      A_cnt.CountsInTimeAndSpace enc
        (fun a => if (a ∈ A ↔ targetAccept = true) then 1 else 0)
        (fun a => c' * (Nat.log2 (enc a).length + 1)) tNat := by
  let _ : Fintype StackSym := Fintype.ofFinite StackSym
  let _ : Fintype State := Fintype.ofFinite State
  have hspec (a : α) := scanMachine_haltsIn_and_countAccept M cSpace At Dt targetAccept (enc a)
    (hdec a).1 (hdec a).2.1
  obtain ⟨k', State', hfin', A_cnt, c', tNat, hpoly, hcnt⟩ :=
    CountingStackMachine.exists_countingAuxPDA_logSpace (enc := enc) (encS := encScanState)
      (scanMachine M cSpace targetAccept)
      (scanQuery_inSpace (k := k) (StackSym := StackSym) (State := State) cSpace)
      scanHalted_inSpace scanAccept_inSpace scanBranches_inSpace scanStackOp_inSpace
      (scanNext_inSpace M cSpace targetAccept) (scanStart enc M cSpace At Dt)
      (scanStart_inSpace enc M cSpace At Dt)
      (reachable_encLength_le enc M cSpace At Dt targetAccept)
      (fun a => totalAbsTime M cSpace At Dt (enc a))
      (polyBounded_totalAbsTime enc M cSpace At Dt) (fun a => (hspec a).haltsIn)
  refine ⟨k', State', hfin', A_cnt, c', tNat, hpoly, fun a =>
    ⟨(hcnt a).1, (hcnt a).2.1,
      (hcnt a).2.2 ▸ ((hspec a).countAccept_eq.trans (by simp [(hdec a).2.2])).symm⟩⟩

end Compile

end Cslib.Complexity.LogCFL.UniformScan
