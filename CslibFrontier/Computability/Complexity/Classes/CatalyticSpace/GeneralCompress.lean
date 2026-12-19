/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.GeneralEscape
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSTour
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Ring

/-!
# Generalized KMPS compress-or-compute engine (`modes 40..56`)

Lifts the KMPS compress-or-compute loop, brute-force fallback, and exact catalytic unwinding
(`modes 40..56`) from logspace `(O(log n), poly(n))` to arbitrary
`log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3,
Theorems 3–7).

The main entry point `reaches_compress_to_solve` executes pure `KMPSGenReaches` from `mode 40` to
a small-tree entry configuration `(st33, catMid)` (`|treeFinset| < K`) together with a universal
unwinding continuation (`KMPSUnwindCont`) that unwinds ANY post-solver state `(st51, catMid)`
back to `(st54, cat)`, restoring the entire catalytic tape bit-for-bit.

## Main definitions

* `Cslib.Complexity.CatalyticStep.IsKMPSCompMachine`: core + `kmpsStepComp` specification.
* `Cslib.Complexity.CatalyticStep.KMPSCompParamsOk`: parameter invariant for `modes 40..56`.
* `Cslib.Complexity.CatalyticStep.KMPSUnwindCont`: universal catalytic unwinding continuation.

## Main results

* `Cslib.Complexity.CatalyticStep.reaches_compress_to_solve`: generalized compress-or-compute
  reachability with universal exact-unwinding continuation.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3, Theorems 3–7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Shared compress-or-compute machine and parameter specifications -/

/-- Specification that a `CatalyticStepMachine KMPSState` implements the core KMPS subroutines
(`IsKMPSCoreMachine`) together with the compress-or-compute / brute-force / unwinding transitions
(`kmpsStepComp`, `modes 40..56`, excluding `mode 54` with `compT = 0`). -/
structure IsKMPSCompMachine {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (mach : CatalyticStepMachine KMPSState) : Prop extends IsKMPSCoreMachine M eS mach where
  /-- Execute `kmpsStepComp` on aligned states in `modes 40..56` (except `mode 54 ∧ compT = 0`). -/
  comp_eq (x : StepInput KMPSState) :
    40 ≤ x.state.head.mode →
    (x.state.head.mode = 54 → 0 < x.state.comp.compT) →
    x.state.head.inPos = x.state.head.tgtIn → x.state.head.catPos = x.state.head.tgtCat →
    mach.step x = kmpsStepComp x

/-- `kmpsStepMachine` satisfies `IsKMPSCompMachine`. -/
theorem isKMPSCompMachine_kmpsStepMachine {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) :
    IsKMPSCompMachine M eS (kmpsStepMachine M eS dM pM) where
  toIsKMPSCoreMachine := isKMPSCoreMachine_kmpsStepMachine M eS dM pM
  comp_eq x h40 _ hi hc := by
    have h0 : ¬ x.state.head.mode = 0 := by omega
    have h4 : ¬ x.state.head.mode ≤ 4 := by omega
    have h13 : ¬ x.state.head.mode ≤ 13 := by omega
    have h17 : ¬ x.state.head.mode ≤ 17 := by omega
    have h24 : ¬ x.state.head.mode ≤ 24 := by omega
    have h32 : ¬ x.state.head.mode ≤ 32 := by omega
    have h39 : ¬ x.state.head.mode ≤ 39 := by omega
    simp [kmpsStepMachine, kmpsStep, h0, hi, hc, h4, h13, h17, h24, h32, h39]

/-- Parameter invariant required by the generalized KMPS compress-or-compute loop (`modes 40..56`)
for arbitrary clean window `s`, active catalyst length `c`, register bound `B`, and total catalyst
length `cTot`. -/
structure KMPSCompParamsOk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (p : KMPSParams) (B cTot : ℕ) : Prop
    extends KMPSCoreParamsOk M eS w s c p B where
  /-- Maximum compression depth equals `c / p.b + 2`. -/
  mSteps_eq : p.mSteps = c / p.b + 2
  /-- Catalytic scratch base equals `c + p.mSteps * p.b`. -/
  extraBase_eq : p.extraBase = c + p.mSteps * p.b
  /-- Scratch base fits inside register bound `B`. -/
  extraBase_le_B : p.extraBase ≤ B
  /-- Scratch base fits inside total catalytic length `cTot`. -/
  extraBase_le_cTot : p.extraBase ≤ cTot

/-- Derived bounds from `KMPSCompParamsOk`. -/
theorem KMPSCompParamsOk.derived {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c B cTot : ℕ} {p : KMPSParams}
    (hp : KMPSCompParamsOk M eS w s c p B cTot) :
    0 < p.mSteps ∧ p.mSteps ≤ B ∧ c ≤ B ∧ c ≤ (p.mSteps - 1) * p.b ∧
    2 * c ≤ p.extraBase ∧ 2 ^ (2 * p.b) ≤ B ∧ 2 ^ p.b ≤ B := by
  have hb := hp.b_pos
  have hms := hp.mSteps_eq
  have hex := hp.extraBase_eq
  have hdiv : c ≤ (c / p.b + 1) * p.b := by
    rw [add_mul, one_mul]
    have := Nat.div_add_mod c p.b
    have := Nat.mod_lt c (by omega : 0 < p.b)
    nlinarith
  have hm_le_mb : p.mSteps ≤ p.mSteps * p.b := Nat.le_mul_of_pos_right _ hb
  have hmb_ge : c ≤ p.mSteps * p.b := hdiv.trans (Nat.mul_le_mul_right p.b (by omega))
  have h2b_le : 2 ^ p.b ≤ 2 ^ (2 * p.b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2kB := hp.two_kThr_le_B
  rw [hp.kThr_eq] at h2kB
  have hms_sub : p.mSteps - 1 = c / p.b + 1 := by rw [hms]; simp
  have h2c : 2 * c ≤ p.extraBase := by omega
  exact ⟨by omega, hm_le_mb.trans ((Nat.le_add_left _ _).trans (hex ▸ hp.extraBase_le_B)),
    (Nat.le_add_right _ _).trans (hex ▸ hp.extraBase_le_B), by rwa [hms_sub],
    h2c, by omega, h2b_le.trans (by omega)⟩

/-- Shared compression-stack offset bounds for `reaches_compPush_gen` and `reaches_compPop_gen`. -/
private theorem KMPSCompParamsOk.compOffsets {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c B cTot t : ℕ} {p : KMPSParams}
    (hp : KMPSCompParamsOk M eS w s c p B cTot) (ht : t + 1 < p.mSteps) :
    0 + c ≤ p.extraBase ∧ (c + t * p.b) + 2 * p.b ≤ p.extraBase ∧
    (c + (t + 1) * p.b) + p.b ≤ p.extraBase := by
  have hmul : (t + 2) * p.b ≤ p.mSteps * p.b := Nat.mul_le_mul_right p.b (by omega)
  have h1 : (c + t * p.b) + 2 * p.b = c + (t + 2) * p.b := by ring
  have h2 : (c + (t + 1) * p.b) + p.b = (c + t * p.b) + 2 * p.b := by ring
  have hex := hp.extraBase_eq
  omega

/-- `kmpsGenParams` satisfies `KMPSCompParamsOk` for any `B ≥ kmpsGenRegBound` and
`cTot ≥ kmpsGenCatFactor * (c + 1)` whenever `Nat.log2 w.length ≤ c` and `s' ≤ c`. -/
theorem kmpsGenParams_compOk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s' c B cTot : ℕ}
    (hlog : Nat.log2 w.length ≤ c) (hs' : s' ≤ c)
    (hB : kmpsGenRegBound k (Fintype.card State) w.length s' c ≤ B)
    (hcTot : kmpsGenCatFactor k (Fintype.card State) * (c + 1) ≤ cTot) :
    KMPSCompParamsOk M eS w s' c
      (kmpsGenParams k (Fintype.card State) w.length s' c
        (initCleanCode (k := k) eS w.length s' c M.initial)) B cTot where
  toKMPSCoreParamsOk := kmpsGenParams_coreOk M eS w s' c B hB
  mSteps_eq := rfl
  extraBase_eq := rfl
  extraBase_le_B := by
    have hreg : (kmpsGenParams k (Fintype.card State) w.length s' c 0).extraBase ≤ B := by
      unfold kmpsGenRegBound at hB; dsimp only at hB; omega
    exact hreg
  extraBase_le_cTot := (kmpsGenParams_extraBase_le (k := k) (cardS := Fintype.card State)
    (ic := initCleanCode (k := k) eS w.length s' c M.initial) hlog hs').trans hcTot

/-! ### `kmpsStepComp` mode equations and Euler/bit helpers -/

/-- Exact `kmpsStepComp` equation at `mode = 40`. -/
private theorem kmpsStepComp_mode40 (x : StepInput KMPSState) (h : x.state.head.mode = 40) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 10 },
        tour := { x.state.tour with
          fwd := true, node := 0, dir := true, steps := 0, goal := 2 * x.state.params.kThr,
          loopRet := 41 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 41`. -/
private theorem kmpsStepComp_mode41 (x : StepInput KMPSState) (h : x.state.head.mode = 41) :
    kmpsStepComp x =
      if x.state.tour.steps < 2 * x.state.params.kThr then
        .cont { x.state with head := { x.state.head with mode := 33 } } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 9 },
          tour := { x.state.tour with
            fwd := false, goal := 2 * x.state.params.kThr, steps := 0, loopRet := 42 } }
          .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(41 = 40) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 42`. -/
private theorem kmpsStepComp_mode42 (x : StepInput KMPSState) (h : x.state.head.mode = 42) :
    kmpsStepComp x =
      if x.state.comp.compT + 1 < x.state.params.mSteps then
        .cont { x.state with
          head := { x.state.head with mode := 14 },
          bits := KMPSBits.mk (x.state.params.c + x.state.comp.compT * x.state.params.b)
            (2 * x.state.params.b) 0 0 1 true 43 } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 46 },
          comp := { x.state.comp with actOff := x.state.params.c, inBrute := true } }
          .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(42 = 40) by decide, show ¬(42 = 41) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 43`. -/
private theorem kmpsStepComp_mode43 (x : StepInput KMPSState) (h : x.state.head.mode = 43) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 11 },
        tour := { x.state.tour with
          fwd := true, node := 0, dir := true, steps := 0, cnt := 0,
          goal := x.state.bits.acc, loopRet := 44 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(43 = 40) by decide, show ¬(43 = 41) by decide, show ¬(43 = 42) by decide,
    ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 44`. -/
private theorem kmpsStepComp_mode44 (x : StepInput KMPSState) (h : x.state.head.mode = 44) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 16 },
        bits := KMPSBits.mk (x.state.params.c + (x.state.comp.compT + 1) * x.state.params.b)
          x.state.params.b 0 x.state.tour.node 1 false 45 } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(44 = 40) by decide, show ¬(44 = 41) by decide, show ¬(44 = 42) by decide,
    show ¬(44 = 43) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 45`. -/
private theorem kmpsStepComp_mode45 (x : StepInput KMPSState) (h : x.state.head.mode = 45) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 40 },
        comp := { x.state.comp with compT := x.state.comp.compT + 1 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(45 = 40) by decide, show ¬(45 = 41) by decide, show ¬(45 = 42) by decide,
    show ¬(45 = 43) by decide, show ¬(45 = 44) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 46`. -/
private theorem kmpsStepComp_mode46 (x : StepInput KMPSState) (h : x.state.head.mode = 46) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 10 },
        tour := { x.state.tour with
          fwd := true, node := 0, dir := true, steps := 0, goal := 2 * x.state.params.kThr,
          loopRet := 47 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(46 = 40) by decide, show ¬(46 = 41) by decide, show ¬(46 = 42) by decide,
    show ¬(46 = 43) by decide, show ¬(46 = 44) by decide, show ¬(46 = 45) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 47`. -/
private theorem kmpsStepComp_mode47 (x : StepInput KMPSState) (h : x.state.head.mode = 47) :
    kmpsStepComp x =
      if x.state.tour.steps < 2 * x.state.params.kThr then
        .cont { x.state with head := { x.state.head with mode := 33 } } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 9 },
          tour := { x.state.tour with
            fwd := false, goal := 2 * x.state.params.kThr, steps := 0, loopRet := 48 } }
          .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(47 = 40) by decide, show ¬(47 = 41) by decide, show ¬(47 = 42) by decide,
    show ¬(47 = 43) by decide, show ¬(47 = 44) by decide, show ¬(47 = 45) by decide,
    show ¬(47 = 46) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 48`. -/
private theorem kmpsStepComp_mode48 (x : StepInput KMPSState) (h : x.state.head.mode = 48) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 49 },
        comp := { x.state.comp with brIdx := 0 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(48 = 40) by decide, show ¬(48 = 41) by decide, show ¬(48 = 42) by decide,
    show ¬(48 = 43) by decide, show ¬(48 = 44) by decide, show ¬(48 = 45) by decide,
    show ¬(48 = 46) by decide, show ¬(48 = 47) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 49`. -/
private theorem kmpsStepComp_mode49 (x : StepInput KMPSState) (h : x.state.head.mode = 49) :
    kmpsStepComp x =
      if x.state.comp.brIdx < x.state.params.c then
        .cont { x.state with head := { x.state.head with
          mode := 50, tgtCat := x.state.params.c + x.state.comp.brIdx } } .stay false .stay
      else .halt false := by
  unfold kmpsStepComp
  simp only [h, show ¬(49 = 40) by decide, show ¬(49 = 41) by decide, show ¬(49 = 42) by decide,
    show ¬(49 = 43) by decide, show ¬(49 = 44) by decide, show ¬(49 = 45) by decide,
    show ¬(49 = 46) by decide, show ¬(49 = 47) by decide, show ¬(49 = 48) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 50`. -/
private theorem kmpsStepComp_mode50 (x : StepInput KMPSState) (h : x.state.head.mode = 50) :
    kmpsStepComp x =
      if x.catSym.getD false then
        .cont { x.state with
          head := { x.state.head with mode := 49 },
          comp := { x.state.comp with brIdx := x.state.comp.brIdx + 1 } } .stay true .stay
      else .cont { x.state with head := { x.state.head with mode := 46 } } .stay true .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(50 = 40) by decide, show ¬(50 = 41) by decide, show ¬(50 = 42) by decide,
    show ¬(50 = 43) by decide, show ¬(50 = 44) by decide, show ¬(50 = 45) by decide,
    show ¬(50 = 46) by decide, show ¬(50 = 47) by decide, show ¬(50 = 48) by decide,
    show ¬(50 = 49) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 51`. -/
private theorem kmpsStepComp_mode51 (x : StepInput KMPSState) (h : x.state.head.mode = 51) :
    kmpsStepComp x =
      if x.state.comp.inBrute then
        .cont { x.state with
          head := { x.state.head with mode := 52 },
          comp := { x.state.comp with brIdx := 0 } } .stay false .stay
      else .cont { x.state with head := { x.state.head with mode := 54 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(51 = 40) by decide, show ¬(51 = 41) by decide, show ¬(51 = 42) by decide,
    show ¬(51 = 43) by decide, show ¬(51 = 44) by decide, show ¬(51 = 45) by decide,
    show ¬(51 = 46) by decide, show ¬(51 = 47) by decide, show ¬(51 = 48) by decide,
    show ¬(51 = 49) by decide, show ¬(51 = 50) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 52`. -/
private theorem kmpsStepComp_mode52 (x : StepInput KMPSState) (h : x.state.head.mode = 52) :
    kmpsStepComp x =
      if x.state.comp.brIdx < x.state.params.c then
        .cont { x.state with head := { x.state.head with
          mode := 53, tgtCat := x.state.params.c + x.state.comp.brIdx } } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 54 },
          comp := { x.state.comp with actOff := 0, inBrute := false } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(52 = 40) by decide, show ¬(52 = 41) by decide, show ¬(52 = 42) by decide,
    show ¬(52 = 43) by decide, show ¬(52 = 44) by decide, show ¬(52 = 45) by decide,
    show ¬(52 = 46) by decide, show ¬(52 = 47) by decide, show ¬(52 = 48) by decide,
    show ¬(52 = 49) by decide, show ¬(52 = 50) by decide, show ¬(52 = 51) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 53`. -/
private theorem kmpsStepComp_mode53 (x : StepInput KMPSState) (h : x.state.head.mode = 53) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 52 },
        comp := { x.state.comp with brIdx := x.state.comp.brIdx + 1 } }
        .stay (x.catSym.getD false) .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(53 = 40) by decide, show ¬(53 = 41) by decide, show ¬(53 = 42) by decide,
    show ¬(53 = 43) by decide, show ¬(53 = 44) by decide, show ¬(53 = 45) by decide,
    show ¬(53 = 46) by decide, show ¬(53 = 47) by decide, show ¬(53 = 48) by decide,
    show ¬(53 = 49) by decide, show ¬(53 = 50) by decide, show ¬(53 = 51) by decide,
    show ¬(53 = 52) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 54`. -/
theorem kmpsStepComp_mode54 (x : StepInput KMPSState) (h : x.state.head.mode = 54) :
    kmpsStepComp x =
      if x.state.comp.compT = 0 then .halt x.state.comp.ans
      else
        let t' := x.state.comp.compT - 1
        .cont { x.state with
          head := { x.state.head with mode := 14 },
          comp := { x.state.comp with compT := t' },
          bits := KMPSBits.mk (x.state.params.c + (t' + 1) * x.state.params.b)
            x.state.params.b 0 0 1 true 55 } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(54 = 40) by decide, show ¬(54 = 41) by decide, show ¬(54 = 42) by decide,
    show ¬(54 = 43) by decide, show ¬(54 = 44) by decide, show ¬(54 = 45) by decide,
    show ¬(54 = 46) by decide, show ¬(54 = 47) by decide, show ¬(54 = 48) by decide,
    show ¬(54 = 49) by decide, show ¬(54 = 50) by decide, show ¬(54 = 51) by decide,
    show ¬(54 = 52) by decide, show ¬(54 = 53) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 55`. -/
private theorem kmpsStepComp_mode55 (x : StepInput KMPSState) (h : x.state.head.mode = 55) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 13 },
        tour := { x.state.tour with
          fwd := false, node := x.state.bits.acc, dir := true, steps := 0, cnt := 0,
          goal := 2 * x.state.params.kThr, loopRet := 56 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(55 = 40) by decide, show ¬(55 = 41) by decide, show ¬(55 = 42) by decide,
    show ¬(55 = 43) by decide, show ¬(55 = 44) by decide, show ¬(55 = 45) by decide,
    show ¬(55 = 46) by decide, show ¬(55 = 47) by decide, show ¬(55 = 48) by decide,
    show ¬(55 = 49) by decide, show ¬(55 = 50) by decide, show ¬(55 = 51) by decide,
    show ¬(55 = 52) by decide, show ¬(55 = 53) by decide, show ¬(55 = 54) by decide, ↓reduceIte]

/-- Exact `kmpsStepComp` equation at `mode = 56`. -/
private theorem kmpsStepComp_mode56 (x : StepInput KMPSState) (h : x.state.head.mode = 56) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 16 },
        bits := KMPSBits.mk (x.state.params.c + x.state.comp.compT * x.state.params.b)
          (2 * x.state.params.b) 0 x.state.tour.cnt 1 false 54 } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(56 = 40) by decide, show ¬(56 = 41) by decide, show ¬(56 = 42) by decide,
    show ¬(56 = 43) by decide, show ¬(56 = 44) by decide, show ¬(56 = 45) by decide,
    show ¬(56 = 46) by decide, show ¬(56 = 47) by decide, show ¬(56 = 48) by decide,
    show ¬(56 = 49) by decide, show ¬(56 = 50) by decide, show ¬(56 = 51) by decide,
    show ¬(56 = 52) by decide, show ¬(56 = 53) by decide, show ¬(56 = 54) by decide,
    show ¬(56 = 55) by decide, ↓reduceIte]

/-- Backward Euler-tour return to a root-entering edge inside `treeFinset σ` recovers
`((none, σ), true)`. -/
private theorem tourPrev_eq_root_of_isNone_and_dir {W c : ℕ} (F : LocalCatForest W c)
    {σ : Fin c → Bool} {t s : ℕ}
    (hnone : LocalCatForest.tourCode (F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true))) = none)
    (hdir : (F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true))).2 = true) :
    F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true)) = ((none, σ), true) := by
  let x₀ : LocalCatForest.Vertex W c × Bool := ((none, σ), true)
  let N := 2 * (F.treeFinset σ).card
  have hNpos : 0 < N := by
    have := Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩; omega
  have hper : ∀ q r : ℕ, F.tourNext^[q * N + r] x₀ = F.tourNext^[r] x₀ := fun q => by
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show (q + 1) * N + r = (q * N + r) + N by ring, Function.iterate_add_apply,
        (F.tourNext_tree_spec σ).1, ih r]
  have hmod : ∀ m : ℕ, F.tourNext^[m] x₀ = F.tourNext^[m % N] x₀ := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m N, mul_comm N (m / N)]
    exact hper (m / N) (m % N)
  have hle : s ≤ s * N + t := (Nat.le_mul_of_pos_right s hNpos).trans (Nat.le_add_right _ _)
  have hshift : F.tourPrev^[s] (F.tourNext^[t] x₀) = F.tourNext^[s * N + t - s] x₀ := by
    conv_lhs =>
      rw [← hper s t, show s * N + t = s + (s * N + t - s) by omega,
        Function.iterate_add_apply, F.tourPrev_iterate_tourNext]
  rw [hshift, hmod] at hnone hdir ⊢
  have hrem0 : (s * N + t - s) % N = 0 := by
    by_contra hne
    exact F.tourNext_ne_root_true (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hNpos) ⟨hnone, hdir⟩
  rw [hrem0, Function.iterate_zero_apply]

/-- Round-trip of `encodeCatTape` on `catalyticTape (List.ofFn σ)`. -/
@[simp, scoped grind =]
theorem encodeCatTape_catalyticTape_ofFn {c : ℕ} (σ : Fin c → Bool) :
    encodeCatTape c (catalyticTape (List.ofFn σ)) = σ := by
  funext i
  simp [encodeCatTape, catalyticTape, i.isLt]

/-- Recover a bounded integer from its little-endian bit slice in `cat`. -/
private theorem readBitsVal_of_bits_eq {cat : List Bool} {off len x : ℕ} (hx : x < 2 ^ len)
    (hget : ∀ i < len, cat.getD (off + i) false = x.testBit i) :
    readBitsVal cat off len = x := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_readBitsVal]
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]
    exact hget i hi
  · simp only [hi, ↓reduceIte]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Extract root return and rank match from `reaches_unwindBounded_gen` output and `boundedRank`. -/
theorem unwindBounded_of_rank {W c : ℕ} (F : LocalCatForest W c) {σ : Fin c → Bool}
    {K T s cnt r : ℕ} {x : LocalCatForest.Vertex W c × Bool}
    (hT : F.tourNext^[T] ((none, σ), true) = x) (hd : x.2 = true)
    (hbr : boundedRank F K x.1 = some r)
    (hbrU : (if (LocalCatForest.tourCode (F.tourPrev^[s] x)).isNone && (F.tourPrev^[s] x).2
      then some cnt else none) = boundedRankAux F (2 * K) x 0) :
    LocalCatForest.tourCode (F.tourPrev^[s] x) = none ∧ (F.tourPrev^[s] x).2 = true ∧
      cnt = r ∧ F.tourPrev^[s] x = ((none, σ), true) := by
  have hbr' : (if (LocalCatForest.tourCode (F.tourPrev^[s] x)).isNone && (F.tourPrev^[s] x).2
      then some cnt else none) = some r := by
    rw [← hbr]; unfold boundedRank; rw [show (x.1, true) = x from Prod.ext rfl hd.symm]; exact hbrU
  have hnone : LocalCatForest.tourCode (F.tourPrev^[s] x) = none := by
    cases h : LocalCatForest.tourCode (F.tourPrev^[s] x) <;> simp [h] at hbr' ⊢
  have hdir : (F.tourPrev^[s] x).2 = true := by
    cases h : (F.tourPrev^[s] x).2 <;> simp [h] at hbr' ⊢
  have hcnt : cnt = r := by simpa [hnone, hdir] using hbr'
  have heq : F.tourPrev^[s] x = ((none, σ), true) := by
    rw [← hT] at hnone hdir ⊢
    exact tourPrev_eq_root_of_isNone_and_dir F hnone hdir
  exact ⟨hnone, hdir, hcnt, heq⟩

/-- A bit-slice update starting at `off ≥ c` leaves the prefix slice `catSlice _ 0 c` unchanged. -/
private theorem catSlice_eq_of_disjoint_getD {cat cat' : List Bool} {c off len cTot : ℕ}
    {f : ℕ → Bool} (hc : c ≤ cTot) (hdisj : c ≤ off)
    (hget : ∀ j < cTot, cat'.getD j false =
      if off ≤ j ∧ j < off + len then f j else cat.getD j false) :
    catSlice cat' 0 c = catSlice cat 0 c := by
  funext i
  dsimp only [catSlice]
  rw [zero_add, hget i.val (lt_of_lt_of_le i.isLt hc), ite_eq_right (by have := i.isLt; omega)]

/-! ### Generalized compress-or-compute engine (`modes 40..56`, pure `KMPSGenReaches`) -/

private theorem reaches_align_comp_noflip_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h40 : 40 ≤ st.head.mode) (h54 : st.head.mode = 54 → 0 < st.comp.compT)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepComp
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn := by rfl)
    (hcat' : st'.head.catPos = st.head.tgtCat := by rfl) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip_gen hcomp.toIsKMPSCoreMachine (by omega) hB hcat htgtCat
    ((hcomp.comp_eq _ h40 h54 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_comp_noflip_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h40 : 40 ≤ st.head.mode) (h54 : st.head.mode = 54 → 0 < st.comp.compT)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepComp
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos := by rfl)
    (hcat' : st'.head.catPos = st.head.catPos := by rfl) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_noflip_gen mach ((hcomp.comp_eq _ h40 h54 hi hc).trans hstep) hB hcat hin' hcat'

/-- Aligned state after a size-test / walk-back branch with updated mode, heads, and tour. -/
private abbrev compBranchState (st : KMPSState) (mode inP catP : ℕ) (tr : KMPSTour) : KMPSState :=
  { st with
    head := { st.head with
      mode := mode, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP },
    tour := tr }

private theorem reaches_zeroPrefix_loop_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot mLoop mFlip N : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot) (hmode : st.head.mode = mLoop)
    (hmLoop : 40 ≤ mLoop) (hmFlip : 40 ≤ mFlip) (hmLoop54 : mLoop ≠ 54) (hmFlip54 : mFlip ≠ 54)
    (hmLoop64 : mLoop ≤ 64) (hmFlip64 : mFlip ≤ 64) (hidx0 : st.comp.brIdx = 0) (hN : N ≤ c)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2)
    (htgtIn : st.head.tgtIn < w.length + 2) (hcat : st.head.catPos ≤ cTot)
    (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep1 : ∀ (r : ℕ) (catR : List Bool) (tcR : ℕ), r < N →
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
          comp := { st.comp with brIdx := r } }
      kmpsStepComp ⟨stR, inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape catR (tcR : ℤ)⟩ =
        .cont { stR with head := { stR.head with mode := mFlip, tgtCat := c + r } }
          .stay false .stay)
    (hstep2 : ∀ (r : ℕ) (catR : List Bool), r < N → catR.length = cTot →
      (∀ j < cTot, catR.getD j false =
        if c ≤ j ∧ j < c + r then false else cat.getD j false) →
      let addr := c + r
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := mFlip, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          comp := { st.comp with brIdx := r } }
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          comp := { st.comp with brIdx := r + 1 } }
      kmpsStepComp ⟨stR, inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape catR (addr : ℤ)⟩ =
        .cont stNext .stay (catR.getD addr false) .stay) :
    ∀ r ≤ N,
      ∃ (catR : List Bool) (tcR : ℕ),
        catR.length = cTot ∧ tcR ≤ cTot ∧
        (∀ j < cTot, catR.getD j false = if c ≤ j ∧ j < c + r then false else cat.getD j false) ∧
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
            comp := { st.comp with brIdx := r } }
        KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stR htgtIn catR) ∧
          stR.Bounded B := by
  obtain ⟨_, _, hcB, _, h2c, _, _⟩ := hp.derived
  obtain ⟨hc1, hc2, _⟩ := hB.comp_le
  have h64 := hp.sixtyfour_le_B
  have hexB := hp.extraBase_le_B
  have hexC := hp.extraBase_le_cTot
  intro r
  induction r with
  | zero =>
    intro _
    have hal := reaches_align_gen hcomp.toIsKMPSCoreMachine st cat (by omega) hB hin htgtIn hcat
      htgtCat
    have hstEq :
        { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := st.head.tgtCat,
            tgtCat := st.head.tgtCat },
          comp := { st.comp with brIdx := 0 } } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
      dsimp only at hmode hidx0; subst hmode; subst hidx0; rfl
    exact ⟨cat, st.head.tgtCat, hlenCat, htgtCat,
      fun j _ => by rw [ite_eq_right (by omega)], by simpa only [← hstEq] using hal,
      hstEq ▸ hB.with_head_align⟩
  | succ r ih =>
    intro hr
    obtain ⟨catR, tcR, hlenR, htcR, hgetR, hreachR, hBR⟩ := ih (by omega)
    let stR : KMPSState :=
      { st with
        head := { st.head with
          mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
        comp := { st.comp with brIdx := r } }
    let addr := c + r
    have haddr_lt : addr < cTot := by dsimp only [addr]; omega
    have haddrB : addr ≤ B := by dsimp only [addr]; omega
    let fl := catR.getD addr false
    let cat' := if fl then flipBitList catR addr else catR
    let stNext : KMPSState :=
      { st with
        head := { st.head with
          mode := mLoop, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
        comp := { st.comp with brIdx := r + 1 } }
    have hrStep := reaches_seekCat_step_gen hcomp.toIsKMPSCoreMachine (m2 := mFlip) (addr := addr)
      (st := stR) (st' := stNext) (hin := htgtIn) (htgtIn := htgtIn) (cat := catR) (fl := fl)
      (by dsimp only [stR]; omega) (by omega) (hmFlip64.trans h64) hBR htcR htcR haddr_lt.le
      haddrB
      ((hcomp.comp_eq _ (by dsimp only [stR]; omega) (fun h => absurd h hmLoop54) rfl rfl).trans
        (hstep1 r catR tcR (by omega)))
      ((hcomp.comp_eq _ (by dsimp only; omega) (fun h => absurd h hmFlip54) rfl rfl).trans
        (hstep2 r catR (by omega) hlenR hgetR)) rfl rfl
    obtain ⟨_, _, htiB, _, _⟩ := hBR.head_le
    have hBNext : stNext.Bounded B :=
      (hBR.with_head (hmLoop64.trans h64) htiB htiB haddrB haddrB).with_comp hc1 hc2 (by omega)
    refine ⟨cat', addr, by rw [length_ite_flipBitList, hlenR], haddr_lt.le, fun j hj => ?_,
      hreachR.trans hrStep, hBNext⟩
    rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
    by_cases hja : j = addr
    · subst hja
      have hinR : c ≤ addr ∧ addr < c + (r + 1) := by dsimp only [addr]; omega
      simp only [fl, Bool.xor_self, hinR, and_self, ↓reduceIte]
    · rw [ite_eq_right hja, hgetR j hj]
      have : (c ≤ j ∧ j < c + r) ↔ (c ≤ j ∧ j < c + (r + 1)) := by dsimp only [addr] at hja; omega
      simp [this]

private theorem reaches_clearSlice_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot) (hmode : st.head.mode = 52)
    (hidx0 : st.comp.brIdx = 0) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (cat' : List Bool) (tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ j < cTot, cat'.getD j false = if c ≤ j ∧ j < 2 * c then false else cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 54, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          comp := { st.comp with actOff := 0, brIdx := c, inBrute := false } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  obtain ⟨_, _, hcB, _, h2c, _, _⟩ := hp.derived
  obtain ⟨hc1, _, _⟩ := hB.comp_le
  have h64 := hp.sixtyfour_le_B
  have hpc := hp.c_eq
  have hexC := hp.extraBase_le_cTot
  obtain ⟨cat', tc', hlen', htc', hget', hreach', hB'⟩ :=
    reaches_zeroPrefix_loop_gen hcomp (mLoop := 52) (mFlip := 53) (N := c) st cat hlenCat hp
      hmode (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hidx0 le_rfl
      hB hin htgtIn hcat htgtCat
      (fun r _ _ hr => by
        dsimp only; rw [kmpsStepComp_mode52 _ rfl]; simp only [hpc, hr, ↓reduceIte])
      (fun r catR hr hlenR _ => by
        dsimp only; rw [kmpsStepComp_mode53 _ rfl]
        have hlt : c + r < catR.length := by omega
        simp only [catalyticTape_at_nat hlt, Option.getD_some])
      c le_rfl
  let stEnd : KMPSState :=
    { st with
      head := { st.head with mode := 52, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
      comp := { st.comp with brIdx := c } }
  let stOut : KMPSState :=
    { stEnd with
      head := { stEnd.head with mode := 54 },
      comp := { stEnd.comp with actOff := 0, inBrute := false } }
  have hrEnd := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := stEnd) (st' := stOut)
    (hin := htgtIn) (cat := cat') (by dsimp only [stEnd]; omega)
    (fun h => by simp [stEnd] at h) rfl rfl
    (by rw [kmpsStepComp_mode52 _ rfl]; simp only [stEnd, stOut, hpc, lt_irrefl, ↓reduceIte])
    hB' htc'
  exact ⟨cat', tc', hlen', htc', fun j hj => by rw [hget' j hj, two_mul], hreach'.trans hrEnd,
    (hB'.with_head_mode ((by decide : 54 ≤ 64).trans h64)).with_comp hc1 (Nat.zero_le _) hcB⟩

private theorem exists_zero_bit_of_succ_lt {c m : ℕ} (hm : m + 1 < 2 ^ c) :
    ∃ z < c, m.testBit z = false := by
  by_contra hall
  push Not at hall
  have hmod : m % 2 ^ c = 2 ^ c - 1 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < c
    · simp [hj, Bool.eq_true_of_not_eq_false (hall j hj)]
    · simp [hj]
  have := Nat.mod_le m (2 ^ c)
  omega

/-- Binary incrementer on the brute-force candidate slice `[c .. 2 * c)`
(`modes 48 → 49 → 50 → 46`). -/
private theorem reaches_incBrute_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot m : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot) (hmode : st.head.mode = 48)
    (hm : m + 1 < 2 ^ c) (hbits : ∀ i : Fin c, cat.getD (c + i.val) false = m.testBit i.val)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2)
    (htgtIn : st.head.tgtIn < w.length + 2) (hcat : st.head.catPos ≤ cTot)
    (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (cat' : List Bool) (tc' brIdx' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ i : Fin c, cat'.getD (c + i.val) false = (m + 1).testBit i.val) ∧
      (∀ j < cTot, (j < c ∨ 2 * c ≤ j) → cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 46, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          comp := { st.comp with brIdx := brIdx' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  obtain ⟨_, _, _, _, h2c, _, _⟩ := hp.derived
  obtain ⟨hc1, hc2, _⟩ := hB.comp_le
  have h64 := hp.sixtyfour_le_B
  have hpc := hp.c_eq
  have hexB := hp.extraBase_le_B
  have hexC := hp.extraBase_le_cTot
  have hzero := exists_zero_bit_of_succ_lt hm
  let z0 := Nat.find hzero
  have hz0_lt : z0 < c := (Nat.find_spec hzero).1
  have hz0_false : m.testBit z0 = false := (Nat.find_spec hzero).2
  have hz0_ones : ∀ j < z0, m.testBit j = true := fun j hj =>
    Bool.eq_true_of_not_eq_false fun hf => Nat.find_min hzero hj ⟨hj.trans hz0_lt, hf⟩
  let st49 : KMPSState :=
    { st with
      head := { st.head with mode := 49, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      comp := { st.comp with brIdx := 0 } }
  have hr48 := reaches_align_comp_noflip_gen hcomp (w := w) (st := st) (st' := st49) (hin := hin)
    (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by rw [kmpsStepComp_mode48 _ hmode])
  have hB49 : st49.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 49 ≤ 64).trans h64)).with_comp hc1 hc2
      (Nat.zero_le _)
  obtain ⟨catZ, tcZ, hlenZ, htcZ, hgetZ, hreachZ, hBZ⟩ :=
    reaches_zeroPrefix_loop_gen hcomp (mLoop := 49) (mFlip := 50) (N := z0) st49 cat hlenCat hp
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hz0_lt.le
      hB49 htgtIn htgtIn htgtCat htgtCat
      (fun r _ _ hr => by
        dsimp only
        rw [kmpsStepComp_mode49 _ rfl]
        simp only [st49, hpc, show r < c by omega, ↓reduceIte])
      (fun r catR hr hlenR hgetR => by
        dsimp only
        rw [kmpsStepComp_mode50 _ rfl]
        have hlt : c + r < cTot := by omega
        have hbit1 : catR.getD (c + r) false = true := by
          rw [hgetR (c + r) hlt, ite_eq_right (by omega), hbits ⟨r, hr.trans hz0_lt⟩]
          exact hz0_ones r hr
        simp only [st49, catalyticTape_at_nat (hlenR.symm ▸ hlt), Option.getD_some, hbit1,
          ↓reduceIte])
      z0 le_rfl
  let stZ : KMPSState :=
    { st49 with
      head := { st49.head with catPos := tcZ, tgtCat := tcZ },
      comp := { st49.comp with brIdx := z0 } }
  let addrZ := c + z0
  have haddrZ_lt : addrZ < cTot := by dsimp only [addrZ]; omega
  have haddrZB : addrZ ≤ B := by dsimp only [addrZ]; omega
  have hbit0 : catZ.getD addrZ false = false := by
    rw [hgetZ addrZ haddrZ_lt]
    dsimp only [addrZ]
    rw [ite_eq_right (by omega), hbits ⟨z0, hz0_lt⟩]
    exact hz0_false
  let stOut : KMPSState :=
    { stZ with head := { stZ.head with mode := 46, catPos := addrZ, tgtCat := addrZ } }
  have hr49_50 := reaches_seekCat_step_gen hcomp.toIsKMPSCoreMachine (m2 := 50) (addr := addrZ)
    (st := stZ) (st' := stOut) (hin := htgtIn) (htgtIn := htgtIn) (cat := catZ) (fl := true)
    (by dsimp only [stZ, st49]; omega) (by decide) ((by decide : 50 ≤ 64).trans h64)
    hBZ htcZ htcZ haddrZ_lt.le haddrZB
    ((hcomp.comp_eq _ (by dsimp only [stZ, st49]; omega) (by simp [stZ, st49]) rfl rfl).trans
      (by
        rw [kmpsStepComp_mode49 _ rfl]
        simp only [stZ, st49, hpc, hz0_lt, addrZ, ↓reduceIte]))
    ((hcomp.comp_eq _ (show 40 ≤ 50 by decide) (fun h => by simp at h) rfl rfl).trans
      (by
        rw [kmpsStepComp_mode50 _ rfl]
        simp only [stZ, st49, stOut, catalyticTape_at_nat (hlenZ.symm ▸ haddrZ_lt),
          Option.getD_some, hbit0, Bool.false_eq_true, ↓reduceIte])) rfl rfl
  obtain ⟨_, _, htiB, _, _⟩ := hBZ.head_le
  refine ⟨flipBitList catZ addrZ, addrZ, z0, by simp [hlenZ], haddrZ_lt.le,
    fun i => ?_, fun j hj hout => ?_,
    (hr48.trans hreachZ).trans (by simpa only [↓reduceIte] using hr49_50),
    hBZ.with_head ((by decide : 46 ≤ 64).trans h64) htiB htiB haddrZB haddrZB⟩
  · rw [getD_flipBitList (hlenZ.symm ▸ haddrZ_lt),
      Nat.testBit_add_one_of_lowest hz0_false hz0_ones i.val]
    by_cases hiz : i.val = z0
    · rw [ite_eq_left (by dsimp only [addrZ]; omega), ite_eq_left (by omega), hbit0, hiz, hz0_false]
    · rw [ite_eq_right (by dsimp only [addrZ]; omega), hgetZ (c + i.val) (by omega)]
      by_cases hlt : i.val < z0
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), hz0_ones i.val hlt]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hbits i]
  · rw [getD_flipBitList (hlenZ.symm ▸ haddrZ_lt), ite_eq_right (by dsimp only [addrZ]; omega),
      hgetZ j hj, ite_eq_right (by omega)]

private theorem reaches_compSizeTest_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot)
    (hmode : st.head.mode = 40 ∨ st.head.mode = 46)
    (hoff : st.comp.actOff + c ≤ st.params.extraBase) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let F := ptmForest M eS w s c
    let σ := catSlice cat st.comp.actOff c
    let T1 := min (2 * (F.treeFinset σ).card) (2 * st.params.kThr)
    let x1 := F.tourNext^[T1] ((none, σ), true)
    ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 ret1 : ℕ) (scanU1 : Bool) (hin1 : in1 < w.length + 2),
      cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      catSlice cat1 st.comp.actOff c = LocalCatForest.tourTape x1 ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat1.getD j false = cat.getD j false) ∧
      ((F.treeFinset σ).card < st.params.kThr → cat1 = cat) ∧
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := st.head.mode + 1, inPos := in1, tgtIn := in1,
            catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st.tour with
            fwd := true, node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
            scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := T1,
            goal := 2 * st.params.kThr, loopRet := st.head.mode + 1 } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stNext hin1 cat1) ∧
        stNext.Bounded B := by
  intro F σ T1 x1
  have h64 := hp.sixtyfour_le_B
  let st10 : KMPSState :=
    { st with
      head := { st.head with mode := 10, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      tour := { st.tour with
        fwd := true, node := 0, dir := true, steps := 0, goal := 2 * st.params.kThr,
        loopRet := st.head.mode + 1 } }
  have hr40 := reaches_align_comp_noflip_gen hcomp (w := w) (st := st) (st' := st10) (hin := hin)
    (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rcases hmode with hm | hm
      · rw [kmpsStepComp_mode40 _ hm]; simp only [st10, hm]
      · rw [kmpsStepComp_mode46 _ hm]; simp only [st10, hm])
  obtain ⟨_, htsi, htr, _, htc2, _, _⟩ := hB.tour_le
  have hB10 : st10.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 10 ≤ 64).trans h64)).with_tour
      (Nat.zero_le _) htsi htr (Nat.zero_le _) htc2 hp.two_kThr_le_B (by omega)
  obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hrest1, hreach10, hB1⟩ :=
    reaches_sizeTest_gen hcomp.toIsKMPSCoreMachine st10 cat hlenCat hp.toKMPSCoreParamsOk
      rfl rfl rfl rfl rfl rfl (hoff.trans hp.extraBase_le_B) (hoff.trans hp.extraBase_le_cTot)
      hB10 htgtIn htgtIn htgtCat htgtCat
  exact ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1, hrest1,
    hr40.trans hreach10, hB1⟩

private theorem reaches_compWalkBack_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat cat1 : List Bool)
    (hlenCat : cat.length = cTot) (hlen1 : cat1.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot)
    (hmode : st.head.mode = 41 ∨ st.head.mode = 47)
    (hoff : st.comp.actOff + c ≤ st.params.extraBase)
    (hsteps : st.tour.steps = 2 * st.params.kThr)
    (hnode : st.tour.node = valOf (LocalCatForest.tourCode
      ((ptmForest M eS w s c).tourNext^[2 * st.params.kThr]
        ((none, catSlice cat st.comp.actOff c), true))))
    (hdir : st.tour.dir = ((ptmForest M eS w s c).tourNext^[2 * st.params.kThr]
      ((none, catSlice cat st.comp.actOff c), true)).2)
    (hslice1 : catSlice cat1 st.comp.actOff c = LocalCatForest.tourTape
      ((ptmForest M eS w s c).tourNext^[2 * st.params.kThr]
        ((none, catSlice cat st.comp.actOff c), true)))
    (hout1 : ∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
      cat1.getD j false = cat.getD j false)
    (hB1 : st.Bounded B) (hin1 : st.head.inPos < w.length + 2)
    (hieq : st.head.inPos = st.head.tgtIn) (hcat1 : st.head.catPos ≤ cTot)
    (hceq : st.head.catPos = st.head.tgtCat) :
    ∃ (in2 cat2Pos : ℕ) (tr2 : KMPSTour) (hin2 : in2 < w.length + 2),
      cat2Pos ≤ cTot ∧
      let stNext := compBranchState st (st.head.mode + 1) in2 cat2Pos tr2
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin1 cat1) (kmpsCfg w stNext hin2 cat) ∧
        stNext.Bounded B := by
  let W := ptmWCard k (Fintype.card State) w.length s c
  let F := ptmForest M eS w s c
  let σ := catSlice cat st.comp.actOff c
  let x1 := F.tourNext^[2 * st.params.kThr] ((none, σ), true)
  have h64 := hp.sixtyfour_le_B
  let st9 : KMPSState :=
    { st with
      head := { st.head with mode := 9 },
      tour := { st.tour with
        fwd := false, goal := 2 * st.params.kThr, steps := 0, loopRet := st.head.mode + 1 } }
  have hrStep := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st) (st' := st9) (hin := hin1)
    (cat := cat1) (by omega) (by omega) hieq hceq
    (by
      rcases hmode with hm | hm
      · rw [kmpsStepComp_mode41 _ hm]; simp only [st9, hm, hsteps, lt_irrefl, ↓reduceIte]
      · rw [kmpsStepComp_mode47 _ hm]; simp only [st9, hm, hsteps, lt_irrefl, ↓reduceIte])
    hB1 hcat1
  obtain ⟨htn1, htsi1, htr1, _, htc1, _, _⟩ := hB1.tour_le
  have hB9 : st9.Bounded B :=
    (hB1.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour htn1 htsi1 htr1
      (Nat.zero_le _) htc1 hp.two_kThr_le_B (by omega)
  have hnode9 : st9.tour.node ≤ st9.params.wCard := by
    rw [show st9.params.wCard = W from hp.wCard_eq]
    dsimp only [st9]; rw [hnode]; exact valOf_le (LocalCatForest.tourCode x1)
  obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
    hreach9, hB2⟩ :=
    reaches_tourWalkN_gen hcomp.toIsKMPSCoreMachine st9 cat1 hlen1 hp.toKMPSCoreParamsOk
      rfl hnode9 (Nat.zero_le _) (hoff.trans hp.extraBase_le_B) (hoff.trans hp.extraBase_le_cTot)
      hB9 hin1 (hieq ▸ hin1) hcat1 (hceq ▸ hcat1)
  have hst9x : ((nodeOf W st9.tour.node (le_of_le_of_eq hnode9 hp.wCard_eq),
      catSlice cat1 st9.comp.actOff c), st9.tour.dir) = x1 :=
    Prod.ext (Prod.ext (by simp only [st9, x1, F, σ, hnode, LocalCatForest.tourCode, nodeOf_valOf])
      hslice1) hdir
  have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen2
    (by
      dsimp only [st9, W, F, σ] at hst9x hslice2 ⊢
      simp only [Nat.sub_zero, Bool.false_eq_true, ↓reduceIte] at hslice2
      rw [hst9x, F.tourPrev_iterate_tourNext] at hslice2
      exact hslice2)
    (fun j hj hout => (hout2 j hj hout).trans (hout1 j hj hout))
  exact ⟨in2, cat2Pos, _, hin2, hcat2,
    hrStep.trans (by
      simpa only [st9, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hst9x, hcat2_eq] using
        hreach9),
    by simpa only [st9, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hst9x] using hB2⟩

private theorem reaches_compTest_branch_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot)
    (hmode : st.head.mode = 40 ∨ st.head.mode = 46)
    (hoff : st.comp.actOff + c ≤ st.params.extraBase) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let F := ptmForest M eS w s c
    let σ := catSlice cat st.comp.actOff c
    ((F.treeFinset σ).card < st.params.kThr ∧
      ∃ (in1 cat1Pos : ℕ) (tr1 : KMPSTour) (hin1 : in1 < w.length + 2),
        cat1Pos ≤ cTot ∧ tr1.steps < 2 * st.params.kThr ∧
        let st1 := compBranchState st (st.head.mode + 1) in1 cat1Pos tr1
        KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 hin1 cat) ∧
          st1.Bounded B) ∨
    (st.params.kThr ≤ (F.treeFinset σ).card ∧
      ∃ (in2 cat2Pos : ℕ) (tr2 : KMPSTour) (hin2 : in2 < w.length + 2),
        cat2Pos ≤ cTot ∧
        let st2 := compBranchState st (st.head.mode + 2) in2 cat2Pos tr2
        KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st2 hin2 cat) ∧
          st2.Bounded B) := by
  intro F σ
  obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hrest1, hreachT, hB1⟩ :=
    reaches_compSizeTest_gen hcomp st cat hlenCat hp hmode hoff hB hin htgtIn hcat htgtCat
  let T1 := min (2 * (F.treeFinset σ).card) (2 * st.params.kThr)
  let stMid : KMPSState :=
    { st with
      head := { st.head with
        mode := st.head.mode + 1, inPos := in1, tgtIn := in1,
        catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st.tour with
        fwd := true,
        node := valOf (LocalCatForest.tourCode (F.tourNext^[T1] ((none, σ), true))),
        dir := (F.tourNext^[T1] ((none, σ), true)).2, scanUp := scanU1, scanIdx := scanI1,
        ret := ret1, steps := T1, goal := 2 * st.params.kThr, loopRet := st.head.mode + 1 } }
  by_cases hsm : (F.treeFinset σ).card < st.params.kThr
  · exact Or.inl ⟨hsm, in1, cat1Pos, stMid.tour, hin1, hcat1, by dsimp only [stMid, T1]; omega,
      by rw [hrest1 hsm] at hreachT; exact hreachT, hB1⟩
  · have hT1_eq : T1 = 2 * st.params.kThr := by dsimp only [T1]; omega
    obtain ⟨in2, cat2Pos, tr2, hin2, hcat2, hreachBack, hB2⟩ :=
      reaches_compWalkBack_gen hcomp stMid cat cat1 hlenCat hlen1 hp
        (hmode.imp (fun h => by dsimp only [stMid]; omega) (fun h => by dsimp only [stMid]; omega))
        hoff hT1_eq (by dsimp only [stMid, σ]; rw [hT1_eq]) (by dsimp only [stMid, σ]; rw [hT1_eq])
        (by dsimp only [stMid]; dsimp only [T1, σ] at hT1_eq; rwa [hT1_eq] at hslice1)
        hout1 hB1 hin1 rfl hcat1 rfl
    exact Or.inr ⟨by omega, in2, cat2Pos, tr2, hin2, hcat2, hreachT.trans hreachBack, hB2⟩

/-- Shared bit-slice read-and-load phase (`modeStart → 14 → retMode → tourMode`) reused by both
compression push (`42 → 14 → 43 → 11`) and compression pop (`54 → 14 → 55 → 13`). -/
private theorem reaches_compReadBitsToTour {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot off len val retMode tourMode : ℕ}
    (st0 : KMPSState) (comp' : KMPSComp) (tour' : KMPSTour)
    (cat : List Bool) (hlenCat : cat.length = cTot)
    (hm0 : 40 ≤ st0.head.mode) (hm0_ne54 : st0.head.mode = 54 → st0.comp.compT ≠ 0)
    (hieq : st0.head.inPos = st0.head.tgtIn) (hceq : st0.head.catPos = st0.head.tgtCat)
    (hin0 : st0.head.inPos < w.length + 2) (hcat0 : st0.head.catPos ≤ cTot)
    (hstep0 : kmpsStepComp ⟨st0, inputSymAt w ⟨st0.head.inPos, hin0⟩,
      catalyticTape cat (st0.head.catPos : ℤ)⟩ =
      .cont
        { st0 with
          head := { st0.head with mode := 14 }, comp := comp',
          bits := KMPSBits.mk off len 0 0 1 true retMode } .stay false .stay)
    (hret40 : 40 ≤ retMode) (hret_ne54 : retMode ≠ 54) (hretB : retMode ≤ 64)
    (htourB : tourMode ≤ 64)
    (hendC : off + len ≤ cTot) (hendB : off + len ≤ B) (h2lenB : 2 ^ len ≤ B)
    (hval : readBitsVal cat off len = val) (h64 : 64 ≤ B) (hB0 : st0.Bounded B)
    (hcompB : comp'.compT ≤ B ∧ comp'.actOff ≤ B ∧ comp'.brIdx ≤ B)
    (htourF : tour'.node ≤ B ∧ tour'.scanIdx ≤ B ∧ tour'.ret ≤ B ∧
      tour'.steps ≤ B ∧ tour'.cnt ≤ B ∧ tour'.goal ≤ B ∧ tour'.loopRet ≤ B)
    (hstepRet : ∀ tc (cat3 : List Bool) (hinT : st0.head.tgtIn < w.length + 2),
      let stRet : KMPSState :=
        { st0 with
          head :=
            { st0.head with
              mode := retMode, inPos := st0.head.tgtIn, catPos := tc, tgtCat := tc },
          comp := comp', bits := KMPSBits.mk off len len val (2 ^ len) true retMode }
      kmpsStepComp ⟨stRet, inputSymAt w ⟨st0.head.tgtIn, hinT⟩, catalyticTape cat3 (tc : ℤ)⟩ =
        .cont { stRet with head := { stRet.head with mode := tourMode }, tour := tour' }
          .stay false .stay) :
    ∃ (cat3 : List Bool) (tc3 : ℕ),
      cat3.length = cTot ∧ tc3 ≤ cTot ∧
      (∀ j < cTot, cat3.getD j false =
        if off ≤ j ∧ j < off + len then false else cat.getD j false) ∧
      let stOut : KMPSState :=
        { st0 with
          head :=
            { st0.head with
              mode := tourMode, inPos := st0.head.tgtIn, catPos := tc3, tgtCat := tc3 },
          comp := comp', tour := tour',
          bits := KMPSBits.mk off len len val (2 ^ len) true retMode }
      KMPSGenReaches mach w B cTot (kmpsCfg w st0 hin0 cat)
        (kmpsCfg w stOut (show st0.head.tgtIn < w.length + 2 from hieq ▸ hin0) cat3) ∧
        stOut.Bounded B := by
  let st14 : KMPSState :=
    { st0 with
      head := { st0.head with mode := 14 }, comp := comp',
      bits := KMPSBits.mk off len 0 0 1 true retMode }
  have hB14 : st14.Bounded B := by
    simp only [KMPSState.Bounded, st14] at hB0 ⊢
    omega
  have hr0 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st0) (st' := st14) (hin := hin0)
    (cat := cat) hm0 (fun h => Nat.pos_of_ne_zero (hm0_ne54 h)) hieq hceq hstep0 hB0 hcat0
  have hinT : st0.head.tgtIn < w.length + 2 := hieq ▸ hin0
  obtain ⟨cat3, tc3, hlen3, htc3, _, hget3, hreach14, hB3⟩ :=
    reaches_readBits_gen hcomp.toIsKMPSCoreMachine st14 cat hlenCat rfl rfl rfl rfl
      hendC hendB h2lenB hB14 h64 hin0 hinT hcat0 (hceq ▸ hcat0)
  let stRet : KMPSState :=
    { st0 with
      head :=
        { st0.head with
          mode := retMode, inPos := st0.head.tgtIn, catPos := tc3, tgtCat := tc3 },
      comp := comp', bits := KMPSBits.mk off len len val (2 ^ len) true retMode }
  have hBRet : stRet.Bounded B := by simpa only [stRet, st14, hval] using hB3
  have hrRet := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := stRet)
    (st' := { stRet with head := { stRet.head with mode := tourMode }, tour := tour' })
    (hin := hinT) (cat := cat3) hret40 (fun h => absurd h hret_ne54) rfl rfl
    (hstepRet tc3 cat3 hinT) hBRet htc3
  refine ⟨cat3, tc3, hlen3, htc3, fun j hj => by simpa only [st14, true_and] using hget3 j hj,
    (hr0.trans (by simpa only [stRet, st14, hval] using hreach14)).trans hrRet, ?_⟩
  simp only [KMPSState.Bounded, stRet] at hBRet ⊢
  omega

/-- Shared bit-slice XOR-write transition (`mode_0 → 16 → retMode`) for both compression push
(`44 → 16 → 45`) and pop (`56 → 16 → 54`). -/
private theorem reaches_compWriteBits {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot off len val retMode : ℕ}
    (st0 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hm0 : 40 ≤ st0.head.mode) (hm0_ne54 : st0.head.mode ≠ 54)
    (hieq : st0.head.inPos = st0.head.tgtIn) (hceq : st0.head.catPos = st0.head.tgtCat)
    (hin0 : st0.head.inPos < w.length + 2) (hcat0 : st0.head.catPos ≤ cTot)
    (hstep0 : kmpsStepComp ⟨st0, inputSymAt w ⟨st0.head.inPos, hin0⟩,
      catalyticTape cat (st0.head.catPos : ℤ)⟩ =
      .cont { st0 with
        head := { st0.head with mode := 16 },
        bits := KMPSBits.mk off len 0 val 1 false retMode } .stay false .stay)
    (hendC : off + len ≤ cTot) (hendB : off + len ≤ B) (hvalB : val ≤ B) (hretB : retMode ≤ 64)
    (h64 : 64 ≤ B) (hB0 : st0.Bounded B) :
    ∃ (cat' : List Bool) (tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ j < cTot, cat'.getD j false =
        if off ≤ j ∧ j < off + len then (cat.getD j false) ^^ val.testBit (j - off)
        else cat.getD j false) ∧
      let stOut : KMPSState :=
        { st0 with
          head :=
            { st0.head with
              mode := retMode, inPos := st0.head.tgtIn, catPos := tc', tgtCat := tc' },
          bits := KMPSBits.mk off len len val 1 false retMode }
      KMPSGenReaches mach w B cTot (kmpsCfg w st0 hin0 cat)
        (kmpsCfg w stOut (show st0.head.tgtIn < w.length + 2 from hieq ▸ hin0) cat') ∧
        stOut.Bounded B := by
  let st16 : KMPSState :=
    { st0 with
      head := { st0.head with mode := 16 },
      bits := KMPSBits.mk off len 0 val 1 false retMode }
  have hr0 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st0) (st' := st16) (hin := hin0)
    (cat := cat) hm0 (fun h => absurd h hm0_ne54) hieq hceq hstep0 hB0 hcat0
  have hB16 : st16.Bounded B := by
    simp only [KMPSState.Bounded, st16] at hB0 ⊢
    omega
  obtain ⟨cat', tc', hlen', htc', _, hget', hreach16, hB'⟩ :=
    reaches_writeBits_gen hcomp.toIsKMPSCoreMachine st16 cat hlenCat rfl rfl hendC hendB hB16 h64
      hin0 (show st0.head.tgtIn < w.length + 2 from hieq ▸ hin0) hcat0 (hceq ▸ hcat0)
  exact ⟨cat', tc', hlen', htc', hget', hr0.trans hreach16, hB'⟩

/-- One recursive compression push step (`modes 42 → 14 → 43 → 11 → 44 → 16 → 45 → 40`): reads
and clears the `2 * b`-bit rank `rT`, advances the Euler tour to rank `rT`, writes the `b`-bit
vertex code into `[off2 .. off2 + b)`, and increments `compT`. -/
private theorem reaches_compPush_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st42 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st42.params B cTot) (hmode : st42.head.mode = 42)
    (hact : st42.comp.actOff = 0) (htLt : st42.comp.compT + 1 < st42.params.mSteps)
    (hbig : st42.params.kThr ≤ ((ptmForest M eS w s c).treeFinset (catSlice cat 0 c)).card)
    (hB42 : st42.Bounded B) (hin2 : st42.head.inPos < w.length + 2)
    (hieq : st42.head.inPos = st42.head.tgtIn) (hcat2 : st42.head.catPos ≤ cTot)
    (hceq : st42.head.catPos = st42.head.tgtCat) :
    let p := st42.params
    let F := ptmForest M eS w s c
    let σ := catSlice cat 0 c
    let off1 := c + st42.comp.compT * p.b
    let off2 := c + (st42.comp.compT + 1) * p.b
    let rT := readBitsVal cat off1 (2 * p.b)
    ∃ (T2 : ℕ) (cat5 : List Bool) (in4 tc5 : ℕ) (tr4 : KMPSTour) (bs5 : KMPSBits)
      (hin4 : in4 < w.length + 2),
      let x2 := F.tourNext^[T2] ((none, σ), true)
      T2 < 2 * (F.treeFinset σ).card ∧ T2 ≤ 2 * p.kThr ∧ x2.2 = true ∧
      F.enterCount ((none, σ), true) T2 = rT ∧
      cat5.length = cTot ∧ tc5 ≤ cTot ∧
      catSlice cat5 0 c = LocalCatForest.tourTape x2 ∧
      (∀ i < p.b, cat5.getD (off2 + i) false = (valOf (LocalCatForest.tourCode x2)).testBit i) ∧
      (∀ j < cTot, c ≤ j → (j < off2 ∨ off2 + p.b ≤ j) →
        cat5.getD j false = if off1 ≤ j ∧ j < off1 + 2 * p.b then false else cat.getD j false) ∧
      let st40' : KMPSState :=
        { st42 with
          head := { st42.head with
            mode := 40, inPos := in4, tgtIn := in4, catPos := tc5, tgtCat := tc5 },
          comp := { st42.comp with compT := st42.comp.compT + 1 },
          tour := tr4, bits := bs5 }
      KMPSGenReaches mach w B cTot (kmpsCfg w st42 hin2 cat) (kmpsCfg w st40' hin4 cat5) ∧
        st40'.Bounded B := by
  intro p F σ off1 off2 rT
  obtain ⟨_, hmB, _, _, _, h2b_le_B, _⟩ := hp.derived
  obtain ⟨hc_ex, hoff1_end, hoff2_end⟩ := hp.compOffsets htLt
  have h64 := hp.sixtyfour_le_B
  obtain ⟨cat3, tc3, hlen3, htc3, hget3, hrRead, hB11⟩ :=
    reaches_compReadBitsToTour hcomp st42 st42.comp
      { st42.tour with
        fwd := true, node := 0, dir := true, steps := 0, cnt := 0, goal := rT, loopRet := 44 }
      cat hlenCat (by omega) (by omega) hieq hceq hin2 hcat2
      (by rw [kmpsStepComp_mode42 _ hmode]; simp only [hp.c_eq, htLt, ↓reduceIte])
      (by decide) (by decide) (by decide) (by decide) (hoff1_end.trans hp.extraBase_le_cTot)
      (hoff1_end.trans hp.extraBase_le_B) h2b_le_B rfl h64 hB42 hB42.comp_le
      ⟨Nat.zero_le _, hB42.tour_le.2.1, hB42.tour_le.2.2.1, Nat.zero_le _, Nat.zero_le _,
        (readBitsVal_lt cat off1 (2 * p.b)).le.trans h2b_le_B, (by decide : 44 ≤ 64).trans h64⟩
      (fun _ _ _ => kmpsStepComp_mode43 _ rfl)
  let st11 : KMPSState :=
    { st42 with
      head := { st42.head with mode := 11, inPos := st42.head.tgtIn, catPos := tc3, tgtCat := tc3 },
      tour := { st42.tour with
        fwd := true, node := 0, dir := true, steps := 0, cnt := 0, goal := rT, loopRet := 44 },
      bits := KMPSBits.mk off1 (2 * p.b) (2 * p.b) rT (2 ^ (2 * p.b)) true 43 }
  have hrT_lt : rT < p.kThr := hp.kThr_eq.symm ▸ readBitsVal_lt cat off1 (2 * p.b)
  have hslice3 : catSlice cat3 0 c = σ :=
    catSlice_eq_of_disjoint_getD ((Nat.zero_add _ ▸ hc_ex).trans hp.extraBase_le_cTot)
      (Nat.le_add_right _ _) hget3
  have hslice3' : catSlice cat3 st11.comp.actOff c = σ := by simpa only [st11, hact] using hslice3
  obtain ⟨T2, cnt2, cat4, in4, cat4Pos, scanI4, ret4, scanU4, hin4, hT2_2K, hlen4, hcat4,
    hslice4, hout4, hltSpec4, _, hreach11, hB4⟩ :=
    reaches_findRank_gen hcomp.toIsKMPSCoreMachine st11 cat3 hlen3 hp.toKMPSCoreParamsOk
      rfl rfl rfl rfl rfl rfl hrT_lt.le (Or.inl (hslice3'.symm ▸ lt_of_lt_of_le hrT_lt hbig))
      (by simpa only [st11, hact] using hc_ex.trans hp.extraBase_le_B)
      (by simpa only [st11, hact] using hc_ex.trans hp.extraBase_le_cTot)
      hB11 (show st42.head.tgtIn < w.length + 2 from hieq ▸ hin2)
        (show st42.head.tgtIn < w.length + 2 from hieq ▸ hin2) htc3 htc3
  obtain ⟨hT2_card, hd2, hcnt2, _⟩ := hltSpec4 (hslice3'.symm ▸ lt_of_lt_of_le hrT_lt hbig)
  rw [hslice3'] at hT2_card hd2 hcnt2
  let x2 := F.tourNext^[T2] ((none, σ), true)
  let node2 := valOf (LocalCatForest.tourCode x2)
  let st44 : KMPSState :=
    { st11 with
      head := { st11.head with
        mode := 44, inPos := in4, tgtIn := in4, catPos := cat4Pos, tgtCat := cat4Pos },
      tour := { st11.tour with
        node := node2, dir := x2.2, scanUp := scanU4, scanIdx := scanI4, ret := ret4,
        steps := T2, cnt := cnt2 } }
  have hB44 : st44.Bounded B := by
    simpa only [st44, st11, node2, x2, F, σ, p, hact, hslice3] using hB4
  obtain ⟨cat5, tc5, hlen5, htc5, hget5, hrWrite, hB5⟩ :=
    reaches_compWriteBits (retMode := 45) hcomp st44 cat4 hlen4 (show 40 ≤ 44 by decide)
      (show 44 ≠ 54 by decide) rfl rfl hin4 hcat4
      ((kmpsStepComp_mode44 _ rfl).trans (by
        simp only [st44, st11, hp.c_eq]
        rfl))
      (hoff2_end.trans hp.extraBase_le_cTot) (hoff2_end.trans hp.extraBase_le_B)
      ((le_of_le_of_eq (valOf_le (LocalCatForest.tourCode x2)) hp.wCard_eq.symm).trans
        ((Nat.le_mul_of_pos_left _ (by decide)).trans hp.two_wCard_le_B))
      (by decide) h64 hB44
  let st45 : KMPSState :=
    { st44 with
      head := { st44.head with mode := 45, inPos := in4, catPos := tc5, tgtCat := tc5 },
      bits := KMPSBits.mk off2 p.b p.b node2 1 false 45 }
  have hr45 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st45)
    (st' := { st45 with
      head := { st45.head with mode := 40 },
      comp := { st45.comp with compT := st42.comp.compT + 1 } }) (hin := hin4)
    (cat := cat5) (show 40 ≤ 45 by decide) (fun h => by simp [st45] at h) rfl rfl
    (kmpsStepComp_mode45 _ rfl) hB5 htc5
  have hcat4_out : ∀ j < cTot, c ≤ j → cat4.getD j false = cat3.getD j false := fun j hj hge =>
    hout4 j hj (Or.inr (by simpa only [st11, hact, zero_add] using hge))
  refine ⟨T2, cat5, in4, tc5, st44.tour, st45.bits, hin4, hT2_card, hT2_2K, hd2,
    hcnt2, hlen5, htc5, ?_, ?_, ?_,
    ((hrRead.trans (by
        simpa only [st44, st11, node2, x2, F, σ, p, hact, hslice3] using hreach11)).trans
      hrWrite).trans hr45,
    (hB5.with_head_mode ((by decide : 40 ≤ 64).trans h64)).with_comp
      (htLt.le.trans hmB) (hact.symm ▸ Nat.zero_le _) hB42.comp_le.2.2⟩
  · rw [catSlice_eq_of_disjoint_getD ((Nat.zero_add _ ▸ hc_ex).trans hp.extraBase_le_cTot)
      (Nat.le_add_right _ _) hget5]
    simpa only [st11, x2, F, σ, p, hact, hslice3] using hslice4
  · intro i hi
    have hjC : off2 + i < cTot :=
      (Nat.add_lt_add_left hi off2).trans_le (hoff2_end.trans hp.extraBase_le_cTot)
    rw [hget5 (off2 + i) hjC, ite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi off2⟩,
      add_tsub_cancel_left,
      hcat4_out (off2 + i) hjC ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
      hget3 (off2 + i) hjC]
    have hin1 : c + st42.comp.compT * st42.params.b ≤ off2 + i ∧
        off2 + i < c + st42.comp.compT * st42.params.b + 2 * st42.params.b := by
      dsimp only [off2, p] at hi ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega
    simp [hin1, x2]
  · intro j hj hge hout2
    rw [hget5 j hj, ite_eq_right (show ¬ (off2 ≤ j ∧ j < off2 + p.b) by omega),
      hcat4_out j hj hge, hget3 j hj]

/-- Pure tape-restoration lemma for compression pop: once `[0 .. c)` matches `catSlice cat 0 c`,
`[off1 .. off1 + 2 * b)` is restored by XORing `readBitsVal cat off1 (2 * b)` onto zeros, and all
other indices match `cat`, the full tape equals `cat`. -/
private theorem cat_eq_of_compPop_write {cat cat6 cat7 cat8 : List Bool} {c cTot tCur b : ℕ}
    (hlenCat : cat.length = cTot) (hlen8 : cat8.length = cTot)
    (hout5 : ∀ j < cTot, c ≤ j →
      (j < c + (tCur + 1) * b ∨ c + (tCur + 1) * b + b ≤ j) →
      cat6.getD j false =
        if c + tCur * b ≤ j ∧ j < c + tCur * b + 2 * b then false else cat.getD j false)
    (hclr6 : ∀ j < cTot, c + (tCur + 1) * b ≤ j ∧ j < c + (tCur + 1) * b + b →
      cat6.getD j false = false)
    (hout7 : ∀ j < cTot, c ≤ j → cat7.getD j false = cat6.getD j false)
    (hslice7 : ∀ j : Fin c, cat7.getD j.val false = cat.getD j.val false)
    (hget8 : ∀ j < cTot, cat8.getD j false =
      if c + tCur * b ≤ j ∧ j < c + tCur * b + 2 * b then
        xor (cat7.getD j false)
          ((readBitsVal cat (c + tCur * b) (2 * b)).testBit (j - (c + tCur * b)))
      else cat7.getD j false) :
    cat8 = cat := by
  let off1 := c + tCur * b
  let off2 := c + (tCur + 1) * b
  have hcat7_out : ∀ j < cTot, c ≤ j →
      cat7.getD j false = if off1 ≤ j ∧ j < off1 + 2 * b then false else cat.getD j false := by
    intro j hj hge
    rw [hout7 j hj hge]
    by_cases hin2 : off2 ≤ j ∧ j < off2 + b
    · have hin1 : off1 ≤ j ∧ j < off1 + 2 * b := by
        dsimp only [off1, off2] at hin2 ⊢
        rw [Nat.add_mul, Nat.one_mul] at hin2
        omega
      rw [ite_eq_left hin1]
      exact hclr6 j hj hin2
    · exact hout5 j hj hge (by omega)
  refine list_eq_of_length_and_getD false (hlen8.trans hlenCat.symm) fun j hj => ?_
  rw [hlen8] at hj
  rw [hget8 j hj]
  by_cases hin1 : off1 ≤ j ∧ j < off1 + 2 * b
  · simp only [off1, hin1, hcat7_out j hj ((Nat.le_add_right _ _).trans hin1.1), and_self,
      ↓reduceIte, Bool.false_xor]
    have htb := testBit_readBitsVal cat off1 (2 * b) (j - off1)
    rw [show off1 + (j - off1) = j by omega] at htb
    simpa only [off1, show j - off1 < 2 * b by omega, and_self, ↓reduceIte] using htb
  · simp only [off1, hin1, ↓reduceIte]
    by_cases hinA : j < c
    · exact hslice7 ⟨j, hinA⟩
    · simpa only [off1, hin1, ↓reduceIte] using hcat7_out j hj (Nat.le_of_not_lt hinA)

/-- One recursive compression pop/unwind step (`modes 54 → 14 → 55 → 13 → 56 → 16 → 54`): reads
and clears the `b`-bit vertex code, unwinds the Euler tour back to root `((none, σ), true)`, and
XOR-writes the recovered `2 * b`-bit rank `rT` back into `[off1 .. off1 + 2 * b)`. -/
private theorem reaches_compPop_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot T2 tCur : ℕ}
    (st54 : KMPSState) (cat cat5 : List Bool) (hlenCat : cat.length = cTot)
    (hlen5 : cat5.length = cTot) (hp : KMPSCompParamsOk M eS w s c st54.params B cTot)
    (hmode : st54.head.mode = 54) (hact : st54.comp.actOff = 0)
    (hcompT : st54.comp.compT = tCur + 1)
    (htLt : tCur + 1 < st54.params.mSteps)
    (hT2_card : T2 < 2 * ((ptmForest M eS w s c).treeFinset (catSlice cat 0 c)).card)
    (hT2_2K : T2 ≤ 2 * st54.params.kThr)
    (hd2 : ((ptmForest M eS w s c).tourNext^[T2] ((none, catSlice cat 0 c), true)).2 = true)
    (hcnt2 : (ptmForest M eS w s c).enterCount ((none, catSlice cat 0 c), true) T2 =
      readBitsVal cat (c + tCur * st54.params.b) (2 * st54.params.b))
    (hslice5 : catSlice cat5 0 c = LocalCatForest.tourTape
      ((ptmForest M eS w s c).tourNext^[T2] ((none, catSlice cat 0 c), true)))
    (hnode5 : ∀ i < st54.params.b,
      cat5.getD (c + (tCur + 1) * st54.params.b + i) false =
        (valOf (LocalCatForest.tourCode
          ((ptmForest M eS w s c).tourNext^[T2] ((none, catSlice cat 0 c), true)))).testBit i)
    (hout5 : ∀ j < cTot, c ≤ j →
      (j < c + (tCur + 1) * st54.params.b ∨ c + (tCur + 1) * st54.params.b + st54.params.b ≤ j) →
      cat5.getD j false =
        if c + tCur * st54.params.b ≤ j ∧ j < c + tCur * st54.params.b + 2 * st54.params.b
        then false else cat.getD j false)
    (hB54 : st54.Bounded B) (hin5 : st54.head.inPos < w.length + 2)
    (hieq : st54.head.inPos = st54.head.tgtIn) (hcat5 : st54.head.catPos ≤ cTot)
    (hceq : st54.head.catPos = st54.head.tgtCat) :
    ∃ (in7 tc8 : ℕ) (tr7 : KMPSTour) (bs8 : KMPSBits) (hin7 : in7 < w.length + 2),
      tc8 ≤ cTot ∧
      let stOut : KMPSState :=
        { st54 with
          head := { st54.head with
            mode := 54, inPos := in7, tgtIn := in7, catPos := tc8, tgtCat := tc8 },
          comp := { st54.comp with compT := tCur }, tour := tr7, bits := bs8 }
      KMPSGenReaches mach w B cTot (kmpsCfg w st54 hin5 cat5) (kmpsCfg w stOut hin7 cat) ∧
        stOut.Bounded B := by
  let p := st54.params
  let W := ptmWCard k (Fintype.card State) w.length s c
  let F := ptmForest M eS w s c
  let off1 := c + tCur * p.b
  let off2 := c + (tCur + 1) * p.b
  let rT := readBitsVal cat off1 (2 * p.b)
  let x2 := F.tourNext^[T2] ((none, catSlice cat 0 c), true)
  let node2 := valOf (LocalCatForest.tourCode x2)
  obtain ⟨_, hmB, _, _, _, h2b_le_B, h2b1_le_B⟩ := hp.derived
  obtain ⟨hc_ex, hoff1_end, hoff2_end⟩ := hp.compOffsets htLt
  have h64 := hp.sixtyfour_le_B
  have hnode2_le : node2 ≤ W := valOf_le (LocalCatForest.tourCode x2)
  have hnode2_lt : node2 < 2 ^ p.b := by
    have h := hp.two_wCard_le
    rw [hp.wCard_eq] at h
    dsimp only [p, W] at *
    omega
  have hinTgt : st54.head.tgtIn < w.length + 2 := hieq ▸ hin5
  obtain ⟨cat6, tc6, hlen6, htc6, hget6, hrRead, hB13u⟩ :=
    reaches_compReadBitsToTour hcomp st54 { st54.comp with compT := tCur }
      { st54.tour with
        fwd := false, node := node2, dir := true, steps := 0, cnt := 0, goal := 2 * p.kThr,
        loopRet := 56 }
      cat5 hlen5 (by omega) (fun _ => by omega) hieq hceq hin5 hcat5
      (by rw [kmpsStepComp_mode54 _ hmode]
          simp only [hp.c_eq, hcompT, Nat.succ_ne_zero, add_tsub_cancel_right, ↓reduceIte])
      (by decide) (by decide) (by decide) (by decide) (hoff2_end.trans hp.extraBase_le_cTot)
      (hoff2_end.trans hp.extraBase_le_B) h2b1_le_B (readBitsVal_of_bits_eq hnode2_lt hnode5) h64
      hB54 ⟨(Nat.le_succ tCur).trans (htLt.le.trans hmB), hact.symm ▸ Nat.zero_le _,
        hB54.comp_le.2.2⟩
      ⟨hnode2_lt.le.trans h2b1_le_B, hB54.tour_le.2.1, hB54.tour_le.2.2.1, Nat.zero_le _,
        Nat.zero_le _, hp.two_kThr_le_B, (by decide : 56 ≤ 64).trans h64⟩
      (fun _ _ _ => kmpsStepComp_mode55 _ rfl)
  let st13u : KMPSState :=
    { st54 with
      head := { st54.head with mode := 13, inPos := st54.head.tgtIn, catPos := tc6, tgtCat := tc6 },
      comp := { st54.comp with compT := tCur },
      tour := { st54.tour with
        fwd := false, node := node2, dir := true, steps := 0, cnt := 0,
        goal := 2 * p.kThr, loopRet := 56 },
      bits := KMPSBits.mk off2 p.b p.b node2 (2 ^ p.b) true 55 }
  have hslice6 : catSlice cat6 0 c = LocalCatForest.tourTape x2 :=
    (catSlice_eq_of_disjoint_getD ((Nat.zero_add _ ▸ hc_ex).trans hp.extraBase_le_cTot)
      (Nat.le_add_right _ _) hget6).trans hslice5
  obtain ⟨sU, cntU, cat7, in7, cat7Pos, scanI7, ret7, fwd7, scanU7, hin7, _, hlen7, hcat7,
    hslice7, hout7, hbrU, hreach13u, hB7⟩ :=
    reaches_unwindBounded_gen hcomp.toIsKMPSCoreMachine st13u cat6 hlen6 hp.toKMPSCoreParamsOk
      rfl (hp.wCard_eq.symm ▸ hnode2_le) (Nat.zero_le _)
      (by simpa only [st13u, Nat.zero_add, Nat.sub_zero] using hp.two_kThr_le_B)
      (by simpa only [st13u, hact] using hc_ex.trans hp.extraBase_le_B)
      (by simpa only [st13u, hact] using hc_ex.trans hp.extraBase_le_cTot)
      hB13u hinTgt hinTgt htc6 htc6
  have hx2_pair : ((nodeOf W node2 hnode2_le, catSlice cat6 st13u.comp.actOff c), true) = x2 := by
    dsimp only [st13u, node2, LocalCatForest.tourCode]
    rw [hact, hslice6, nodeOf_valOf]
    exact Prod.ext rfl hd2.symm
  obtain ⟨_, _, hcntU_eq, hxU_eq⟩ := unwindBounded_of_rank F rfl hd2
    (boundedRank_eq_some_of_mem F hT2_card hT2_2K (Prod.ext rfl hd2) hcnt2) (by
      dsimp only [st13u, p, W, F] at hx2_pair hbrU ⊢
      rwa [Nat.sub_zero, hx2_pair] at hbrU)
  let st56 : KMPSState :=
    { st13u with
      head := { st13u.head with
        mode := 56, inPos := in7, tgtIn := in7, catPos := cat7Pos, tgtCat := cat7Pos },
      tour := { st13u.tour with
        fwd := fwd7, node := valOf (LocalCatForest.tourCode (F.tourPrev^[sU] x2)),
        dir := (F.tourPrev^[sU] x2).2, scanUp := scanU7, scanIdx := scanI7, ret := ret7,
        steps := 0 + sU, cnt := rT } }
  have hB56 : st56.Bounded B := by
    dsimp only [st56, st13u, p, W, F] at hx2_pair hB7 ⊢
    rwa [hx2_pair, hcntU_eq] at hB7
  obtain ⟨cat8, tc8, hlen8, htc8, hget8, hrWrite, hB8⟩ :=
    reaches_compWriteBits (retMode := 54) hcomp st56 cat7 hlen7 (by dsimp only [st56]; decide)
      (by dsimp only [st56]; decide) rfl rfl hin7 hcat7
      (by rw [kmpsStepComp_mode56 _ rfl]; simp only [st56, st13u, hp.c_eq]; rfl)
      (hoff1_end.trans hp.extraBase_le_cTot) (hoff1_end.trans hp.extraBase_le_B)
      ((readBitsVal_lt cat off1 (2 * p.b)).le.trans h2b_le_B) (by decide) h64 hB56
  have hcat8_eq : cat8 = cat := cat_eq_of_compPop_write (c := c) (tCur := tCur) (b := p.b)
    hlenCat hlen8
    (fun j hj hge ho => by
      rw [hget6 j hj, ite_eq_right (by dsimp only [p] at ho ⊢; omega)]
      exact hout5 j hj hge ho)
    (fun j hj hi => by rw [hget6 j hj, ite_eq_left (by dsimp only [p] at hi ⊢; exact hi)])
    (fun j hj hge => hout7 j hj (Or.inr (by simpa only [st13u, hact, zero_add] using hge)))
    (fun j => by
      have h := congrFun hslice7 j
      dsimp only [catSlice, st13u, p, W, F] at h hx2_pair ⊢
      rw [hact] at hx2_pair
      rw [hact, zero_add, hx2_pair, hxU_eq] at h
      simpa only [LocalCatForest.tourTape, catSlice, zero_add] using h)
    (fun j hj => by simpa only [off1, rT, p] using hget8 j hj)
  exact ⟨in7, tc8, st56.tour, KMPSBits.mk off1 (2 * p.b) (2 * p.b) rT 1 false 54, hin7, htc8,
    (hrRead.trans (by
      dsimp only [st56, st13u, p, W, F] at hx2_pair hreach13u ⊢
      rwa [hx2_pair, hcntU_eq] at hreach13u)).trans (by simpa only [hcat8_eq] using hrWrite), hB8⟩

/-- Universal unwinding continuation from any post-solver state (`mode = 51`, same `catMid`) back
to `mode = 54` with `cat` restored bit-for-bit, preserving `comp.ans`, `query`, `stream`, `pow`,
and `rip`. -/
@[expose] def KMPSUnwindCont (mach : CatalyticStepMachine KMPSState) (w : List Bool) (B cTot : ℕ)
    (stStart st33 : KMPSState) (cat catMid : List Bool) : Prop :=
  ∀ (in2 cat2Pos : ℕ) (ans' : Bool) (tr2 : KMPSTour) (q2 : KMPSQuery) (sr2 : KMPSStream)
    (pw2 : KMPSPow) (rp2 : KMPSRip) (hin2 : in2 < w.length + 2),
    cat2Pos ≤ cTot →
    let st51 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 51, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
        comp := { st33.comp with ans := ans' },
        tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
    st51.Bounded B →
    ∃ (inP' catP' brIdx' : ℕ) (tr' : KMPSTour) (bs' : KMPSBits) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      let st54 : KMPSState :=
        { stStart with
          head := { stStart.head with
            mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { stStart.comp with brIdx := brIdx', ans := ans' },
          tour := tr', bits := bs', query := q2, stream := sr2, pow := pw2, rip := rp2 }
      KMPSGenReaches mach w B cTot (kmpsCfg w st51 hin2 catMid) (kmpsCfg w st54 hin' cat) ∧
        st54.Bounded B

/-- Direct small-tree exit continuation (`mode 51 → 54`, `inBrute = false`). -/
private theorem KMPSUnwindCont.ofDirect {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st33 : KMPSState} {cat : List Bool}
    (h64 : 64 ≤ B) (hp : st33.params = st.params) (hcompEq : st33.comp = st.comp)
    (hbr : st.comp.inBrute = false) (hbits : st33.bits = st.bits) :
    KMPSUnwindCont mach w B cTot st st33 cat cat := by
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 st51 hB51
  let st54 : KMPSState := { st51 with head := { st51.head with mode := 54 } }
  have hr51 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st51) (st' := st54)
    (hin := hin2) (cat := cat) (show 40 ≤ 51 by decide) (fun h => by simp [st51] at h) rfl rfl
    (by rw [kmpsStepComp_mode51 _ rfl]
        simp only [st51, st54, hcompEq, hbr, Bool.false_eq_true, ↓reduceIte]) hB51 hcat2
  have hstEq : st54 =
      { st with
        head := { st.head with
          mode := 54, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
        comp := { st.comp with brIdx := st.comp.brIdx, ans := ans' },
        tour := tr2, bits := st.bits, query := q2, stream := sr2, pow := pw2, rip := rp2 } := by
    rcases st with ⟨hd, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
    rcases st33 with ⟨hd3, pr3, cp3, tr3, bs3, q3, sr3, pw3, rp3⟩
    dsimp only [st54, st51] at hp hcompEq hbits ⊢
    subst hp
    subst hcompEq
    subst hbits
    rfl
  exact ⟨in2, cat2Pos, st.comp.brIdx, tr2, st.bits, hin2, hcat2,
    by
      have hcfg : kmpsCfg w st54 hin2 cat = kmpsCfg w
          { st with
            head := { st.head with
              mode := 54, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
            comp := { st.comp with brIdx := st.comp.brIdx, ans := ans' },
            tour := tr2, bits := st.bits, query := q2, stream := sr2, pow := pw2, rip := rp2 }
          hin2 cat := by
        simp only [kmpsCfg, hstEq]
      exact hcfg ▸ hr51,
    hstEq ▸ hB51.with_head_mode ((by decide : 54 ≤ 64).trans h64)⟩

/-- Brute-force fallback unwinding continuation (`mode 51 → 52 → clearSlice → 54`,
`inBrute = true`): zeroes the brute-force region `[c .. 2*c)` and restores `cat` bit-for-bit. -/
private theorem KMPSUnwindCont.ofBruteClear {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ} {st st33 : KMPSState} {cat catR : List Bool}
    (hlenCat : cat.length = cTot) (hlenR : catR.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st33.params B cTot)
    (hpEq : st33.params = st.params) (hctEq : st33.comp.compT = st.comp.compT)
    (hbr : st33.comp.inBrute = true) (hbits : st33.bits = st.bits)
    (hzeroB : ∀ i : Fin c, cat.getD (c + i.val) false = false)
    (houtR : ∀ j < cTot, (j < c ∨ 2 * c ≤ j) → catR.getD j false = cat.getD j false) :
    KMPSUnwindCont mach w B cTot
      { st with comp := { st.comp with actOff := 0, inBrute := false } } st33 cat catR := by
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 st51 hB51
  have h64 := hp.sixtyfour_le_B
  let st52 : KMPSState :=
    { st51 with
      head := { st51.head with mode := 52 },
      comp := { st51.comp with brIdx := 0 } }
  have hr51 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st51) (st' := st52)
    (hin := hin2) (cat := catR) (show 40 ≤ 51 by decide) (fun h => by simp [st51] at h) rfl rfl
    (by rw [kmpsStepComp_mode51 _ rfl]; simp only [st51, st52, hbr, ↓reduceIte]) hB51 hcat2
  obtain ⟨hc1, hc2, _⟩ := hB51.comp_le
  obtain ⟨catClr, tcClr, hlenClr, htcClr, hgetClr, hreach52, hBClr⟩ :=
    reaches_clearSlice_gen hcomp st52 catR hlenR hp rfl rfl
      ((hB51.with_head_mode ((by decide : 52 ≤ 64).trans h64)).with_comp hc1 hc2
        (Nat.zero_le _)) hin2 hin2 hcat2 hcat2
  have hcatClr_eq : catClr = cat :=
    list_eq_of_length_and_getD false (hlenClr.trans hlenCat.symm) fun j hj => by
      rw [hlenClr] at hj
      rw [hgetClr j hj]
      by_cases hinB : c ≤ j ∧ j < 2 * c
      · rw [ite_eq_left hinB]
        have h0 := hzeroB ⟨j - c, by omega⟩
        rw [show c + (j - c) = j by omega] at h0
        exact h0.symm
      · rw [ite_eq_right hinB]
        exact houtR j hj (by omega)
  let stBase : KMPSState := { st with comp := { st.comp with actOff := 0, inBrute := false } }
  have hstEq : { st52 with
      head := { st52.head with
        mode := 54, inPos := st52.head.tgtIn, catPos := tcClr, tgtCat := tcClr },
      comp := { st52.comp with actOff := 0, brIdx := c, inBrute := false } } =
      { stBase with
        head := { stBase.head with
          mode := 54, inPos := in2, tgtIn := in2, catPos := tcClr, tgtCat := tcClr },
        comp := { stBase.comp with brIdx := c, ans := ans' },
        tour := tr2, bits := st.bits, query := q2, stream := sr2, pow := pw2, rip := rp2 } := by
    rcases st with ⟨hd, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
    rcases st33 with ⟨hd3, pr3, ⟨ct3, ao3, bi3, ib3, an3⟩, tr3, bs3, q3, sr3, pw3, rp3⟩
    dsimp only [stBase, st52, st51] at hpEq hctEq hbits ⊢
    subst hpEq
    subst hctEq
    subst hbits
    rfl
  have hcfg : kmpsCfg w
      { st52 with
        head := { st52.head with
          mode := 54, inPos := st52.head.tgtIn, catPos := tcClr, tgtCat := tcClr },
        comp := { st52.comp with actOff := 0, brIdx := c, inBrute := false } } hin2 catClr =
      kmpsCfg w
        { stBase with
          head := { stBase.head with
            mode := 54, inPos := in2, tgtIn := in2, catPos := tcClr, tgtCat := tcClr },
          comp := { stBase.comp with brIdx := c, ans := ans' },
          tour := tr2, bits := st.bits, query := q2, stream := sr2, pow := pw2, rip := rp2 }
        hin2 cat := by
    simp only [kmpsCfg, hcatClr_eq, hstEq, st52, st51]
  exact ⟨in2, tcClr, c, tr2, st.bits, hin2, htcClr, hcfg ▸ hr51.trans hreach52, hstEq ▸ hBClr⟩

/-- Shared small-tree exit step (`mode 41` or `mode 47` → `mode 33`) used by both
`reaches_bruteSearch_to_solve` and `reaches_compress_to_solve`. -/
private theorem reaches_compExit33 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot in1 cat1Pos : ℕ} {st : KMPSState} {tr1 : KMPSTour}
    {cat : List Bool} (h64 : 64 ≤ B) (hm : st.head.mode = 40 ∨ st.head.mode = 46)
    (htLt : tr1.steps < 2 * st.params.kThr)
    (hB1 : (compBranchState st (st.head.mode + 1) in1 cat1Pos tr1).Bounded B)
    (hin1 : in1 < w.length + 2) (hcat1 : cat1Pos ≤ cTot) :
    let st33 : KMPSState :=
      { compBranchState st (st.head.mode + 1) in1 cat1Pos tr1 with
        head := { (compBranchState st (st.head.mode + 1) in1 cat1Pos tr1).head with mode := 33 } }
    KMPSGenReaches mach w B cTot
      (kmpsCfg w (compBranchState st (st.head.mode + 1) in1 cat1Pos tr1) hin1 cat)
      (kmpsCfg w st33 hin1 cat) ∧ st33.Bounded B := by
  let stB := compBranchState st (st.head.mode + 1) in1 cat1Pos tr1
  refine ⟨kmpsSingle_comp_noflip_gen hcomp (w := w) (st := stB)
      (st' := { stB with head := { stB.head with mode := 33 } }) (hin := hin1) (cat := cat)
      (by dsimp only [stB, compBranchState]; omega)
      (by dsimp only [stB, compBranchState]; omega) rfl rfl ?_ hB1 hcat1,
    hB1.with_head_mode ((by decide : 33 ≤ 64).trans h64)⟩
  rcases hm with hm | hm
  · rw [kmpsStepComp_mode41 _ (by dsimp only [stB, compBranchState]; omega)]
    simp only [stB, htLt, ↓reduceIte]
  · rw [kmpsStepComp_mode47 _ (by dsimp only [stB, compBranchState]; omega)]
    simp only [stB, htLt, ↓reduceIte]

/-- Brute-force fallback search (`modes 46..53`) finding a small-tree catalyst in region `B` and
supplying the universal clear-and-return unwinding continuation (`mode 51 → 52 → 54`). -/
private theorem reaches_bruteSearch_to_solve {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot) (hmode : st.head.mode = 46)
    (hact : st.comp.actOff = c) (hbr : st.comp.inBrute = true)
    (hzeroB : ∀ i : Fin c, cat.getD (c + i.val) false = false)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2)
    (htgtIn : st.head.tgtIn < w.length + 2) (hcat : st.head.catPos ≤ cTot)
    (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (st33 : KMPSState) (hin33 : st33.head.inPos < w.length + 2) (catMid : List Bool),
      st33.head.mode = 33 ∧ st33.head.inPos = st33.head.tgtIn ∧
      st33.head.catPos = st33.head.tgtCat ∧ st33.head.catPos ≤ cTot ∧
      st33.params = st.params ∧ st33.comp.actOff = c ∧
      st33.comp.actOff + c ≤ st.params.extraBase ∧
      st33.Bounded B ∧ catMid.length = cTot ∧
      ((ptmForest M eS w s c).treeFinset (catSlice catMid st33.comp.actOff c)).card <
        st.params.kThr ∧
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st33 hin33 catMid) ∧
      KMPSUnwindCont mach w B cTot
        { st with comp := { st.comp with actOff := 0, inBrute := false } } st33 cat catMid := by
  obtain ⟨_, _, _, _, h2c, _, _⟩ := hp.derived
  have h64 := hp.sixtyfour_le_B
  let F := ptmForest M eS w s c
  obtain ⟨τGood, hτGood⟩ := F.exists_treeFinset_card_lt (K := st.params.kThr) (by
    have := hp.two_wCard_le
    have := hp.two_pow_b_le
    rw [hp.wCard_eq] at *
    omega)
  have : NeZero (2 ^ c) := ⟨(Nat.two_pow_pos c).ne'⟩
  let mGood : ℕ := (Catalytic.ofBits τGood).val
  have hmGood_lt : mGood < 2 ^ c := ZMod.val_lt _
  have hmGood_tb : (fun i : Fin c => mGood.testBit i.val) = τGood := toBits_ofBits τGood
  have hloop : ∀ (rem m : ℕ) (stR : KMPSState) (catR : List Bool)
      (hinR : stR.head.inPos < w.length + 2),
      stR.head.tgtIn < w.length + 2 → m ≤ mGood → mGood - m = rem → catR.length = cTot →
      stR.params = st.params → stR.head.mode = 46 → stR.comp.compT = st.comp.compT →
      stR.comp.actOff = c → stR.comp.inBrute = true → stR.bits = st.bits →
      (∀ i : Fin c, catR.getD (c + i.val) false = m.testBit i.val) →
      (∀ j < cTot, (j < c ∨ 2 * c ≤ j) → catR.getD j false = cat.getD j false) →
      stR.Bounded B → stR.head.catPos ≤ cTot → stR.head.tgtCat ≤ cTot →
      ∃ (st33 : KMPSState) (hin33 : st33.head.inPos < w.length + 2) (catMid : List Bool),
        st33.head.mode = 33 ∧ st33.head.inPos = st33.head.tgtIn ∧
        st33.head.catPos = st33.head.tgtCat ∧ st33.head.catPos ≤ cTot ∧
        st33.params = st.params ∧ st33.comp.actOff = c ∧
        st33.comp.actOff + c ≤ st.params.extraBase ∧
        st33.Bounded B ∧ catMid.length = cTot ∧
        (F.treeFinset (catSlice catMid st33.comp.actOff c)).card < st.params.kThr ∧
        KMPSGenReaches mach w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w st33 hin33 catMid) ∧
        KMPSUnwindCont mach w B cTot
          { st with comp := { st.comp with actOff := 0, inBrute := false } } st33 cat catMid := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro m stR catR hinR htgtInR hmLe hrem hlenR hpR hmR hctR hactR hbrR hbitsR hbitsM houtR
        hBR hcatR htgtCatR
      have hpR' : KMPSCompParamsOk M eS w s c stR.params B cTot := hpR.symm ▸ hp
      rcases reaches_compTest_branch_gen hcomp stR catR hlenR hpR' (Or.inr hmR)
          (by rw [hpR, hactR]; omega) hBR hinR htgtInR hcatR htgtCatR with
        ⟨hsm, in1, cat1Pos, tr1, hin1, hcat1, htLt, hreach46, hB1⟩ |
        ⟨hbig, in2, cat2Pos, tr2, hin2, hcat2, hreach48, hB2⟩
      · obtain ⟨hr47, hB33⟩ := reaches_compExit33 hcomp h64 (Or.inr hmR) htLt hB1 hin1 hcat1
        let stB := compBranchState stR (stR.head.mode + 1) in1 cat1Pos tr1
        exact ⟨{ stB with head := { stB.head with mode := 33 } }, hin1, catR, rfl, rfl, rfl, hcat1,
          hpR, hactR, by dsimp only [stB, compBranchState]; rw [hactR]; omega, hB33, hlenR,
          hpR ▸ hsm, hreach46.trans hr47,
          KMPSUnwindCont.ofBruteClear hcomp hlenCat hlenR hpR' hpR hctR hbrR hbitsR hzeroB houtR⟩
      · cases rem with
        | zero =>
          have hmeq : m = mGood := by omega
          have hsliceEq : catSlice catR stR.comp.actOff c = τGood := by
            funext i
            dsimp only [catSlice]
            rw [hactR, hbitsM i, hmeq, ← hmGood_tb]
          dsimp only [F] at hτGood
          rw [hsliceEq, hpR] at hbig
          omega
        | succ rem' =>
          let st48 := compBranchState stR (stR.head.mode + 2) in2 cat2Pos tr2
          obtain ⟨cat3, tc3, br3, hlen3, htc3, hbits3, hout3, hreachInc, hB3⟩ :=
            reaches_incBrute_gen hcomp st48 catR hlenR hpR'
              (by dsimp only [st48, compBranchState]; omega) (by omega) hbitsM hB2 hin2 hin2
              hcat2 hcat2
          let stNext : KMPSState :=
            { st48 with
              head := { st48.head with mode := 46, inPos := in2, catPos := tc3, tgtCat := tc3 },
              comp := { st48.comp with brIdx := br3 } }
          obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, ha33, hex33, hB33, hlenM,
            hsmM, hreachRest, hcont⟩ :=
            ih rem' (Nat.lt_succ_self _) (m + 1) stNext cat3 hin2 hin2 (by omega) (by omega) hlen3
              hpR rfl hctR hactR hbrR hbitsR hbits3
              (fun j hj hout => (hout3 j hj hout).trans (houtR j hj hout)) hB3 htc3 htc3
          exact ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, ha33, hex33, hB33, hlenM,
            hsmM, (hreach48.trans hreachInc).trans hreachRest, hcont⟩
  exact hloop mGood 0 st cat hin htgtIn (Nat.zero_le _) (Nat.sub_zero _) hlenCat rfl hmode rfl hact
    hbr rfl (fun i => by rw [hzeroB i]; simp) (fun _ _ _ => rfl) hB hcat htgtCat

/-- Recursive pop continuation combinator: lifts an inner `KMPSUnwindCont` through one
`reaches_compPop_gen` step. -/
private theorem KMPSUnwindCont.ofPop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot T2 : ℕ} {st st40' st33 : KMPSState} {cat cat5 catMid : List Bool}
    (hlenCat : cat.length = cTot) (hlen5 : cat5.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot)
    (hp' : st40'.params = st.params) (hact : st.comp.actOff = 0)
    (hact' : st40'.comp.actOff = 0) (hct' : st40'.comp.compT = st.comp.compT + 1)
    (hbr' : st40'.comp.inBrute = st.comp.inBrute)
    (htLt : st.comp.compT + 1 < st.params.mSteps)
    (hT2_card : T2 < 2 * ((ptmForest M eS w s c).treeFinset (catSlice cat 0 c)).card)
    (hT2_2K : T2 ≤ 2 * st.params.kThr)
    (hd2 : ((ptmForest M eS w s c).tourNext^[T2] ((none, catSlice cat 0 c), true)).2 = true)
    (hcnt2 : (ptmForest M eS w s c).enterCount ((none, catSlice cat 0 c), true) T2 =
      readBitsVal cat (c + st.comp.compT * st.params.b) (2 * st.params.b))
    (hslice5 : catSlice cat5 0 c = LocalCatForest.tourTape
      ((ptmForest M eS w s c).tourNext^[T2] ((none, catSlice cat 0 c), true)))
    (hnode5 : ∀ i < st.params.b,
      cat5.getD (c + (st.comp.compT + 1) * st.params.b + i) false =
        (valOf (LocalCatForest.tourCode
          ((ptmForest M eS w s c).tourNext^[T2] ((none, catSlice cat 0 c), true)))).testBit i)
    (hout5 : ∀ j < cTot, c ≤ j →
      (j < c + (st.comp.compT + 1) * st.params.b ∨
        c + (st.comp.compT + 1) * st.params.b + st.params.b ≤ j) →
      cat5.getD j false =
        if c + st.comp.compT * st.params.b ≤ j ∧
          j < c + st.comp.compT * st.params.b + 2 * st.params.b
        then false else cat.getD j false)
    (hcontRec : KMPSUnwindCont mach w B cTot st40' st33 cat5 catMid) :
    KMPSUnwindCont mach w B cTot st st33 cat catMid := by
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 _ hB51
  obtain ⟨in5, cat5Pos, br5, tr5, bs5', hin5, hcat5, hreachUnw, hBRec⟩ :=
    hcontRec in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 hB51
  let st54' : KMPSState :=
    { st40' with
      head := { st40'.head with
        mode := 54, inPos := in5, tgtIn := in5, catPos := cat5Pos, tgtCat := cat5Pos },
      comp := { st40'.comp with brIdx := br5, ans := ans' },
      tour := tr5, bits := bs5', query := q2, stream := sr2, pow := pw2, rip := rp2 }
  obtain ⟨in7, tc8, tr7, bs8, hin7, htc8, hreachPop, hBPop⟩ :=
    reaches_compPop_gen hcomp st54' cat cat5 hlenCat hlen5 (hp'.symm ▸ hp) rfl hact' hct'
      (hp'.symm ▸ htLt) hT2_card (hp'.symm ▸ hT2_2K) hd2 (hp'.symm ▸ hcnt2) hslice5
      (hp'.symm ▸ hnode5) (hp'.symm ▸ hout5) hBRec hin5 rfl hcat5 rfl
  have hstEq : { st54' with
      head := { st54'.head with
        mode := 54, inPos := in7, tgtIn := in7, catPos := tc8, tgtCat := tc8 },
      comp := { st54'.comp with compT := st.comp.compT }, tour := tr7, bits := bs8 } =
      { st with
        head := { st.head with
          mode := 54, inPos := in7, tgtIn := in7, catPos := tc8, tgtCat := tc8 },
        comp := { st.comp with brIdx := br5, ans := ans' },
        tour := tr7, bits := bs8, query := q2, stream := sr2, pow := pw2, rip := rp2 } := by
    rcases st with ⟨hd, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
    rcases st40' with ⟨hd', pr', ⟨ct', ao', bi', ib', an'⟩, tr', bs', q', sr', pw', rp'⟩
    dsimp only [st54'] at hp' hact hact' hbr' ⊢
    subst hp'
    subst hact
    subst hact'
    subst hbr'
    rfl
  exact ⟨in7, tc8, br5, tr7, bs8, hin7, htc8,
    (by
      have hcfg : kmpsCfg w
          { st54' with
            head := { st54'.head with
              mode := 54, inPos := in7, tgtIn := in7, catPos := tc8, tgtCat := tc8 },
            comp := { st54'.comp with compT := st.comp.compT }, tour := tr7, bits := bs8 }
            hin7 cat =
          kmpsCfg w
            { st with
              head := { st.head with
                mode := 54, inPos := in7, tgtIn := in7, catPos := tc8, tgtCat := tc8 },
              comp := { st.comp with brIdx := br5, ans := ans' },
              tour := tr7, bits := bs8, query := q2, stream := sr2, pow := pw2, rip := rp2 }
            hin7 cat := by
        simp only [kmpsCfg, hstEq]
      exact hcfg ▸ hreachUnw.trans hreachPop), hstEq ▸ hBPop⟩

/-- **Generalized KMPS compress-or-compute engine (`modes 40..56`)**: from `mode = 40`, pure
`KMPSGenReaches` reaches a small-tree entry configuration `(st33, catMid)` (`|treeFinset| < K`)
together with a universal unwinding continuation (`KMPSUnwindCont`) that unwinds ANY post-solver
state `(st51, catMid)` back to `(st54, cat)`, restoring the catalytic tape bit-for-bit. -/
theorem reaches_compress_to_solve {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st.params B cTot) (hmode : st.head.mode = 40)
    (hact : st.comp.actOff = 0) (hbr : st.comp.inBrute = false)
    (hcompT : st.comp.compT < st.params.mSteps)
    (hzeroPref : ∀ j < st.comp.compT * st.params.b, cat.getD (c + j) false = false)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2)
    (htgtIn : st.head.tgtIn < w.length + 2) (hcat : st.head.catPos ≤ cTot)
    (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (st33 : KMPSState) (hin33 : st33.head.inPos < w.length + 2) (catMid : List Bool),
      st33.head.mode = 33 ∧ st33.head.inPos = st33.head.tgtIn ∧
      st33.head.catPos = st33.head.tgtCat ∧ st33.head.catPos ≤ cTot ∧
      st33.params = st.params ∧ st33.comp.actOff + c ≤ st.params.extraBase ∧
      st33.Bounded B ∧ catMid.length = cTot ∧
      ((ptmForest M eS w s c).treeFinset (catSlice catMid st33.comp.actOff c)).card <
        st.params.kThr ∧
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st33 hin33 catMid) ∧
      KMPSUnwindCont mach w B cTot st st33 cat catMid := by
  generalize hrem : st.params.mSteps - 1 - st.comp.compT = rem
  induction rem using Nat.strong_induction_on generalizing st cat hin htgtIn hcat htgtCat with
  | ind rem ih =>
    obtain ⟨_, _, hcB, hc_mb, h2c, _, _⟩ := hp.derived
    have h64 := hp.sixtyfour_le_B
    have hexC := hp.extraBase_le_cTot
    have hexEq := hp.extraBase_eq
    have hc_ex : 0 + c ≤ st.params.extraBase := by omega
    rcases reaches_compTest_branch_gen hcomp st cat hlenCat hp (Or.inl hmode)
        (hact.symm ▸ hc_ex) hB hin htgtIn hcat htgtCat with
      ⟨hsm, in1, cat1Pos, tr1, hin1, hcat1, htLt, hreach40, hB1⟩ |
      ⟨hbig0, in2, cat2Pos, tr2, hin2, hcat2, hreach42, hB42⟩
    · obtain ⟨hr41, hB33⟩ := reaches_compExit33 hcomp h64 (Or.inl hmode) htLt hB1 hin1 hcat1
      let stB := compBranchState st (st.head.mode + 1) in1 cat1Pos tr1
      exact ⟨{ stB with head := { stB.head with mode := 33 } }, hin1, cat, rfl, rfl, rfl, hcat1,
        rfl, by dsimp only [stB, compBranchState]; rw [hact]; exact hc_ex, hB33, hlenCat, hsm,
        hreach40.trans hr41, KMPSUnwindCont.ofDirect hcomp h64 rfl rfl hbr rfl⟩
    · let st42 := compBranchState st (st.head.mode + 2) in2 cat2Pos tr2
      have hm42 : st42.head.mode = 42 := by dsimp only [st42, compBranchState]; omega
      cases rem with
      | zero =>
        let st46 : KMPSState :=
          { st42 with
            head := { st42.head with mode := 46 },
            comp := { st42.comp with actOff := c, inBrute := true } }
        have hr42 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st42) (st' := st46)
          (hin := hin2) (cat := cat) (by omega) (by omega) rfl rfl
          (by rw [kmpsStepComp_mode42 _ hm42]
              have hnotLt : ¬ st.comp.compT + 1 < st.params.mSteps := by omega
              simp only [st42, st46, hp.c_eq, hnotLt, ↓reduceIte]) hB42 hcat2
        obtain ⟨hc1, _, hc3⟩ := hB.comp_le
        have hc_le_tb : c ≤ st.comp.compT * st.params.b := by
          have : st.comp.compT = st.params.mSteps - 1 := by omega
          rwa [this]
        obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, _, hex33, hB33, hlenM,
          hsmM, hreach46, hcont⟩ :=
          reaches_bruteSearch_to_solve hcomp st46 cat hlenCat hp rfl rfl rfl
            (fun i => hzeroPref i.val (lt_of_lt_of_le i.isLt hc_le_tb))
            ((hB42.with_head_mode ((by decide : 46 ≤ 64).trans h64)).with_comp hc1 hcB hc3)
            hin2 hin2 hcat2 hcat2
        refine ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
          (hreach42.trans hr42).trans hreach46, fun in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2
            hB51 => ?_⟩
        obtain ⟨inP', catP', brIdx', tr', bs', hin', hcatP', hrU, hBU⟩ :=
          hcont in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 hB51
        exact ⟨inP', catP', brIdx', tr', bs', hin', hcatP',
          by simpa only [st46, st42, compBranchState, hact, hbr] using hrU,
          by simpa only [st46, st42, compBranchState, hact, hbr] using hBU⟩
      | succ rem' =>
        have htLt : st.comp.compT + 1 < st.params.mSteps := by omega
        obtain ⟨T2, cat5, in4, tc5, tr4, bs5, hin4, hT2_card, hT2_2K, hd2, hcnt2, hlen5, htc5,
          hslice5, hnode5, hout5, hreachPush, hB40'⟩ :=
          reaches_compPush_gen hcomp st42 cat hlenCat hp hm42 hact htLt (hact ▸ hbig0) hB42 hin2
            rfl hcat2 rfl
        let st40' : KMPSState :=
          { st42 with
            head := { st42.head with
              mode := 40, inPos := in4, tgtIn := in4, catPos := tc5, tgtCat := tc5 },
            comp := { st42.comp with compT := st.comp.compT + 1 }, tour := tr4, bits := bs5 }
        have hzero_rec : ∀ j < (st.comp.compT + 1) * st.params.b,
            cat5.getD (c + j) false = false := by
          intro j hj
          have hjC : c + j < cTot := by
            have := Nat.mul_le_mul_right st.params.b htLt.le
            omega
          rw [hout5 (c + j) hjC (Nat.le_add_right _ _) (Or.inl (Nat.add_lt_add_left hj c))]
          by_cases hge1 : st.comp.compT * st.params.b ≤ j
          · have : (st.comp.compT + 1) * st.params.b =
                st.comp.compT * st.params.b + st.params.b := by ring
            dsimp only [st42, compBranchState]
            rw [ite_eq_left (by omega)]
          · dsimp only [st42, compBranchState] at hge1 ⊢
            rw [ite_eq_right (by omega)]
            exact hzeroPref j (by omega)
        obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
          hreachRec, hcontRec⟩ :=
          ih rem' (Nat.lt_succ_self _) st40' cat5 hlen5 hp rfl hact hbr htLt hzero_rec hB40'
            hin4 hin4 htc5 htc5 (by dsimp only [st40', st42, compBranchState]; omega)
        exact ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
          (hreach42.trans hreachPush).trans hreachRec,
          KMPSUnwindCont.ofPop (st40' := st40') hcomp hlenCat hlen5 hp rfl hact hact rfl rfl htLt
            hT2_card hT2_2K hd2 hcnt2 hslice5 hnode5 hout5 hcontRec⟩

end Cslib.Complexity.CatalyticStep
