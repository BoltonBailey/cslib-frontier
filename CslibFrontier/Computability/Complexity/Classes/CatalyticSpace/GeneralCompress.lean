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
    simp [kmpsStepMachine, kmpsStep, hi, hc, show x.state.head.mode ≠ 0 by omega,
      show ¬x.state.head.mode ≤ 4 by omega, show ¬x.state.head.mode ≤ 13 by omega,
      show ¬x.state.head.mode ≤ 17 by omega, show ¬x.state.head.mode ≤ 24 by omega,
      show ¬x.state.head.mode ≤ 32 by omega, show ¬x.state.head.mode ≤ 39 by omega]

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
    nlinarith [Nat.div_add_mod c p.b, Nat.mod_lt c (by omega : 0 < p.b)]
  have hm_le_mb := Nat.le_mul_of_pos_right p.mSteps hb
  have hmb_ge : c ≤ p.mSteps * p.b := hdiv.trans (Nat.mul_le_mul_right p.b (by omega))
  have h2b_le : 2 ^ p.b ≤ 2 ^ (2 * p.b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2kB : 2 * 2 ^ (2 * p.b) ≤ B := hp.kThr_eq ▸ hp.two_kThr_le_B
  exact ⟨hms ▸ Nat.succ_pos _,
    hm_le_mb.trans ((Nat.le_add_left _ _).trans (hex ▸ hp.extraBase_le_B)),
    (Nat.le_add_right _ _).trans (hex ▸ hp.extraBase_le_B), by simpa [hms] using hdiv,
    by omega, by omega, h2b_le.trans (by omega)⟩

/-- Shared compression-stack offset bounds for `reaches_compPush_gen` and `reaches_compPop_gen`. -/
private theorem KMPSCompParamsOk.compOffsets {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c B cTot t actOff : ℕ} {p : KMPSParams}
    (hp : KMPSCompParamsOk M eS w s c p B cTot) (hact : actOff = 0) (ht : t + 1 < p.mSteps) :
    actOff + c ≤ B ∧ actOff + c ≤ cTot ∧ (c + t * p.b) + 2 * p.b ≤ p.extraBase ∧
    (c + (t + 1) * p.b) + p.b ≤ p.extraBase ∧ (t + 1) * p.b = t * p.b + p.b := by
  have hmul : (t + 2) * p.b ≤ p.mSteps * p.b := Nat.mul_le_mul_right p.b (by omega)
  have h1 : (c + t * p.b) + 2 * p.b = c + (t + 2) * p.b := by ring
  have h2 : (c + (t + 1) * p.b) + p.b = (c + t * p.b) + 2 * p.b := by ring
  have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨hp.extraBase_eq, hp.extraBase_le_B, hp.extraBase_le_cTot⟩
  exact ⟨by omega, by omega, by omega, by omega, add_one_mul t p.b⟩

/-- Every encoded forest vertex code fits strictly below `2 ^ p.b`. -/
private theorem KMPSCompParamsOk.valOf_lt {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c B cTot : ℕ} {p : KMPSParams}
    (hp : KMPSCompParamsOk M eS w s c p B cTot)
    (v : Option (Fin (ptmWCard k (Fintype.card State) w.length s c))) :
    valOf v < 2 ^ p.b := by
  linarith [valOf_le v, hp.wCard_eq, hp.two_wCard_le]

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
    simp only [kmpsGenRegBound, kmpsGenParams] at hB ⊢
    omega
  extraBase_le_cTot := (kmpsGenParams_extraBase_le (k := k) (cardS := Fintype.card State)
    (ic := initCleanCode (k := k) eS w.length s' c M.initial) hlog hs').trans hcTot

/-! ### `kmpsStepComp` mode equation and Euler/bit helpers -/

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
  simp only [kmpsStepComp, h, Nat.reduceEqDiff, ↓reduceIte]

/-- Backward Euler-tour return to a root-entering edge inside `treeFinset σ` recovers
`((none, σ), true)`. -/
private theorem tourPrev_eq_root_of_isNone_and_dir {W c : ℕ} (F : LocalCatForest W c)
    {σ : Fin c → Bool} {t s : ℕ}
    (hnone : LocalCatForest.tourCode (F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true))) = none)
    (hdir : (F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true))).2 = true) :
    F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true)) = ((none, σ), true) := by
  let x₀ : LocalCatForest.Vertex W c × Bool := ((none, σ), true)
  let N := 2 * (F.treeFinset σ).card
  have hNpos : 0 < N :=
    Nat.mul_pos Nat.two_pos (Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩)
  have hper (q r : ℕ) : F.tourNext^[q * N + r] x₀ = F.tourNext^[r] x₀ := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * N + r = (q * N + r) + N by ring, Function.iterate_add_apply,
        (F.tourNext_tree_spec σ).1, ih]
  have hshift : F.tourPrev^[s] (F.tourNext^[t] x₀) = F.tourNext^[(s * N + t - s) % N] x₀ := by
    have := (Nat.le_mul_of_pos_right s hNpos).trans (Nat.le_add_right _ t)
    rw [← hper s t, show s * N + t = s + (s * N + t - s) by omega, Function.iterate_add_apply,
      F.tourPrev_iterate_tourNext, Nat.add_sub_cancel_left]
    conv_lhs => rw [← Nat.div_add_mod (s * N + t - s) N, mul_comm N _]
    exact hper _ _
  rw [hshift] at hnone hdir ⊢
  have hrem0 : (s * N + t - s) % N = 0 := Classical.byContradiction fun hne =>
    F.tourNext_ne_root_true (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hNpos) ⟨hnone, hdir⟩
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
  split_ifs with hi
  · exact hget i hi
  · exact (Nat.testBit_lt_two_pow
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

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
    simpa only [← hbr, boundedRank, show (x.1, true) = x from Prod.ext rfl hd.symm] using hbrU
  rcases h1 : LocalCatForest.tourCode (F.tourPrev^[s] x) with _ | _
  · rcases h2 : (F.tourPrev^[s] x).2 with _ | _
    · simp [h1, h2] at hbr'
    · exact ⟨rfl, rfl, Option.some.inj (by simpa [h1, h2] using hbr'),
        hT ▸ tourPrev_eq_root_of_isNone_and_dir F (hT ▸ h1) (hT ▸ h2)⟩
  · simp [h1] at hbr'

/-- A bit-slice update starting at `off ≥ c` leaves the prefix slice `catSlice _ 0 c` unchanged. -/
private theorem catSlice_eq_of_disjoint_getD {cat cat' : List Bool} {c off len cTot : ℕ}
    {f : ℕ → Bool} (hc : c ≤ cTot) (hdisj : c ≤ off)
    (hget : ∀ j < cTot, cat'.getD j false =
      if off ≤ j ∧ j < off + len then f j else cat.getD j false) :
    catSlice cat' 0 c = catSlice cat 0 c := by
  funext i
  dsimp only [catSlice]
  rw [zero_add, hget i.val (lt_of_lt_of_le i.isLt hc), ite_eq_right (by omega)]

/-- Reconstruct full list equality when `cat'` agrees with `cat` on `[off .. off + len)` and
outside `[off .. off + len)`. -/
private theorem cat_eq_of_region_and_outside {cat' cat : List Bool} {off len cTot : ℕ}
    (hlen' : cat'.length = cTot) (hlen : cat.length = cTot)
    (hin : ∀ i < len, cat'.getD (off + i) false = cat.getD (off + i) false)
    (hout : ∀ j < cTot, (j < off ∨ off + len ≤ j) → cat'.getD j false = cat.getD j false) :
    cat' = cat :=
  list_eq_of_length_and_getD false (hlen'.trans hlen.symm) fun j hj => by
    rw [hlen'] at hj
    by_cases h : off ≤ j ∧ j < off + len
    · simpa only [Nat.add_sub_cancel' h.1] using hin (j - off) (by omega)
    · exact hout j hj (by omega)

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
  have ⟨hexB, hexC⟩ : _ ∧ _ := ⟨hp.extraBase_le_B, hp.extraBase_le_cTot⟩
  intro r
  induction r with
  | zero =>
    intro _
    have hstEq :
        { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := st.head.tgtCat,
            tgtCat := st.head.tgtCat },
          comp := { st.comp with brIdx := 0 } } := by
      rcases st with ⟨⟨_, _, _, _, _⟩, _, ⟨_, _, _, _, _⟩, _, _, _, _, _, _⟩
      simp_all
    exact ⟨cat, st.head.tgtCat, hlenCat, htgtCat,
      fun j _ => by rw [ite_eq_right (by omega)],
      by simpa only [← hstEq] using
        reaches_align_gen hcomp.toIsKMPSCoreMachine st cat (by omega) hB hin htgtIn hcat htgtCat,
      hstEq ▸ hB.with_head_align⟩
  | succ r ih =>
    intro hr
    obtain ⟨catR, tcR, hlenR, htcR, hgetR, hreachR, hBR⟩ := ih (by omega)
    let stR : KMPSState := { st with
      head := { st.head with mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
      comp := { st.comp with brIdx := r } }
    have ⟨haddr_lt, haddrB⟩ : c + r < cTot ∧ c + r ≤ B := ⟨by omega, by omega⟩
    let stNext : KMPSState := { st with
      head := { st.head with
        mode := mLoop, inPos := st.head.tgtIn, catPos := c + r, tgtCat := c + r },
      comp := { st.comp with brIdx := r + 1 } }
    have hrStep := reaches_seekCat_step_gen hcomp.toIsKMPSCoreMachine (m2 := mFlip) (addr := c + r)
      (st := stR) (st' := stNext) (hin := htgtIn) (htgtIn := htgtIn) (cat := catR)
      (fl := catR.getD (c + r) false) (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 40) hmLoop))
      (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 40) hmFlip)) (hmFlip64.trans hp.sixtyfour_le_B)
      hBR htcR htcR haddr_lt.le haddrB
      ((hcomp.comp_eq _ hmLoop (fun h => absurd h hmLoop54) rfl rfl).trans
        (hstep1 r catR tcR (by omega)))
      ((hcomp.comp_eq _ hmFlip (fun h => absurd h hmFlip54) rfl rfl).trans
        (hstep2 r catR (by omega) hlenR hgetR)) rfl rfl
    refine ⟨_, c + r, by rw [length_ite_flipBitList, hlenR], haddr_lt.le, fun j hj => ?_,
      hreachR.trans hrStep, (hBR.with_head (hmLoop64.trans hp.sixtyfour_le_B)
        hBR.head_le.2.2.1 hBR.head_le.2.2.1 haddrB haddrB).with_comp hc1 hc2 (by omega)⟩
    rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
    by_cases hja : j = c + r
    · simp [hja, show c ≤ c + r ∧ c + r < c + (r + 1) from ⟨Nat.le_add_right _ _, by omega⟩]
    · rw [ite_eq_right hja, hgetR j hj]
      simp [show (c ≤ j ∧ j < c + r) ↔ (c ≤ j ∧ j < c + (r + 1)) by omega]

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
  have hexC := hp.extraBase_le_cTot
  obtain ⟨cat', tc', hlen', htc', hget', hreach', hB'⟩ :=
    reaches_zeroPrefix_loop_gen hcomp (mLoop := 52) (mFlip := 53) (N := c) st cat hlenCat hp
      hmode (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hidx0 le_rfl
      hB hin htgtIn hcat htgtCat (fun r _ _ hr => by simp [kmpsStepComp, hp.c_eq, hr])
      (fun r catR hr hlenR _ => by
        dsimp only
        rw [catalyticTape_at_nat (show c + r < catR.length by omega)]
        simp [kmpsStepComp]) c le_rfl
  let stEnd : KMPSState := { st with
    head := { st.head with mode := 52, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
    comp := { st.comp with brIdx := c } }
  have hrEnd := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := stEnd)
    (st' := { stEnd with
      head := { stEnd.head with mode := 54 },
      comp := { stEnd.comp with actOff := 0, inBrute := false } })
    (hin := htgtIn) (cat := cat') (show 40 ≤ 52 by decide) (fun h => by simp [stEnd] at h) rfl rfl
    (by simp [kmpsStepComp, stEnd, hp.c_eq]) hB' htc'
  exact ⟨cat', tc', hlen', htc', fun j hj => by rw [hget' j hj, two_mul], hreach'.trans hrEnd,
    (hB'.with_head_mode ((by decide : 54 ≤ 64).trans hp.sixtyfour_le_B)).with_comp hB.comp_le.1
      (Nat.zero_le _) hcB⟩

private theorem exists_zero_bit_of_succ_lt {c m : ℕ} (hm : m + 1 < 2 ^ c) :
    ∃ z < c, m.testBit z = false := by
  by_contra hall
  push Not at hall
  have hmod : m % 2 ^ c = 2 ^ c - 1 := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < c <;> simp [hj, hall]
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
  have ⟨hpc, hexB, hexC⟩ : _ ∧ _ ∧ _ := ⟨hp.c_eq, hp.extraBase_le_B, hp.extraBase_le_cTot⟩
  have hzero := exists_zero_bit_of_succ_lt hm
  let z0 := Nat.find hzero
  have ⟨hz0_lt, hz0_false⟩ := Nat.find_spec hzero
  have hz0_ones (j) (hj : j < z0) : m.testBit j = true :=
    Bool.eq_true_of_not_eq_false fun hf => Nat.find_min hzero hj ⟨hj.trans hz0_lt, hf⟩
  let st49 : KMPSState := { st with
    head := { st.head with mode := 49, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
    comp := { st.comp with brIdx := 0 } }
  have hr48 := reaches_align_comp_noflip_gen hcomp (w := w) (st := st) (st' := st49) (hin := hin)
    (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by simp [kmpsStepComp, hmode, st49])
  obtain ⟨catZ, tcZ, hlenZ, htcZ, hgetZ, hreachZ, hBZ⟩ :=
    reaches_zeroPrefix_loop_gen hcomp (mLoop := 49) (mFlip := 50) (N := z0) st49 cat hlenCat hp
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hz0_lt.le
      ((hB.with_head_align.with_head_mode ((by decide : 49 ≤ 64).trans hp.sixtyfour_le_B)).with_comp
        hc1 hc2 (Nat.zero_le _)) htgtIn htgtIn htgtCat htgtCat
      (fun r _ _ hr => by simp [kmpsStepComp, st49, hpc, show r < c by omega])
      (fun r catR hr hlenR hgetR => by
        dsimp only
        rw [catalyticTape_at_nat (show c + r < catR.length by omega), hgetR (c + r) (by omega),
          ite_eq_right (by omega), hbits ⟨r, hr.trans hz0_lt⟩, hz0_ones r hr]
        simp [kmpsStepComp, st49]) z0 le_rfl
  let stZ : KMPSState := { st49 with
    head := { st49.head with catPos := tcZ, tgtCat := tcZ },
    comp := { st49.comp with brIdx := z0 } }
  have ⟨haddrZ_lt, haddrZB⟩ : c + z0 < cTot ∧ c + z0 ≤ B := ⟨by omega, by omega⟩
  have hbit0 : catZ.getD (c + z0) false = false := by
    rw [hgetZ (c + z0) haddrZ_lt, ite_eq_right (by omega), hbits ⟨z0, hz0_lt⟩, hz0_false]
  have hr49_50 := reaches_seekCat_step_gen hcomp.toIsKMPSCoreMachine (m2 := 50) (addr := c + z0)
    (st := stZ) (st' := { stZ with
      head := { stZ.head with mode := 46, catPos := c + z0, tgtCat := c + z0 } })
    (hin := htgtIn) (htgtIn := htgtIn) (cat := catZ) (fl := true) (show (49 : ℕ) ≠ 0 by decide)
    (by decide) ((by decide : 50 ≤ 64).trans hp.sixtyfour_le_B) hBZ htcZ htcZ haddrZ_lt.le haddrZB
    ((hcomp.comp_eq _ (show 40 ≤ 49 by decide) (fun h => by simp [stZ, st49] at h) rfl rfl).trans
      (by simp +zetaDelta [kmpsStepComp, hpc, hz0_lt]))
    ((hcomp.comp_eq _ (show 40 ≤ 50 by decide) (fun h => by simp at h) rfl rfl).trans (by
      rw [catalyticTape_at_nat (hlenZ.symm ▸ haddrZ_lt), hbit0]
      simp [kmpsStepComp, stZ, st49])) rfl rfl
  refine ⟨flipBitList catZ (c + z0), c + z0, z0, by simp [hlenZ], haddrZ_lt.le,
    fun i => ?_, fun j hj hout => ?_,
    (hr48.trans hreachZ).trans (by simpa only [↓reduceIte] using hr49_50),
    hBZ.with_head ((by decide : 46 ≤ 64).trans hp.sixtyfour_le_B) hBZ.head_le.2.2.1
      hBZ.head_le.2.2.1 haddrZB haddrZB⟩
  · rw [getD_flipBitList (hlenZ.symm ▸ haddrZ_lt), Nat.testBit_add_one_of_lowest hz0_false hz0_ones]
    rcases lt_trichotomy i.val z0 with hlt | hiz | hgt
    · rw [ite_eq_right (by omega), hgetZ _ (by omega), ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_left hlt.le, hz0_ones _ hlt]
      rfl
    · rw [hiz, ite_eq_left rfl, hbit0, ite_eq_left le_rfl, hz0_false]
    · rw [ite_eq_right (by omega), hgetZ _ (by omega), ite_eq_right (by omega),
        ite_eq_right (not_le_of_gt hgt), hbits i]
  · rw [getD_flipBitList (hlenZ.symm ▸ haddrZ_lt), ite_eq_right (by omega), hgetZ j hj,
      ite_eq_right (by omega)]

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
  let st10 : KMPSState := { st with
    head := { st.head with mode := 10, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
    tour := { st.tour with
      fwd := true, node := 0, dir := true, steps := 0,
      goal := 2 * st.params.kThr, loopRet := st.head.mode + 1 } }
  have hr40 := reaches_align_comp_noflip_gen hcomp (w := w) (st := st) (st' := st10) (hin := hin)
    (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by rcases hmode with hm | hm <;> simp [kmpsStepComp, st10, hm])
  obtain ⟨_, htsi, htr, _, htc2, _, _⟩ := hB.tour_le
  obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hrest1, hreach10, hB1⟩ :=
    reaches_sizeTest_gen hcomp.toIsKMPSCoreMachine st10 cat hlenCat hp.toKMPSCoreParamsOk
      rfl rfl rfl rfl rfl rfl (hoff.trans hp.extraBase_le_B) (hoff.trans hp.extraBase_le_cTot)
      ((hB.with_head_align.with_head_mode
        ((by decide : 10 ≤ 64).trans hp.sixtyfour_le_B)).with_tour
        (Nat.zero_le _) htsi htr (Nat.zero_le _) htc2 hp.two_kThr_le_B
        ((show st.head.mode + 1 ≤ 64 by omega).trans hp.sixtyfour_le_B))
      htgtIn htgtIn htgtCat htgtCat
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
  let x1 := (ptmForest M eS w s c).tourNext^[2 * st.params.kThr]
    ((none, catSlice cat st.comp.actOff c), true)
  let st9 : KMPSState := { st with
    head := { st.head with mode := 9 },
    tour := { st.tour with
      fwd := false, goal := 2 * st.params.kThr, steps := 0, loopRet := st.head.mode + 1 } }
  have hrStep := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st) (st' := st9) (hin := hin1)
    (cat := cat1) (by omega) (by omega) hieq hceq
    (by rcases hmode with hm | hm <;> simp [kmpsStepComp, st9, hm, hsteps]) hB1 hcat1
  obtain ⟨htn1, htsi1, htr1, _, htc1, _, _⟩ := hB1.tour_le
  have hB9 : st9.Bounded B :=
    (hB1.with_head_mode ((by decide : 9 ≤ 64).trans hp.sixtyfour_le_B)).with_tour htn1 htsi1 htr1
      (Nat.zero_le _) htc1 hp.two_kThr_le_B
      ((show st.head.mode + 1 ≤ 64 by omega).trans hp.sixtyfour_le_B)
  have hnode9 : st9.tour.node ≤ st9.params.wCard :=
    hp.wCard_eq.symm ▸ hnode ▸ valOf_le (LocalCatForest.tourCode x1)
  obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
    hreach9, hB2⟩ :=
    reaches_tourWalkN_gen hcomp.toIsKMPSCoreMachine st9 cat1 hlen1 hp.toKMPSCoreParamsOk
      rfl hnode9 (Nat.zero_le _) (hoff.trans hp.extraBase_le_B) (hoff.trans hp.extraBase_le_cTot)
      hB9 hin1 (hieq ▸ hin1) hcat1 (hceq ▸ hcat1)
  have hst9x : ((nodeOf _ st9.tour.node (le_of_le_of_eq hnode9 hp.wCard_eq),
      catSlice cat1 st9.comp.actOff c), st9.tour.dir) = x1 :=
    Prod.ext (Prod.ext (by simp only [st9, x1, hnode, LocalCatForest.tourCode, nodeOf_valOf])
      hslice1) hdir
  have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen2
    (by simpa only [st9, x1, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hst9x,
      LocalCatForest.tourPrev_iterate_tourNext, LocalCatForest.tourTape] using hslice2)
    (fun j hj hout => (hout2 j hj hout).trans (hout1 j hj hout))
  exact ⟨in2, cat2Pos, _, hin2, hcat2,
    hrStep.trans (by simpa only [st9, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hst9x,
      hcat2_eq] using hreach9),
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
        cat1Pos ≤ cTot ∧
        let st33 := compBranchState st 33 in1 cat1Pos tr1
        KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st33 hin1 cat) ∧
          st33.Bounded B) ∨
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
  let stMid := compBranchState st (st.head.mode + 1) in1 cat1Pos
    { st.tour with
      fwd := true,
      node := valOf (LocalCatForest.tourCode (F.tourNext^[T1] ((none, σ), true))),
      dir := (F.tourNext^[T1] ((none, σ), true)).2, scanUp := scanU1, scanIdx := scanI1,
      ret := ret1, steps := T1, goal := 2 * st.params.kThr, loopRet := st.head.mode + 1 }
  by_cases hsm : (F.treeFinset σ).card < st.params.kThr
  · have hr33 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := stMid)
      (st' := compBranchState st 33 in1 cat1Pos stMid.tour) (hin := hin1) (cat := cat)
      (show 40 ≤ st.head.mode + 1 by omega) (fun (h : st.head.mode + 1 = 54) => by omega) rfl rfl
      (by rcases hmode with hm | hm <;> simp +zetaDelta [kmpsStepComp, hm, hsm]) hB1 hcat1
    exact Or.inl ⟨hsm, in1, cat1Pos, stMid.tour, hin1, hcat1, (hrest1 hsm ▸ hreachT).trans hr33,
      hB1.with_head_mode ((by decide : 33 ≤ 64).trans hp.sixtyfour_le_B)⟩
  · have hT1_eq : T1 = 2 * st.params.kThr := min_eq_right (by omega)
    obtain ⟨in2, cat2Pos, tr2, hin2, hcat2, hreachBack, hB2⟩ :=
      reaches_compWalkBack_gen hcomp stMid cat cat1 hlenCat hlen1 hp
        (hmode.imp (by simp [stMid, ·]) (by simp [stMid, ·])) hoff hT1_eq
        (by simp +zetaDelta [hT1_eq]) (by simp +zetaDelta [hT1_eq])
        (by simpa only [F, σ, T1, hT1_eq] using hslice1) hout1 hB1 hin1 rfl hcat1 rfl
    exact Or.inr ⟨by omega, in2, cat2Pos, tr2, hin2, hcat2, hreachT.trans hreachBack, hB2⟩

/-- Shared bit-slice read-and-load phase (`modeStart → 14 → retMode → tourMode`) reused by both
compression push (`42 → 14 → 43 → 11`) and compression pop (`54 → 14 → 55 → 13`). -/
private theorem reaches_compStackRead {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot off len val retMode tourMode node' goal' loopRet' : ℕ}
    {fwd' : Bool} (st0 : KMPSState) (comp' : KMPSComp) (cat : List Bool)
    (hlenCat : cat.length = cTot) (hp : KMPSCompParamsOk M eS w s c st0.params B cTot)
    (hm0 : 40 ≤ st0.head.mode) (hm0_ne54 : st0.head.mode = 54 → st0.comp.compT ≠ 0)
    (hieq : st0.head.inPos = st0.head.tgtIn) (hceq : st0.head.catPos = st0.head.tgtCat)
    (hin0 : st0.head.inPos < w.length + 2) (hcat0 : st0.head.catPos ≤ cTot)
    (hstep0 : kmpsStepComp ⟨st0, inputSymAt w ⟨st0.head.inPos, hin0⟩,
      catalyticTape cat (st0.head.catPos : ℤ)⟩ =
      .cont { st0 with
        head := { st0.head with mode := 14 }, comp := comp',
        bits := KMPSBits.mk off len 0 0 1 true retMode } .stay false .stay)
    (hret : 40 ≤ retMode ∧ retMode ≠ 54 ∧ retMode ≤ 64)
    (htourB : tourMode ≤ 64 ∧ loopRet' ≤ 64)
    (hc_off : c ≤ off) (hend : off + len ≤ st0.params.extraBase) (h2lenB : 2 ^ len ≤ B)
    (hval : readBitsVal cat off len = val) (hnodeB : node' ≤ B) (hgoalB : goal' ≤ B)
    (hB0 : st0.Bounded B) (hcompB : comp'.compT ≤ B ∧ comp'.actOff ≤ B ∧ comp'.brIdx ≤ B)
    (hstepRet : ∀ tc (cat3 : List Bool) (hinT : st0.head.tgtIn < w.length + 2),
      let stRet : KMPSState :=
        { st0 with
          head := { st0.head with
            mode := retMode, inPos := st0.head.tgtIn, catPos := tc, tgtCat := tc },
          comp := comp', bits := KMPSBits.mk off len len val (2 ^ len) true retMode }
      kmpsStepComp ⟨stRet, inputSymAt w ⟨st0.head.tgtIn, hinT⟩, catalyticTape cat3 (tc : ℤ)⟩ =
        .cont { stRet with
          head := { stRet.head with mode := tourMode },
          tour := { st0.tour with
            fwd := fwd', node := node', dir := true, steps := 0, cnt := 0, goal := goal',
            loopRet := loopRet' } } .stay false .stay) :
    ∃ (cat3 : List Bool) (tc3 : ℕ),
      cat3.length = cTot ∧ tc3 ≤ cTot ∧
      catSlice cat3 0 c = catSlice cat 0 c ∧
      (∀ j < cTot, cat3.getD j false =
        if off ≤ j ∧ j < off + len then false else cat.getD j false) ∧
      let stOut : KMPSState :=
        { st0 with
          head := { st0.head with
            mode := tourMode, inPos := st0.head.tgtIn, catPos := tc3, tgtCat := tc3 },
          comp := comp',
          tour := { st0.tour with
            fwd := fwd', node := node', dir := true, steps := 0, cnt := 0, goal := goal',
            loopRet := loopRet' },
          bits := KMPSBits.mk off len len val (2 ^ len) true retMode }
      KMPSGenReaches mach w B cTot (kmpsCfg w st0 hin0 cat)
        (kmpsCfg w stOut (show st0.head.tgtIn < w.length + 2 from hieq ▸ hin0) cat3) ∧
        stOut.Bounded B := by
  have h64 := hp.sixtyfour_le_B
  let st14 : KMPSState :=
    { st0 with
      head := { st0.head with mode := 14 }, comp := comp',
      bits := KMPSBits.mk off len 0 0 1 true retMode }
  have hendC := hend.trans hp.extraBase_le_cTot
  have hendB := hend.trans hp.extraBase_le_B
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
      head := { st0.head with
        mode := retMode, inPos := st0.head.tgtIn, catPos := tc3, tgtCat := tc3 },
      comp := comp', bits := KMPSBits.mk off len len val (2 ^ len) true retMode }
  have hBRet : stRet.Bounded B := by simpa only [stRet, st14, hval] using hB3
  have hrRet := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := stRet)
    (st' := { stRet with
      head := { stRet.head with mode := tourMode },
      tour := { st0.tour with
        fwd := fwd', node := node', dir := true, steps := 0, cnt := 0, goal := goal',
        loopRet := loopRet' } })
    (hin := hinT) (cat := cat3) hret.1 (fun h => absurd h hret.2.1) rfl rfl
    (hstepRet tc3 cat3 hinT) hBRet htc3
  have hget3' (j) (hj : j < cTot) := by simpa only [st14, true_and] using hget3 j hj
  refine ⟨cat3, tc3, hlen3, htc3,
    catSlice_eq_of_disjoint_getD (hc_off.trans ((Nat.le_add_right _ _).trans hendC)) hc_off hget3',
    hget3', (hr0.trans (by simpa only [stRet, st14, hval] using hreach14)).trans hrRet, ?_⟩
  simp only [KMPSState.Bounded, stRet] at hBRet ⊢
  omega

/-- Shared zero-slice bit-write transition (`mode_0 → 16 → retMode`) reused by both compression
push (`44 → 16 → 45`) and compression pop (`56 → 16 → 54`). -/
private theorem reaches_compStackWrite {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot off len val retMode : ℕ}
    (st0 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st0.params B cTot)
    (hm0 : 40 ≤ st0.head.mode ∧ st0.head.mode ≠ 54)
    (hieq : st0.head.inPos = st0.head.tgtIn) (hceq : st0.head.catPos = st0.head.tgtCat)
    (hin0 : st0.head.inPos < w.length + 2) (hcat0 : st0.head.catPos ≤ cTot)
    (hstep0 : kmpsStepComp ⟨st0, inputSymAt w ⟨st0.head.inPos, hin0⟩,
      catalyticTape cat (st0.head.catPos : ℤ)⟩ =
      .cont { st0 with
        head := { st0.head with mode := 16 },
        bits := KMPSBits.mk off len 0 val 1 false retMode } .stay false .stay)
    (hc_off : c ≤ off) (hend : off + len ≤ st0.params.extraBase)
    (hvalB : val ≤ B) (hretB : retMode ≤ 64) (hB0 : st0.Bounded B)
    (hzero : ∀ j < cTot, off ≤ j ∧ j < off + len → cat.getD j false = false) :
    ∃ (cat' : List Bool) (tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      catSlice cat' 0 c = catSlice cat 0 c ∧
      (∀ i < len, cat'.getD (off + i) false = val.testBit i) ∧
      (∀ j < cTot, (j < off ∨ off + len ≤ j) → cat'.getD j false = cat.getD j false) ∧
      let stOut : KMPSState :=
        { st0 with
          head := { st0.head with
            mode := retMode, inPos := st0.head.tgtIn, catPos := tc', tgtCat := tc' },
          bits := KMPSBits.mk off len len val 1 false retMode }
      KMPSGenReaches mach w B cTot (kmpsCfg w st0 hin0 cat)
        (kmpsCfg w stOut (show st0.head.tgtIn < w.length + 2 from hieq ▸ hin0) cat') ∧
        stOut.Bounded B := by
  have h64 := hp.sixtyfour_le_B
  have hendC := hend.trans hp.extraBase_le_cTot
  have hendB := hend.trans hp.extraBase_le_B
  let st16 : KMPSState := { st0 with
    head := { st0.head with mode := 16 },
    bits := KMPSBits.mk off len 0 val 1 false retMode }
  have hr0 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st0) (st' := st16) (hin := hin0)
    (cat := cat) hm0.1 (fun h => absurd h hm0.2) hieq hceq hstep0 hB0 hcat0
  have hB16 : st16.Bounded B := by
    simp only [KMPSState.Bounded, st16] at hB0 ⊢
    omega
  obtain ⟨cat', tc', hlen', htc', _, hget', hreach16, hB'⟩ :=
    reaches_writeBits_gen hcomp.toIsKMPSCoreMachine st16 cat hlenCat rfl rfl hendC hendB hB16 h64
      hin0 (show st0.head.tgtIn < w.length + 2 from hieq ▸ hin0) hcat0 (hceq ▸ hcat0)
  refine ⟨cat', tc', hlen', htc',
    catSlice_eq_of_disjoint_getD (hc_off.trans ((Nat.le_add_right _ _).trans hendC)) hc_off hget',
    fun i hi => ?_, fun j hj hout => ?_, hr0.trans hreach16, hB'⟩
  · have hjC : off + i < cTot := (Nat.add_lt_add_left hi off).trans_le hendC
    have hinW : off ≤ off + i ∧ off + i < off + len :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi off⟩
    rw [hget' (off + i) hjC, ite_eq_left hinW, hzero (off + i) hjC hinW, Bool.false_xor,
      add_tsub_cancel_left]
  · rw [hget' j hj, ite_eq_right (show ¬(off ≤ j ∧ j < off + len) by omega)]

/-- Aligned compression-stack state with updated mode, heads, `comp`, `tour`, and `bits`. -/
private abbrev compStackStage (st : KMPSState) (mode inP catP : ℕ) (comp' : KMPSComp)
    (tr : KMPSTour) (bs : KMPSBits) : KMPSState :=
  { st with
    head := { st.head with
      mode := mode, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP },
    comp := comp', tour := tr, bits := bs }

/-- Shared post-tour non-active tape read (`c ≤ j`) used by both `reaches_compPush_gen` and
`reaches_compPop_gen`. -/
private theorem compStack_mid_getD {catMid catRead cat0 : List Bool}
    {actOff c cTot offR lenR j : ℕ}
    (hact : actOff = 0) (hj : j < cTot) (hge : c ≤ j)
    (hout : ∀ j < cTot, (j < actOff ∨ actOff + c ≤ j) →
      catMid.getD j false = catRead.getD j false)
    (hget : ∀ j < cTot, catRead.getD j false =
      if offR ≤ j ∧ j < offR + lenR then false else cat0.getD j false) :
    catMid.getD j false =
      if offR ≤ j ∧ j < offR + lenR then false else cat0.getD j false :=
  (hout j hj (Or.inr (by simpa only [hact, zero_add] using hge))).trans (hget j hj)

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
  obtain ⟨_, hmB, _, _, _, h2b_le_B, hpb_le_B⟩ := hp.derived
  obtain ⟨hcB, hcC, hoff1_end, hoff2_end, h1b⟩ := hp.compOffsets hact htLt
  obtain ⟨cat3, tc3, hlen3, htc3, hslice3, hget3, hrRead, hB11⟩ :=
    reaches_compStackRead (retMode := 43) (tourMode := 11) (node' := 0) (goal' := rT)
      (loopRet' := 44) (fwd' := true) hcomp st42 st42.comp cat hlenCat hp (by omega) (by omega)
      hieq hceq hin2 hcat2 (by simp [kmpsStepComp, hmode, hp.c_eq, htLt])
      ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ (Nat.le_add_right _ _) hoff1_end
      h2b_le_B rfl (Nat.zero_le _) ((readBitsVal_lt cat off1 (2 * p.b)).le.trans h2b_le_B)
      hB42 hB42.comp_le (fun _ _ _ => by simp +zetaDelta [kmpsStepComp])
  let st11 := compStackStage st42 11 st42.head.tgtIn tc3 st42.comp
    { st42.tour with
      fwd := true, node := 0, dir := true, steps := 0, cnt := 0, goal := rT, loopRet := 44 }
    (KMPSBits.mk off1 (2 * p.b) (2 * p.b) rT (2 ^ (2 * p.b)) true 43)
  have hrT_lt : rT < p.kThr := hp.kThr_eq.symm ▸ readBitsVal_lt cat off1 (2 * p.b)
  have hslice3' : catSlice cat3 st11.comp.actOff c = σ := by simpa only [st11, hact] using hslice3
  have hinT : st42.head.tgtIn < w.length + 2 := hieq ▸ hin2
  obtain ⟨T2, cnt2, cat4, in4, cat4Pos, scanI4, ret4, scanU4, hin4, hT2_2K, hlen4, hcat4,
    hslice4, hout4, hltSpec4, _, hreach11, hB4⟩ :=
    reaches_findRank_gen hcomp.toIsKMPSCoreMachine st11 cat3 hlen3 hp.toKMPSCoreParamsOk
      rfl rfl rfl rfl rfl rfl hrT_lt.le (Or.inl (hslice3'.symm ▸ lt_of_lt_of_le hrT_lt hbig))
      hcB hcC hB11 hinT hinT htc3 htc3
  obtain ⟨hT2_card, hd2, hcnt2, _⟩ := hltSpec4 (hslice3'.symm ▸ lt_of_lt_of_le hrT_lt hbig)
  rw [hslice3'] at hT2_card hd2 hcnt2
  let x2 := F.tourNext^[T2] ((none, σ), true)
  let st44 := compStackStage st11 44 in4 cat4Pos st11.comp
    { st11.tour with
      node := valOf (LocalCatForest.tourCode x2), dir := x2.2, scanUp := scanU4,
      scanIdx := scanI4, ret := ret4, steps := T2, cnt := cnt2 } st11.bits
  obtain ⟨cat5, tc5, hlen5, htc5, hslice5, hnode5, hout5, hrWrite, hB5⟩ :=
    reaches_compStackWrite (off := off2) (len := p.b) (val := valOf (LocalCatForest.tourCode x2))
      (retMode := 45) hcomp st44 cat4 hlen4 hp ⟨show 40 ≤ 44 by decide, show 44 ≠ 54 by decide⟩
      rfl rfl hin4 hcat4 (by simp +zetaDelta [kmpsStepComp, hp.c_eq]) (Nat.le_add_right _ _)
      hoff2_end ((hp.valOf_lt _).le.trans hpb_le_B)
      (by decide) (by simpa only [st44, st11, x2, F, σ, p, hact, hslice3] using hB4)
      (fun j hj ⟨h1, h2⟩ => by
        dsimp only [off1, off2, p] at h1 h2 hget3
        exact (compStack_mid_getD hact hj ((Nat.le_add_right _ _).trans h1) hout4 hget3).trans
          (ite_eq_left (by omega)))
  let st45 := compStackStage st44 45 in4 tc5 st44.comp st44.tour
    (KMPSBits.mk off2 p.b p.b (valOf (LocalCatForest.tourCode x2)) 1 false 45)
  have hr45 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st45)
    (st' := { st45 with
      head := { st45.head with mode := 40 },
      comp := { st45.comp with compT := st42.comp.compT + 1 } }) (hin := hin4) (cat := cat5)
    (show 40 ≤ 45 by decide) (fun h => by simp [st45] at h) rfl rfl
    (by simp [kmpsStepComp, st45, st44, st11]) hB5 htc5
  exact ⟨T2, cat5, in4, tc5, st44.tour, st45.bits, hin4, hT2_card, hT2_2K, hd2, hcnt2, hlen5,
    htc5, hslice5.trans (by simpa only [st11, x2, F, σ, p, hact, hslice3] using hslice4), hnode5,
    fun j hj hge ho => (hout5 j hj ho).trans (compStack_mid_getD hact hj hge hout4 hget3),
    ((hrRead.trans (by simpa only [st44, st11, x2, F, σ, p, hact, hslice3] using hreach11)).trans
      hrWrite).trans hr45,
    (hB5.with_head_mode ((by decide : 40 ≤ 64).trans hp.sixtyfour_le_B)).with_comp
      (htLt.le.trans hmB) (hact.symm ▸ Nat.zero_le _) hB42.comp_le.2.2⟩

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
  let F := ptmForest M eS w s c
  let x2 := F.tourNext^[T2] ((none, catSlice cat 0 c), true)
  let node2 := valOf (LocalCatForest.tourCode x2)
  obtain ⟨hd, hcB, hcC, hoff1_end, hoff2_end, h1b⟩ :=
    And.intro hp.derived (hp.compOffsets hact htLt)
  obtain ⟨cat6, tc6, hlen6, htc6, hslice6, hget6, hrRead, hB13u⟩ :=
    reaches_compStackRead (retMode := 55) (tourMode := 13) (node' := node2) (goal' := 2 * p.kThr)
      (loopRet' := 56) (fwd' := false) hcomp st54 { st54.comp with compT := tCur } cat5 hlen5 hp
      (by omega) (by omega) hieq hceq hin5 hcat5
      (by simp [kmpsStepComp_mode54 ⟨st54, _, _⟩ hmode, hp.c_eq, hcompT])
      ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ (Nat.le_add_right _ _) hoff2_end
      hd.2.2.2.2.2.2 (readBitsVal_of_bits_eq (hp.valOf_lt (LocalCatForest.tourCode x2)) hnode5)
      ((hp.valOf_lt (LocalCatForest.tourCode x2)).le.trans hd.2.2.2.2.2.2)
      hp.two_kThr_le_B hB54 ⟨(Nat.le_succ _).trans (htLt.le.trans hd.2.1),
        hact.symm ▸ Nat.zero_le _, hB54.comp_le.2.2⟩ fun _ _ _ => by simp +zetaDelta [kmpsStepComp]
  let st13u := compStackStage st54 13 st54.head.tgtIn tc6 { st54.comp with compT := tCur }
    { st54.tour with fwd := false, node := node2, dir := true, steps := 0, cnt := 0,
                     goal := 2 * p.kThr, loopRet := 56 }
    (KMPSBits.mk (c + (tCur + 1) * p.b) p.b p.b node2 (2 ^ p.b) true 55)
  obtain ⟨sU, cntU, cat7, in7, cat7Pos, scanI7, ret7, fwd7, scanU7, hin7, _, hlen7, hcat7,
    hslice7, hout7, hbrU, hreach13u, hB7⟩ :=
    reaches_unwindBounded_gen hcomp.toIsKMPSCoreMachine st13u cat6 hlen6 hp.toKMPSCoreParamsOk rfl
      (hp.wCard_eq.symm ▸ valOf_le _) (Nat.zero_le _) (by simpa [st13u] using hp.two_kThr_le_B) hcB
      hcC hB13u (hieq ▸ hin5 : st54.head.tgtIn < _) (hieq ▸ hin5 : st54.head.tgtIn < _) htc6 htc6
  have hx2_pair : ((nodeOf _ node2 (valOf_le _), catSlice cat6 st13u.comp.actOff c), true) = x2 :=
    tourState_eta (valOf_le _) rfl (by simpa only [st13u, hact] using hslice6.trans hslice5)
      hd2.symm
  obtain ⟨_, _, hcntU_eq, hxU_eq⟩ := unwindBounded_of_rank F rfl hd2
    (boundedRank_eq_some_of_mem F hT2_card hT2_2K (Prod.ext rfl hd2) hcnt2)
    (by simpa only [st13u, Nat.sub_zero, hx2_pair] using hbrU)
  let st56 := compStackStage st13u 56 in7 cat7Pos st13u.comp { st13u.tour with
    fwd := fwd7, node := valOf (LocalCatForest.tourCode (F.tourPrev^[sU] x2)),
    dir := (F.tourPrev^[sU] x2).2, scanUp := scanU7, scanIdx := scanI7, ret := ret7,
    steps := 0 + sU, cnt := readBitsVal cat (c + tCur * p.b) (2 * p.b) } st13u.bits
  have hcat7_out (j) (hj : j < cTot) (hge : c ≤ j) : cat7.getD j false =
      if c + tCur * st54.params.b ≤ j ∧ j < c + tCur * st54.params.b + 2 * st54.params.b
      then false else cat.getD j false := (compStack_mid_getD hact hj hge hout7 hget6).trans
    (if h2 : c + (tCur + 1) * st54.params.b ≤ j ∧ j < c + (tCur + 1) * st54.params.b + st54.params.b
      then (ite_eq_left h2).trans (ite_eq_left (by omega)).symm
      else (ite_eq_right h2).trans (hout5 j hj hge (by omega)))
  obtain ⟨cat8, tc8, hlen8, htc8, hslice8, hbits8, hout8, hrWrite, hB8⟩ :=
    reaches_compStackWrite (off := c + tCur * st54.params.b) (len := 2 * st54.params.b)
      (val := st56.tour.cnt) (retMode := 54) hcomp st56 cat7 hlen7 hp
      ⟨show 40 ≤ 56 by decide, show 56 ≠ 54 by decide⟩ rfl rfl hin7 hcat7
      (by simp +zetaDelta [kmpsStepComp, hp.c_eq]) (Nat.le_add_right _ _) hoff1_end
      ((readBitsVal_lt ..).le.trans hd.2.2.2.2.2.1) (by decide)
      (by simpa only [st56, st13u, hx2_pair, hcntU_eq] using hB7)
      fun j hj h1 => (hcat7_out j hj ((Nat.le_add_right _ _).trans h1.1)).trans (ite_eq_left h1)
  exact ⟨in7, tc8, st56.tour, _, hin7, htc8, (hrRead.trans
    (by simpa only [st56, st13u, hx2_pair, hcntU_eq] using hreach13u)).trans
    (cat_eq_of_region_and_outside hlen8 hlenCat
      (fun i hi => (hbits8 i hi).trans ((testBit_readBitsVal ..).trans (ite_eq_left hi)))
      (fun j hj ho => if hjc : j < c then by
        simpa +zetaDelta [catSlice, hact, hact ▸ hx2_pair, hxU_eq, LocalCatForest.tourTape] using
          congrFun (hslice8.trans (hact ▸ hslice7)) ⟨j, hjc⟩
      else (hout8 j hj ho).trans ((hcat7_out j hj (Nat.le_of_not_lt hjc)).trans
        (ite_eq_right (by omega)))) ▸ hrWrite), hB8⟩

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

/-- `KMPSUnwindCont` depends on `stStart` only through `params`, `comp.compT`, `comp.actOff`, and
`comp.inBrute`. -/
private theorem KMPSUnwindCont.of_eq_fields {mach : CatalyticStepMachine KMPSState}
    {w : List Bool} {B cTot : ℕ} {st₁ st₂ st33 : KMPSState} {cat catMid : List Bool}
    (hp : st₁.params = st₂.params) (hct : st₁.comp.compT = st₂.comp.compT)
    (hao : st₁.comp.actOff = st₂.comp.actOff) (hib : st₁.comp.inBrute = st₂.comp.inBrute)
    (h : KMPSUnwindCont mach w B cTot st₁ st33 cat catMid) :
    KMPSUnwindCont mach w B cTot st₂ st33 cat catMid := by
  have hstEq (inP' catP' brIdx' : ℕ) (ans' : Bool) (tr' : KMPSTour) (bs' : KMPSBits)
      (q2 : KMPSQuery) (sr2 : KMPSStream) (pw2 : KMPSPow) (rp2 : KMPSRip) :
      ({ st₁ with
        head := { st₁.head with
          mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        comp := { st₁.comp with brIdx := brIdx', ans := ans' },
        tour := tr', bits := bs', query := q2, stream := sr2, pow := pw2, rip := rp2 } :
          KMPSState) =
      { st₂ with
        head := { st₂.head with
          mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        comp := { st₂.comp with brIdx := brIdx', ans := ans' },
        tour := tr', bits := bs', query := q2, stream := sr2, pow := pw2, rip := rp2 } := by
    rcases st₁ with ⟨⟨_, _, _, _, _⟩, _, ⟨_, _, _, _, _⟩, _, _, _, _, _, _⟩
    rcases st₂ with ⟨⟨_, _, _, _, _⟩, _, ⟨_, _, _, _, _⟩, _, _, _, _, _, _⟩
    simp_all
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 _ hB51
  obtain ⟨inP', catP', brIdx', tr', bs', hin', hcatP', hr, hB⟩ :=
    h in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 hB51
  exact ⟨inP', catP', brIdx', tr', bs', hin', hcatP',
    by simpa only [hstEq] using hr, hstEq .. ▸ hB⟩

/-- Direct small-tree exit continuation (`mode 51 → 54`, `inBrute = false`). -/
private theorem KMPSUnwindCont.ofDirect {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st33 : KMPSState} {cat : List Bool}
    (h64 : 64 ≤ B) (hp : st33.params = st.params) (hcompEq : st33.comp = st.comp)
    (hbr : st.comp.inBrute = false) :
    KMPSUnwindCont mach w B cTot st st33 cat cat := by
  refine KMPSUnwindCont.of_eq_fields hp (congrArg KMPSComp.compT hcompEq)
    (congrArg KMPSComp.actOff hcompEq) (congrArg KMPSComp.inBrute hcompEq) ?_
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 st51 hB51
  exact ⟨in2, cat2Pos, st33.comp.brIdx, tr2, st33.bits, hin2, hcat2,
    kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st51) (hin := hin2) (cat := cat)
      (show 40 ≤ 51 by decide) (fun h => by simp [st51] at h) rfl rfl
      (by simp [kmpsStepComp, st51, hcompEq, hbr]) hB51 hcat2,
    hB51.with_head_mode ((by decide : 54 ≤ 64).trans h64)⟩

/-- Brute-force fallback unwinding continuation (`mode 51 → 52 → clearSlice → 54`,
`inBrute = true`): zeroes the brute-force region `[c .. 2*c)` and restores `cat` bit-for-bit. -/
private theorem KMPSUnwindCont.ofBruteClear {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcomp : IsKMPSCompMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ} {st st33 : KMPSState} {cat catR : List Bool}
    (hlenCat : cat.length = cTot) (hlenR : catR.length = cTot)
    (hp : KMPSCompParamsOk M eS w s c st33.params B cTot)
    (hpEq : st33.params = st.params) (hctEq : st33.comp.compT = st.comp.compT)
    (hbr : st33.comp.inBrute = true)
    (hzeroB : ∀ i : Fin c, cat.getD (c + i.val) false = false)
    (houtR : ∀ j < cTot, (j < c ∨ 2 * c ≤ j) → catR.getD j false = cat.getD j false) :
    KMPSUnwindCont mach w B cTot
      { st with comp := { st.comp with actOff := 0, inBrute := false } } st33 cat catR := by
  refine KMPSUnwindCont.of_eq_fields (st₁ := { st33 with comp := { st33.comp with
      actOff := 0, inBrute := false } }) hpEq hctEq rfl rfl ?_
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 st51 hB51
  have h64 := hp.sixtyfour_le_B
  let st52 : KMPSState :=
    { st51 with head := { st51.head with mode := 52 }, comp := { st51.comp with brIdx := 0 } }
  have hr51 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st51) (st' := st52)
    (hin := hin2) (cat := catR) (show 40 ≤ 51 by decide) (fun h => by simp [st51] at h) rfl rfl
    (by simp [kmpsStepComp, st51, st52, hbr]) hB51 hcat2
  obtain ⟨hc1, hc2, _⟩ := hB51.comp_le
  obtain ⟨catClr, tcClr, hlenClr, htcClr, hgetClr, hreach52, hBClr⟩ :=
    reaches_clearSlice_gen hcomp st52 catR hlenR hp rfl rfl
      ((hB51.with_head_mode ((by decide : 52 ≤ 64).trans h64)).with_comp hc1 hc2 (Nat.zero_le _))
      hin2 hin2 hcat2 hcat2
  have hcatClr_eq : catClr = cat := cat_eq_of_region_and_outside hlenClr hlenCat
    (fun i hi => by
      have hj : c + i < cTot := (Nat.add_lt_add_left hi c).trans_le
        ((two_mul c ▸ hp.derived.2.2.2.2.1).trans hp.extraBase_le_cTot)
      rw [hgetClr (c + i) hj, ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, hzeroB ⟨i, hi⟩])
    (fun j hj ho => (hgetClr j hj).trans
      ((ite_eq_right (show ¬(c ≤ j ∧ j < 2 * c) by omega)).trans
        (houtR j hj (by simpa only [two_mul] using ho))))
  exact ⟨in2, tcClr, c, tr2, st33.bits, hin2, htcClr,
    hcatClr_eq ▸ hr51.trans hreach52, hBClr⟩

/-- Internal brute-force postcondition packaging the 12 small-tree solver entry properties. -/
private def KMPSBruteGoal {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (mach : CatalyticStepMachine KMPSState) (w : List Bool) (s c B cTot : ℕ)
    (stBase stR : KMPSState) (hinR : stR.head.inPos < w.length + 2)
    (cat catR : List Bool) : Prop :=
  ∃ (st33 : KMPSState) (hin33 : st33.head.inPos < w.length + 2) (catMid : List Bool),
    st33.head.mode = 33 ∧ st33.head.inPos = st33.head.tgtIn ∧
    st33.head.catPos = st33.head.tgtCat ∧ st33.head.catPos ≤ cTot ∧
    st33.params = stBase.params ∧ st33.comp.actOff = c ∧
    st33.comp.actOff + c ≤ stBase.params.extraBase ∧
    st33.Bounded B ∧ catMid.length = cTot ∧
    ((ptmForest M eS w s c).treeFinset (catSlice catMid st33.comp.actOff c)).card <
      stBase.params.kThr ∧
    KMPSGenReaches mach w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w st33 hin33 catMid) ∧
    KMPSUnwindCont mach w B cTot
      { stBase with comp := { stBase.comp with actOff := 0, inBrute := false } } st33 cat catMid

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
    KMPSBruteGoal M eS mach w s c B cTot st st hin cat cat := by
  obtain ⟨_, _, _, _, h2c, _, _⟩ := hp.derived
  have h2W := (hp.wCard_eq ▸ hp.two_wCard_le).trans hp.two_pow_b_le
  obtain ⟨τGood, hτGood⟩ := (ptmForest M eS w s c).exists_treeFinset_card_lt (K := st.params.kThr)
    (by omega)
  have : NeZero (2 ^ c) := ⟨(Nat.two_pow_pos c).ne'⟩
  let mGood : ℕ := (Catalytic.ofBits τGood).val
  have hmGood_lt : mGood < 2 ^ c := ZMod.val_lt _
  have hmGood_tb : (fun i : Fin c => mGood.testBit i.val) = τGood := toBits_ofBits τGood
  have hloop : ∀ (rem m : ℕ) (stR : KMPSState) (catR : List Bool)
      (hinR : stR.head.inPos < w.length + 2),
      stR.head.tgtIn < w.length + 2 → m ≤ mGood → mGood - m = rem → catR.length = cTot →
      stR.params = st.params → stR.head.mode = 46 → stR.comp.compT = st.comp.compT →
      stR.comp.actOff = c → stR.comp.inBrute = true →
      (∀ i : Fin c, catR.getD (c + i.val) false = m.testBit i.val) →
      (∀ j < cTot, (j < c ∨ 2 * c ≤ j) → catR.getD j false = cat.getD j false) →
      stR.Bounded B → stR.head.catPos ≤ cTot → stR.head.tgtCat ≤ cTot →
      KMPSBruteGoal M eS mach w s c B cTot st stR hinR cat catR := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro m stR catR hinR htgtInR hmLe hrem hlenR hpR hmR hctR hactR hbrR hbitsM houtR hBR
        hcatR htgtCatR
      have hpR' : KMPSCompParamsOk M eS w s c stR.params B cTot := hpR.symm ▸ hp
      rcases reaches_compTest_branch_gen hcomp stR catR hlenR hpR' (Or.inr hmR)
          (hpR.symm ▸ hactR.symm ▸ show c + c ≤ st.params.extraBase by omega) hBR hinR htgtInR
          hcatR htgtCatR with
        ⟨hsm, in1, cat1Pos, tr1, hin1, hcat1, hreach33, hB33⟩ |
        ⟨hbig, in2, cat2Pos, tr2, hin2, hcat2, hreach48, hB2⟩
      · exact ⟨compBranchState stR 33 in1 cat1Pos tr1, hin1, catR, rfl, rfl, rfl, hcat1, hpR, hactR,
          hactR.symm ▸ show c + c ≤ st.params.extraBase by omega, hB33, hlenR, hpR ▸ hsm,
          hreach33,
          KMPSUnwindCont.ofBruteClear hcomp hlenCat hlenR hpR' hpR hctR hbrR hzeroB houtR⟩
      · cases rem with
        | zero =>
          have hsliceEq : catSlice catR stR.comp.actOff c = τGood := funext fun i => by
            dsimp only [catSlice]
            rw [hactR, hbitsM i, show m = mGood by omega, congrFun hmGood_tb i]
          rw [hsliceEq, hpR] at hbig
          omega
        | succ rem' =>
          let st48 := compBranchState stR (stR.head.mode + 2) in2 cat2Pos tr2
          obtain ⟨cat3, tc3, br3, hlen3, htc3, hbits3, hout3, hreachInc, hB3⟩ :=
            reaches_incBrute_gen hcomp st48 catR hlenR hpR' (by simp [st48, hmR])
              (by omega) hbitsM hB2 hin2 hin2 hcat2 hcat2
          let st46' : KMPSState := { st48 with
            head := { st48.head with mode := 46, inPos := in2, catPos := tc3, tgtCat := tc3 },
            comp := { st48.comp with brIdx := br3 } }
          obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, ha33, hex33, hB33, hlenM,
            hsmM, hreachRest, hcont⟩ :=
            ih rem' (Nat.lt_succ_self _) (m + 1) st46' cat3 hin2 hin2 (by omega) (by omega) hlen3
              hpR rfl hctR hactR hbrR hbits3
              (fun j hj hout => (hout3 j hj hout).trans (houtR j hj hout)) hB3 htc3 htc3
          exact ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, ha33, hex33, hB33, hlenM,
            hsmM, (hreach48.trans hreachInc).trans hreachRest, hcont⟩
  exact hloop mGood 0 st cat hin htgtIn (Nat.zero_le _) (Nat.sub_zero _) hlenCat rfl hmode rfl hact
    hbr (fun i => (hzeroB i).trans (Nat.zero_testBit i.val).symm) (fun _ _ _ => rfl) hB hcat htgtCat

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
  refine KMPSUnwindCont.of_eq_fields (st₁ := { st40' with comp := { st40'.comp with
      compT := st.comp.compT } }) hp' rfl (hact'.trans hact.symm) hbr' ?_
  intro in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 _ hB51
  obtain ⟨in5, cat5Pos, br5, tr5, bs5', hin5, hcat5, hreachUnw, hBRec⟩ :=
    hcontRec in2 cat2Pos ans' tr2 q2 sr2 pw2 rp2 hin2 hcat2 hB51
  let st54' : KMPSState :=
    { (compStackStage st40' 54 in5 cat5Pos { st40'.comp with brIdx := br5, ans := ans' } tr5 bs5')
      with query := q2, stream := sr2, pow := pw2, rip := rp2 }
  obtain ⟨in7, tc8, tr7, bs8, hin7, htc8, hreachPop, hBPop⟩ :=
    reaches_compPop_gen hcomp st54' cat cat5 hlenCat hlen5 (hp'.symm ▸ hp) rfl hact' hct'
      (hp'.symm ▸ htLt) hT2_card (hp'.symm ▸ hT2_2K) hd2 (hp'.symm ▸ hcnt2) hslice5
      (hp'.symm ▸ hnode5) (hp'.symm ▸ hout5) hBRec hin5 rfl hcat5 rfl
  exact ⟨in7, tc8, br5, tr7, bs8, hin7, htc8, hreachUnw.trans hreachPop, hBPop⟩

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
    have hc_ex : 0 + c ≤ st.params.extraBase := by omega
    rcases reaches_compTest_branch_gen hcomp st cat hlenCat hp (Or.inl hmode)
        (hact.symm ▸ hc_ex) hB hin htgtIn hcat htgtCat with
      ⟨hsm, in1, cat1Pos, tr1, hin1, hcat1, hreach33, hB33⟩ |
      ⟨hbig0, in2, cat2Pos, tr2, hin2, hcat2, hreach42, hB42⟩
    · exact ⟨compBranchState st 33 in1 cat1Pos tr1, hin1, cat, rfl, rfl, rfl, hcat1, rfl,
        hact.symm ▸ hc_ex, hB33, hlenCat, hsm, hreach33,
        KMPSUnwindCont.ofDirect hcomp hp.sixtyfour_le_B rfl rfl hbr⟩
    · let st42 := compBranchState st (st.head.mode + 2) in2 cat2Pos tr2
      cases rem with
      | zero =>
        let st46 : KMPSState := { st42 with
          head := { st42.head with mode := 46 },
          comp := { st42.comp with actOff := c, inBrute := true } }
        have hr42 := kmpsSingle_comp_noflip_gen hcomp (w := w) (st := st42) (st' := st46)
          (hin := hin2) (cat := cat) (show 40 ≤ st.head.mode + 2 by omega) (by simp [st42, hmode])
          rfl rfl (by simp [kmpsStepComp, st42, st46, hmode, hp.c_eq,
            show ¬ st.comp.compT + 1 < st.params.mSteps by omega]) hB42 hcat2
        obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, _, hex33, hB33, hlenM,
          hsmM, hreach46, hcont⟩ :=
          reaches_bruteSearch_to_solve hcomp st46 cat hlenCat hp rfl rfl rfl
            (fun i => hzeroPref i.val (i.isLt.trans_le
              ((show st.comp.compT = st.params.mSteps - 1 by omega) ▸ hc_mb)))
            ((hB42.with_head_mode ((by decide : 46 ≤ 64).trans hp.sixtyfour_le_B)).with_comp
              hB.comp_le.1 hcB hB.comp_le.2.2) hin2 hin2 hcat2 hcat2
        exact ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
          (hreach42.trans hr42).trans hreach46, KMPSUnwindCont.of_eq_fields
            (st₁ := { st46 with comp := { st46.comp with actOff := 0, inBrute := false } })
            rfl rfl hact.symm hbr.symm hcont⟩
      | succ rem' =>
        have htLt : st.comp.compT + 1 < st.params.mSteps := by omega
        obtain ⟨T2, cat5, in4, tc5, tr4, bs5, hin4, hT2_card, hT2_2K, hd2, hcnt2, hlen5, htc5,
          hslice5, hnode5, hout5, hreachPush, hB40'⟩ :=
          reaches_compPush_gen hcomp st42 cat hlenCat hp (by simp [st42, hmode]) hact htLt
            (hact ▸ hbig0) hB42 hin2 rfl hcat2 rfl
        let st40' := compStackStage st42 40 in4 tc5
          { st42.comp with compT := st.comp.compT + 1 } tr4 bs5
        have hzero_rec (j) (hj : j < (st.comp.compT + 1) * st.params.b) :
            cat5.getD (c + j) false = false := by
          dsimp only [st42, compBranchState] at hout5
          have : (st.comp.compT + 1) * st.params.b =
              st.comp.compT * st.params.b + st.params.b := by ring
          rw [hout5 (c + j) (lt_of_lt_of_le (Nat.add_lt_add_left hj c)
            ((Nat.add_le_add_left (Nat.mul_le_mul_right _ htLt.le) c).trans
              (hp.extraBase_eq ▸ hp.extraBase_le_cTot)))
            (Nat.le_add_right _ _) (Or.inl (Nat.add_lt_add_left hj c))]
          exact if h1 : _ then ite_eq_left h1 else (ite_eq_right h1).trans (hzeroPref j (by omega))
        obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
          hreachRec, hcontRec⟩ :=
          ih rem' (Nat.lt_succ_self _) st40' cat5 hlen5 hp rfl hact hbr htLt hzero_rec hB40'
            hin4 hin4 htc5 htc5 (show st.params.mSteps - 1 - (st.comp.compT + 1) = rem' by omega)
        exact ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
          (hreach42.trans hreachPush).trans hreachRec,
          KMPSUnwindCont.ofPop (st40' := st40') hcomp hlenCat hlen5 hp rfl hact hact rfl rfl htLt
            hT2_card hT2_2K hd2 hcnt2 hslice5 hnode5 hout5 hcontRec⟩

end Cslib.Complexity.CatalyticStep
