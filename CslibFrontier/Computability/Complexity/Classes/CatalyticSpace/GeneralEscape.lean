/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach
import Mathlib.Tactic.Ring

/-!
# General KMPS parameters and `s'`-escape certification on `ptmTreeMatrix`

Provides the parameter theory and small-tree soundness lemmas needed to lift the KMPS
compress-or-compute engine from logspace `(O(log n), poly(n))` to arbitrary
`log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` without any space-constructibility assumption on `s` or `c`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3, Theorems 3–7):

1. **General parameters (`kmpsGenParams`, `kmpsGenRegBound`, `kmpsGenCatFactor`)**:
   - Exact catalytic tape multiplier `D_c = kmpsGenCatFactor k cardS` so a simulator given a
     catalytic tape of length `D_c * (c + 1)` recovers `c` exactly and satisfies
     `extraBase ≤ D_c * (c + 1)` for every candidate window `s' ≤ s`.
   - Linear clean-space bit-length bound `kmpsGenRegBound ≤ 2 ^ (C * (s + 1))` and
     `KMPSCoreParamsOk` witness for every `s' ≤ s`.
2. **Reversible initial-root uniqueness (`init_mem_treeFinset_of_tourPrev_root`)**:
   - Under `CatalyticPTMValid M w τ s c T` (at true space `s`), no reachable configuration can lie
     in `treeFinset τ'` of `ptmForest` at any candidate `s'` for any
     `τ' ≠ encodeCatTape c (catalyticTape τ)`.
   - Consequently, if backward Euler-tour unwinding from `(initCode, τ)` reaches a root
     `(none, τ')`, then `τ' = τ` automatically and `initCode` lies in `treeFinset τ`.
3. **Prefix-stay matrix-power counts (`acceptProb_stay_bounds`, `stayCount_full_of_valid`)**:
   - At any candidate `s'` and small tree `|treeFinset τ| < K` containing the initial configuration
     at rank `iStart`, the entries of `C ^ m` and `C ^ m *ᵥ e` count exactly those `m`-coin walks
     staying inside `CleanInWindow s'` and `treeFinset τ`.
   - Yields exact `s'`-certified decision criteria for `CNSPACE`, `coCNSPACE`, `CBPSPACE`, and
     `CPrSPACE` (and shows full stay probability `1` at `s' = s`).

## Main definitions

* `Cslib.Complexity.CatalyticStep.kmpsGenBConst`, `Cslib.Complexity.CatalyticStep.kmpsGenCatFactor`,
  `Cslib.Complexity.CatalyticStep.kmpsGenParams`, `Cslib.Complexity.CatalyticStep.kmpsGenRegBound`
* `Cslib.Complexity.CatalyticStep.ptmTreeSub`, `Cslib.Complexity.CatalyticStep.ptmTreeAcceptVec`

## Main results

* `Cslib.Complexity.CatalyticStep.kmpsGenParams_coreOk`,
  `Cslib.Complexity.CatalyticStep.kmpsGenParams_extraBase_le`,
  `Cslib.Complexity.CatalyticStep.kmpsGenRegBound_le_two_pow`
* `Cslib.Complexity.CatalyticStep.init_mem_treeFinset_of_tourPrev_root`
* `Cslib.Complexity.CatalyticStep.acceptProb_stay_bounds`,
  `Cslib.Complexity.CatalyticStep.stayCount_full_of_valid`,
  `Cslib.Complexity.CatalyticStep.ptmTreeMatrix_cnspace_iff`,
  `Cslib.Complexity.CatalyticStep.ptmTreeMatrix_cbpspace_bounds`,
  `Cslib.Complexity.CatalyticStep.ptmTreeMatrix_cprspace_iff`

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3–§4, Theorems 3–7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### General KMPS parameters for arbitrary `log n ≤ s ≤ c ≤ 2 ^ s` -/

/-- Linear slope constant bounding
`b = Nat.clog 2 (wCard + 1) + 1 ≤ kmpsGenBConst k cardS * (s + 1)` whenever
`Nat.log2 n ≤ s`, `s' ≤ s`, and `c ≤ 2 ^ s`. -/
@[expose] def kmpsGenBConst (k cardS : ℕ) : ℕ :=
  6 * k + cardS.size + 12

/-- Constant catalytic tape multiplier `D_c` so `cTot = D_c * (c + 1)` covers `extraBase` for all
candidate windows `s' ≤ s` with `Nat.log2 n ≤ s ≤ c ≤ 2 ^ s` and recovers `c = cTot / D_c - 1`. -/
@[expose] def kmpsGenCatFactor (k cardS : ℕ) : ℕ :=
  2 * kmpsGenBConst k cardS + 6

/-- General KMPS parameter bundle for arbitrary input length `n`, candidate clean window `s'`,
active catalyst length `c`, and initial clean code `initCode`. -/
@[expose] def kmpsGenParams (k cardS n s' c initCode : ℕ) : KMPSParams :=
  let pow3 := pow3Window s'
  let wCard := ptmWCard k cardS n s' c
  let b := Nat.clog 2 (wCard + 1) + 1
  let kThr := 2 ^ (2 * b)
  let mSteps := c / b + 2
  let dPow := Nat.clog 2 (kThr + 1)
  let lPow := 2 ^ dPow
  { n := n, s := s', c := c, pow3 := pow3, wCard := wCard, b := b, kThr := kThr,
    mSteps := mSteps, dPow := dPow, lPow := lPow, bitW := 0, extraBase := c + mSteps * b,
    initCode := initCode }

/-- Register-value ceiling covering all fields of `kmpsGenParams` and Euler-tour/compression
registers for candidate window `s'`. -/
@[expose] def kmpsGenRegBound (k cardS n s' c : ℕ) : ℕ :=
  let p := kmpsGenParams k cardS n s' c 0
  p.extraBase + 2 * p.lPow + 2 * p.kThr + p.pow3 + n + 64

/-- Exact recovery of `c` from `cTot = kmpsGenCatFactor k cardS * (c + 1)`. -/
@[simp, scoped grind =]
theorem kmpsGenCatFactor_recover (k cardS c : ℕ) :
    kmpsGenCatFactor k cardS * (c + 1) / kmpsGenCatFactor k cardS - 1 = c := by
  have hpos : 0 < kmpsGenCatFactor k cardS := by unfold kmpsGenCatFactor kmpsGenBConst; omega
  rw [Nat.mul_div_cancel_left _ hpos]
  omega

/-- `kmpsGenParams` satisfies `KMPSCoreParamsOk` for any register ceiling `B ≥ kmpsGenRegBound`. -/
theorem kmpsGenParams_coreOk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c B : ℕ) (hB : kmpsGenRegBound k (Fintype.card State) w.length s' c ≤ B) :
    KMPSCoreParamsOk M eS w s' c
      (kmpsGenParams k (Fintype.card State) w.length s' c
        (initCleanCode (k := k) eS w.length s' c M.initial)) B := by
  set p := kmpsGenParams k (Fintype.card State) w.length s' c
    (initCleanCode (k := k) eS w.length s' c M.initial)
  have hb_pos : 1 ≤ p.b := Nat.succ_pos _
  have h2w : 2 * (p.wCard + 1) ≤ 2 ^ p.b := by
    rw [show p.b = Nat.clog 2 (p.wCard + 1) + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog Nat.one_lt_two (p.wCard + 1))
  have h2bk : 2 ^ p.b ≤ p.kThr :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ Nat.two_pos)
  have hreg : p.extraBase + 2 * p.lPow + 2 * p.kThr + p.pow3 + w.length + 64 ≤ B := hB
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hb_pos,
    (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)), h2w, h2bk,
    by omega, by omega, by omega, by omega, by omega, rfl⟩

/-- Helper: `cleanTapeBase s' ≤ 2 ^ (6 * (s' + 1))`. -/
private theorem cleanTapeBase_le_two_pow (s' : ℕ) : cleanTapeBase s' ≤ 2 ^ (6 * (s' + 1)) :=
  (Nat.mul_le_mul
    ((Nat.lt_two_pow_self (n := 2 * s' + 1)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : 2 * s' + 1 ≤ 2 * (s' + 1))))
    (((Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _).trans_eq (pow_mul 2 2 _).symm).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 2 * (2 * s' + 1) ≤ 4 * (s' + 1))))).trans_eq
    (by
      rw [← pow_add]
      congr 1
      ring)

/-- Upper bound `ptmWCard k cardS n s' c + 1 ≤ 2 ^ ((6 * k + cardS.size + 10) * (s + 1))`
whenever `Nat.log2 n ≤ s`, `s' ≤ s`, and `c ≤ 2 ^ s`. -/
private theorem ptmWCard_add_one_le_two_pow {k cardS n s' s c : ℕ}
    (hlog : Nat.log2 n ≤ s) (hs' : s' ≤ s) (hc : c ≤ 2 ^ s) :
    ptmWCard k cardS n s' c + 1 ≤ 2 ^ ((6 * k + cardS.size + 10) * (s + 1)) := by
  have hcard : cardS + 1 ≤ 2 ^ (cardS.size + 1) :=
    (Nat.lt_size_self cardS).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have h2 : 2 ≤ 2 ^ (s + 1) :=
    (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.succ_pos s))
  have hn : n + 2 ≤ 2 ^ (s + 2) := by
    have hlt : n < 2 ^ (s + 1) := match eq_or_ne n 0 with
      | .inl h0 => h0 ▸ Nat.two_pow_pos _
      | .inr hne => (Nat.log2_lt hne).mp (by omega)
    rw [pow_succ]
    omega
  have hc2 : c + 2 ≤ 2 ^ (s + 2) := by
    have h1 : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ s)
    rw [pow_succ]
    omega
  have hbase : (cleanTapeBase s') ^ k ≤ 2 ^ (6 * k * (s + 1)) :=
    ((Nat.pow_le_pow_left (cleanTapeBase_le_two_pow s') k).trans_eq
      (show (2 ^ (6 * (s' + 1))) ^ k = 2 ^ (6 * k * (s' + 1)) by
        rw [← pow_mul]
        congr 1
        ring)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (6 * k) (by omega)))
  set E0 := cardS.size + 1 + 2 + (s + 2) + (s + 2) + 6 * k * (s + 1)
  have hprod : ptmWCard k cardS n s' c ≤ 2 ^ E0 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hcard (by decide : 3 ≤ 2 ^ 2)) hn) hc2) hbase).trans_eq
      (by simp only [E0, ← pow_add])
  have hadd : ptmWCard k cardS n s' c + 1 ≤ 2 ^ (E0 + 1) := by
    have hpos : 1 ≤ 2 ^ E0 := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega
  refine hadd.trans (Nat.pow_le_pow_right (by decide) ?_)
  have hcs : cardS.size ≤ cardS.size * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
  have hring : (6 * k + cardS.size + 10) * (s + 1) =
      6 * k * (s + 1) + cardS.size * (s + 1) + 10 * (s + 1) := by ring
  omega

/-- Linear bound on `b`: `(kmpsGenParams ...).b ≤ kmpsGenBConst k cardS * (s + 1)`. -/
theorem kmpsGenParams_b_le {k cardS n s' s c ic : ℕ}
    (hlog : Nat.log2 n ≤ s) (hs' : s' ≤ s) (hc : c ≤ 2 ^ s) :
    (kmpsGenParams k cardS n s' c ic).b ≤ kmpsGenBConst k cardS * (s + 1) := by
  have hcl : Nat.clog 2 (ptmWCard k cardS n s' c + 1) ≤ (6 * k + cardS.size + 10) * (s + 1) :=
    Nat.clog_le_of_le_pow (ptmWCard_add_one_le_two_pow hlog hs' hc)
  have hsplit : kmpsGenBConst k cardS * (s + 1) =
      (6 * k + cardS.size + 10) * (s + 1) + 2 * (s + 1) := by
    unfold kmpsGenBConst
    ring
  change Nat.clog 2 (ptmWCard k cardS n s' c + 1) + 1 ≤ _
  omega

private theorem kmpsGenParams_extraBase_le_linear (k cardS n s' c ic : ℕ) :
    (kmpsGenParams k cardS n s' c ic).extraBase ≤
      2 * c + 2 * (kmpsGenParams k cardS n s' c ic).b := by
  set p := kmpsGenParams k cardS n s' c ic
  have hdiv : c / p.b * p.b ≤ c := Nat.div_mul_le_self c p.b
  change c + (c / p.b + 2) * p.b ≤ 2 * c + 2 * p.b
  rw [add_mul]
  omega

/-- Linear catalytic footprint bound: `extraBase ≤ kmpsGenCatFactor k cardS * (c + 1)` whenever
`Nat.log2 n ≤ c` and `s' ≤ c`. -/
theorem kmpsGenParams_extraBase_le {k cardS n s' c ic : ℕ}
    (hlog : Nat.log2 n ≤ c) (hs' : s' ≤ c) :
    (kmpsGenParams k cardS n s' c ic).extraBase ≤ kmpsGenCatFactor k cardS * (c + 1) := by
  have hb := kmpsGenParams_b_le (k := k) (cardS := cardS) (ic := ic) hlog hs' Nat.lt_two_pow_self.le
  have hex := kmpsGenParams_extraBase_le_linear k cardS n s' c ic
  have hfac : kmpsGenCatFactor k cardS * (c + 1) =
      2 * (kmpsGenBConst k cardS * (c + 1)) + 6 * (c + 1) := by
    unfold kmpsGenCatFactor
    ring
  omega

/-- Monotone uniform ceiling: for any `s' ≤ s`, the per-window register ceiling
`kmpsGenRegBound k cardS n s' c` is bounded by
`kmpsGenCatFactor k cardS * (c + 1) + kmpsGenRegBound k cardS n s c`. -/
theorem kmpsGenRegBound_le_uniform {k cardS n s' s c : ℕ} (hs' : s' ≤ s) :
    kmpsGenRegBound k cardS n s' c ≤
      kmpsGenCatFactor k cardS * (c + 1) + kmpsGenRegBound k cardS n s c := by
  have hp3 : pow3Window s' ≤ pow3Window s := Nat.pow_le_pow_right (by decide) (by omega)
  have hw : ptmWCard k cardS n s' c ≤ ptmWCard k cardS n s c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) hp3) k)
  set p' := kmpsGenParams k cardS n s' c 0
  set p := kmpsGenParams k cardS n s c 0
  have hb : p'.b ≤ p.b :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hw 1)) 1
  have hkt : p'.kThr ≤ p.kThr := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hb)
  have hlp : p'.lPow ≤ p.lPow :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 (Nat.add_le_add_right hkt 1))
  have h1 : p'.extraBase ≤ 2 * c + 2 * p'.b :=
    kmpsGenParams_extraBase_le_linear k cardS n s' c 0
  have h2 : c + 2 * p.b ≤ p.extraBase :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left 2 _)) c
  have hcat : c ≤ kmpsGenCatFactor k cardS * (c + 1) :=
    (Nat.le_succ c).trans
      (Nat.le_mul_of_pos_left _ (by unfold kmpsGenCatFactor kmpsGenBConst; omega))
  change p'.extraBase + 2 * p'.lPow + 2 * p'.kThr + p'.pow3 + n + 64 ≤
    kmpsGenCatFactor k cardS * (c + 1) + (p.extraBase + 2 * p.lPow + 2 * p.kThr + p.pow3 + n + 64)
  have hp3' : p'.pow3 ≤ p.pow3 := hp3
  omega

/-- Exponential bound on `kmpsGenRegBound` (`O(s)` clean bits) for all `s' ≤ s`. -/
theorem kmpsGenRegBound_le_two_pow (k cardS : ℕ) :
    ∃ C : ℕ, ∀ {n s' s c : ℕ}, Nat.log2 n ≤ s → s' ≤ s → c ≤ 2 ^ s →
      kmpsGenRegBound k cardS n s' c ≤ 2 ^ (C * (s + 1)) := by
  refine ⟨4 * kmpsGenBConst k cardS + 20, fun {n s' s c} hlog hs' hc => ?_⟩
  set B0 := kmpsGenBConst k cardS
  set p := kmpsGenParams k cardS n s' c 0
  set E := 4 * B0 + 10
  have hpow {a : ℕ} (ha : a ≤ E) : 2 ^ (a * (s + 1)) ≤ 2 ^ (E * (s + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (s + 1) ha)
  have hb : p.b ≤ B0 * (s + 1) := kmpsGenParams_b_le (k := k) (cardS := cardS) (ic := 0) hlog hs' hc
  have hkt : p.kThr ≤ 2 ^ (E * (s + 1)) :=
    (Nat.pow_le_pow_right (by decide) (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hb)).trans
      (hpow (by omega))
  have hlp : p.lPow ≤ 2 * (p.kThr + 1) := by
    cases hd : p.dPow with
    | zero => exact (show 2 ^ p.dPow = 1 by rw [hd, pow_zero]).trans_le (by omega)
    | succ d =>
      exact (show 2 ^ p.dPow = 2 * 2 ^ d by rw [hd, pow_succ']).trans_le (Nat.mul_le_mul_left 2
        ((Nat.lt_clog_iff_pow_lt (by decide)).mp (by change d < p.dPow; omega)).le)
  have hp3 : p.pow3 ≤ 2 ^ (E * (s + 1)) :=
    ((Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _).trans_eq (pow_mul 2 2 _).symm).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : 2 * (2 * s' + 1) ≤ 4 * (s + 1))).trans
        (hpow (by omega)))
  have hn : n ≤ 2 ^ (E * (s + 1)) :=
    (match eq_or_ne n 0 with
      | .inl h0 => h0 ▸ Nat.zero_le _
      | .inr hne => ((Nat.log2_lt hne).mp (by omega)).le).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega)))
  have hex : p.extraBase ≤ 4 * 2 ^ (E * (s + 1)) := by
    have : p.extraBase ≤ 2 * c + 2 * p.b := kmpsGenParams_extraBase_le_linear k cardS n s' c 0
    have : c ≤ 2 ^ (E * (s + 1)) := hc.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ (by omega))))
    have : p.b ≤ 2 ^ (E * (s + 1)) := (hb.trans Nat.lt_two_pow_self.le).trans (hpow (by omega))
    omega
  have h1 : 1 ≤ 2 ^ (E * (s + 1)) := Nat.one_le_pow _ _ (by decide)
  have hreg : kmpsGenRegBound k cardS n s' c ≤ 2 ^ (E * (s + 1)) * 2 ^ 10 := by
    change p.extraBase + 2 * p.lPow + 2 * p.kThr + p.pow3 + n + 64 ≤ _
    omega
  refine hreg.trans ((pow_add 2 _ 10).symm.trans_le (Nat.pow_le_pow_right (by decide) ?_))
  have h10 : 10 ≤ 10 * (s + 1) := Nat.le_mul_of_pos_right 10 (Nat.succ_pos s)
  have hring : (4 * B0 + 20) * (s + 1) = E * (s + 1) + 10 * (s + 1) := by
    dsimp only [E]
    ring
  omega

/-- Addressability of `c_sim n = D_c * (c n + 1)` whenever `c n ≤ 2 ^ s n`. -/
theorem kmpsGenCatFactor_addr {s c : ℕ → ℕ} (D_c : ℕ) (haddr : ∀ n, c n ≤ 2 ^ s n) :
    ∀ n, D_c * (c n + 1) ≤ 2 ^ ((D_c + 2) * (s n + 1)) := by
  intro n
  have hc1 : c n + 1 ≤ 2 ^ (s n + 1) := by
    have h1 := haddr n
    have h2 := Nat.two_pow_pos (s n)
    rw [pow_succ]
    omega
  calc D_c * (c n + 1) ≤ 2 ^ D_c * 2 ^ (s n + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le hc1
    _ = 2 ^ (D_c + (s n + 1)) := (pow_add ..).symm
    _ ≤ 2 ^ ((D_c + 2) * (s n + 1)) := Nat.pow_le_pow_right (by decide) (by
      have hD : D_c ≤ D_c * (s n + 1) := Nat.le_mul_of_pos_right D_c (Nat.succ_pos _)
      rw [add_mul]
      omega)

/-! ### Reversible initial-root uniqueness across candidate clean windows `s'` -/

/-- If `F.tourPrev^[sp] (v, true) = ((none, τ'), true)`, then `v ∈ F.treeFinset τ'`. -/
private theorem mem_treeFinset_of_tourPrev_root {W c : ℕ} (F : LocalCatForest W c)
    {v : LocalCatForest.Vertex W c} {τ' : Fin c → Bool} {sp : ℕ}
    (h : F.tourPrev^[sp] (v, true) = ((none, τ'), true)) :
    v ∈ F.treeFinset τ' := by
  simpa only [← h, F.tourNext_iterate_tourPrev] using F.tourNext_iterate_mem_treeFinset τ' sp

/-- If `boundedRankAux F rem x acc = some r`, then some `sp ≤ rem` reaches a root-entering state. -/
private theorem boundedRankAux_eq_some_exists {W c : ℕ} (F : LocalCatForest W c) :
    ∀ {rem : ℕ} {x : LocalCatForest.Vertex W c × Bool} {acc r : ℕ},
      boundedRankAux F rem x acc = some r →
      ∃ (sp : ℕ) (τ' : Fin c → Bool), sp ≤ rem ∧ F.tourPrev^[sp] x = ((none, τ'), true)
  | 0, ((v, τ'), d), acc, r, h => by
    unfold boundedRankAux at h
    by_cases hrt : v = none ∧ d = true
    · exact ⟨0, τ', le_rfl, Prod.ext (Prod.ext hrt.1 rfl) hrt.2⟩
    · rw [ite_eq_right hrt] at h; cases h
  | rem + 1, ((v, τ'), d), acc, r, h => by
    unfold boundedRankAux at h
    by_cases hrt : v = none ∧ d = true
    · exact ⟨0, τ', Nat.zero_le _, Prod.ext (Prod.ext hrt.1 rfl) hrt.2⟩
    · rw [ite_eq_right hrt] at h
      obtain ⟨sp, τ'', hle, heq⟩ := boundedRankAux_eq_some_exists F h
      exact ⟨sp + 1, τ'', Nat.succ_le_succ hle,
        by simpa only [Function.iterate_succ_apply] using heq⟩

/-- Roots of distinct trees in a `LocalCatForest` are disjoint. -/
private theorem inTree_root_eq {W c : ℕ} {F : LocalCatForest W c} {τ₁ τ₂ : Fin c → Bool}
    (h : F.InTree τ₁ (none, τ₂)) : τ₁ = τ₂ := by
  refine LocalCatForest.InTree.induction (motive := fun u => u.1 = none → τ₁ = u.2)
    (fun _ => rfl) (fun {u _} hpar _ _ hu => by
      cases u with
      | mk o τ =>
        dsimp only at hu; subst hu
        simp [LocalCatForest.parent, LocalCatForest.parentWithIdx] at hpar) h rfl

/-- Under `CatalyticPTMValid M w τ s c T` (at true space `s`), no configuration reachable from
`(w, τ)` can lie in `(ptmForest M eS w s' c).InTree τ'` at ANY candidate window `s'` unless
`τ' = encodeCatTape c (catalyticTape τ)`. -/
private theorem reachable_root_eq_of_inTree {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T : ℕ}
    (hval : CatalyticPTMValid M w τ s c T) {τ' : Fin c → Bool}
    {u : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s' c) c}
    (hin : (ptmForest M eS w s' c).InTree τ' u) :
    ∀ (coins : List Bool)
      (hwin : CleanInWindow s' (M.stepCoins coins (catalyticInitNTM M.toNTM w τ))),
      u = encodeVertex eS (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)) hwin
        (hval.1 coins).2 →
      τ' = encodeCatTape c (catalyticTape τ) := by
  set F' := ptmForest M eS w s' c
  set c0 := catalyticInitNTM M.toNTM w τ
  refine LocalCatForest.InTree.induction (F := F') (τ := τ')
    (motive := fun u => ∀ (coins : List Bool)
      (hwin : CleanInWindow s' (M.stepCoins coins c0)),
      u = encodeVertex eS (M.stepCoins coins c0) hwin (hval.1 coins).2 →
      τ' = encodeCatTape c (catalyticTape τ)) ?_ ?_ hin
  · intro coins hwin heq
    cases congrArg Prod.fst heq
  · intro u v hpar hv ih coins hwin heq
    set cfg := M.stepCoins coins c0
    have hcat := (hval.1 coins).2
    by_cases hh : cfg.Halted
    · have hnext_eq : (M.withCoin false).toTM.step cfg = cfg := MultiTapeTM.step_of_halt hh
      have hp := ptmForest_parent_encodeVertex M eS hwin hcat (hnext_eq.symm ▸ hwin)
        (hnext_eq.symm ▸ hcat)
      rw [← heq, ite_eq_left hh] at hp
      rw [Option.some.inj (hpar.symm.trans hp)] at hv
      rw [inTree_root_eq hv, hval.2.2 coins hh]
    · have hsome : (ptmStepCode M eS w.length s' c (pow3Window s') true false
          (encodeCleanCfg eS s' c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k))).isSome =
          true := by
        rw [heq] at hpar
        dsimp only [F', LocalCatForest.parent, LocalCatForest.parentWithIdx, ptmForest,
          encodeVertex] at hpar
        rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt,
          show Option.map (encodeCatTape c (cfg.workTapes (Fin.last k)))
              (ptmCatCell (Fintype.card State) w.length c (encodeCleanCfg eS s' c cfg)) =
              cfg.workTapeSymbols (Fin.last k) from ptmForest_catCell_map M eS hh hwin hcat] at hpar
        cases hst : ptmStepCode M eS w.length s' c (pow3Window s') true false _ _ _ with
        | none => simp [cfg, hst] at hpar
        | some _ => rfl
      have hwin' := cleanInWindow_of_ptmStepCode_isSome M eS hh hwin hcat hsome
      have hsnoc := stepCoins_snoc M coins false c0
      have hcat' : IsBinaryCatalytic c (((M.withCoin false).toTM.step cfg).workTapes (Fin.last k))
          (((M.withCoin false).toTM.step cfg).workTapePos (Fin.last k)) :=
        hsnoc ▸ (hval.1 (coins ++ [false])).2
      have hp := ptmForest_parent_encodeVertex M eS hwin hcat hwin' hcat'
      rw [← heq, ite_eq_right hh] at hp
      exact ih (coins ++ [false]) (hsnoc ▸ hwin')
        ((Option.some.inj (hpar.symm.trans hp)).trans
          (encodeVertex_congr eS hsnoc.symm hwin' hcat' _ _))

/-- Initial catalytic configurations always satisfy `CleanInWindow s'` for every `s' : ℕ`. -/
theorem cleanInWindow_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM (k + 1) Bool State)
    (w τ : List Bool) (s' : ℕ) : CleanInWindow s' (catalyticInitNTM ntm w τ) := fun _ => by
  simp [catalyticInitNTM]

/-- Corollary for `mode 33 → 34`: if backward unwinding from `(initCode, τ)` reaches a root
`((none, τ'), true)` under `CatalyticPTMValid M w τ s c T`, then
`τ' = encodeCatTape c (catalyticTape τ)` and `encodeVertex c0 ∈ treeFinset τFn`. -/
theorem init_mem_treeFinset_of_tourPrev_root {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T sp : ℕ}
    (hval : CatalyticPTMValid M w τ s c T) {τ' : Fin c → Bool}
    (hprev : (ptmForest M eS w s' c).tourPrev^[sp]
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ) (cleanInWindow_init M.toNTM w τ s')
        (hval.1 []).2, true) = ((none, τ'), true)) :
    τ' = encodeCatTape c (catalyticTape τ) ∧
    encodeVertex eS (catalyticInitNTM M.toNTM w τ) (cleanInWindow_init M.toNTM w τ s')
      (hval.1 []).2 ∈ (ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ)) := by
  have hmem := mem_treeFinset_of_tourPrev_root (ptmForest M eS w s' c) hprev
  have hin := (ptmForest M eS w s' c).mem_treeFinset.mp hmem
  have hτ := reachable_root_eq_of_inTree M eS hval hin [] (cleanInWindow_init M.toNTM w τ s') rfl
  exact ⟨hτ, hτ ▸ hmem⟩

/-! ### Prefix-stay coin counts and exact `s'`-certified matrix bounds -/

/-- Upper-left `K × K` transition submatrix of `ptmTreeMatrix`. -/
@[expose] noncomputable def ptmTreeSub {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) (K : ℕ) : Matrix (Fin K) (Fin K) ℕ :=
  Matrix.of fun u v => ptmTreeMatrix M eS w s' c τFn K u.castSucc v.castSucc

/-- Accepting-vertex indicator column `e : Fin K → ℕ` (column `K` of `ptmTreeMatrix`). -/
@[expose] noncomputable def ptmTreeAcceptVec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) (K : ℕ) : Fin K → ℕ :=
  fun u => ptmTreeMatrix M eS w s' c τFn K u.castSucc (Fin.last K)

/-- A reachable configuration after coin string `coins` lies in `CleanInWindow s'` and
`(ptmForest M eS w s' c).treeFinset τFn`. -/
private def InSmallTree {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (s' : ℕ) (coins : List Bool) : Prop :=
  ∃ hwin : CleanInWindow s' (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)),
    encodeVertex eS (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)) hwin (hval.1 coins).2 ∈
      (ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))

/-- A suffix coin list `cs` starting from `M.stepCoins coins₀ c0` stays inside `InSmallTree`
at every prefix `j ≤ cs.length`. -/
private def StayWalk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (s' : ℕ) (coins₀ cs : List Bool) : Prop :=
  ∀ j ≤ cs.length, InSmallTree M eS hval s' (coins₀ ++ cs.take j)

/-- Pre-order rank in `Fin K` of any configuration satisfying `InSmallTree`. -/
private noncomputable def treeRank {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w τ : List Bool} {s s' c T K : ℕ} {hval : CatalyticPTMValid M w τ s c T}
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {coins : List Bool} (h : InSmallTree M eS hval s' coins) : Fin K :=
  ⟨((ptmForest M eS w s' c).exists_rank_of_mem_treeFinset h.choose_spec).choose,
    ((ptmForest M eS w s' c).exists_rank_of_mem_treeFinset h.choose_spec).choose_spec.1.trans
      hsmall⟩

private theorem treeRank_spec {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w τ : List Bool} {s s' c T K : ℕ} {hval : CatalyticPTMValid M w τ s c T}
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {coins : List Bool} (h : InSmallTree M eS hval s' coins) :
    let F' := ptmForest M eS w s' c
    let τFn := encodeCatTape c (catalyticTape τ)
    ∃ t < 2 * (F'.treeFinset τFn).card,
      F'.tourNext^[t] ((none, τFn), true) =
        (encodeVertex eS (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)) h.choose
          (hval.1 coins).2, true) ∧
      F'.enterCount ((none, τFn), true) t = (treeRank hsmall h).val := by
  obtain ⟨_, t, ht, hteq, hcnt⟩ :=
    ((ptmForest M eS w s' c).exists_rank_of_mem_treeFinset h.choose_spec).choose_spec
  exact ⟨t, ht, hteq, hcnt⟩

/-- Equal vertices reached during the Euler tour of `τFn` have identical pre-order ranks. -/
private theorem rank_eq_of_tourNext_eq {W c : ℕ} (F : LocalCatForest W c) (τFn : Fin c → Bool)
    {v₁ v₂ : LocalCatForest.Vertex W c} {t₁ t₂ r₁ r₂ : ℕ}
    (ht₁ : t₁ < 2 * (F.treeFinset τFn).card) (ht₂ : t₂ < 2 * (F.treeFinset τFn).card)
    (heq₁ : F.tourNext^[t₁] ((none, τFn), true) = (v₁, true))
    (heq₂ : F.tourNext^[t₂] ((none, τFn), true) = (v₂, true))
    (hv : v₁ = v₂)
    (hc₁ : F.enterCount ((none, τFn), true) t₁ = r₁)
    (hc₂ : F.enterCount ((none, τFn), true) t₂ = r₂) : r₁ = r₂ := by
  have ht := (F.tourNext_tree_spec τFn).2.2.1 t₁ ht₁ t₂ ht₂ (heq₁.trans (hv ▸ heq₂.symm))
  exact hc₁.symm.trans (ht ▸ hc₂)

private theorem treeRank_congr {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w τ : List Bool} {s s' c T K : ℕ} {hval : CatalyticPTMValid M w τ s c T}
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {coins₁ coins₂ : List Bool} (heq : coins₁ = coins₂)
    (h₁ : InSmallTree M eS hval s' coins₁) (h₂ : InSmallTree M eS hval s' coins₂) :
    treeRank hsmall h₁ = treeRank hsmall h₂ := by
  subst heq
  obtain ⟨t₁, ht₁, heq₁, hc₁⟩ := treeRank_spec hsmall h₁
  obtain ⟨t₂, ht₂, heq₂, hc₂⟩ := treeRank_spec hsmall h₂
  exact Fin.ext (rank_eq_of_tourNext_eq _ _ ht₁ ht₂ heq₁ heq₂ rfl hc₁ hc₂)

/-- One-step characterization of `ptmStepHitsRank` at arbitrary candidate window `s'`:
`ptmStepHitsRank bit x v = true` iff stepping with `bit` stays in `CleanInWindow s'` and
`treeFinset τFn` AND lands at exact pre-order rank `v`. -/
private theorem ptmStepHitsRank_iff_stay {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T K : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {coins₀ : List Bool}
    (hwin : CleanInWindow s' (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)))
    (bit : Bool) (v : Fin K) :
    let F' := ptmForest M eS w s' c
    let τFn := encodeCatTape c (catalyticTape τ)
    let c0 := catalyticInitNTM M.toNTM w τ
    let x := encodeVertex eS (M.stepCoins coins₀ c0) hwin (hval.1 coins₀).2
    ptmStepHitsRank M eS w s' c K bit x v.val = true ↔
      ∃ (hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [bit]) c0)) (t' : ℕ),
        t' < 2 * (F'.treeFinset τFn).card ∧
        F'.tourNext^[t'] ((none, τFn), true) =
          (encodeVertex eS (M.stepCoins (coins₀ ++ [bit]) c0) hwin'
            (hval.1 (coins₀ ++ [bit])).2, true) ∧
        F'.enterCount ((none, τFn), true) t' = v.val := by
  intro F' τFn c0 x
  set cfg := M.stepCoins coins₀ c0
  have hcat := (hval.1 coins₀).2
  have hsnoc := stepCoins_snoc M coins₀ bit c0
  have hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k)) :=
    hsnoc ▸ (hval.1 (coins₀ ++ [bit])).2
  constructor
  · intro hhit
    have hwin' : CleanInWindow s' ((M.withCoin bit).toTM.step cfg) := by
      by_cases hh : cfg.Halted
      · rw [MultiTapeTM.step_of_halt hh]
        exact hwin
      · refine cleanInWindow_of_ptmStepCode_isSome M eS (forForest := false) hh hwin hcat ?_
        unfold ptmStepHitsRank at hhit
        dsimp only [x, encodeVertex] at hhit
        rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt,
          ptmForest_catCell_map M eS hh hwin hcat] at hhit
        cases hst : ptmStepCode M eS w.length s' c (pow3Window s') false bit _ _ _ with
        | none => simp [cfg, hst] at hhit
        | some _ => rfl
    have hbr : boundedRank F' K (encodeVertex eS ((M.withCoin bit).toTM.step cfg) hwin' hcat') =
        some v.val := by
      rwa [ptmStepHitsRank_eq_decide M eS bit v.val hwin hcat hwin' hcat',
        decide_eq_true_eq] at hhit
    obtain ⟨_, _, _, hprev⟩ := boundedRankAux_eq_some_exists F' hbr
    have hmem' := mem_treeFinset_of_tourPrev_root F' hprev
    rw [reachable_root_eq_of_inTree M eS hval (F'.mem_treeFinset.mp hmem')
      (coins₀ ++ [bit]) (hsnoc ▸ hwin') (encodeVertex_congr eS hsnoc.symm hwin' hcat' _ _)] at hmem'
    obtain ⟨r', _, t', ht', hteq', hcnt'⟩ := F'.exists_rank_of_mem_treeFinset hmem'
    have hrv : r' = v.val := Option.some.inj
      ((boundedRank_eq_some_of_mem (K := K) F' ht' (ht'.le.trans (Nat.mul_le_mul_left 2 hsmall.le))
        hteq' hcnt').symm.trans hbr)
    exact ⟨hsnoc ▸ hwin', t', ht', hteq'.trans (Prod.ext (encodeVertex_congr eS hsnoc.symm hwin'
      hcat' (hsnoc ▸ hwin') (hval.1 (coins₀ ++ [bit])).2) rfl), hcnt'.trans hrv⟩
  · rintro ⟨hwin', t', ht', hteq', hcnt'⟩
    have hbr : boundedRank (ptmForest M eS w s' c) K
        (encodeVertex eS ((M.withCoin bit).toTM.step cfg) (hsnoc.symm ▸ hwin') hcat') =
        some v.val :=
      boundedRank_eq_some_of_mem (K := K) F' ht'
        (ht'.le.trans (Nat.mul_le_mul_left 2 hsmall.le))
        (hteq'.trans (Prod.ext (encodeVertex_congr eS hsnoc hwin' (hval.1 _).2
          (hsnoc.symm ▸ hwin') hcat') rfl)) hcnt'
    rw [ptmStepHitsRank_eq_decide M eS bit v.val hwin hcat (hsnoc.symm ▸ hwin') hcat', hbr]
    simp

/-- Exact row decomposition of `ptmTreeSub` at any reachable vertex `u : Fin K`. -/
private theorem ptmTreeSub_row_spec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T K : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {coins₀ : List Bool}
    (hwin : CleanInWindow s' (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)))
    {u : Fin K} {tu : ℕ}
    (htu : tu < 2 * ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card)
    (hteq : (ptmForest M eS w s' c).tourNext^[tu]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
        (hval.1 coins₀).2, true))
    (hcnt : (ptmForest M eS w s' c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tu = u.val) (f : Fin K → ℕ) :
    let τFn := encodeCatTape c (catalyticTape τ)
    (∑ v : Fin K, ptmTreeSub M eS w s' c τFn K u v * f v) =
      open scoped Classical in
      (if h : InSmallTree M eS hval s' (coins₀ ++ [false]) then f (treeRank hsmall h) else 0) +
      (if h : InSmallTree M eS hval s' (coins₀ ++ [true]) then f (treeRank hsmall h) else 0) := by
  classical
  set F' := ptmForest M eS w s' c
  set τFn := encodeCatTape c (catalyticTape τ)
  set x := encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
    (hval.1 coins₀).2
  have hrv : rankVertex F' τFn u.val = some x := by
    rw [rankVertex_eq_some_of_tourStep F' htu (by rw [hteq]) hcnt, hteq]
  have hC (v : Fin K) : ptmTreeSub M eS w s' c τFn K u v =
      (ptmStepHitsRank M eS w s' c K false x v.val).toNat +
      (ptmStepHitsRank M eS w s' c K true x v.val).toNat := by
    dsimp only [ptmTreeSub, ptmTreeMatrix]
    simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, v.isLt, ↓reduceIte]
    change (match rankVertex F' τFn u.val with | _ => _) = _
    rw [hrv]
  have hbit (bit : Bool) :
      (∑ v : Fin K, (ptmStepHitsRank M eS w s' c K bit x v.val).toNat * f v) =
      if h : InSmallTree M eS hval s' (coins₀ ++ [bit]) then f (treeRank hsmall h) else 0 := by
    by_cases h : InSmallTree M eS hval s' (coins₀ ++ [bit])
    · rw [dite_eq_left h]
      obtain ⟨t', ht', hteq', hcnt'⟩ := treeRank_spec hsmall h
      have heqV (v : Fin K) : (ptmStepHitsRank M eS w s' c K bit x v.val).toNat =
          if v = treeRank hsmall h then 1 else 0 := by
        by_cases hvv : v = treeRank hsmall h
        · subst hvv
          have ht : ptmStepHitsRank M eS w s' c K bit x (treeRank hsmall h).val = true :=
            (ptmStepHitsRank_iff_stay M eS hval hsmall hwin bit _).mpr
              ⟨h.choose, t', ht', hteq', hcnt'⟩
          simp [ht]
        · have hfl : ptmStepHitsRank M eS w s' c K bit x v.val = false :=
            Bool.eq_false_iff.mpr fun ht => by
              obtain ⟨_, t2, ht2, hteq2, hcnt2⟩ :=
                (ptmStepHitsRank_iff_stay M eS hval hsmall hwin bit v).mp ht
              exact hvv (Fin.ext
                (rank_eq_of_tourNext_eq F' τFn ht2 ht' hteq2 hteq' rfl hcnt2 hcnt'))
          simp [hfl, hvv]
      simp [heqV]
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun v _ => by
        have hfl : ptmStepHitsRank M eS w s' c K bit x v.val = false :=
          Bool.eq_false_iff.mpr fun ht => by
            obtain ⟨hwin2, t2, ht2, hteq2, _⟩ :=
              (ptmStepHitsRank_iff_stay M eS hval hsmall hwin bit v).mp ht
            exact h ⟨hwin2, by simpa [F', τFn, hteq2] using (F'.tourNext_tree_spec τFn).2.1 t2 ht2⟩
        simp [hfl]
  simp_rw [hC, add_mul, Finset.sum_add_distrib, hbit]

/-- **Prefix-stay matrix-power counts**: at any candidate window `s'` and small tree
`|treeFinset τFn| < K`, `(C ^ m *ᵥ f) u` sums `f (treeRank ...)` over all `m`-coin strings from `u`
that stay inside `InSmallTree` at every prefix. -/
private theorem ptmTreeSub_pow_mulVec_stay {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T K : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (f : Fin K → ℕ) :
    let F' := ptmForest M eS w s' c
    let τFn := encodeCatTape c (catalyticTape τ)
    let C := ptmTreeSub M eS w s' c τFn K
    ∀ (m : ℕ) (coins₀ : List Bool)
      (hwin : CleanInWindow s' (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)))
      (u : Fin K) (tu : ℕ),
      tu < 2 * (F'.treeFinset τFn).card →
      F'.tourNext^[tu] ((none, τFn), true) =
        (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
          (hval.1 coins₀).2, true) →
      F'.enterCount ((none, τFn), true) tu = u.val →
      (C ^ m *ᵥ f) u =
        open scoped Classical in
        ∑ cs : Fin m → Bool,
          if h : StayWalk M eS hval s' coins₀ (List.ofFn cs) then
            f (treeRank hsmall (h m (by simp)))
          else 0 := by
  classical
  intro F' τFn C m
  induction m with
  | zero =>
    intro coins₀ hwin u tu htu hteq hcnt
    rw [pow_zero, Matrix.one_mulVec,
      show (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} by
        ext g
        simp [funext_iff],
      Finset.sum_singleton]
    have hstay : StayWalk M eS hval s' coins₀ (List.ofFn Fin.elim0) := fun j hj => by
      obtain rfl : j = 0 := by
        simp only [List.length_ofFn] at hj
        omega
      simpa [InSmallTree] using
        ⟨hwin, by simpa [hteq] using (F'.tourNext_tree_spec τFn).2.1 tu htu⟩
    rw [dite_eq_left hstay]
    obtain ⟨t', ht', hteq', hcnt'⟩ := treeRank_spec hsmall (hstay 0 (by simp))
    exact congrArg f (Fin.ext (rank_eq_of_tourNext_eq F' τFn htu ht' hteq hteq'
      (encodeVertex_congr eS (by simp [List.ofFn_zero]) hwin (hval.1 coins₀).2 _ _) hcnt hcnt'))
  | succ m ih =>
    intro coins₀ hwin u tu htu hteq hcnt
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ v : Fin K, C u v * (C ^ m *ᵥ f) v = _
    rw [ptmTreeSub_row_spec M eS hval hsmall hwin htu hteq hcnt]
    let g (suf : List Bool) (hlen : m + 1 ≤ suf.length) : ℕ :=
      if h : StayWalk M eS hval s' coins₀ suf then f (treeRank hsmall (h (m + 1) hlen)) else 0
    have hsplit : (∑ cs : Fin (m + 1) → Bool, g (List.ofFn cs) (by simp)) =
        (∑ cs : Fin m → Bool, g (false :: List.ofFn cs) (by simp)) +
        (∑ cs : Fin m → Bool, g (true :: List.ofFn cs) (by simp)) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)), Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun cs _ => ?_ <;> simp [List.ofFn_succ]
    have hmem0 : InSmallTree M eS hval s' coins₀ :=
      ⟨hwin, by simpa [hteq] using (F'.tourNext_tree_spec τFn).2.1 tu htu⟩
    have hbranch (bit : Bool) :
        (if h : InSmallTree M eS hval s' (coins₀ ++ [bit]) then
          (C ^ m *ᵥ f) (treeRank hsmall h) else 0) =
        ∑ cs : Fin m → Bool, g (bit :: List.ofFn cs) (by simp) := by
      by_cases h1 : InSmallTree M eS hval s' (coins₀ ++ [bit])
      · rw [dite_eq_left h1]
        obtain ⟨t', ht', hteq', hcnt'⟩ := treeRank_spec hsmall h1
        rw [ih (coins₀ ++ [bit]) h1.choose (treeRank hsmall h1) t' ht' hteq' hcnt']
        refine Finset.sum_congr rfl fun cs _ => ?_
        have hiff : StayWalk M eS hval s' (coins₀ ++ [bit]) (List.ofFn cs) ↔
            StayWalk M eS hval s' coins₀ (bit :: List.ofFn cs) :=
          ⟨fun hst j hj => match j with
            | 0 => by simpa using hmem0
            | j + 1 => by
                simpa [List.take_succ_cons, List.append_assoc] using hst j (by
                  simp only [List.length_cons, List.length_ofFn] at hj ⊢
                  omega),
           fun hst j hj => by
             simpa [List.take_succ_cons, List.append_assoc] using
               hst (j + 1) (by
                 simp only [List.length_cons, List.length_ofFn] at hj ⊢
                 omega)⟩
        dsimp only [g]
        by_cases hst : StayWalk M eS hval s' (coins₀ ++ [bit]) (List.ofFn cs)
        · rw [dite_eq_left hst, dite_eq_left (hiff.mp hst)]
          exact congrArg f (treeRank_congr hsmall
            (by simp [List.take_of_length_le, List.append_assoc])
            (hst m (by simp)) ((hiff.mp hst) (m + 1) (by simp)))
        · rw [dite_eq_right hst, dite_eq_right (mt hiff.mpr hst)]
      · rw [dite_eq_right h1]
        exact (Finset.sum_eq_zero fun cs _ =>
          dite_eq_right fun hst => h1 (by simpa using hst 1 (by simp))).symm
    change _ = ∑ cs : Fin (m + 1) → Bool, g (List.ofFn cs) (by simp)
    rw [hsplit, hbranch false, hbranch true]

/-- Splitting an `N`-coin acceptance count into an `m`-coin prefix and `(N - m)`-coin suffix via
Mathlib's `finSumFinEquiv` and `Equiv.sumArrowEquivProdArrow`. -/
private theorem catalyticAcceptCoins_eq_split_card {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ : List Bool) {m N : ℕ} (hmN : m ≤ N) :
    catalyticAcceptCoins M w τ N =
      open scoped Classical in
      (Finset.univ.filter fun p : (Fin m → Bool) × (Fin (N - m) → Bool) =>
        (M.stepCoins (List.ofFn p.1 ++ List.ofFn p.2) (catalyticInitNTM M.toNTM w τ)).Halted ∧
        (M.stepCoins (List.ofFn p.1 ++ List.ofFn p.2) (catalyticInitNTM M.toNTM w τ)).output =
          [true]).card := by
  classical
  let e : (Fin N → Bool) ≃ (Fin m → Bool) × (Fin (N - m) → Bool) :=
    ((Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hmN).symm) (Equiv.refl _)).trans
      (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _))).trans
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (N - m)) Bool)
  have hof (x : Fin N → Bool) : List.ofFn x = List.ofFn (e x).1 ++ List.ofFn (e x).2 := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn, List.getElem_ofFn]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
      exact congrArg x (Fin.ext (by simp [e, Equiv.sumArrowEquivProdArrow]; omega))
  unfold catalyticAcceptCoins
  exact Finset.card_equiv e fun x => by simp [hof x]

/-- **Core `s'`-certified stay/acceptance probability bounds**:
at ANY candidate window `s'` and small tree `|treeFinset τFn| < K` containing `c0` at rank `iStart`,
for any `m ≥ K` and `N = max T m`:
1. `accStayCount ≤ stayCount ≤ 2 ^ m`
2. `accStayCount * 2 ^ (N - m) ≤ catalyticAcceptCoins M w τ N`
3. `catalyticAcceptCoins M w τ N ≤ accStayCount * 2 ^ (N - m) + (2 ^ m - stayCount) * 2 ^ (N - m)`
where `stayCount = ∑ v, (C ^ m) iStart v` and `accStayCount = (C ^ m *ᵥ e) iStart`. -/
theorem acceptProb_stay_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T K m : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (hmK : K ≤ m) {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS w s' c).treeFinset
      (encodeCatTape c (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS w s' c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ) (cleanInWindow_init M.toNTM w τ s')
        (hval.1 []).2, true))
    (hcntStart : (ptmForest M eS w s' c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tStart = iStart.val) :
    let τFn := encodeCatTape c (catalyticTape τ)
    let C := ptmTreeSub M eS w s' c τFn K
    let e := ptmTreeAcceptVec M eS w s' c τFn K
    let stayCount := (C ^ m *ᵥ fun _ => 1) iStart
    let accStayCount := (C ^ m *ᵥ e) iStart
    let N := max T m
    accStayCount ≤ stayCount ∧ stayCount ≤ 2 ^ m ∧
    accStayCount * 2 ^ (N - m) ≤ catalyticAcceptCoins M w τ N ∧
    catalyticAcceptCoins M w τ N ≤
      accStayCount * 2 ^ (N - m) + (2 ^ m - stayCount) * 2 ^ (N - m) := by
  classical
  intro τFn C e stayCount accStayCount N
  set F' := ptmForest M eS w s' c
  set c0 := catalyticInitNTM M.toNTM w τ
  have hstay_eq : stayCount =
      (Finset.univ.filter fun cs : Fin m → Bool =>
        StayWalk M eS hval s' [] (List.ofFn cs)).card := by
    dsimp only [stayCount]
    rw [ptmTreeSub_pow_mulVec_stay M eS hval hsmall (fun _ => 1) m []
      (cleanInWindow_init M.toNTM w τ s') iStart tStart htStart heqStart hcntStart,
      Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have hacc_eq : accStayCount =
      (Finset.univ.filter fun cs : Fin m → Bool =>
        StayWalk M eS hval s' [] (List.ofFn cs) ∧
        (M.stepCoins (List.ofFn cs) c0).Halted ∧
        (M.stepCoins (List.ofFn cs) c0).output = [true]).card := by
    dsimp only [accStayCount]
    rw [ptmTreeSub_pow_mulVec_stay M eS hval hsmall e m []
      (cleanInWindow_init M.toNTM w τ s') iStart tStart htStart heqStart hcntStart,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun cs _ => ?_
    by_cases hst : StayWalk M eS hval s' [] (List.ofFn cs)
    · rw [dite_eq_left hst]
      obtain ⟨t', ht', hteq', hcnt'⟩ := treeRank_spec hsmall (hst m (by simp))
      have htk : [] ++ List.take m (List.ofFn cs) = List.ofFn cs := by
        simp [List.take_of_length_le]
      have hwin_cs : CleanInWindow s' (M.stepCoins (List.ofFn cs) c0) :=
        htk ▸ (hst m (by simp)).choose
      have hev := ptmTreeMatrix_last_eq M eS (cfg := M.stepCoins (List.ofFn cs) c0)
        hwin_cs (hval.1 (List.ofFn cs)).2 (u := treeRank hsmall (hst m (by simp))) ht'
        (hteq'.trans (Prod.ext (encodeVertex_congr eS (congrArg (fun l => M.stepCoins l c0) htk)
          (hst m (by simp)).choose (hval.1 _).2 hwin_cs (hval.1 (List.ofFn cs)).2) rfl)) hcnt'
      simpa [e, ptmTreeAcceptVec, hst] using hev
    · simp [hst]
  have hacc_le_stay : accStayCount ≤ stayCount := by
    rw [hacc_eq, hstay_eq]
    exact Finset.card_le_card fun _ h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
  have hstay_le : stayCount ≤ 2 ^ m :=
    hstay_eq ▸ (Finset.card_filter_le ..).trans (by simp)
  have hcat_eq := catalyticAcceptCoins_eq_split_card M w τ (le_max_right T m)
  set S_acc := Finset.univ.filter fun cs : Fin m → Bool =>
    StayWalk M eS hval s' [] (List.ofFn cs) ∧
    (M.stepCoins (List.ofFn cs) c0).Halted ∧
    (M.stepCoins (List.ofFn cs) c0).output = [true]
  set S_esc := Finset.univ.filter fun cs : Fin m → Bool =>
    ¬ StayWalk M eS hval s' [] (List.ofFn cs)
  set S_tot := Finset.univ.filter fun p : (Fin m → Bool) × (Fin (N - m) → Bool) =>
    (M.stepCoins (List.ofFn p.1 ++ List.ofFn p.2) c0).Halted ∧
    (M.stepCoins (List.ofFn p.1 ++ List.ofFn p.2) c0).output = [true]
  have hsub1 : S_acc ×ˢ (Finset.univ : Finset (Fin (N - m) → Bool)) ⊆ S_tot := fun ⟨u, v⟩ huv => by
    obtain ⟨_, _, hh, hout⟩ := Finset.mem_filter.mp (Finset.mem_product.mp huv).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [M.stepCoins_append, M.stepCoins_of_halted hh]
    exact ⟨hh, hout⟩
  have hsub2 : S_tot ⊆ (S_acc ∪ S_esc) ×ˢ (Finset.univ : Finset (Fin (N - m) → Bool)) :=
    fun ⟨u, v⟩ huv => by
      obtain ⟨_, hh, hout⟩ := Finset.mem_filter.mp huv
      refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr ?_, Finset.mem_univ _⟩
      by_cases hst : StayWalk M eS hval s' [] (List.ofFn u)
      · left
        have hhu : (M.stepCoins (List.ofFn u) c0).Halted :=
          halted_of_small_tree_prefix M eS hval.2.1 (fun j hj => by simpa using (hst j hj).choose)
            (fun j _ => (hval.1 _).2) (fun j hj => by simpa using (hst j hj).choose_spec)
            hsmall (by simp [hmK])
        rw [M.stepCoins_append, M.stepCoins_of_halted hhu] at hout
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hhu, hout⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)
  have hcard_esc : S_esc.card = 2 ^ m - stayCount := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Bool)))
      (p := fun cs => StayWalk M eS hval s' [] (List.ofFn cs))
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcomp
    rw [← hstay_eq] at hcomp
    dsimp only [S_esc]
    omega
  refine ⟨hacc_le_stay, hstay_le, ?_, ?_⟩
  · rw [hacc_eq, hcat_eq]
    simpa using Finset.card_le_card hsub1
  · rw [hacc_eq, hcat_eq]
    have hdisj : Disjoint S_acc S_esc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.1
    simpa only [Finset.card_product, Finset.card_union_of_disjoint hdisj, hcard_esc, add_mul,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_le_card hsub2

/-- At the true space `s' = s`, `StayWalk` holds for all coin lists, so `stayCount = 2 ^ m`. -/
theorem stayCount_full_of_valid {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K m : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS w s c).treeFinset
      (encodeCatTape c (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS w s c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ) (cleanInWindow_init M.toNTM w τ s)
        (hval.1 []).2, true))
    (hcntStart : (ptmForest M eS w s c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tStart = iStart.val) :
    ((ptmTreeSub M eS w s c (encodeCatTape c (catalyticTape τ)) K ^ m) *ᵥ fun _ => 1) iStart =
      2 ^ m := by
  have h := ptmTreeSub_pow_mulVec_stay M eS hval hsmall (fun _ => 1) m []
    (cleanInWindow_init M.toNTM w τ s) iStart tStart htStart heqStart hcntStart
  rw [h]
  have hall : ∀ cs : Fin m → Bool, StayWalk M eS hval s [] (List.ofFn cs) := fun cs j _ =>
    ⟨(hval.1 _).1, encodeVertex_mem_treeFinset M eS hval _⟩
  simp [hall]

/-- Every row of `ptmTreeSub` has total weight at most `2` (`≤ 1` per coin bit). -/
theorem ptmTreeSub_rowSum_le_two {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) (K : ℕ) (u : Fin K) :
    ∑ v : Fin K, ptmTreeSub M eS w s' c τFn K u v ≤ 2 := by
  classical
  have hbit (bit : Bool)
      (x : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s' c) c) :
      ∑ v : Fin K, (ptmStepHitsRank M eS w s' c K bit x v.val).toNat ≤ 1 := by
    have huniq : ∀ v₁ v₂ : Fin K,
        ptmStepHitsRank M eS w s' c K bit x v₁.val = true →
        ptmStepHitsRank M eS w s' c K bit x v₂.val = true → v₁ = v₂ := by
      intro v₁ v₂ h1 h2
      unfold ptmStepHitsRank at h1 h2
      rcases hx : x.1 with _ | wCode
      · simp [hx] at h1
      · simp only [hx] at h1 h2
        rcases hst : ptmStepCode M eS w.length s' c (pow3Window s') false bit wCode.val
            (Turing.inputAt w (wInPos (Fintype.card State) w.length wCode.val))
            (((ptmForest M eS w s' c).catCell wCode).map x.2) with _ | ⟨_ | next, flip⟩ <;>
          simp only [hst] at h1 h2 <;> try cases h1
        split_ifs at h1 h2 <;> try cases h1
        all_goals exact Fin.ext (Option.some.inj
          ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2)))
    have hsum : ∑ v : Fin K, (ptmStepHitsRank M eS w s' c K bit x v.val).toNat =
        (Finset.univ.filter fun v : Fin K =>
          ptmStepHitsRank M eS w s' c K bit x v.val = true).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun v _ => by
        cases ptmStepHitsRank M eS w s' c K bit x v.val <;> rfl
    exact hsum.trans_le (Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ =>
      huniq v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)
  dsimp only [ptmTreeSub, ptmTreeMatrix]
  simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, ↓reduceIte]
  cases hrv : rankVertex (ptmForest M eS w s' c) τFn u.val with
  | none => simp
  | some x =>
    simp only [Fin.is_lt, ↓reduceIte, Finset.sum_add_distrib]
    exact Nat.add_le_add (hbit false x) (hbit true x)

/-- Shared scaling identity relating `catalyticAcceptCoins` at `T` and `max T m`. -/
private theorem acceptCoins_max_scale {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w τ : List Bool} {s c T m : ℕ}
    (hval : CatalyticPTMValid M w τ s c T) :
    catalyticAcceptCoins M w τ (max T m) * 2 ^ T =
      catalyticAcceptCoins M w τ T * 2 ^ max T m :=
  M.acceptCoinsFrom_mul_two_pow (c := catalyticInitNTM M.toNTM w τ)
    hval.2.1 fun cs hge => hval.2.1 cs ((le_max_left T m).trans hge)

/-- **Exact `CNSPACE` / `coCNSPACE` decision via `ptmTreeSub` reachability** at ANY `s'` with
no reachable escaping vertex: `a ∈ A ↔ ∃ u, (∃ r ≤ m, 0 < (C ^ r) iStart u) ∧ e u = 1` (and
equivalently `0 < (C ^ m *ᵥ e) iStart`). -/
theorem ptmTreeMatrix_cnspace_iff {α : Type} {k : ℕ} {State : Type} [Finite State]
    [Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)]
    (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc A s c)
    (a : α) (τ : List Bool) (hlen : τ.length = c a) {s' K m : ℕ}
    (hsmall : ((ptmForest ntm.choiceTable eS (enc a) s' (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card < K)
    (hmK : K ≤ m) {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest ntm.choiceTable eS (enc a) s' (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card)
    (heqStart : (ptmForest ntm.choiceTable eS (enc a) s' (c a)).tourNext^[tStart]
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM ntm.choiceTable.toNTM (enc a) τ)
        (cleanInWindow_init ntm.choiceTable.toNTM (enc a) τ s')
        ((DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hlen).choose_spec.1.1 []).2, true))
    (hcntStart : (ptmForest ntm.choiceTable eS (enc a) s' (c a)).enterCount
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) tStart = iStart.val)
    (hfull : ((ptmTreeSub ntm.choiceTable eS (enc a) s' (c a)
      (encodeCatTape (c a) (catalyticTape τ)) K ^ m) *ᵥ fun _ => 1) iStart = 2 ^ m) :
    let τFn := encodeCatTape (c a) (catalyticTape τ)
    let C := ptmTreeSub ntm.choiceTable eS (enc a) s' (c a) τFn K
    let e := ptmTreeAcceptVec ntm.choiceTable eS (enc a) s' (c a) τFn K
    a ∈ A ↔ 0 < (C ^ m *ᵥ e) iStart := by
  intro τFn C e
  obtain ⟨hval, hiff⟩ := (DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hlen).choose_spec
  set T := (DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hlen).choose
  obtain ⟨_, _, hlo, hhi⟩ := acceptProb_stay_bounds ntm.choiceTable eS hval hsmall hmK
    htStart heqStart hcntStart
  rw [hfull, Nat.sub_self, zero_mul, add_zero] at hhi
  have hEq : catalyticAcceptCoins ntm.choiceTable (enc a) τ (max T m) =
      (C ^ m *ᵥ e) iStart * 2 ^ (max T m - m) := le_antisymm hhi hlo
  have hmul := acceptCoins_max_scale ntm.choiceTable (m := m) hval
  rw [hiff]
  exact ⟨fun hp => Nat.pos_of_mul_pos_right (hEq ▸ Nat.pos_of_mul_pos_right
      (hmul ▸ Nat.mul_pos hp (Nat.two_pow_pos _))),
    fun hp => Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.mul_pos
      (hEq.symm ▸ Nat.mul_pos hp (Nat.two_pow_pos _)) (Nat.two_pow_pos T))⟩

/-- **Certified `CBPSPACE` promise thresholds** at ANY `s'` with stay probability `> 5/6`:
`a ∈ A → 2 ^ m < 2 * accStayCount` (`> 1/2`), `a ∉ A → 3 * accStayCount ≤ 2 ^ m` (`≤ 1/3`). -/
theorem ptmTreeMatrix_cbpspace_bounds {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    (hdec : DecidesCatalyticallyBP M enc A s c)
    (a : α) (τ : List Bool) (hlen : τ.length = c a) {s' K m : ℕ}
    (hsmall : ((ptmForest M eS (enc a) s' (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card < K)
    (hmK : K ≤ m) {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) s' (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS (enc a) s' (c a)).tourNext^[tStart]
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) τ)
        (cleanInWindow_init M.toNTM (enc a) τ s')
        ((hdec a τ hlen).choose_spec.1.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) s' (c a)).enterCount
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) tStart = iStart.val)
    (hstay : 10 * 2 ^ m < 12 * ((ptmTreeSub M eS (enc a) s' (c a)
      (encodeCatTape (c a) (catalyticTape τ)) K ^ m) *ᵥ fun _ => 1) iStart) :
    let τFn := encodeCatTape (c a) (catalyticTape τ)
    let C := ptmTreeSub M eS (enc a) s' (c a) τFn K
    let e := ptmTreeAcceptVec M eS (enc a) s' (c a) τFn K
    (a ∈ A → 2 ^ m < 2 * (C ^ m *ᵥ e) iStart) ∧
    (a ∉ A → 3 * (C ^ m *ᵥ e) iStart ≤ 2 ^ m) := by
  intro τFn C e
  obtain ⟨hval, hyes, hno⟩ := (hdec a τ hlen).choose_spec
  set T := (hdec a τ hlen).choose
  obtain ⟨_, hstay_le, hlo, hhi⟩ := acceptProb_stay_bounds M eS hval hsmall hmK
    htStart heqStart hcntStart
  have hmul := acceptCoins_max_scale M (m := m) hval
  have hN_pow : 2 ^ max T m = 2 ^ m * 2 ^ (max T m - m) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right T m)]
  have hstay' : 10 * 2 ^ m < 12 * (C ^ m *ᵥ fun _ => 1) iStart := hstay
  constructor
  · intro ha
    have h2 : 2 * 2 ^ max T m ≤ 3 * catalyticAcceptCoins M (enc a) τ (max T m) :=
      Nat.le_of_mul_le_mul_right (by
        have h1 := Nat.mul_le_mul_right (2 ^ max T m) (hyes ha)
        rw [mul_assoc 3, ← hmul] at h1
        linarith) (Nat.two_pow_pos T)
    have h3 : 2 * 2 ^ m ≤ 3 * (C ^ m *ᵥ e) iStart + 3 * (2 ^ m - (C ^ m *ᵥ fun _ => 1) iStart) :=
      Nat.le_of_mul_le_mul_right (by
        have hmul3 := Nat.mul_le_mul_left 3 hhi
        dsimp only [C, e, τFn] at hmul3 ⊢
        rw [hN_pow] at h2
        linarith) (Nat.two_pow_pos (max T m - m))
    have hleC : (C ^ m *ᵥ fun _ => 1) iStart ≤ 2 ^ m := hstay_le
    omega
  · intro ha
    have h2 : 3 * catalyticAcceptCoins M (enc a) τ (max T m) ≤ 2 ^ max T m :=
      Nat.le_of_mul_le_mul_right (by
        have h1 := Nat.mul_le_mul_right (2 ^ max T m) (hno ha)
        rw [mul_assoc 3, ← hmul] at h1
        linarith) (Nat.two_pow_pos T)
    exact Nat.le_of_mul_le_mul_right (by
      have hmul3 := Nat.mul_le_mul_left 3 hlo
      dsimp only [C, e, τFn] at hmul3 ⊢
      rw [hN_pow] at h2
      linarith) (Nat.two_pow_pos (max T m - m))

/-- **Exact `CPrSPACE` decision** at ANY `s'` with full stay count `stayCount = 2 ^ m`:
`a ∈ A ↔ 2 ^ (m - 1) < (C ^ m *ᵥ e) iStart`. -/
theorem ptmTreeMatrix_cprspace_iff {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    (hdec : DecidesCatalyticallyPr M enc A s c)
    (a : α) (τ : List Bool) (hlen : τ.length = c a) {s' K m : ℕ}
    (hsmall : ((ptmForest M eS (enc a) s' (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card < K)
    (hmK : K ≤ m) {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) s' (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS (enc a) s' (c a)).tourNext^[tStart]
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) τ)
        (cleanInWindow_init M.toNTM (enc a) τ s')
        ((hdec a τ hlen).choose_spec.1.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) s' (c a)).enterCount
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) tStart = iStart.val)
    (hfull : ((ptmTreeSub M eS (enc a) s' (c a)
      (encodeCatTape (c a) (catalyticTape τ)) K ^ m) *ᵥ fun _ => 1) iStart = 2 ^ m) :
    let τFn := encodeCatTape (c a) (catalyticTape τ)
    let C := ptmTreeSub M eS (enc a) s' (c a) τFn K
    let e := ptmTreeAcceptVec M eS (enc a) s' (c a) τFn K
    a ∈ A ↔ 2 ^ (m - 1) < (C ^ m *ᵥ e) iStart := by
  intro τFn C e
  have hm1 : 1 ≤ m := le_trans (Fin.pos iStart) hmK
  obtain ⟨hval, hyes, hno⟩ := (hdec a τ hlen).choose_spec
  set T := (hdec a τ hlen).choose
  obtain ⟨_, _, hlo, hhi⟩ := acceptProb_stay_bounds M eS hval hsmall hmK
    htStart heqStart hcntStart
  rw [hfull, Nat.sub_self, zero_mul, add_zero] at hhi
  have hEq : catalyticAcceptCoins M (enc a) τ (max T m) =
      (C ^ m *ᵥ e) iStart * 2 ^ (max T m - m) := le_antisymm hhi hlo
  have hmul := acceptCoins_max_scale M (m := m) hval
  have hN_pow : 2 ^ max T m = 2 ^ (m - 1) * (2 * 2 ^ (max T m - m)) := by
    rw [← mul_assoc, ← pow_succ, show (m - 1) + 1 = m by omega, ← pow_add,
      Nat.add_sub_of_le (le_max_right T m)]
  have hiff_T : a ∈ A ↔ 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T :=
    ⟨hyes, fun hlt => by_contra fun hna => not_lt_of_ge (hno hna) hlt⟩
  rw [hiff_T, ← Nat.mul_lt_mul_right (Nat.two_pow_pos (max T m)),
    mul_assoc 2, ← hmul, ← mul_assoc 2, mul_comm (2 ^ T),
    Nat.mul_lt_mul_right (Nat.two_pow_pos T), hEq, hN_pow,
    show 2 * ((C ^ m *ᵥ e) iStart * 2 ^ (max T m - m)) =
      (C ^ m *ᵥ e) iStart * (2 * 2 ^ (max T m - m)) by ring,
    Nat.mul_lt_mul_right (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]

end Cslib.Complexity.CatalyticStep
