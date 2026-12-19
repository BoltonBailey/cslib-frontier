/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach
import Mathlib.Tactic.Linarith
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

@[local simp, local grind =]
private theorem kmpsGenParams_pow3 (k cardS n s' c ic : ℕ) :
    (kmpsGenParams k cardS n s' c ic).pow3 = pow3Window s' := rfl

@[local simp, local grind =]
private theorem kmpsGenParams_extraBase (k cardS n s' c ic : ℕ) :
    (kmpsGenParams k cardS n s' c ic).extraBase =
      c + (kmpsGenParams k cardS n s' c ic).mSteps * (kmpsGenParams k cardS n s' c ic).b := rfl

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
  have hb_pos : 1 ≤ p.b := Nat.succ_le_succ (Nat.zero_le _)
  have h2b_ge : 2 ≤ 2 * p.b := by omega
  have h2w : 2 * (p.wCard + 1) ≤ 2 ^ p.b := by
    have hcl : p.wCard + 1 ≤ 2 ^ Nat.clog 2 (p.wCard + 1) :=
      Nat.le_pow_clog Nat.one_lt_two (p.wCard + 1)
    change 2 * (p.wCard + 1) ≤ 2 ^ (Nat.clog 2 (p.wCard + 1) + 1)
    rw [pow_succ, mul_comm (2 ^ _)]
    exact Nat.mul_le_mul_left 2 hcl
  have h2bk : 2 ^ p.b ≤ p.kThr := by
    change 2 ^ p.b ≤ 2 ^ (2 * p.b)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk4 : 4 ≤ p.kThr := (show 4 ≤ 2 ^ 2 by decide).trans
    (Nat.pow_le_pow_right (by decide) h2b_ge)
  have hreg : p.extraBase + 2 * p.lPow + 2 * p.kThr + p.pow3 + w.length + 64 ≤ B := hB
  exact
    { n_eq := rfl
      s_eq := rfl
      c_eq := rfl
      pow3_eq := rfl
      wCard_eq := rfl
      kThr_eq := rfl
      b_pos := hb_pos
      kThr_ge := hk4
      two_wCard_le := h2w
      two_pow_b_le := h2bk
      n_add_two_le_B := by omega
      two_wCard_le_B := by omega
      two_kThr_le_B := by omega
      pow3_le_B := by omega
      sixtyfour_le_B := by omega
      initCode_eq := rfl }

/-- Helper: `cleanTapeBase s' ≤ 2 ^ (6 * (s' + 1))`. -/
private theorem cleanTapeBase_le_two_pow (s' : ℕ) : cleanTapeBase s' ≤ 2 ^ (6 * (s' + 1)) := by
  have h1 : 2 * s' + 1 ≤ 2 ^ (2 * (s' + 1)) := by
    have hlt := Nat.lt_two_pow_self (n := 2 * s' + 1)
    have hle : 2 ^ (2 * s' + 1) ≤ 2 ^ (2 * (s' + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 : pow3Window s' ≤ 2 ^ (4 * (s' + 1)) := by
    calc pow3Window s' = 3 ^ (2 * s' + 1) := rfl
      _ ≤ (2 ^ 2) ^ (2 * s' + 1) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * (2 * s' + 1)) := (pow_mul 2 2 _).symm
      _ ≤ 2 ^ (4 * (s' + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  calc cleanTapeBase s' = (2 * s' + 1) * pow3Window s' := rfl
    _ ≤ 2 ^ (2 * (s' + 1)) * 2 ^ (4 * (s' + 1)) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (6 * (s' + 1)) := by rw [← pow_add]; congr 1; ring

/-- Upper bound `ptmWCard k cardS n s' c + 1 ≤ 2 ^ ((6 * k + cardS.size + 10) * (s + 1))`
whenever `Nat.log2 n ≤ s`, `s' ≤ s`, and `c ≤ 2 ^ s`. -/
private theorem ptmWCard_add_one_le_two_pow {k cardS n s' s c : ℕ}
    (hlog : Nat.log2 n ≤ s) (hs' : s' ≤ s) (hc : c ≤ 2 ^ s) :
    ptmWCard k cardS n s' c + 1 ≤ 2 ^ ((6 * k + cardS.size + 10) * (s + 1)) := by
  have hcard : cardS + 1 ≤ 2 ^ (cardS.size + 1) := by
    have := Nat.lt_size_self cardS
    have hle : 2 ^ cardS.size ≤ 2 ^ (cardS.size + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hn : n + 2 ≤ 2 ^ (s + 2) := by
    have hnlt : n < 2 ^ (s + 1) := by
      rcases eq_or_ne n 0 with rfl | hne
      · exact Nat.two_pow_pos _
      · have h1 := (Nat.log2_lt hne).mp (by omega : Nat.log2 n < s + 1)
        exact h1
    have h2 : 2 ≤ 2 ^ (s + 1) := (show 2 ≤ 2 ^ 1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]
    omega
  have hc2 : c + 2 ≤ 2 ^ (s + 2) := by
    have h2 : 2 ≤ 2 ^ (s + 1) := (show 2 ≤ 2 ^ 1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    omega
  have hbase : (cleanTapeBase s') ^ k ≤ 2 ^ (6 * k * (s + 1)) := by
    calc (cleanTapeBase s') ^ k ≤ (2 ^ (6 * (s' + 1))) ^ k :=
          Nat.pow_le_pow_left (cleanTapeBase_le_two_pow s') k
      _ = 2 ^ (6 * (s' + 1) * k) := (pow_mul 2 _ k).symm
      _ ≤ 2 ^ (6 * k * (s + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h3 : (3 : ℕ) ≤ 2 ^ 2 := by decide
  have hprod : ptmWCard k cardS n s' c ≤
      2 ^ (cardS.size + 1 + 2 + (s + 2) + (s + 2) + 6 * k * (s + 1)) := by
    unfold ptmWCard
    calc (cardS + 1) * 3 * (n + 2) * (c + 2) * (cleanTapeBase s') ^ k
        ≤ 2 ^ (cardS.size + 1) * 2 ^ 2 * 2 ^ (s + 2) * 2 ^ (s + 2) * 2 ^ (6 * k * (s + 1)) := by
          gcongr
      _ = 2 ^ (cardS.size + 1 + 2 + (s + 2) + (s + 2) + 6 * k * (s + 1)) := by
          simp only [← pow_add]
  have hexp : cardS.size + 1 + 2 + (s + 2) + (s + 2) + 6 * k * (s + 1) + 1 ≤
      (6 * k + cardS.size + 10) * (s + 1) := by nlinarith
  have hpos : 1 ≤ 2 ^ (cardS.size + 1 + 2 + (s + 2) + (s + 2) + 6 * k * (s + 1)) :=
    Nat.one_le_pow _ _ (by decide)
  have hadd : ptmWCard k cardS n s' c + 1 ≤
      2 ^ (cardS.size + 1 + 2 + (s + 2) + (s + 2) + 6 * k * (s + 1) + 1) := by
    rw [pow_succ]
    omega
  exact hadd.trans (Nat.pow_le_pow_right (by decide) hexp)

/-- Linear bound on `b`: `(kmpsGenParams ...).b ≤ kmpsGenBConst k cardS * (s + 1)`. -/
theorem kmpsGenParams_b_le {k cardS n s' s c ic : ℕ}
    (hlog : Nat.log2 n ≤ s) (hs' : s' ≤ s) (hc : c ≤ 2 ^ s) :
    (kmpsGenParams k cardS n s' c ic).b ≤ kmpsGenBConst k cardS * (s + 1) := by
  have hcl : Nat.clog 2 (ptmWCard k cardS n s' c + 1) ≤ (6 * k + cardS.size + 10) * (s + 1) :=
    Nat.clog_le_of_le_pow (ptmWCard_add_one_le_two_pow hlog hs' hc)
  change Nat.clog 2 (ptmWCard k cardS n s' c + 1) + 1 ≤ (6 * k + cardS.size + 12) * (s + 1)
  nlinarith

/-- Linear catalytic footprint bound: `extraBase ≤ kmpsGenCatFactor k cardS * (c + 1)` whenever
`Nat.log2 n ≤ c` and `s' ≤ c`. -/
theorem kmpsGenParams_extraBase_le {k cardS n s' c ic : ℕ}
    (hlog : Nat.log2 n ≤ c) (hs' : s' ≤ c) :
    (kmpsGenParams k cardS n s' c ic).extraBase ≤ kmpsGenCatFactor k cardS * (c + 1) := by
  have hb := kmpsGenParams_b_le (k := k) (cardS := cardS) (ic := ic) hlog hs' Nat.lt_two_pow_self.le
  set p := kmpsGenParams k cardS n s' c ic
  have hdiv : c / p.b * p.b ≤ c := Nat.div_mul_le_self c p.b
  have hms : p.mSteps * p.b = c / p.b * p.b + 2 * p.b := by
    change (c / p.b + 2) * p.b = c / p.b * p.b + 2 * p.b
    ring
  rw [kmpsGenParams_extraBase, hms]
  unfold kmpsGenCatFactor
  nlinarith

/-- Monotone uniform ceiling: for any `s' ≤ s`, the per-window register ceiling
`kmpsGenRegBound k cardS n s' c` is bounded by
`kmpsGenCatFactor k cardS * (c + 1) + kmpsGenRegBound k cardS n s c`. -/
theorem kmpsGenRegBound_le_uniform {k cardS n s' s c : ℕ} (hs' : s' ≤ s) :
    kmpsGenRegBound k cardS n s' c ≤
      kmpsGenCatFactor k cardS * (c + 1) + kmpsGenRegBound k cardS n s c := by
  have hp3 : pow3Window s' ≤ pow3Window s := Nat.pow_le_pow_right (by decide) (by omega)
  have htb : cleanTapeBase s' ≤ cleanTapeBase s :=
    Nat.mul_le_mul (by omega) hp3
  have hw : ptmWCard k cardS n s' c ≤ ptmWCard k cardS n s c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htb k)
  have hb : (kmpsGenParams k cardS n s' c 0).b ≤ (kmpsGenParams k cardS n s c 0).b :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hw 1)) 1
  have hkt : (kmpsGenParams k cardS n s' c 0).kThr ≤ (kmpsGenParams k cardS n s c 0).kThr :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hb)
  have hdp : (kmpsGenParams k cardS n s' c 0).dPow ≤ (kmpsGenParams k cardS n s c 0).dPow :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right hkt 1)
  have hlp : (kmpsGenParams k cardS n s' c 0).lPow ≤ (kmpsGenParams k cardS n s c 0).lPow :=
    Nat.pow_le_pow_right (by decide) hdp
  have hex : (kmpsGenParams k cardS n s' c 0).extraBase ≤
      kmpsGenCatFactor k cardS * (c + 1) + (kmpsGenParams k cardS n s c 0).extraBase := by
    set p' := kmpsGenParams k cardS n s' c 0
    set p := kmpsGenParams k cardS n s c 0
    have hdiv : c / p'.b * p'.b ≤ c := Nat.div_mul_le_self c p'.b
    have h1 : p'.extraBase = c + c / p'.b * p'.b + 2 * p'.b := by
      change c + (c / p'.b + 2) * p'.b = _
      ring
    have h2 : c + 2 * p.b ≤ p.extraBase :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left 2 _)) c
    have hcat : c ≤ kmpsGenCatFactor k cardS * (c + 1) := by
      unfold kmpsGenCatFactor kmpsGenBConst
      nlinarith
    omega
  unfold kmpsGenRegBound
  dsimp only
  rw [kmpsGenParams_pow3, kmpsGenParams_pow3]
  omega

/-- Exponential bound on `kmpsGenRegBound` (`O(s)` clean bits) for all `s' ≤ s`. -/
theorem kmpsGenRegBound_le_two_pow (k cardS : ℕ) :
    ∃ C : ℕ, ∀ {n s' s c : ℕ}, Nat.log2 n ≤ s → s' ≤ s → c ≤ 2 ^ s →
      kmpsGenRegBound k cardS n s' c ≤ 2 ^ (C * (s + 1)) := by
  refine ⟨4 * kmpsGenBConst k cardS + 20, fun {n s' s c} hlog hs' hc => ?_⟩
  set p := kmpsGenParams k cardS n s' c 0
  have hb := kmpsGenParams_b_le (k := k) (cardS := cardS) (ic := 0) hlog hs' hc
  have hkt : p.kThr ≤ 2 ^ (2 * kmpsGenBConst k cardS * (s + 1)) := by
    change 2 ^ (2 * p.b) ≤ _
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hlp : p.lPow ≤ 2 * (p.kThr + 1) := by
    change 2 ^ Nat.clog 2 (p.kThr + 1) ≤ _
    rcases eq_or_ne (Nat.clog 2 (p.kThr + 1)) 0 with h0 | hpos
    · rw [h0]; omega
    · have hlt : 2 ^ (Nat.clog 2 (p.kThr + 1) - 1) < p.kThr + 1 :=
        not_le.mp fun hle => by
          have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
          omega
      have hpow : 2 ^ Nat.clog 2 (p.kThr + 1) = 2 * 2 ^ (Nat.clog 2 (p.kThr + 1) - 1) := by
        conv_lhs => rw [show Nat.clog 2 (p.kThr + 1) = (Nat.clog 2 (p.kThr + 1) - 1) + 1 by omega,
          pow_succ, mul_comm]
      omega
  have hp3 : p.pow3 ≤ 2 ^ (4 * (s + 1)) := by
    calc p.pow3 = 3 ^ (2 * s' + 1) := rfl
      _ ≤ (2 ^ 2) ^ (2 * s' + 1) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * (2 * s' + 1)) := (pow_mul 2 2 _).symm
      _ ≤ 2 ^ (4 * (s + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : n ≤ 2 ^ (s + 1) := by
    rcases eq_or_ne n 0 with rfl | hne
    · exact Nat.zero_le _
    · exact ((Nat.log2_lt hne).mp (by omega : Nat.log2 n < s + 1)).le
  have hex2 : p.extraBase ≤ 2 ^ ((kmpsGenBConst k cardS + 2) * (s + 1)) := by
    have hdiv : c / p.b * p.b ≤ c := Nat.div_mul_le_self c p.b
    have hex_le : p.extraBase ≤ 2 * c + 2 * p.b := by
      change c + (c / p.b + 2) * p.b ≤ _
      nlinarith
    have hc2 : 2 * c ≤ 2 ^ ((kmpsGenBConst k cardS + 1) * (s + 1)) :=
      ((Nat.mul_le_mul_left 2 hc).trans_eq (pow_succ' 2 s).symm).trans
        (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have hb2 : 2 * p.b ≤ 2 ^ ((kmpsGenBConst k cardS + 1) * (s + 1)) :=
      ((Nat.mul_le_mul_left 2 (hb.trans Nat.lt_two_pow_self.le)).trans_eq
        (pow_succ' 2 _).symm).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
    calc p.extraBase ≤ 2 * 2 ^ ((kmpsGenBConst k cardS + 1) * (s + 1)) := by omega
      _ = 2 ^ ((kmpsGenBConst k cardS + 1) * (s + 1) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ ((kmpsGenBConst k cardS + 2) * (s + 1)) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
  set E := 4 * kmpsGenBConst k cardS + 10
  have hpow_le (a : ℕ) (ha : a ≤ E * (s + 1)) : 2 ^ a ≤ 2 ^ (E * (s + 1)) :=
    Nat.pow_le_pow_right (by decide) ha
  have hE1 : p.extraBase ≤ 2 ^ (E * (s + 1)) :=
    hex2.trans (hpow_le _ (by dsimp only [E]; nlinarith))
  have hE2 : p.kThr ≤ 2 ^ (E * (s + 1)) := hkt.trans (hpow_le _ (by dsimp only [E]; nlinarith))
  have hE3 : p.pow3 ≤ 2 ^ (E * (s + 1)) := hp3.trans (hpow_le _ (by dsimp only [E]; nlinarith))
  have hE4 : n ≤ 2 ^ (E * (s + 1)) := hn.trans (hpow_le _ (by dsimp only [E]; nlinarith))
  have hE5 : 1 ≤ 2 ^ (E * (s + 1)) := Nat.one_le_pow _ _ (by decide)
  have hmul : 2 ^ (E * (s + 1)) * 2 ^ 10 ≤
      2 ^ ((4 * kmpsGenBConst k cardS + 20) * (s + 1)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [E]; nlinarith)
  have hreg : kmpsGenRegBound k cardS n s' c ≤ 1024 * 2 ^ (E * (s + 1)) := by
    change p.extraBase + 2 * p.lPow + 2 * p.kThr + p.pow3 + n + 64 ≤ _
    omega
  exact hreg.trans (by simpa [mul_comm] using hmul)

/-- Addressability of `c_sim n = D_c * (c n + 1)` whenever `c n ≤ 2 ^ s n`. -/
theorem kmpsGenCatFactor_addr {s c : ℕ → ℕ} (D_c : ℕ) (haddr : ∀ n, c n ≤ 2 ^ s n) :
    ∀ n, D_c * (c n + 1) ≤ 2 ^ ((D_c + 2) * (s n + 1)) := by
  intro n
  have hD : D_c ≤ 2 ^ D_c := Nat.lt_two_pow_self.le
  have hc1 : c n + 1 ≤ 2 ^ (s n + 1) := by
    have := haddr n
    have := Nat.two_pow_pos (s n)
    rw [pow_succ]
    omega
  calc D_c * (c n + 1) ≤ 2 ^ D_c * 2 ^ (s n + 1) := Nat.mul_le_mul hD hc1
    _ = 2 ^ (D_c + (s n + 1)) := (pow_add ..).symm
    _ ≤ 2 ^ ((D_c + 2) * (s n + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-! ### Reversible initial-root uniqueness across candidate clean windows `s'` -/

/-- If `F.tourPrev^[sp] (v, true) = ((none, τ'), true)`, then `v ∈ F.treeFinset τ'`. -/
private theorem mem_treeFinset_of_tourPrev_root {W c : ℕ} (F : LocalCatForest W c)
    {v : LocalCatForest.Vertex W c} {τ' : Fin c → Bool} {sp : ℕ}
    (h : F.tourPrev^[sp] (v, true) = ((none, τ'), true)) :
    v ∈ F.treeFinset τ' := by
  have hfwd : (v, true) = F.tourNext^[sp] ((none, τ'), true) := by
    rw [← h, F.tourNext_iterate_tourPrev]
  obtain ⟨hper, hin, _, _⟩ := F.tourNext_tree_spec τ'
  set N := (F.treeFinset τ').card
  have hNpos : 0 < 2 * N := by
    have := Finset.card_pos.mpr ⟨(none, τ'), F.mem_treeFinset.mpr (F.root_inTree τ')⟩
    omega
  have hmod : ∀ q : ℕ, F.tourNext^[2 * N * q + sp % (2 * N)] ((none, τ'), true) =
      F.tourNext^[sp % (2 * N)] ((none, τ'), true) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * N * (q + 1) + sp % (2 * N) = (2 * N * q + sp % (2 * N)) + 2 * N by ring,
        Function.iterate_add_apply, hper, ih]
  have hsp : F.tourNext^[sp] ((none, τ'), true) =
      F.tourNext^[sp % (2 * N)] ((none, τ'), true) := by
    have hdiv := (Nat.div_add_mod sp (2 * N)).symm
    conv_lhs => rw [hdiv]
    exact hmod (sp / (2 * N))
  have hmem := hin (sp % (2 * N)) (Nat.mod_lt sp hNpos)
  rw [← hsp, ← hfwd] at hmem
  exact hmem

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

/-- Proof-irrelevant congruence for `encodeVertex` under configuration equality. -/
private theorem encodeVertex_congr {k : ℕ} {State : Type} [Fintype State]
    {w : List Bool} {s' c : ℕ} (eS : State ≃ Fin (Fintype.card State))
    {cfg₁ cfg₂ : Cfg (k + 1) Bool State w} (heq : cfg₁ = cfg₂)
    (hw₁ : CleanInWindow s' cfg₁)
    (hc₁ : IsBinaryCatalytic c (cfg₁.workTapes (Fin.last k)) (cfg₁.workTapePos (Fin.last k)))
    (hw₂ : CleanInWindow s' cfg₂)
    (hc₂ : IsBinaryCatalytic c (cfg₂.workTapes (Fin.last k)) (cfg₂.workTapePos (Fin.last k))) :
    encodeVertex eS cfg₁ hw₁ hc₁ = encodeVertex eS cfg₂ hw₂ hc₂ := by
  subst heq; rfl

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
      have hwin' : CleanInWindow s' ((M.withCoin false).toTM.step cfg) := hnext_eq.symm ▸ hwin
      have hcat' : IsBinaryCatalytic c (((M.withCoin false).toTM.step cfg).workTapes (Fin.last k))
          (((M.withCoin false).toTM.step cfg).workTapePos (Fin.last k)) := hnext_eq.symm ▸ hcat
      have hp := ptmForest_parent_encodeVertex M eS hwin hcat hwin' hcat'
      rw [← heq, ite_eq_left hh] at hp
      have hv_eq : v = (none, encodeCatTape c (cfg.workTapes (Fin.last k))) :=
        Option.some.inj (hpar.symm.trans hp)
      rw [hv_eq] at hv
      rw [inTree_root_eq hv, hval.2.2 coins hh]
    · have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
      have hsome : (ptmStepCode M eS w.length s' c (pow3Window s') true false
          (encodeCleanCfg eS s' c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k))).isSome =
          true := by
        rw [heq] at hpar
        dsimp only [F', LocalCatForest.parent, LocalCatForest.parentWithIdx, ptmForest,
          encodeVertex] at hpar
        have hcatSym' : Option.map (encodeCatTape c (cfg.workTapes (Fin.last k)))
            (ptmCatCell (Fintype.card State) w.length c (encodeCleanCfg eS s' c cfg)) =
            cfg.workTapeSymbols (Fin.last k) := hcatSym
        rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt, hcatSym'] at hpar
        cases hst : ptmStepCode M eS w.length s' c (pow3Window s') true false
            (encodeCleanCfg eS s' c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k)) with
        | none => rw [hst] at hpar; simp at hpar
        | some _ => rfl
      have hwin' : CleanInWindow s' ((M.withCoin false).toTM.step cfg) :=
        cleanInWindow_of_ptmStepCode_isSome M eS hh hwin hcat hsome
      have hsnoc := stepCoins_snoc M coins false c0
      have hcat' : IsBinaryCatalytic c (((M.withCoin false).toTM.step cfg).workTapes (Fin.last k))
          (((M.withCoin false).toTM.step cfg).workTapePos (Fin.last k)) :=
        hsnoc ▸ (hval.1 (coins ++ [false])).2
      have hp := ptmForest_parent_encodeVertex M eS hwin hcat hwin' hcat'
      rw [← heq, ite_eq_right hh] at hp
      have hv_eq : v = encodeVertex eS ((M.withCoin false).toTM.step cfg) hwin' hcat' :=
        Option.some.inj (hpar.symm.trans hp)
      exact ih (coins ++ [false]) (hsnoc ▸ hwin')
        (hv_eq.trans (encodeVertex_congr eS hsnoc.symm hwin' hcat' _ _))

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

/-- A suffix coin list `cs` starting from `M.stepCoins coins₀ c0` stays inside `CleanInWindow s'`
and `(ptmForest M eS w s' c).treeFinset τFn` at every prefix `j ≤ cs.length`. -/
private def StayWalk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (s' : ℕ) (coins₀ cs : List Bool) : Prop :=
  ∀ j ≤ cs.length,
    ∃ hwin : CleanInWindow s' (M.stepCoins (coins₀ ++ cs.take j) (catalyticInitNTM M.toNTM w τ)),
      encodeVertex eS (M.stepCoins (coins₀ ++ cs.take j) (catalyticInitNTM M.toNTM w τ)) hwin
        (hval.1 (coins₀ ++ cs.take j)).2 ∈
        (ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))

/-- Direct evaluation of `ptmStepHitsRank` whenever the post-step configuration stays in
`CleanInWindow s'`. -/
private theorem ptmStepHitsRank_eq_decide {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s' c K : ℕ} {cfg : Cfg (k + 1) Bool State w}
    (bit : Bool) (r : ℕ)
    (hwin : CleanInWindow s' cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hwin' : CleanInWindow s' ((M.withCoin bit).toTM.step cfg))
    (hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k))) :
    ptmStepHitsRank M eS w s' c K bit (encodeVertex eS cfg hwin hcat) r =
      decide (boundedRank (ptmForest M eS w s' c) K
        (encodeVertex eS ((M.withCoin bit).toTM.step cfg) hwin' hcat') = some r) := by
  by_cases hh : cfg.Halted
  · have hsame : (M.withCoin bit).toTM.step cfg = cfg := MultiTapeTM.step_of_halt hh
    have hst0 : wState (Fintype.card State) (encodeCleanCfg eS s' c cfg) = 0 := by
      rw [wState_encodeCleanCfg, hh]
    have hlt := encodeCleanCfg_lt eS hwin hcat
    have hstep0 (is cs : Option Bool) :
        ptmStepCode M eS w.length s' c (pow3Window s') false bit
            (encodeCleanCfg eS s' c cfg) is cs =
          some (some (encodeCleanCfg eS s' c cfg), false) := by
      unfold ptmStepCode
      simp only [hst0, ↓reduceIte, Bool.false_eq_true]
    unfold ptmStepHitsRank
    dsimp only [encodeVertex]
    rw [hstep0]
    dsimp only
    rw [dite_eq_left hlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hveq : encodeVertex eS ((M.withCoin bit).toTM.step cfg) hwin' hcat' =
        encodeVertex eS cfg hwin hcat := encodeVertex_congr eS hsame hwin' hcat' hwin hcat
    exact decide_eq_decide.mpr (by
      rw [show (some ⟨encodeCleanCfg eS s' c cfg, hlt⟩,
          encodeCatTape c (cfg.workTapes (Fin.last k))) = encodeVertex eS cfg hwin hcat from rfl,
        ← hveq]; rfl)
  · obtain ⟨flip, hstep, hcat_upd⟩ :=
      ptmStepCode_tracks_stepCoins M eS false bit hh hwin hcat hwin' hcat'
    have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
    have hlt' := encodeCleanCfg_lt eS hwin' hcat'
    unfold ptmStepHitsRank
    dsimp only [encodeVertex]
    rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt, hcatSym, hstep]
    dsimp only
    rw [dite_eq_left hlt']
    have hveq : (some ⟨encodeCleanCfg eS s' c ((M.withCoin bit).toTM.step cfg), hlt'⟩,
        if flip then flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
          ((ptmForest M eS w s' c).catCell
            ⟨encodeCleanCfg eS s' c cfg, encodeCleanCfg_lt eS hwin hcat⟩)
        else encodeCatTape c (cfg.workTapes (Fin.last k))) =
        encodeVertex eS ((M.withCoin bit).toTM.step cfg) hwin' hcat' :=
      Prod.ext rfl hcat_upd.symm
    rw [hveq]
    rfl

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
      · rw [MultiTapeTM.step_of_halt hh]; exact hwin
      · have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
        refine cleanInWindow_of_ptmStepCode_isSome M eS (forForest := false) hh hwin hcat ?_
        unfold ptmStepHitsRank at hhit
        dsimp only [x, encodeVertex] at hhit
        rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt, hcatSym] at hhit
        cases hst : ptmStepCode M eS w.length s' c (pow3Window s') false bit
            (encodeCleanCfg eS s' c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k)) with
        | none => rw [hst] at hhit; simp at hhit
        | some _ => rfl
    have hbr : boundedRank F' K (encodeVertex eS ((M.withCoin bit).toTM.step cfg) hwin' hcat') =
        some v.val := by
      rw [ptmStepHitsRank_eq_decide M eS bit v.val hwin hcat hwin' hcat', decide_eq_true_eq] at hhit
      exact hhit
    obtain ⟨sp, τ', _, hprev⟩ := boundedRankAux_eq_some_exists F' hbr
    have hmem' := mem_treeFinset_of_tourPrev_root F' hprev
    have hτ' := reachable_root_eq_of_inTree M eS hval (F'.mem_treeFinset.mp hmem')
      (coins₀ ++ [bit]) (hsnoc ▸ hwin') (encodeVertex_congr eS hsnoc.symm hwin' hcat' _ _)
    rw [hτ'] at hmem'
    obtain ⟨r', hr', t', ht', hteq', hcnt'⟩ := F'.exists_rank_of_mem_treeFinset hmem'
    have hsm : (F'.treeFinset (encodeCatTape c (catalyticTape τ))).card < K := hsmall
    have hbr' := boundedRank_eq_some_of_mem (K := K) F' ht' (by omega) hteq' hcnt'
    have hrv : r' = v.val := Option.some.inj (hbr'.symm.trans hbr)
    refine ⟨hsnoc ▸ hwin', t', ht', ?_, hcnt'.trans hrv⟩
    exact hteq'.trans (Prod.ext (encodeVertex_congr eS hsnoc.symm hwin' hcat' (hsnoc ▸ hwin')
      (hval.1 (coins₀ ++ [bit])).2) rfl)
  · rintro ⟨hwin', t', ht', hteq', hcnt'⟩
    have hwin1 : CleanInWindow s' ((M.withCoin bit).toTM.step cfg) := hsnoc.symm ▸ hwin'
    have hsm : (F'.treeFinset τFn).card < K := hsmall
    have hteq1 : F'.tourNext^[t'] ((none, τFn), true) =
        (encodeVertex eS ((M.withCoin bit).toTM.step cfg) hwin1 hcat', true) := by
      rw [hteq']
      exact Prod.ext
        (encodeVertex_congr eS hsnoc hwin' (hval.1 (coins₀ ++ [bit])).2 hwin1 hcat') rfl
    have hbr := boundedRank_eq_some_of_mem (K := K) F' ht' (by omega) hteq1 hcnt'
    rw [ptmStepHitsRank_eq_decide M eS bit v.val hwin hcat hwin1 hcat', hbr]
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
        ((none, encodeCatTape c (catalyticTape τ)), true) tu = u.val) :
    let F' := ptmForest M eS w s' c
    let τFn := encodeCatTape c (catalyticTape τ)
    let C := ptmTreeSub M eS w s' c τFn K
    ∀ f : Fin K → ℕ,
      (∑ v : Fin K, C u v * f v) =
        (open scoped Classical in
          if h : ∃ hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [false])
              (catalyticInitNTM M.toNTM w τ)),
              encodeVertex eS (M.stepCoins (coins₀ ++ [false]) (catalyticInitNTM M.toNTM w τ))
                hwin' (hval.1 (coins₀ ++ [false])).2 ∈ F'.treeFinset τFn then
            f ⟨(F'.exists_rank_of_mem_treeFinset h.choose_spec).choose,
              (F'.exists_rank_of_mem_treeFinset h.choose_spec).choose_spec.1.trans hsmall⟩
          else 0) +
        (open scoped Classical in
          if h : ∃ hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [true])
              (catalyticInitNTM M.toNTM w τ)),
              encodeVertex eS (M.stepCoins (coins₀ ++ [true]) (catalyticInitNTM M.toNTM w τ))
                hwin' (hval.1 (coins₀ ++ [true])).2 ∈ F'.treeFinset τFn then
            f ⟨(F'.exists_rank_of_mem_treeFinset h.choose_spec).choose,
              (F'.exists_rank_of_mem_treeFinset h.choose_spec).choose_spec.1.trans hsmall⟩
          else 0) := by
  classical
  intro F' τFn C f
  have hrv : rankVertex F' τFn u.val =
      some (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
        (hval.1 coins₀).2) := by
    rw [rankVertex_eq_some_of_tourStep F' htu (by rw [hteq]) hcnt, hteq]
  have hC : ∀ v : Fin K, C u v =
      (ptmStepHitsRank M eS w s' c K false
        (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
          (hval.1 coins₀).2) v.val).toNat +
      (ptmStepHitsRank M eS w s' c K true
        (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
          (hval.1 coins₀).2) v.val).toNat := by
    intro v
    dsimp only [C, ptmTreeSub, ptmTreeMatrix]
    simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, v.isLt, ↓reduceIte]
    change (match rankVertex F' τFn u.val with | _ => _) = _
    rw [hrv]
  have hbit (bit : Bool) :
      (∑ v : Fin K, (ptmStepHitsRank M eS w s' c K bit
        (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
          (hval.1 coins₀).2) v.val).toNat * f v) =
      if h : ∃ hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [bit])
          (catalyticInitNTM M.toNTM w τ)),
          encodeVertex eS (M.stepCoins (coins₀ ++ [bit]) (catalyticInitNTM M.toNTM w τ))
            hwin' (hval.1 (coins₀ ++ [bit])).2 ∈ F'.treeFinset τFn then
        f ⟨(F'.exists_rank_of_mem_treeFinset h.choose_spec).choose,
          (F'.exists_rank_of_mem_treeFinset h.choose_spec).choose_spec.1.trans hsmall⟩
      else 0 := by
    by_cases h : ∃ hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [bit])
        (catalyticInitNTM M.toNTM w τ)),
        encodeVertex eS (M.stepCoins (coins₀ ++ [bit]) (catalyticInitNTM M.toNTM w τ))
          hwin' (hval.1 (coins₀ ++ [bit])).2 ∈ F'.treeFinset τFn
    · rw [dite_eq_left h]
      set hwin' := h.choose
      set hr := F'.exists_rank_of_mem_treeFinset h.choose_spec
      set vr : Fin K := ⟨hr.choose, hr.choose_spec.1.trans hsmall⟩
      obtain ⟨_, t', ht', hteq', hcnt'⟩ := hr.choose_spec
      have heqV : ∀ v : Fin K, (ptmStepHitsRank M eS w s' c K bit
          (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
            (hval.1 coins₀).2) v.val).toNat = if v = vr then 1 else 0 := by
        intro v
        by_cases hvv : v = vr
        · subst hvv
          have htr := (ptmStepHitsRank_iff_stay M eS hval hsmall hwin bit vr).mpr
            ⟨hwin', t', ht', hteq', hcnt'⟩
          simp [htr]
        · have hfl : ptmStepHitsRank M eS w s' c K bit
              (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
                (hval.1 coins₀).2) v.val = false := by
            by_contra hne
            obtain ⟨hwin2, t2, ht2, hteq2, hcnt2⟩ :=
              (ptmStepHitsRank_iff_stay M eS hval hsmall hwin bit v).mp
                (Bool.eq_true_of_not_eq_false hne)
            have ht_eq := (F'.tourNext_tree_spec τFn).2.2.1 t2 ht2 t' ht' (hteq2.trans hteq'.symm)
            exact hvv (Fin.ext (hcnt2.symm.trans (ht_eq ▸ hcnt')))
          simp [hfl, hvv]
      simp [heqV]
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hfl : ptmStepHitsRank M eS w s' c K bit
          (encodeVertex eS (M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)) hwin
            (hval.1 coins₀).2) v.val = false := by
        by_contra hne
        obtain ⟨hwin2, t2, ht2, hteq2, _⟩ :=
          (ptmStepHitsRank_iff_stay M eS hval hsmall hwin bit v).mp
            (Bool.eq_true_of_not_eq_false hne)
        have hmem := (F'.tourNext_tree_spec τFn).2.1 t2 ht2
        rw [hteq2] at hmem
        exact h ⟨hwin2, hmem⟩
      simp [hfl]
  simp_rw [hC, add_mul, Finset.sum_add_distrib, hbit]

/-- **Prefix-stay matrix-power counts**: at any candidate window `s'` and small tree
`|treeFinset τFn| < K`, `(C ^ m *ᵥ f) u` sums `f (rank (end))` over all `m`-coin strings from `u`
that stay inside `CleanInWindow s'` and `treeFinset τFn` at every prefix. -/
private theorem ptmTreeSub_pow_mulVec_stay {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s s' c T K : ℕ} (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (f : Fin K → ℕ) :
    let F' := ptmForest M eS w s' c
    let τFn := encodeCatTape c (catalyticTape τ)
    let c0 := catalyticInitNTM M.toNTM w τ
    let C := ptmTreeSub M eS w s' c τFn K
    ∀ (m : ℕ) (coins₀ : List Bool) (hwin : CleanInWindow s' (M.stepCoins coins₀ c0))
      (u : Fin K) (tu : ℕ),
      tu < 2 * (F'.treeFinset τFn).card →
      F'.tourNext^[tu] ((none, τFn), true) =
        (encodeVertex eS (M.stepCoins coins₀ c0) hwin (hval.1 coins₀).2, true) →
      F'.enterCount ((none, τFn), true) tu = u.val →
      (C ^ m *ᵥ f) u =
        open scoped Classical in
        ∑ cs : Fin m → Bool,
          if h : StayWalk M eS hval s' coins₀ (List.ofFn cs) then
            f ⟨(F'.exists_rank_of_mem_treeFinset (h m (by simp)).choose_spec).choose,
              (F'.exists_rank_of_mem_treeFinset (h m (by simp)).choose_spec).choose_spec.1.trans
                hsmall⟩
          else 0 := by
  classical
  intro F' τFn c0 C m
  induction m with
  | zero =>
    intro coins₀ hwin u tu htu hteq hcnt
    rw [pow_zero, Matrix.one_mulVec,
      show (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} by ext g; simp [funext_iff],
      Finset.sum_singleton]
    have hstay : StayWalk M eS hval s' coins₀ (List.ofFn Fin.elim0) := fun j hj => by
      simp only [List.length_ofFn] at hj
      obtain rfl : j = 0 := by omega
      have hmem := (F'.tourNext_tree_spec τFn).2.1 tu htu
      rw [hteq] at hmem
      exact ⟨by simpa using hwin, by simpa using hmem⟩
    rw [dite_eq_left hstay]
    congr 1
    set hr := F'.exists_rank_of_mem_treeFinset (hstay 0 (by simp)).choose_spec
    obtain ⟨_, t', ht', hteq', hcnt'⟩ := hr.choose_spec
    have hteq1 : F'.tourNext^[t'] ((none, τFn), true) = F'.tourNext^[tu] ((none, τFn), true) := by
      rw [hteq', hteq]
      exact Prod.ext (encodeVertex_congr eS (by simp [c0, List.ofFn_zero])
        (hstay 0 (by simp)).choose (hval.1 _).2 hwin (hval.1 coins₀).2) rfl
    exact Fin.ext (hcnt.symm.trans ((F'.tourNext_tree_spec τFn).2.2.1 t' ht' tu htu hteq1 ▸ hcnt'))
  | succ m ih =>
    intro coins₀ hwin u tu htu hteq hcnt
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ v : Fin K, C u v * (C ^ m *ᵥ f) v = _
    rw [ptmTreeSub_row_spec M eS hval hsmall hwin htu hteq hcnt]
    let g (pref suf : List Bool) (hlen : m + 1 ≤ suf.length) : ℕ :=
      if h : StayWalk M eS hval s' pref suf then
        let hr := F'.exists_rank_of_mem_treeFinset (h (m + 1) hlen).choose_spec
        f ⟨hr.choose, hr.choose_spec.1.trans hsmall⟩
      else 0
    have hsplit : (∑ cs : Fin (m + 1) → Bool, g coins₀ (List.ofFn cs) (by simp)) =
        (∑ cs : Fin m → Bool, g coins₀ (false :: List.ofFn cs) (by simp)) +
        (∑ cs : Fin m → Bool, g coins₀ (true :: List.ofFn cs) (by simp)) := by
      let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun cs _ => ?_ <;> simp [e, List.ofFn_succ]
    have hbranch (bit : Bool) :
        (if h : ∃ hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [bit]) c0),
            encodeVertex eS (M.stepCoins (coins₀ ++ [bit]) c0) hwin'
              (hval.1 (coins₀ ++ [bit])).2 ∈ F'.treeFinset τFn then
          (C ^ m *ᵥ f) ⟨(F'.exists_rank_of_mem_treeFinset h.choose_spec).choose,
            (F'.exists_rank_of_mem_treeFinset h.choose_spec).choose_spec.1.trans hsmall⟩
        else 0) = ∑ cs : Fin m → Bool, g coins₀ (bit :: List.ofFn cs) (by simp) := by
      have hmem0 : encodeVertex eS (M.stepCoins coins₀ c0) hwin (hval.1 coins₀).2 ∈
          F'.treeFinset τFn := by
        have := (F'.tourNext_tree_spec τFn).2.1 tu htu; rwa [hteq] at this
      by_cases h1 : ∃ hwin' : CleanInWindow s' (M.stepCoins (coins₀ ++ [bit]) c0),
          encodeVertex eS (M.stepCoins (coins₀ ++ [bit]) c0) hwin'
            (hval.1 (coins₀ ++ [bit])).2 ∈ F'.treeFinset τFn
      · rw [dite_eq_left h1]
        set hr := F'.exists_rank_of_mem_treeFinset h1.choose_spec
        obtain ⟨hr_lt, t', ht', hteq', hcnt'⟩ := hr.choose_spec
        rw [ih (coins₀ ++ [bit]) h1.choose ⟨hr.choose, hr_lt.trans hsmall⟩ t' ht' hteq' hcnt']
        refine Finset.sum_congr rfl fun cs _ => ?_
        have hiff : StayWalk M eS hval s' (coins₀ ++ [bit]) (List.ofFn cs) ↔
            StayWalk M eS hval s' coins₀ (bit :: List.ofFn cs) :=
          ⟨fun hst j hj => match j with
            | 0 => by simpa using ⟨hwin, hmem0⟩
            | j + 1 => by
                simpa [List.take_succ_cons, List.append_assoc] using hst j (by simp at hj ⊢; omega),
           fun hst j hj => by
             simpa [List.take_succ_cons, List.append_assoc] using
               hst (j + 1) (by simp at hj ⊢; omega)⟩
        dsimp only [g]
        by_cases hst : StayWalk M eS hval s' (coins₀ ++ [bit]) (List.ofFn cs)
        · rw [dite_eq_left hst, dite_eq_left (hiff.mp hst)]
          congr 1
          set hr1 := F'.exists_rank_of_mem_treeFinset (hst m (by simp)).choose_spec
          set hr2 := F'.exists_rank_of_mem_treeFinset ((hiff.mp hst) (m + 1) (by simp)).choose_spec
          obtain ⟨_, t1, ht1, hteq1, hcnt1⟩ := hr1.choose_spec
          obtain ⟨_, t2, ht2, hteq2, hcnt2⟩ := hr2.choose_spec
          have hteq12 : F'.tourNext^[t1] ((none, τFn), true) =
              F'.tourNext^[t2] ((none, τFn), true) := by
            rw [hteq1, hteq2]
            exact Prod.ext (encodeVertex_congr eS
              (by simp [List.take_of_length_le, List.append_assoc])
              (hst m (by simp)).choose (hval.1 _).2
              ((hiff.mp hst) (m + 1) (by simp)).choose (hval.1 _).2) rfl
          exact Fin.ext (hcnt1.symm.trans
            ((F'.tourNext_tree_spec τFn).2.2.1 t1 ht1 t2 ht2 hteq12 ▸ hcnt2))
        · rw [dite_eq_right hst, dite_eq_right (mt hiff.mpr hst)]
      · rw [dite_eq_right h1]
        symm
        exact Finset.sum_eq_zero fun cs _ => dite_eq_right fun hst =>
          let ⟨hw1, hm1⟩ := hst 1 (by simp); h1 ⟨by simpa using hw1, by simpa using hm1⟩
    change _ = ∑ cs : Fin (m + 1) → Bool, g coins₀ (List.ofFn cs) (by simp)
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
      set hr := F'.exists_rank_of_mem_treeFinset (hst m (by simp)).choose_spec
      obtain ⟨hr_lt, t', ht', hteq', hcnt'⟩ := hr.choose_spec
      have htk : [] ++ List.take m (List.ofFn cs) = List.ofFn cs := by
        simp [List.take_of_length_le]
      have hwin_cs : CleanInWindow s' (M.stepCoins (List.ofFn cs) c0) :=
        htk ▸ (hst m (by simp)).choose
      have hev := ptmTreeMatrix_last_eq M eS (cfg := M.stepCoins (List.ofFn cs) c0)
        hwin_cs (hval.1 (List.ofFn cs)).2 (u := ⟨hr.choose, hr_lt.trans hsmall⟩) ht'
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
  have hsub1 : S_acc ×ˢ (Finset.univ : Finset (Fin (N - m) → Bool)) ⊆ S_tot := by
    intro ⟨u, v⟩ huv
    obtain ⟨_, _, hh, hout⟩ := Finset.mem_filter.mp (Finset.mem_product.mp huv).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [M.stepCoins_append, M.stepCoins_of_halted hh]; exact ⟨hh, hout⟩
  have hsub2 : S_tot ⊆ (S_acc ∪ S_esc) ×ˢ (Finset.univ : Finset (Fin (N - m) → Bool)) := by
    intro ⟨u, v⟩ huv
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
  have hdisj : Disjoint S_acc S_esc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.1
  have hcard_esc : S_esc.card = 2 ^ m - stayCount := by
    set S_stay := Finset.univ.filter fun cs : Fin m → Bool =>
      StayWalk M eS hval s' [] (List.ofFn cs)
    have hcomp : S_stay.card + S_esc.card = 2 ^ m := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        show S_stay ∪ S_esc = Finset.univ by ext cs; simp [S_stay, S_esc, em]]; simp
    omega
  have hlo : accStayCount * 2 ^ (N - m) ≤ catalyticAcceptCoins M w τ N := by
    rw [hacc_eq, hcat_eq]
    exact (by simp : S_acc.card * 2 ^ (N - m) =
      (S_acc ×ˢ (Finset.univ : Finset (Fin (N - m) → Bool))).card).trans_le
      (Finset.card_le_card hsub1)
  have hhi : catalyticAcceptCoins M w τ N ≤
      accStayCount * 2 ^ (N - m) + (2 ^ m - stayCount) * 2 ^ (N - m) := by
    rw [hacc_eq, hcat_eq]
    calc S_tot.card ≤ ((S_acc ∪ S_esc) ×ˢ (Finset.univ : Finset (Fin (N - m) → Bool))).card :=
          Finset.card_le_card hsub2
      _ = S_acc.card * 2 ^ (N - m) + (2 ^ m - stayCount) * 2 ^ (N - m) := by
          rw [Finset.card_product, Finset.card_union_of_disjoint hdisj, hcard_esc, add_mul]; simp
  exact ⟨hacc_le_stay, hstay_le, hlo, hhi⟩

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
      cases hx : x.1 with
      | none => simp [hx] at h1
      | some wCode =>
        simp only [hx] at h1 h2
        cases hst : ptmStepCode M eS w.length s' c (pow3Window s') false bit wCode.val
            (Turing.inputAt w (wInPos (Fintype.card State) w.length wCode.val))
            (((ptmForest M eS w s' c).catCell wCode).map x.2) with
        | none => simp [hst] at h1
        | some p =>
          rcases p with ⟨_ | next, flip⟩
          · simp [hst] at h1
          · simp only [hst] at h1 h2
            by_cases hlt : next < ptmWCard k (Fintype.card State) w.length s' c
            · rw [dite_eq_left hlt] at h1 h2
              simp only [decide_eq_true_eq] at h1 h2
              exact Fin.ext (Option.some.inj (h1.symm.trans h2))
            · rw [dite_eq_right hlt] at h1
              simp at h1
    by_cases hex : ∃ v₀ : Fin K, ptmStepHitsRank M eS w s' c K bit x v₀.val = true
    · obtain ⟨v₀, hv₀⟩ := hex
      have heq : ∀ v : Fin K, (ptmStepHitsRank M eS w s' c K bit x v.val).toNat =
          if v = v₀ then 1 else 0 := by
        intro v
        by_cases hvv : v = v₀
        · subst hvv; simp [hv₀]
        · have hfl : ptmStepHitsRank M eS w s' c K bit x v.val = false := by
            by_contra hne
            exact hvv (huniq v v₀ (Bool.eq_true_of_not_eq_false hne) hv₀)
          simp [hfl, hvv]
      simp [heq]
    · push Not at hex
      have h0 : ∀ v : Fin K, (ptmStepHitsRank M eS w s' c K bit x v.val).toNat = 0 := fun v => by
        simp [Bool.eq_false_iff.mpr (hex v)]
      simp [h0]
  dsimp only [ptmTreeSub, ptmTreeMatrix]
  simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, ↓reduceIte]
  cases hrv : rankVertex (ptmForest M eS w s' c) τFn u.val with
  | none => simp
  | some x =>
    simp only [Fin.is_lt, ↓reduceIte, Finset.sum_add_distrib]
    have h1 := hbit false x
    have h2 := hbit true x
    omega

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
  have hmul : catalyticAcceptCoins ntm.choiceTable (enc a) τ (max T m) * 2 ^ T =
      catalyticAcceptCoins ntm.choiceTable (enc a) τ T * 2 ^ max T m :=
    ntm.choiceTable.acceptCoinsFrom_mul_two_pow
      (c := catalyticInitNTM ntm.choiceTable.toNTM (enc a) τ)
      hval.2.1 (fun cs hge => hval.2.1 cs (le_trans (le_max_left T m) hge))
  have hpos1 : 0 < 2 ^ T := Nat.two_pow_pos T
  have hpos2 : 0 < 2 ^ (max T m) := Nat.two_pow_pos _
  have hpos3 : 0 < 2 ^ (max T m - m) := Nat.two_pow_pos _
  rw [hiff]
  constructor
  · intro hp
    have h1 : 0 < catalyticAcceptCoins ntm.choiceTable (enc a) τ (max T m) * 2 ^ T := by
      rw [hmul]; exact Nat.mul_pos hp hpos2
    have h2 : 0 < (C ^ m *ᵥ e) iStart * 2 ^ (max T m - m) := by
      rw [← hEq]; exact Nat.pos_of_mul_pos_right h1
    exact Nat.pos_of_mul_pos_right h2
  · intro hp
    have h1 : 0 < catalyticAcceptCoins ntm.choiceTable (enc a) τ (max T m) := by
      rw [hEq]; exact Nat.mul_pos hp hpos3
    have h2 : 0 < catalyticAcceptCoins ntm.choiceTable (enc a) τ T * 2 ^ (max T m) := by
      rw [← hmul]; exact Nat.mul_pos h1 hpos1
    exact Nat.pos_of_mul_pos_right h2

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
  have hmul : catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T =
      catalyticAcceptCoins M (enc a) τ T * 2 ^ max T m :=
    M.acceptCoinsFrom_mul_two_pow (c := catalyticInitNTM M.toNTM (enc a) τ)
      hval.2.1 (fun cs hge => hval.2.1 cs (le_trans (le_max_left T m) hge))
  have hN_pow : 2 ^ max T m = 2 ^ m * 2 ^ (max T m - m) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right T m)]
  have hposT : 0 < 2 ^ T := Nat.two_pow_pos T
  have hposD : 0 < 2 ^ (max T m - m) := Nat.two_pow_pos _
  have hstay' : 10 * 2 ^ m < 12 * (C ^ m *ᵥ fun _ => 1) iStart := hstay
  constructor
  · intro ha
    have h1 := hyes ha
    have h2 : 2 * 2 ^ max T m ≤ 3 * catalyticAcceptCoins M (enc a) τ (max T m) := by
      have : 2 * 2 ^ max T m * 2 ^ T ≤ 3 * catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T := by
        have hrhs : 3 * catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T =
            3 * catalyticAcceptCoins M (enc a) τ T * 2 ^ max T m := by
          rw [mul_assoc, hmul, ← mul_assoc]
        rw [hrhs]
        calc 2 * 2 ^ max T m * 2 ^ T = (2 * 2 ^ T) * 2 ^ max T m := by ring
          _ ≤ (3 * catalyticAcceptCoins M (enc a) τ T) * 2 ^ max T m :=
              Nat.mul_le_mul_right _ h1
      exact Nat.le_of_mul_le_mul_right this hposT
    have h3 : 2 * 2 ^ m ≤ 3 * (C ^ m *ᵥ e) iStart + 3 * (2 ^ m - (C ^ m *ᵥ fun _ => 1) iStart) := by
      have : (2 * 2 ^ m) * 2 ^ (max T m - m) ≤
          (3 * (C ^ m *ᵥ e) iStart + 3 * (2 ^ m - (C ^ m *ᵥ fun _ => 1) iStart)) *
            2 ^ (max T m - m) := by
        rw [hN_pow] at h2; nlinarith
      exact Nat.le_of_mul_le_mul_right this hposD
    have hleC : (C ^ m *ᵥ fun _ => 1) iStart ≤ 2 ^ m := hstay_le
    omega
  · intro ha
    have h1 := hno ha
    have h2 : 3 * catalyticAcceptCoins M (enc a) τ (max T m) ≤ 2 ^ max T m := by
      have : 3 * catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T ≤ 2 ^ max T m * 2 ^ T := by
        have hlhs : 3 * catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T =
            3 * catalyticAcceptCoins M (enc a) τ T * 2 ^ max T m := by
          rw [mul_assoc, hmul, ← mul_assoc]
        rw [hlhs, mul_comm (2 ^ max T m) (2 ^ T)]
        exact Nat.mul_le_mul_right _ h1
      exact Nat.le_of_mul_le_mul_right this hposT
    have : 3 * (C ^ m *ᵥ e) iStart * 2 ^ (max T m - m) ≤ 2 ^ m * 2 ^ (max T m - m) := by
      rw [hN_pow] at h2; nlinarith
    exact Nat.le_of_mul_le_mul_right this hposD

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
  have hmul : catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T =
      catalyticAcceptCoins M (enc a) τ T * 2 ^ max T m :=
    M.acceptCoinsFrom_mul_two_pow (c := catalyticInitNTM M.toNTM (enc a) τ)
      hval.2.1 (fun cs hge => hval.2.1 cs (le_trans (le_max_left T m) hge))
  have hN_pow : 2 ^ max T m = 2 ^ m * 2 ^ (max T m - m) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right T m)]
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hposT : 0 < 2 ^ T := Nat.two_pow_pos T
  have hposN : 0 < 2 ^ max T m := Nat.two_pow_pos _
  have hposD : 0 < 2 ^ (max T m - m) := Nat.two_pow_pos _
  have hiff_T : a ∈ A ↔ 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T :=
    ⟨hyes, fun hlt => by_contra fun hna => by have := hno hna; omega⟩
  rw [hiff_T]
  have hiff_N : 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T ↔
      2 ^ max T m < 2 * catalyticAcceptCoins M (enc a) τ (max T m) := by
    constructor <;> intro h
    · have : 2 ^ max T m * 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ (max T m) * 2 ^ T := by
        rw [mul_assoc, hmul, ← mul_assoc, mul_comm (2 ^ max T m) (2 ^ T)]
        exact Nat.mul_lt_mul_of_pos_right h hposN
      exact Nat.lt_of_mul_lt_mul_right this
    · have : 2 ^ T * 2 ^ max T m < 2 * catalyticAcceptCoins M (enc a) τ T * 2 ^ max T m := by
        rw [mul_assoc, ← hmul, ← mul_assoc, mul_comm (2 ^ T) (2 ^ max T m)]
        exact Nat.mul_lt_mul_of_pos_right h hposT
      exact Nat.lt_of_mul_lt_mul_right this
  rw [hiff_N, hEq, hN_pow, h2m]
  constructor <;> intro h
  · have : 2 * 2 ^ (m - 1) * 2 ^ (max T m - m) < 2 * (C ^ m *ᵥ e) iStart * 2 ^ (max T m - m) := by
      linarith
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  · nlinarith

end Cslib.Complexity.CatalyticStep
