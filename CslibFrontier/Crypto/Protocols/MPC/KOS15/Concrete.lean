/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.KOS15
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Combinatorics.FinsetPiCard
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformPattern
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Security, Parameter Regimes, and Separations for Subfield-VOLE `MPC.KOS15` (`#11047`)

This module provides **original** concrete-security game lifts, parameter-regime criteria,
asymptotic recovery, and sharpness / ablation witnesses over the fixed-instance base-OT-hybrid
`GF(2) ⊆ F` (`[CharP F 2]`) subfield-VOLE consistency-check soundness bounds and check-phase
sender-view simulation of `CslibFrontier/Crypto/Protocols/MPC/KOS15.lean` (rather than a registered
`[KellerOrsiniScholl2015]` endpoint; full KOS '15 OT extension remains open under `#11047`):

1. **Error surface, `< 1` regimes, and asymptotic decay (`kos15SoundnessError`):**
   * `kos15SoundnessError w q := (w : ℝ≥0) / q + ((2 : ℝ≥0)⁻¹) ^ w` characterizes the combined
     consistency-check and selective-failure error bound `w / |F| + 2 ^ (-w)` (with `q = 0` taking
     the junk value `2 ^ (-w)` via division by zero).
   * Exact `< 1` equivalence (`kos15SoundnessError_lt_one_iff`: `2 ^ w * w + q < 2 ^ w * q`),
     universal vacuity `≥ 1` at `1 ≤ q ≤ 2` (`kos15SoundnessError_ge_one_of_card_le_two`,
     covering `F = ZMod 2`), explicit `2 ^ s` regime bounds (`kos15SoundnessError_pow_two_self`,
     `kos15SoundnessError_pow_two_self_lt_one`, `kos15SoundnessError_le_inv_two_pow`), and
     asymptotic `Negligible` decay (`negligible_kos15SoundnessError_of_schedules`).
2. **Concrete selective-failure consistency soundness (`kos15SelectiveFailureGame`):**
   * Randomized adversaries picking subfield-VOLE columns `(T_main, U_main, T_pad, U_pad)` and
     `(χ, xCheck, tCheck)` with at least `w n` bad columns pass `kos15Check` over uniform `Δ` with
     probability at most `((2 : ℝ≥0)⁻¹) ^ w n` (`kos15SubfieldVOLE_selectiveFailure_succWithin`),
     recovering asymptotic indistinguishability from `PMF.pure false` when `n / c ≤ w n`
     (`kos15SubfieldVOLE_selectiveFailure_indistinguishable`), and matched sharply by
     `kos15SelectiveFailureTightAdv` for all `w n ≤ κ n` over any nontrivial ring `F n`.
3. **Two-stage adaptive malicious-receiver consistency soundness
   (`kos15SubfieldVOLEMaliciousReceiverGame`, `kos15SubfieldVOLEHonestTCheckGame`):**
   * Over `[Field (F n)] [CharP (F n) 2]`, interactive stateful randomized adversaries committing
     subfield-VOLE columns `(T_main, U_main : Fin (κ n) → Fin (m n) → Bool, T_pad, U_pad)` before
     `(Δ, χ)` and responding with randomized `(xCheck, tCheck)` after observing `χ` achieve
     base-OT-hybrid consistency-check soundness `kos15SoundnessError (w n) (Fintype.card (F n))`
     against binary choice references `r_ref : Fin (m n) → Bool`
     (`kos15SubfieldVOLE_maliciousReceiver_succWithin`, asymptotic
     `kos15SubfieldVOLE_maliciousReceiver_indistinguishable`), dropping to
     `(Fintype.card (F n) : ℝ≥0)⁻¹` when `tCheck` is honest and `Δ n` selects two inconsistent
     columns (`kos15SubfieldVOLE_honestTCheck_succWithin`,
     `kos15SubfieldVOLE_honestTCheck_indistinguishable`).
   * Sharpness and lower-bound witnesses: `kos15MultiColCheatAdv` attains lower bound
     `|F n|⁻¹ + (|F n| - 1) / (|F n| * 2 ^ w n)` in `kos15SubfieldVOLEMaliciousReceiverGame` and
     probability `1` under fixed challenge `χ = 0` (`kos15SubfieldVOLEZeroChallengeGame`), while
     `kos15HonestTCheckTightAdv` achieves tight probability `|F n|⁻¹`.
4. **Check-phase sender-view privacy and no-padding separations
   (`kos15SubfieldVOLESenderCheckRealGame`, `kos15SubfieldVOLESenderCheckSimGame`,
   `kos15SubfieldVOLENoPadSenderCheckRealGame`):**
   * Over `[Ring (F n)] [CharP (F n) 2]`, stateful malicious senders holding randomized key `Δ`,
     adaptive `advChi`, and randomized distinguisher obtain `0`-error check-phase view simulation
     (`kos15SubfieldVOLE_senderCheckView_indistinguishableWithin`) and `0`-error check-phase input
     privacy (`kos15SubfieldVOLE_senderCheckInputPrivacy_indistinguishableWithin`) on binary
     receiver inputs `r : ∀ n, Fin (m n) → Bool` over arbitrary `{Resource, Within}`.
   * Dropping the uniform `x_pad` one-time pad (`kos15SubfieldVOLENoPadSenderCheckRealGame`,
     `x_pad := 0`) yields exact advantage `1 - (Fintype.card (F n) : ℝ≥0)⁻¹` against
     `kos15SubfieldVOLESenderCheckSimGame` and exact advantage `1` binary-input separation
     (`advantage_kos15SubfieldVOLENoPadSenderRealGame_eq_one`).

## Scope and modeling boundaries

* **Intermediate column-wise `GF(2) ⊆ F` subfield-VOLE base-OT hybrid (open under `#11047`):**
  Inherits the characteristic-`2` subfield-VOLE column model (`T_main, U_main : Fin κ → Fin m →
  Bool`, `T_pad, U_pad : Fin κ → F`, binary `Δ : Fin κ → Bool`) from
  `CslibFrontier/Crypto/Protocols/MPC/KOS15.lean` (rather than the all-binary base-OT matrix and
  single aggregated `GF(2 ^ s)` tag of [KellerOrsiniScholl2015]). Full binary-padding /
  extension-field tag aggregation, output-phase correlation-robustness composition, and UC
  simulation remain open under `#11047` (see `MPC/IKNP` for semi-honest binary CR).
* **Binary main-row typing under `[CharP (F n) 2]`:** Enforces binary OT choice differences
  `kos15BitVec (fun j => U_main i j ^^ T_main i j) ∈ {0, 1} ^ m` at the ideal subfield-VOLE
  interface, so `KOS15SubfieldVOLEEveryRefDisagrees` quantifies over binary references
  `r_ref : Fin m → Bool` and rules out non-Boolean main-row shifts in `kos15Masked`.
* **Single weight-`1` `x_pad : F` one-time pad and check-phase-only sender view:** `kos15LinComb`
  blinds `∑ j, χ j * v j.castSucc` with a single uniform `x_pad : F` of fixed weight `1` (rather
  than challenge-weighted binary padding rows, enabling `0`-error check-view simulation even under
  sender-chosen `advChi`), and `KOS15SubfieldVOLESenderCheckView` models only the check-phase
  transcript `(Q, xCheck, tCheck)` without output-phase ciphertexts `Y = kos15Masked H X Δ Q`,
  joint honest-receiver output `kos15ReceiverOutput`, or sender-input extraction.
* **Arbitrary `{Resource, Within}` bounds:** All positive `Game.SuccWithin` and
  `Game.IndistinguishableWithin` statements hold unconditionally against arbitrary (including
  unbounded) base-OT-hybrid adversaries.
* **Source verification note:** Bibliographic metadata for [KellerOrsiniScholl2015] (CRYPTO 2015,
  LNCS 9215, pp. 724-741) was checked via `references.bib` without opening the paper PDF locally,
  so no section or theorem locator is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15SoundnessError` (original): combined consistency and
  selective-failure concrete error surface `w / q + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.KOS15SubfieldVOLECols`,
  `Cslib.Crypto.Protocols.MPC.KOS15SelectiveFailureChoice`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailureGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailureTightAdv` (original): subfield-VOLE column pair,
  selective-failure consistency game, and exact tightness adversary.
* `Cslib.Crypto.Protocols.MPC.KOS15ReceiverAdv`,
  `Cslib.Crypto.Protocols.MPC.KOS15SubfieldVOLEEveryRefDisagrees`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLEMaliciousReceiverGame`,
  `Cslib.Crypto.Protocols.MPC.kos15MultiColCheatAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLEZeroChallengeGame`,
  `Cslib.Crypto.Protocols.MPC.KOS15HonestTCheckAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLEHonestTCheckGame`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheckTightAdv` (original): adaptive malicious-receiver
  subfield-VOLE consistency games and witnesses.
* `Cslib.Crypto.Protocols.MPC.KOS15SenderAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLESenderCheckRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLESenderCheckSimGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderCheckVerifyAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLENoPadSenderCheckRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadSimDistAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadInputSepAdv` (original): check-phase malicious-sender
  simulation games, verification witness, no-padding variant, and separation distinguishers.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_ge_one_of_card_le_two`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_lt_one_iff`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_pow_two_self`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_pow_two_self_lt_one`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.negligible_kos15SoundnessError_of_schedules` (original): regime
  analysis and negligibility criteria.
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_selectiveFailure_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_selectiveFailure_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15SelectiveFailureGame_tight` (original):
  selective-failure consistency bound, asymptotic recovery, and tightness witness (`#11047`).
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousReceiver_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousReceiver_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15SubfieldVOLEMaliciousReceiverGame_cheat`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15SubfieldVOLEZeroChallengeGame_cheat_eq_one`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_honestTCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_honestTCheck_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15SubfieldVOLEHonestTCheckGame_tight` (original):
  adaptive malicious-receiver subfield-VOLE consistency-check bounds and witnesses (`#11047`).
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_senderCheckView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_senderCheckInputPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_senderCheckView_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLESenderCheckRealGame_verify_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.advantage_kos15SubfieldVOLENoPadSenderRealSim_eq`,
  `Cslib.Crypto.Protocols.MPC.advantage_kos15SubfieldVOLENoPadSenderRealGame_eq_one` (original):
  check-phase sender-view privacy, check acceptance witness, and no-padding breaks (`#11047`).

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015, LNCS 9215, pp. 724-741.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Finset Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.Finset (card_filter_forall_eq card_filter_forall_ne)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Error surface, `< 1` parameter regimes, and asymptotic decay -/

section ErrorRegimes

/-- Concrete consistency-check and selective-failure soundness bound `w / q + 2 ^ (-w)` (original;
at the `q = 0` boundary, `ℝ≥0` division gives `2 ^ (-w)`). -/
@[expose] noncomputable def kos15SoundnessError (w q : ℕ) : ℝ≥0 :=
  (w : ℝ≥0) / (q : ℝ≥0) + ((2 : ℝ≥0)⁻¹) ^ w

/-- For `1 ≤ q ≤ 2` (in particular `F = ZMod 2`), `kos15SoundnessError w q ≥ 1` for every `w : ℕ`:
the concrete consistency soundness bound is vacuous over `𝔽₂` (original). -/
theorem kos15SoundnessError_ge_one_of_card_le_two (w : ℕ) {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    1 ≤ kos15SoundnessError w q := by
  have hq : q = 1 ∨ q = 2 := by omega
  rcases hq with rfl | rfl
  · rcases w with _ | w
    · simp [kos15SoundnessError]
    · calc (1 : ℝ≥0) ≤ ((w + 1 : ℕ) : ℝ≥0) / (1 : ℝ≥0) := by simp
        _ ≤ kos15SoundnessError (w + 1) 1 := by simp [kos15SoundnessError]
  · rcases w with _ | _ | w
    · simp [kos15SoundnessError]
    · norm_num [kos15SoundnessError]
    · have h1 : (1 : ℝ≥0) ≤ ((w + 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by omega : 1 * 2 ≤ w + 2)
      exact h1.trans le_self_add

/-- Exact integer characterization of the non-trivial `< 1` regime for `0 < q`:
`kos15SoundnessError w q < 1 ↔ 2 ^ w * w + q < 2 ^ w * q` (original). -/
theorem kos15SoundnessError_lt_one_iff (w : ℕ) {q : ℕ} (hq : 0 < q) :
    kos15SoundnessError w q < 1 ↔ 2 ^ w * w + q < 2 ^ w * q := by
  have hden : (0 : ℝ) < (q : ℝ) * (2 : ℝ) ^ w := by
    exact_mod_cast Nat.mul_pos hq (pow_pos (by decide : 0 < 2) w)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h20 : (2 : ℝ) ^ w ≠ 0 := by positivity
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, kos15SoundnessError]
  push_cast
  have hrew : (w : ℝ) / (q : ℝ) + (2⁻¹ : ℝ) ^ w =
      ((2 ^ w * w + q : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ w) := by
    push_cast
    rw [inv_pow]
    field_simp [hq0, h20]
  rw [hrew, div_lt_one hden, ← @Nat.cast_lt ℝ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm (q : ℝ) ((2 : ℝ) ^ w)]

/-- Along `w = s`, `q = 2 ^ s`, the soundness bound simplifies to `(s + 1) / 2 ^ s` (original). -/
theorem kos15SoundnessError_pow_two_self (s : ℕ) :
    kos15SoundnessError s (2 ^ s) = ((s : ℝ≥0) + 1) / (2 : ℝ≥0) ^ s := by
  simp only [kos15SoundnessError, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  ring

/-- Over a field of size `2 ^ s`, setting `w = s` yields a non-trivial `< 1` bound for all `2 ≤ s`
(original). -/
theorem kos15SoundnessError_pow_two_self_lt_one {s : ℕ} (hs : 2 ≤ s) :
    kos15SoundnessError s (2 ^ s) < 1 := by
  rw [kos15SoundnessError_pow_two_self, div_lt_one (by positivity)]
  have hlt : s + 1 < 2 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk4 : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      rw [pow_succ]
      omega
  exact_mod_cast hlt

/-- **Concrete `σ`-bit security regime:** whenever `σ + 1 ≤ w` and `w * 2 ^ (σ + 1) ≤ q`,
`kos15SoundnessError w q ≤ (2 : ℝ≥0)⁻¹ ^ σ` (original). -/
theorem kos15SoundnessError_le_inv_two_pow {σ w q : ℕ}
    (hw : σ + 1 ≤ w) (hq : w * 2 ^ (σ + 1) ≤ q) :
    kos15SoundnessError w q ≤ ((2 : ℝ≥0)⁻¹) ^ σ := by
  have hqpos : 0 < q := lt_of_lt_of_le (Nat.mul_pos (by omega) (by positivity)) hq
  have hterm1 : (w : ℝ≥0) / (q : ℝ≥0) ≤ ((2 : ℝ≥0)⁻¹) ^ (σ + 1) := by
    rw [inv_pow, div_le_iff₀ (Nat.cast_pos.mpr hqpos), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast hq
  have hterm2 : ((2 : ℝ≥0)⁻¹) ^ w ≤ ((2 : ℝ≥0)⁻¹) ^ (σ + 1) :=
    pow_le_pow_of_le_one zero_le (by norm_num) hw
  have hsum : ((2 : ℝ≥0)⁻¹) ^ (σ + 1) + ((2 : ℝ≥0)⁻¹) ^ (σ + 1) = ((2 : ℝ≥0)⁻¹) ^ σ := by
    apply NNReal.eq
    push_cast
    rw [pow_succ']
    ring
  calc kos15SoundnessError w q
      ≤ ((2 : ℝ≥0)⁻¹) ^ (σ + 1) + ((2 : ℝ≥0)⁻¹) ^ (σ + 1) := add_le_add hterm1 hterm2
    _ = ((2 : ℝ≥0)⁻¹) ^ σ := hsum

/-- **Asymptotic regime criterion:** polynomial `w` with linear/fraction growth `n / c ≤ w n` and
exponential field growth `2 ^ (n / d) ≤ q n` yields
`Negligible (fun n => kos15SoundnessError (w n) (q n))` (original). -/
theorem negligible_kos15SoundnessError_of_schedules {w q : ℕ → ℕ} {c d : ℕ}
    (hwPoly : PolynomiallyBounded w) (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n)
    (hd : 0 < d) (hq : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ q n) :
    Negligible (fun n => kos15SoundnessError (w n) (q n)) := by
  have hle : ∀ᶠ n in Filter.atTop,
      kos15SoundnessError (w n) (q n) ≤
        (w n : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (n / d) + ((2 : ℝ≥0)⁻¹) ^ (n / c) := by
    filter_upwards [hw, hq] with n hwn hqn
    have hqpos : (0 : ℝ≥0) < (q n : ℝ≥0) := by
      exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2 ^ (n / d)) hqn
    have h1 : (w n : ℝ≥0) / (q n : ℝ≥0) ≤ (w n : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (n / d) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [inv_pow, inv_le_inv₀ hqpos (by positivity)]
      exact_mod_cast hqn
    have h2 : ((2 : ℝ≥0)⁻¹) ^ w n ≤ ((2 : ℝ≥0)⁻¹) ^ (n / c) :=
      pow_le_pow_of_le_one zero_le (by norm_num) hwn
    exact add_le_add h1 h2
  negligible eventually hle

end ErrorRegimes

/-! ### 2. Subfield-VOLE column pairs and selective-failure game -/

section SelectiveFailure

/-- Receiver's subfield-VOLE base-OT column pair over `(m, κ, F)`: `m` binary main rows
`(T_main, U_main)` and one `F`-valued blinding row `(T_pad, U_pad)` (original). -/
structure KOS15SubfieldVOLECols (m κ : ℕ) (F : Type) where
  /-- Receiver's first binary main-row matrix `T_main`. -/
  tMain : Fin κ → Fin m → Bool
  /-- Receiver's second binary main-row matrix `uMain`. -/
  uMain : Fin κ → Fin m → Bool
  /-- Receiver's first `F`-valued blinding row `tPad`. -/
  tPad : Fin κ → F
  /-- Receiver's second `F`-valued blinding row `uPad`. -/
  uPad : Fin κ → F

/-- Malicious-receiver choice `(cols, χ, xCheck, tCheck)` for the selective-failure game
(original). -/
structure KOS15SelectiveFailureChoice (m κ : ℕ) (F : Type) where
  /-- Receiver's subfield-VOLE base-OT column pair. -/
  cols : KOS15SubfieldVOLECols m κ F
  /-- Consistency challenge vector `χ`. -/
  chi : Fin m → F
  /-- Reported scalar check value `x_check`. -/
  xCheck : F
  /-- Reported check tag vector `t_check`. -/
  tCheck : Fin κ → F

/-- Concrete selective-failure consistency game against uniform `Δ : Fin (κ n) → Bool`: adversary
`A n` samples `(cols, χ, xCheck, tCheck)` before `Δ` and wins iff at least `w n` columns are bad
yet `kos15Check` passes (original). -/
@[expose] noncomputable def kos15SelectiveFailureGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let c ← A n
    let Δ ← ProbComp.uniform (Fin (κ n) → Bool)
    let d := kos15ColDiff c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad
    let Q := kos15SenderMatrix Δ c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad
    return decide
      (w n ≤ (kos15BadCols d c.chi c.xCheck).card ∧ kos15Check Δ Q c.chi c.xCheck c.tCheck)

/-- Intermediate base-OT-hybrid selective-failure step for the column-wise subfield-VOLE variant
toward `#11047` (original; open under `#11047`): over arbitrary `{Resource, Within}`, every
adversary succeeds in `kos15SelectiveFailureGame` with probability at most `(2⁻¹) ^ w n`. -/
theorem kos15SubfieldVOLE_selectiveFailure_succWithin {Resource : Type*} (m κ w : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource →
      (∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) → Prop) :
    Game.SuccWithin (kos15SelectiveFailureGame m κ w F) Within
      (fun n _ => ((2 : ℝ≥0)⁻¹) ^ w n) := by
  intro n _ A _
  classical
  have hle : (kos15SelectiveFailureGame m κ w F A n) true ≤
      ((((2 : ℝ≥0)⁻¹) ^ w n : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15SelectiveFailureGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro c _
    by_cases hbad : w n ≤
        (kos15BadCols (kos15ColDiff c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
          c.chi c.xCheck).card
    · have hreal : ((PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
          {Δ | kos15Check Δ
            (kos15SenderMatrix Δ c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
            c.chi c.xCheck c.tCheck}).toReal ≤
          (2 : ℝ) ^ (-(w n : ℤ)) :=
        (kos15SubfieldVOLE_selectiveFailure_bound c.cols.tMain c.cols.uMain c.cols.tPad
          c.cols.uPad c.chi c.xCheck c.tCheck).trans
          (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have houter :
          (PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
              {Δ | kos15Check Δ
                (kos15SenderMatrix Δ c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
                c.chi c.xCheck c.tCheck} ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(w n : ℤ))) :=
        (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (by positivity)).mpr hreal
      have heq :
          ((PMF.uniformOfFintype (Fin (κ n) → Bool)).bind fun Δ =>
            PMF.pure (decide (w n ≤
              (kos15BadCols (kos15ColDiff c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
                c.chi c.xCheck).card ∧
              kos15Check Δ
                (kos15SenderMatrix Δ c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
                c.chi c.xCheck c.tCheck))) true =
            (PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
              {Δ | kos15Check Δ
                (kos15SenderMatrix Δ c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
                c.chi c.xCheck c.tCheck} := by
        simpa [hbad] using Cslib.Probability.PMF.bind_pure_decide_apply_true
          (PMF.uniformOfFintype (Fin (κ n) → Bool))
          (fun Δ =>
            w n ≤ (kos15BadCols (kos15ColDiff c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
              c.chi c.xCheck).card ∧
              kos15Check Δ
                (kos15SenderMatrix Δ c.cols.tMain c.cols.uMain c.cols.tPad c.cols.uPad)
                c.chi c.xCheck c.tCheck)
      rw [heq]
      refine houter.trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, zpow_neg, zpow_natCast, inv_pow]
    · simp only [hbad, false_and, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Intermediate asymptotic selective-failure step for the column-wise subfield-VOLE variant toward
`#11047` (original; open under `#11047`): when `n / c ≤ w n` eventually (`0 < c`),
`kos15SelectiveFailureGame` is indistinguishable from `PMF.pure false` for every `Admissible`. -/
theorem kos15SubfieldVOLE_selectiveFailure_indistinguishable {m κ w : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) → Prop}
    {c : ℕ} (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n) :
    Game.Indistinguishable (kos15SelectiveFailureGame m κ w F) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  negligible eventually hw.mono fun n hn =>
    (kos15SubfieldVOLE_selectiveFailure_succWithin m κ w F (fun _ _ _ => True) n () A trivial).trans
      (pow_le_pow_of_le_one zero_le (by norm_num) hn)

/-- Explicit deterministic cheating strategy placing `1` in the blinding row `U_pad` of the first
`w n` columns, leaving `T_main = U_main = false`, `T_pad = 0`, `xCheck = 0`, `tCheck = 0`, and
`χ = 0` (original). -/
@[expose] def kos15SelectiveFailureTightAdv (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] :
    ∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n)) := fun n =>
  pure
    { cols :=
        { tMain := fun _ _ => false
          uMain := fun _ _ => false
          tPad := 0
          uPad := fun i => if i.val < w n then 1 else 0 }
      chi := 0
      xCheck := 0
      tCheck := 0 }

private lemma kos15SubfieldCols_false_zero {m κ : ℕ} {F : Type} [Zero F] [One F] :
    kos15SubfieldCols (fun (_ : Fin κ) (_ : Fin m) => false) (0 : Fin κ → F) = 0 := by
  funext i k
  refine Fin.lastCases (by simp [kos15SubfieldCols])
    (fun j => by simp [kos15SubfieldCols, kos15BitVec]) k

private lemma kos15SelectiveFailureTight_check_iff {m κ w : ℕ} {F : Type}
    [Ring F] [Nontrivial F] (Δ : Fin κ → Bool) :
    kos15Check Δ
      (kos15SenderMatrix Δ (fun (_ : Fin κ) (_ : Fin m) => false) (fun _ _ => false) 0
        (fun i => if i.val < w then (1 : F) else 0)) 0 0 0 ↔
      ∀ i : Fin κ, i.val < w → Δ i = false := by
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have hi0 := h i
    cases hΔ : Δ i
    · rfl
    · simp [kos15CheckTags, kos15SenderMatrix, kos15SubfieldCols, kos15BitVec, kos15LinComb,
        hΔ, hi] at hi0
  · cases hΔ : Δ i
    · simp [kos15CheckTags, kos15SenderMatrix, kos15SubfieldCols, kos15BitVec, kos15LinComb, hΔ]
    · have hnot : ¬ i.val < w := fun hlt => Bool.false_ne_true ((h i hlt).symm.trans hΔ)
      simp [kos15CheckTags, kos15SenderMatrix, kos15SubfieldCols, kos15BitVec, kos15LinComb,
        hΔ, hnot]

/-- **Exact `((2 : ℝ≥0)⁻¹) ^ w n` tightness for selective failure:** when `w n ≤ κ n` and `F n`
is nontrivial, `kos15SelectiveFailureTightAdv` succeeds with exact probability `((2 : ℝ≥0)⁻¹) ^ w n`
(original). -/
theorem succProbability_kos15SelectiveFailureGame_tight (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} [Nontrivial (F n)] (hw : w n ≤ κ n) :
    Game.succProbability
        (kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) n) =
      ((2 : ℝ≥0)⁻¹) ^ w n := by
  classical
  let U_pad₀ : Fin (κ n) → F n := fun i => if i.val < w n then 1 else 0
  let d₀ := kos15ColDiff (fun (_ : Fin (κ n)) (_ : Fin (m n)) => false)
    (fun _ _ => false) (0 : Fin (κ n) → F n) U_pad₀
  let S : Finset (Fin (κ n)) := Finset.univ.filter fun i : Fin (κ n) => i.val < w n
  have hS : S.card = w n := Fin.card_filter_val_lt_of_le hw
  have hbadCard : (kos15BadCols d₀ (0 : Fin (m n) → F n) 0).card = w n := by
    have hcols : kos15BadCols d₀ (0 : Fin (m n) → F n) 0 = S := by
      ext i
      simp [S, d₀, U_pad₀, kos15BadCols, kos15ColDiff, kos15SubfieldCols, kos15BitVec, kos15LinComb]
    rw [hcols, hS]
  have hmap : kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) n =
      (PMF.uniformOfFintype (Fin (κ n) → Bool)).map
        fun Δ => decide (∀ i ∈ S, Δ i = (fun _ => false) i) := by
    simp only [kos15SelectiveFailureGame, kos15SelectiveFailureTightAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun Δ => congrArg PMF.pure ?_)
    refine decide_eq_decide.mpr ?_
    change w n ≤ (kos15BadCols d₀ (0 : Fin (m n) → F n) 0).card ∧
        kos15Check Δ (kos15SenderMatrix Δ (fun _ _ => false) (fun _ _ => false) 0 U_pad₀) 0 0 0 ↔
      ∀ i ∈ S, Δ i = false
    rw [hbadCard]
    simp only [le_refl, true_and, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact kos15SelectiveFailureTight_check_iff (m := m n) (κ := κ n) (w := w n) (F := F n) Δ
  rw [hmap, Game.succProbability_map_eq_toOuterMeasure]
  simp only [decide_eq_true_eq]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_eqOn S (fun _ => false),
    Fintype.card_bool, hS]
  ennreal_to_nnreal
  simp only [Nat.cast_ofNat, inv_pow]

end SelectiveFailure

/-! ### 3. Two-stage adaptive malicious-receiver soundness, asymptotics, and breaks -/

section MaliciousReceiver

/-- Two-stage adaptive malicious-receiver adversary for subfield-VOLE KOS15 over `(m, κ, F)`.
Stage 1 outputs subfield-VOLE base-OT column inputs `cols : KOS15SubfieldVOLECols m κ F` and
private state `st`; Stage 2 sees uniform challenge `χ` and outputs randomized consistency-check
values `(xCheck, tCheck)` (original). -/
structure KOS15ReceiverAdv (m κ : ℕ) (F : Type) where
  /-- Internal adversary state carried across the challenge message `χ`. -/
  State : Type
  /-- Stage 1 randomized commitment to `(cols, st)`. -/
  commit : ProbComp (KOS15SubfieldVOLECols m κ F × State)
  /-- Stage 2 adaptive randomized response `(xCheck, tCheck)` given `st` and `χ`. -/
  respond : State → (Fin m → F) → ProbComp (F × (Fin κ → F))

/-- Every binary choice vector `r_ref : Fin m → Bool` (`kos15BitVec r_ref`) disagrees on `Fin m`
with at least `w` columns of `kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad`
(original). -/
@[expose] def KOS15SubfieldVOLEEveryRefDisagrees {m κ : ℕ} {F : Type}
    [Zero F] [One F] [Sub F] [DecidableEq F]
    (w : ℕ) (cols : KOS15SubfieldVOLECols m κ F) : Prop :=
  ∀ r_ref : Fin m → Bool,
    w ≤ (Finset.univ.filter fun i : Fin κ =>
      ∃ j : Fin m,
        kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i j.castSucc ≠
          kos15BitVec r_ref j).card

open Classical in
/-- Two-stage adaptive malicious-receiver subfield-VOLE consistency soundness game: adversary `A n`
commits `cols` before `(Δ, χ)` is drawn uniformly, sees `χ` and responds `(xCheck, tCheck)`, and
wins iff `KOS15SubfieldVOLEEveryRefDisagrees (w n) cols` and `kos15Check` passes (original). -/
@[expose] noncomputable def kos15SubfieldVOLEMaliciousReceiverGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨cols, st⟩ ← (A n).commit
    let p ← ProbComp.uniform ((Fin (κ n) → Bool) × (Fin (m n) → F n))
    let ⟨xCheck, tCheck⟩ ← (A n).respond st p.2
    let Q := kos15SenderMatrix p.1 cols.tMain cols.uMain cols.tPad cols.uPad
    return decide
      (KOS15SubfieldVOLEEveryRefDisagrees (w n) cols ∧ kos15Check p.1 Q p.2 xCheck tCheck)

open Classical in
private lemma exists_det_response_bind_le {α β : Type} [Finite β] (μ : PMF α)
    (respond : α → ProbComp β) (g : α → β → PMF Bool) :
    ∃ f : α → β, (μ.bind fun a => (ProbComp.eval (respond a)).bind (g a)) true ≤
      (μ.bind fun a => g a (f a)) true :=
  ⟨fun a =>
      (Cslib.Probability.PMF.exists_bind_apply_le (ProbComp.eval (respond a)) (g a) true).choose,
    Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
      (Cslib.Probability.PMF.exists_bind_apply_le (ProbComp.eval (respond a)) (g a)
        true).choose_spec.2⟩

open Classical in
private lemma kos15MaliciousReceiver_support_le {m κ w : ℕ} {F : Type}
    [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {cols : KOS15SubfieldVOLECols m κ F}
    (hdis : KOS15SubfieldVOLEEveryRefDisagrees w cols)
    (respond : (Fin m → F) → ProbComp (F × (Fin κ → F))) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
        (ProbComp.eval (respond p.2)).bind fun y =>
          PMF.pure (decide (KOS15SubfieldVOLEEveryRefDisagrees w cols ∧
            kos15Check p.1 (kos15SenderMatrix p.1 cols.tMain cols.uMain cols.tPad cols.uPad)
              p.2 y.1 y.2))) true ≤
      ((kos15SoundnessError w (Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
  let g : (Fin m → F) → F × (Fin κ → F) → PMF Bool := fun χ y =>
    (PMF.uniformOfFintype (Fin κ → Bool)).bind fun Δ =>
      PMF.pure (decide (kos15Check Δ
        (kos15SenderMatrix Δ cols.tMain cols.uMain cols.tPad cols.uPad) χ y.1 y.2))
  obtain ⟨yMax, hyMax⟩ := exists_det_response_bind_le (PMF.uniformOfFintype (Fin m → F)) respond g
  calc
    _ = ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (ProbComp.eval (respond χ)).bind (g χ)) true := by
          rw [← Probability.PMF.uniformOfFintype_prod]
          congr 1
          simp only [g, hdis, true_and, pmf_norm, Function.comp_def]
          pmf_swap
    _ ≤ ((PMF.uniformOfFintype (Fin m → F)).bind fun χ => g χ (yMax χ)) true := hyMax
    _ = ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
          PMF.pure (decide (kos15Check p.1
            (kos15SenderMatrix p.1 cols.tMain cols.uMain cols.tPad cols.uPad) p.2
            (yMax p.2).1 (yMax p.2).2))) true := by
          rw [← Probability.PMF.uniformOfFintype_prod]
          congr 1
          simp only [g, pmf_norm, Function.comp_def]
          pmf_swap
    _ = (PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 cols.tMain cols.uMain cols.tPad cols.uPad)
            p.2 (yMax p.2).1 (yMax p.2).2} :=
        Cslib.Probability.PMF.bind_pure_decide_apply_true _ _
    _ ≤ ((kos15SoundnessError w (Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (NNReal.coe_nonneg _)]
        refine (kos15SubfieldVOLE_maliciousReceiver_soundness_of_forall_disagree hdis
          (fun χ => (yMax χ).1) (fun χ => (yMax χ).2)).trans_eq ?_
        rw [kos15SoundnessError]
        push_cast
        simp only [zpow_neg, zpow_natCast, inv_pow]

/-- Intermediate concrete base-OT-hybrid adaptive malicious-receiver consistency-check soundness
step for the column-wise `GF(2) ⊆ F` subfield-VOLE variant toward `#11047` (original; open under
`#11047`): over `[Field (F n)] [CharP (F n) 2]` and arbitrary `{Resource, Within}`, every stateful
randomized two-stage adversary wins `kos15SubfieldVOLEMaliciousReceiverGame` with probability at
most `kos15SoundnessError (w n) (Fintype.card (F n))`. -/
theorem kos15SubfieldVOLE_maliciousReceiver_succWithin {Resource : Type*} (m κ w : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop) :
    Game.SuccWithin (kos15SubfieldVOLEMaliciousReceiverGame m κ w F) Within
      (fun n _ => kos15SoundnessError (w n) (Fintype.card (F n))) := by
  intro n _ A _
  classical
  have hle : (kos15SubfieldVOLEMaliciousReceiverGame m κ w F A n) true ≤
      ((kos15SoundnessError (w n) (Fintype.card (F n)) : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15SubfieldVOLEMaliciousReceiverGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨cols, st⟩ _
    by_cases hdis : KOS15SubfieldVOLEEveryRefDisagrees (w n) cols
    · exact kos15MaliciousReceiver_support_le hdis ((A n).respond st)
    · simp only [hdis, false_and, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Intermediate asymptotic malicious-receiver consistency-check soundness step for the column-wise
`GF(2) ⊆ F` subfield-VOLE variant toward `#11047` (original; open under `#11047`): over
`[Field (F n)] [CharP (F n) 2]`, when `n / c ≤ w n` (`0 < c`) and `2 ^ (n / d) ≤ |F n|` (`0 < d`)
eventually, `kos15SubfieldVOLEMaliciousReceiverGame` is asymptotically indistinguishable from
`PMF.pure false` for every `Admissible`. -/
theorem kos15SubfieldVOLE_maliciousReceiver_indistinguishable {m κ w : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop}
    {c d : ℕ} (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n)
    (hd : 0 < d) (hcard : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ Fintype.card (F n)) :
    Game.Indistinguishable (kos15SubfieldVOLEMaliciousReceiverGame m κ w F)
      (fun _ _ => PMF.pure false) Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  have hneg : Negligible fun n => kos15SoundnessError (n / c) (Fintype.card (F n)) :=
    negligible_kos15SoundnessError_of_schedules (by fun_prop) hc
      (Filter.Eventually.of_forall fun _ => le_rfl) hd hcard
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (kos15SubfieldVOLEMaliciousReceiverGame m κ w F A n) ≤
        kos15SoundnessError (n / c) (Fintype.card (F n)) := by
    filter_upwards [hw] with n hwn
    have hmono : (kos15SubfieldVOLEMaliciousReceiverGame m κ w F A n) true ≤
        (kos15SubfieldVOLEMaliciousReceiverGame m κ (fun k => k / c) F A n) true := by
      simp only [kos15SubfieldVOLEMaliciousReceiverGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ⟨cols, st⟩ _ => ?_
      refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun p _ => ?_
      refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun y _ => ?_
      by_cases hchk : kos15Check p.1
          (kos15SenderMatrix p.1 cols.tMain cols.uMain cols.tPad cols.uPad) p.2 y.1 y.2
      · by_cases hdis : KOS15SubfieldVOLEEveryRefDisagrees (w n) cols
        · have hdis' : KOS15SubfieldVOLEEveryRefDisagrees (n / c) cols :=
            fun r_ref => hwn.trans (hdis r_ref)
          simp [hdis, hdis', hchk]
        · simp [hdis, hchk]
      · simp [hchk]
    exact (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hmono).trans
      (kos15SubfieldVOLE_maliciousReceiver_succWithin m κ (fun k => k / c) F (fun _ _ _ => True)
        n () A trivial)
  negligible eventually hle

/-- Multi-column cheating receiver committing `T_main = false`, `U_main i j = decide (i < w n ∧
j = 0)`, `T_pad = U_pad = 0`, and replying `(xCheck, tCheck) = (0, 0)` (original). -/
@[expose] def kos15MultiColCheatAdv (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    commit := pure
      ({ tMain := fun _ _ => false
         uMain := fun i j => decide (i.val < w n ∧ j.val = 0)
         tPad := 0
         uPad := 0 }, ())
    respond := fun _ _ => pure (0, 0) }

private lemma kos15MultiColCheat_disagrees {m κ w : ℕ} {F : Type}
    [Ring F] [Nontrivial F] [DecidableEq F] (hm : 1 ≤ m) (hw : 2 * w ≤ κ) :
    KOS15SubfieldVOLEEveryRefDisagrees w
      ({ tMain := fun _ _ => false
         uMain := fun i j => decide (i.val < w ∧ j.val = 0)
         tPad := (0 : Fin κ → F)
         uPad := 0 } : KOS15SubfieldVOLECols m κ F) := by
  intro r_ref
  let j0 : Fin m := ⟨0, hm⟩
  cases hr0 : r_ref j0
  · refine (Fin.card_filter_val_lt_of_le (n := κ) (by omega : w ≤ κ)).symm.le.trans
      (Finset.card_le_card fun i hi => ?_)
    have hilt : i.val < w := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, ?_⟩⟩
    simp only [kos15ColDiff, Pi.sub_apply, kos15SubfieldCols, Fin.snoc_castSucc, kos15BitVec,
      hr0]
    simp [j0, hilt]
  · have hge : w ≤ (Finset.univ.filter fun i : Fin κ => ¬ i.val < w).card := by
      simpa only [not_lt, Cslib.ForMathlib.Fin.card_filter_le_val] using (by omega : w ≤ κ - w)
    refine hge.trans (Finset.card_le_card fun i hi => ?_)
    have hnlt : ¬ i.val < w := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, ?_⟩⟩
    simp only [kos15ColDiff, Pi.sub_apply, kos15SubfieldCols, Fin.snoc_castSucc, kos15BitVec,
      hr0]
    simp [j0, hnlt]

private lemma card_filter_chi_zero_or_delta_false {m κ w : ℕ} {F : Type}
    [Fintype F] [Zero F] [DecidableEq F] (hm : 1 ≤ m) (hw : w ≤ κ) :
    (Finset.univ.filter fun p : (Fin κ → Bool) × (Fin m → F) =>
        p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin κ, i.val < w → p.1 i = false).card =
      2 ^ κ * Fintype.card F ^ (m - 1) +
        2 ^ (κ - w) * ((Fintype.card F - 1) * Fintype.card F ^ (m - 1)) := by
  classical
  let j0 : Fin m := ⟨0, hm⟩
  let S : Finset (Fin κ) := Finset.univ.filter fun i : Fin κ => i.val < w
  let Sχ0 : Finset (Fin m → F) := Finset.univ.filter fun χ => χ j0 = 0
  let SχNe : Finset (Fin m → F) := Finset.univ.filter fun χ => χ j0 ≠ 0
  let SΔ : Finset (Fin κ → Bool) := Finset.univ.filter fun Δ => ∀ i ∈ S, Δ i = false
  have hEq : (Finset.univ.filter fun p : (Fin κ → Bool) × (Fin m → F) =>
      p.2 j0 = 0 ∨ ∀ i : Fin κ, i.val < w → p.1 i = false) =
      (Finset.univ ×ˢ Sχ0) ∪ (SΔ ×ˢ SχNe) := by
    ext ⟨Δ, χ⟩
    simp only [Sχ0, SχNe, SΔ, S, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hDisj : Disjoint (Finset.univ ×ˢ Sχ0) (SΔ ×ˢ SχNe) :=
    Finset.disjoint_left.mpr fun _ hA hB =>
      (Finset.mem_filter.mp (Finset.mem_product.mp hB).2).2
        (Finset.mem_filter.mp (Finset.mem_product.mp hA).2).2
  have hChi0 : Sχ0.card = Fintype.card F ^ (m - 1) := by
    simpa [Sχ0] using card_filter_forall_eq ({j0} : Finset (Fin m)) (0 : F)
  have hChiNe : SχNe.card = (Fintype.card F - 1) * Fintype.card F ^ (m - 1) := by
    simpa [SχNe] using card_filter_forall_ne ({j0} : Finset (Fin m)) (0 : F)
  have hDelta : SΔ.card = 2 ^ (κ - w) := by
    have hS : S.card = w := Fin.card_filter_val_lt_of_le hw
    simpa [SΔ, hS, Fintype.card_bool, Fintype.card_fin] using card_filter_forall_eq S false
  rw [hEq, Finset.card_union_of_disjoint hDisj, Finset.card_product, Finset.card_product,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hChi0, hChiNe, hDelta]

private lemma kos15Slot0ColDiff_check_iff {m κ : ℕ} {F : Type} [Semiring F]
    (P : Fin κ → Prop) [DecidablePred P] (hm : 1 ≤ m)
    (Δ : Fin κ → Bool) (χ : Fin m → F) :
    kos15Check Δ (kos15SenderMatrix Δ (fun _ _ => false)
      (fun i j => decide (P i ∧ j.val = 0)) 0 0) χ 0 0 ↔
      χ ⟨0, hm⟩ = 0 ∨ ∀ i : Fin κ, P i → Δ i = false := by
  have hlin : ∀ i, kos15LinComb χ (kos15SubfieldCols
      (fun (i' : Fin κ) (j : Fin m) => decide (P i') && decide (j.val = 0)) (0 : Fin κ → F) i) =
      if P i then χ ⟨0, hm⟩ else 0 := fun i => by
    by_cases hi : P i
    · simp only [kos15LinComb, kos15SubfieldCols, kos15BitVec, hi, decide_true, Bool.true_and,
        Fin.snoc_last, Pi.zero_apply, zero_add, Fin.snoc_castSucc, decide_eq_true_eq]
      rw [Finset.sum_eq_single ⟨0, hm⟩
        (fun j _ hj => by
          have hjn : j.val ≠ 0 := fun heq => hj (Fin.ext heq)
          simp [hjn])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    · simp [kos15LinComb, kos15SubfieldCols, kos15BitVec, hi]
  constructor
  · intro h
    by_cases hχ : χ ⟨0, hm⟩ = 0
    · exact Or.inl hχ
    · refine Or.inr fun i hi => Bool.eq_false_iff.mpr fun hΔ => hχ ?_
      simpa [kos15CheckTags, kos15SenderMatrix, hΔ, hlin i, hi] using h i
  · rintro (hχ | hΔf) i
    · cases hΔ : Δ i
      · simp [kos15CheckTags, kos15SenderMatrix, kos15SubfieldCols, kos15BitVec, kos15LinComb, hΔ]
      · simp [kos15CheckTags, kos15SenderMatrix, hΔ, hlin i, hχ]
    · cases hΔ : Δ i
      · simp [kos15CheckTags, kos15SenderMatrix, kos15SubfieldCols, kos15BitVec, kos15LinComb, hΔ]
      · have hnot : ¬ P i := fun hi => Bool.false_ne_true ((hΔf i hi).symm.trans hΔ)
        simp [kos15CheckTags, kos15SenderMatrix, hΔ, hlin i, hnot]

private lemma kos15MultiColCheat_prob_arith {q m κ w : ℕ}
    (hq : 0 < q) (hm : 1 ≤ m) (hw : w ≤ κ) :
    ((2 ^ κ * q ^ (m - 1) + 2 ^ (κ - w) * ((q - 1) * q ^ (m - 1)) : ℕ) : ℝ≥0∞) *
        (((2 ^ κ * q ^ m : ℕ) : ℝ≥0∞))⁻¹ =
      (((q : ℝ≥0)⁻¹ + ((q - 1 : ℕ) : ℝ≥0) / ((q : ℝ≥0) * (2 : ℝ≥0) ^ w) : ℝ≥0) : ℝ≥0∞) := by
  have hden : ((2 ^ κ * q ^ m : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast (2 ^ κ * q ^ m), ← ENNReal.coe_inv hden,
    ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
  have hm1 : q ^ m = q * q ^ (m - 1) := by simpa [mul_comm] using (pow_sub_mul_pow q hm).symm
  have hk1 : (2 : ℕ) ^ κ = 2 ^ (κ - w) * 2 ^ w := (pow_sub_mul_pow 2 hw).symm
  rw [hm1, hk1]
  push_cast [Nat.cast_sub hq]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqm1 : (q : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hq0
  have h2k : (2 : ℝ) ^ (κ - w) ≠ 0 := by positivity
  have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
  field_simp

/-- **Explicit multi-column cheating lower bound (selective failure over uniform `Δ`):**
whenever `1 ≤ m n` and `2 * w n ≤ κ n`, `kos15MultiColCheatAdv` survives
`kos15SubfieldVOLEMaliciousReceiverGame` with exact probability
`|F n|⁻¹ + (|F n| - 1) / (|F n| * 2 ^ w n)` (original). -/
theorem succProbability_kos15SubfieldVOLEMaliciousReceiverGame_cheat (m κ w : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n) :
    Game.succProbability
        (kos15SubfieldVOLEMaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ +
        ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) /
          ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ w n) := by
  classical
  let P : (Fin (κ n) → Bool) × (Fin (m n) → F n) → Prop :=
    fun p => p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin (κ n), i.val < w n → p.1 i = false
  have hdis := kos15MultiColCheat_disagrees (F := F n) hm hw
  have hmap :
      (kos15SubfieldVOLEMaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) =
        (PMF.uniformOfFintype ((Fin (κ n) → Bool) × (Fin (m n) → F n))).map
          (fun p => decide (P p)) := by
    simp only [kos15SubfieldVOLEMaliciousReceiverGame, kos15MultiColCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun p => congrArg PMF.pure ?_)
    exact decide_eq_decide.mpr
      (by rw [and_iff_right hdis]; exact kos15Slot0ColDiff_check_iff _ hm _ _)
  have hevent :
      (kos15SubfieldVOLEMaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ +
          ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) /
            ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ w n) : ℝ≥0) : ℝ≥0∞) := by
    rw [hmap, Cslib.Probability.PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter (· ∈ {a | P a})).card =
        2 ^ κ n * Fintype.card (F n) ^ (m n - 1) +
          2 ^ (κ n - w n) * ((Fintype.card (F n) - 1) * Fintype.card (F n) ^ (m n - 1)) := by
      simpa only [Set.mem_ofPred_eq, P] using
        card_filter_chi_zero_or_delta_false (F := F n) hm (by omega : w n ≤ κ n)
    rw [hcard, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin]
    exact kos15MultiColCheat_prob_arith Fintype.card_pos hm (by omega)
  ennreal_to_nnreal [Game.succProbability] using hevent

open Classical in
/-- Baseline game identical to `kos15SubfieldVOLEMaliciousReceiverGame` except the challenge is
fixed to `χ = 0` instead of sampled uniformly from `Fin (m n) → F n` (original). -/
@[expose] noncomputable def kos15SubfieldVOLEZeroChallengeGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)]
    (A : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨cols, st⟩ ← (A n).commit
    let Δ ← ProbComp.uniform (Fin (κ n) → Bool)
    let ⟨xCheck, tCheck⟩ ← (A n).respond st 0
    let Q := kos15SenderMatrix Δ cols.tMain cols.uMain cols.tPad cols.uPad
    return decide
      (KOS15SubfieldVOLEEveryRefDisagrees (w n) cols ∧ kos15Check Δ Q 0 xCheck tCheck)

/-- **Random-challenge necessity (`χ = 0` collapse):** under fixed `χ = 0`, `kos15MultiColCheatAdv`
succeeds unconditionally with probability `1` whenever `1 ≤ m n`, `2 * w n ≤ κ n`, and `F n` is
nontrivial (original). -/
theorem succProbability_kos15SubfieldVOLEZeroChallengeGame_cheat_eq_one (m κ w : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Ring (F n)]
    {n : ℕ} [Nontrivial (F n)] (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n) :
    Game.succProbability
        (kos15SubfieldVOLEZeroChallengeGame m κ w F (kos15MultiColCheatAdv m κ w F) n) = 1 := by
  classical
  have hdis := kos15MultiColCheat_disagrees (F := F n) hm hw
  rw [Game.succProbability_eq_one_iff]
  simp only [kos15SubfieldVOLEZeroChallengeGame, kos15MultiColCheatAdv, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
  trans (PMF.uniformOfFintype (Fin (κ n) → Bool)).bind (fun _ => PMF.pure true)
  · refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun Δ => congrArg PMF.pure ?_)
    exact decide_eq_true ⟨hdis, (kos15Slot0ColDiff_check_iff (fun i : Fin (κ n) => i.val < w n)
      hm Δ 0).mpr (Or.inl rfl)⟩
  · exact PMF.bind_const _ _

/-- Two-stage adaptive malicious-receiver subfield-VOLE adversary restricted to honest check tags
`tCheck = kos15CheckTags χ (kos15SubfieldCols cols.tMain cols.tPad)` (original). -/
structure KOS15HonestTCheckAdv (m κ : ℕ) (F : Type) where
  /-- Internal adversary state carried across the challenge message `χ`. -/
  State : Type
  /-- Stage 1 randomized commitment to `(cols, st)`. -/
  commit : ProbComp (KOS15SubfieldVOLECols m κ F × State)
  /-- Stage 2 adaptive randomized scalar choice `xCheck` given `st` and `χ`. -/
  respondX : State → (Fin m → F) → ProbComp F

open Classical in
/-- Concrete soundness game for `kos15SubfieldVOLE_maliciousReceiver_soundness_honestTCheck`: fixed
sender key `Δ n`, randomized subfield-VOLE `cols`, uniform `χ`, and honest check tags; adversary
wins iff `Δ n` selects two inconsistent columns and `kos15Check` passes (original). -/
@[expose] noncomputable def kos15SubfieldVOLEHonestTCheckGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    (A : ∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨cols, st⟩ ← (A n).commit
    let χ ← ProbComp.uniform (Fin (m n) → F n)
    let xCheck ← (A n).respondX st χ
    let d := kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad
    let T := kos15SubfieldCols cols.tMain cols.tPad
    let Q := kos15SenderMatrix (Δ n) cols.tMain cols.uMain cols.tPad cols.uPad
    return decide
      ((∃ (i₁ i₂ : Fin (κ n)) (j₀ : Fin (m n)),
          Δ n i₁ = true ∧ Δ n i₂ = true ∧ d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) ∧
        kos15Check (Δ n) Q χ xCheck (kos15CheckTags χ T))

open Classical in
private lemma kos15HonestTCheck_support_le {m κ : ℕ} {F : Type}
    [Field F] [Fintype F]
    {Δ : Fin κ → Bool} {cols : KOS15SubfieldVOLECols m κ F}
    {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i₁ j₀.castSucc ≠
      kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i₂ j₀.castSucc)
    (respondX : (Fin m → F) → ProbComp F) :
    ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
        (ProbComp.eval (respondX χ)).bind fun x =>
          PMF.pure (decide ((∃ (i₁ i₂ : Fin κ) (j₀ : Fin m),
            Δ i₁ = true ∧ Δ i₂ = true ∧
            kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i₁ j₀.castSucc ≠
              kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i₂ j₀.castSucc) ∧
            kos15Check Δ (kos15SenderMatrix Δ cols.tMain cols.uMain cols.tPad cols.uPad) χ x
              (kos15CheckTags χ (kos15SubfieldCols cols.tMain cols.tPad))))) true ≤
      (((Fintype.card F : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hcon : ∃ (a b : Fin κ) (j : Fin m),
      Δ a = true ∧ Δ b = true ∧
      kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad a j.castSucc ≠
        kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad b j.castSucc :=
    ⟨i₁, i₂, j₀, hΔ₁, hΔ₂, hne⟩
  let g : (Fin m → F) → F → PMF Bool := fun χ x =>
    PMF.pure (decide (kos15Check Δ
      (kos15SenderMatrix Δ cols.tMain cols.uMain cols.tPad cols.uPad) χ x
      (kos15CheckTags χ (kos15SubfieldCols cols.tMain cols.tPad))))
  obtain ⟨xMax, hxMax⟩ := exists_det_response_bind_le (PMF.uniformOfFintype (Fin m → F)) respondX g
  calc
    _ = ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (ProbComp.eval (respondX χ)).bind (g χ)) true := by
          simp only [g, hcon, true_and]
    _ ≤ ((PMF.uniformOfFintype (Fin m → F)).bind fun χ => g χ (xMax χ)) true := hxMax
    _ = (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
          {χ | kos15Check Δ (kos15SenderMatrix Δ cols.tMain cols.uMain cols.tPad cols.uPad)
            χ (xMax χ) (kos15CheckTags χ (kos15SubfieldCols cols.tMain cols.tPad))} :=
        Cslib.Probability.PMF.bind_pure_decide_apply_true _ _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (NNReal.coe_nonneg _)]
        exact (kos15SubfieldVOLE_maliciousReceiver_soundness_honestTCheck hΔ₁ hΔ₂ hne
          xMax).trans_eq (by simp)

open Classical in
/-- Intermediate concrete honest-`tCheck` consistency-check soundness step for the column-wise
subfield-VOLE variant toward `#11047` (original; open under `#11047`): over arbitrary
`{Resource, Within}`, fixing honest `tCheck` together with fixed `Δ n` selecting two disagreeing
columns bounds success in `kos15SubfieldVOLEHonestTCheckGame` by `(Fintype.card (F n) : ℝ≥0)⁻¹`. -/
theorem kos15SubfieldVOLE_honestTCheck_succWithin {Resource : Type*} (m κ : ℕ → ℕ)
    (F : ℕ → Type) (Δ : ∀ n, Fin (κ n) → Bool)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    (Within : ℕ → Resource → (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop) :
    Game.SuccWithin (kos15SubfieldVOLEHonestTCheckGame m κ F Δ) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (kos15SubfieldVOLEHonestTCheckGame m κ F Δ A n) true ≤
      (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15SubfieldVOLEHonestTCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨cols, st⟩ _
    by_cases hincon : ∃ (i₁ i₂ : Fin (κ n)) (j₀ : Fin (m n)),
        Δ n i₁ = true ∧ Δ n i₂ = true ∧
        kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i₁ j₀.castSucc ≠
          kos15ColDiff cols.tMain cols.uMain cols.tPad cols.uPad i₂ j₀.castSucc
    · rcases hincon with ⟨i₁, i₂, j₀, hΔ₁, hΔ₂, hne⟩
      exact kos15HonestTCheck_support_le hΔ₁ hΔ₂ hne ((A n).respondX st)
    · simp only [hincon, false_and, decide_false, PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Intermediate asymptotic honest-`tCheck` consistency-check soundness step for the column-wise
subfield-VOLE variant toward `#11047` (original; open under `#11047`): when `2 ^ (n / d) ≤ |F n|`
eventually (`0 < d`), `kos15SubfieldVOLEHonestTCheckGame` is indistinguishable from
`PMF.pure false`. -/
theorem kos15SubfieldVOLE_honestTCheck_indistinguishable {m κ : ℕ → ℕ} {F : ℕ → Type}
    (Δ : ∀ n, Fin (κ n) → Bool)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    {Admissible : (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop}
    {d : ℕ} (hd : 0 < d) (hcard : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ Fintype.card (F n)) :
    Game.Indistinguishable (kos15SubfieldVOLEHonestTCheckGame m κ F Δ)
      (fun _ _ => PMF.pure false) Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  negligible eventually hcard.mono fun n hn =>
    (kos15SubfieldVOLE_honestTCheck_succWithin m κ F Δ (fun _ _ _ => True) n () A trivial).trans
      (show (Fintype.card (F n) : ℝ≥0)⁻¹ ≤ ((2 : ℝ≥0)⁻¹) ^ (n / d) by
        have hqpos : (0 : ℝ≥0) < (Fintype.card (F n) : ℝ≥0) := Nat.cast_pos.mpr Fintype.card_pos
        rw [inv_pow, inv_le_inv₀ hqpos (by positivity)]
        exact_mod_cast hn)

/-- Honest-`tCheck` tightness adversary setting `U_main i j = decide (i = i₁ n ∧ j = 0)` and `0`
elsewhere (original). -/
@[expose] def kos15HonestTCheckTightAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    (i₁ : ℕ → ℕ) [∀ n, Zero (F n)] :
    ∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    commit := pure
      ({ tMain := fun _ _ => false
         uMain := fun i j => decide (i.val = i₁ n ∧ j.val = 0)
         tPad := 0
         uPad := 0 }, ())
    respondX := fun _ _ => pure 0 }

open Classical in
/-- **Exact `|F n|⁻¹` honest-`tCheck` tightness:** whenever `1 ≤ m n`, `i₁ n < κ n`,
`i₁ n ≠ i₂.val`, and `Δ n ⟨i₁ n, hi₁⟩ = Δ n i₂ = true`, `kos15HonestTCheckTightAdv` succeeds with
exact probability `(Fintype.card (F n) : ℝ≥0)⁻¹` (original). -/
theorem succProbability_kos15SubfieldVOLEHonestTCheckGame_tight (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) (i₁ : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    {n : ℕ} (hi₁ : i₁ n < κ n) (i₂ : Fin (κ n)) (hm : 1 ≤ m n)
    (hne : i₁ n ≠ i₂.val)
    (hΔ₁ : Δ n ⟨i₁ n, hi₁⟩ = true) (hΔ₂ : Δ n i₂ = true) :
    Game.succProbability
        (kos15SubfieldVOLEHonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ := by
  let U_main₀ : Fin (κ n) → Fin (m n) → Bool := fun i j => decide (i.val = i₁ n ∧ j.val = 0)
  let i₁Fin : Fin (κ n) := ⟨i₁ n, hi₁⟩
  let j0 : Fin (m n) := ⟨0, hm⟩
  have hincon : ∃ (a b : Fin (κ n)) (j : Fin (m n)),
      Δ n a = true ∧ Δ n b = true ∧
      kos15ColDiff (fun _ _ => false) U_main₀ (0 : Fin (κ n) → F n) 0 a j.castSucc ≠
        kos15ColDiff (fun _ _ => false) U_main₀ (0 : Fin (κ n) → F n) 0 b j.castSucc :=
    ⟨i₁Fin, i₂, j0, hΔ₁, hΔ₂, by
      simp only [kos15ColDiff, Pi.sub_apply, kos15SubfieldCols, Fin.snoc_castSucc, kos15BitVec]
      simp [U_main₀, i₁Fin, j0, hne.symm]⟩
  have hmap :
      (kos15SubfieldVOLEHonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) =
        (PMF.uniformOfFintype (Fin (m n) → F n)).bind fun χ => PMF.pure (decide (0 = χ j0)) := by
    simp only [kos15SubfieldVOLEHonestTCheckGame, kos15HonestTCheckTightAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun χ => congrArg PMF.pure ?_)
    have htagsZero :
        kos15CheckTags χ (kos15SubfieldCols (fun (_ : Fin (κ n)) (_ : Fin (m n)) => false)
          (0 : Fin (κ n) → F n)) = 0 :=
      funext fun _ => by simp [kos15SubfieldCols_false_zero, kos15CheckTags, kos15LinComb]
    refine decide_eq_decide.mpr ?_
    rw [and_iff_right hincon, htagsZero, kos15Slot0ColDiff_check_iff (fun i => i.val = i₁ n) hm]
    exact ⟨fun h => (h.resolve_right fun hf =>
      Bool.false_ne_true ((hf i₁Fin rfl).symm.trans hΔ₁)).symm, fun h => Or.inl h.symm⟩
  have hevent :
      (kos15SubfieldVOLEHonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hmap, Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_const j0 (0 : F n), ENNReal.coe_inv
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  ennreal_to_nnreal [Game.succProbability] using hevent

end MaliciousReceiver

/-! ### 4. Check-phase sender-view privacy (`Game.IndistinguishableWithin`) and no-padding breaks -/

section MaliciousSenderCheckView

/-- Adaptive stateful malicious-sender adversary on the check-phase transcript
`KOS15SubfieldVOLESenderCheckView` over `(m, κ, F)` (original). -/
structure KOS15SenderAdv (m κ : ℕ) (F : Type) where
  /-- Private state carried across stages. -/
  State : Type
  /-- Stage 1 randomized choice of malicious sender key `Δ` and state. -/
  chooseKey : ProbComp ((Fin κ → Bool) × State)
  /-- Stage 2 adaptive challenge strategy `χ` as a function of `(st, Q)`. -/
  advChi : State → (Fin κ → Fin (m + 1) → F) → (Fin m → F)
  /-- Stage 3 check-view distinguisher returning a Boolean guess. -/
  dist : State → KOS15SubfieldVOLESenderCheckView m κ F → ProbComp Bool

/-- Concrete real malicious-sender check-phase distinguishing game on binary receiver input `r`
(original). -/
@[expose] noncomputable def kos15SubfieldVOLESenderCheckRealGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    (r : ∀ n, Fin (m n) → Bool) (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15SubfieldVOLERealSenderCheckView (r n) Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- Concrete simulated malicious-sender check-phase distinguishing game (`r`-independent,
original). -/
@[expose] noncomputable def kos15SubfieldVOLESenderCheckSimGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)]
    (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15SubfieldVOLEMaliciousSenderCheckSim Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- Malicious-sender check-verification adversary testing `kos15Check Δ v.Q χ v.xCheck v.tCheck`
on the received transcript (original). -/
@[expose] def kos15SenderCheckVerifyAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, DecidableEq (F n)]
    (Δ₀ : ∀ n, Fin (κ n) → Bool) (χ₀ : ∀ n, Fin (m n) → F n) :
    ∀ n, KOS15SenderAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    chooseKey := pure (Δ₀ n, ())
    advChi := fun _ _ => χ₀ n
    dist := fun _ v => pure (decide (kos15Check (Δ₀ n) v.Q (χ₀ n) v.xCheck v.tCheck)) }

/-- In characteristic `2`, every real sender check-phase execution passes `kos15Check` with
probability `1` (`= PMF.pure true`, original). -/
theorem kos15SubfieldVOLESenderCheckRealGame_verify_eq_pure_true (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (r : ∀ n, Fin (m n) → Bool) (Δ₀ : ∀ n, Fin (κ n) → Bool) (χ₀ : ∀ n, Fin (m n) → F n)
    (n : ℕ) :
    kos15SubfieldVOLESenderCheckRealGame m κ F r (kos15SenderCheckVerifyAdv m κ F Δ₀ χ₀) n =
      PMF.pure true := by
  simp only [kos15SubfieldVOLESenderCheckRealGame, kos15SubfieldVOLERealSenderCheckView_eq,
    kos15SenderCheckVerifyAdv, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  have hchk (x_pad : F n) (T_main : Fin (κ n) → Fin (m n) → Bool) (T_pad : Fin (κ n) → F n) :
      decide (kos15Check (Δ₀ n)
        (kos15SenderMatrix (Δ₀ n) T_main (fun i j => T_main i j ^^ r n j)
          T_pad (fun i => T_pad i + x_pad))
        (χ₀ n) (kos15LinComb (χ₀ n) (Fin.snoc (kos15BitVec (r n)) x_pad))
        (kos15CheckTags (χ₀ n) (kos15SubfieldCols T_main T_pad))) = true :=
    decide_eq_true (kos15Check_honest (Δ₀ n) (r n) x_pad T_main T_pad (χ₀ n))
  simp [hchk, PMF.bind_const]

/-- Intermediate concrete `0`-error check-phase sender-view simulation step for the column-wise
`GF(2) ⊆ F` subfield-VOLE variant toward `#11047` (covers check-phase views only, without
output-phase ciphertexts `Y`, joint honest-receiver output, or sender-input extraction; original,
open under `#11047`): over `[Ring (F n)] [CharP (F n) 2]` and arbitrary `{Resource, Within}`, every
stateful malicious sender has `0` advantage separating real and simulated check-phase views. -/
theorem kos15SubfieldVOLE_senderCheckView_indistinguishableWithin {Resource : Type*}
    (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)]
    (r : ∀ n, Fin (m n) → Bool)
    (Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop) :
    Game.IndistinguishableWithin (kos15SubfieldVOLESenderCheckRealGame m κ F r)
      (kos15SubfieldVOLESenderCheckSimGame m κ F) Within (fun _ _ => 0) := by
  intro n _ A _
  have heq : kos15SubfieldVOLESenderCheckRealGame m κ F r A n =
      kos15SubfieldVOLESenderCheckSimGame m κ F A n := by
    simp only [kos15SubfieldVOLESenderCheckRealGame, kos15SubfieldVOLESenderCheckSimGame,
      kos15SubfieldVOLE_maliciousSender_checkView_eq]
  rw [heq, Game.advantage_self]

/-- Intermediate concrete `0`-error check-phase receiver-input privacy step toward `#11047`
(original; open under `#11047`): over `[Ring (F n)] [CharP (F n) 2]`, real check-phase sender views
on binary receiver inputs `r₀` and `r₁` are `0`-error indistinguishable over any `{Within}`. -/
theorem kos15SubfieldVOLE_senderCheckInputPrivacy_indistinguishableWithin {Resource : Type*}
    (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)]
    (r₀ r₁ : ∀ n, Fin (m n) → Bool)
    (Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop) :
    Game.IndistinguishableWithin (kos15SubfieldVOLESenderCheckRealGame m κ F r₀)
      (kos15SubfieldVOLESenderCheckRealGame m κ F r₁) Within (fun _ _ => 0) := by
  simpa using (kos15SubfieldVOLE_senderCheckView_indistinguishableWithin m κ F r₀ Within).trans
    (kos15SubfieldVOLE_senderCheckView_indistinguishableWithin m κ F r₁ Within).symm

/-- Intermediate asymptotic check-phase malicious-sender view simulation step toward `#11047`
(original; open under `#11047`): over `[Ring (F n)] [CharP (F n) 2]` and arbitrary `Admissible`,
real and simulated check-phase sender games are asymptotically indistinguishable. -/
theorem kos15SubfieldVOLE_senderCheckView_indistinguishable {m κ : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Ring (F n)] [∀ n, CharP (F n) 2] [∀ n, Fintype (F n)]
    (r : ∀ n, Fin (m n) → Bool)
    {Admissible : (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop} :
    Game.Indistinguishable (kos15SubfieldVOLESenderCheckRealGame m κ F r)
      (kos15SubfieldVOLESenderCheckSimGame m κ F) Admissible := by
  intro A _
  negligible using fun n =>
    kos15SubfieldVOLE_senderCheckView_indistinguishableWithin m κ F r (fun _ _ _ => True) n () A
      trivial

/-- Real malicious-sender check-phase game without uniform `x_pad` randomization (`x_pad := 0`,
original). -/
@[expose] noncomputable def kos15SubfieldVOLENoPadSenderCheckRealGame (m κ : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    (r : ∀ n, Fin (m n) → Bool) (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    ((PMF.uniformOfFintype (Fin (κ n) → Fin (m n) → Bool)).bind fun T_main =>
      (PMF.uniformOfFintype (Fin (κ n) → F n)).bind fun T_pad =>
        let T := kos15SubfieldCols T_main T_pad
        let Q := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r n j) T_pad T_pad
        let χ := (A n).advChi st Q
        PMF.pure (⟨Q, kos15LinComb χ (Fin.snoc (kos15BitVec (r n)) 0), kos15CheckTags χ T⟩ :
          KOS15SubfieldVOLESenderCheckView (m n) (κ n) (F n))).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- Malicious-sender distinguisher testing `v.xCheck = 0` under `χ = 0` (original). -/
@[expose] def kos15NoPadSimDistAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, DecidableEq (F n)] : ∀ n, KOS15SenderAdv (m n) (κ n) (F n) :=
  fun _ =>
    { State := Unit
      chooseKey := pure (fun _ => false, ())
      advChi := fun _ _ => 0
      dist := fun _ v => pure (decide (v.xCheck = 0)) }

/-- **Padding-necessity simulation break:** omitting `x_pad` yields exact distinguishing advantage
`1 - |F n|⁻¹` between `kos15SubfieldVOLENoPadSenderCheckRealGame` and
`kos15SubfieldVOLESenderCheckSimGame` (original). -/
theorem advantage_kos15SubfieldVOLENoPadSenderRealSim_eq (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (r : ∀ n, Fin (m n) → Bool) (n : ℕ) :
    Game.advantage
      (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r (kos15NoPadSimDistAdv m κ F) n)
      (kos15SubfieldVOLESenderCheckSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) =
      1 - (Fintype.card (F n) : ℝ≥0)⁻¹ := by
  classical
  have hreal : kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r
      (kos15NoPadSimDistAdv m κ F) n = PMF.pure true := by
    simp only [kos15SubfieldVOLENoPadSenderCheckRealGame, kos15NoPadSimDistAdv, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind]
    simp [kos15LinComb, PMF.bind_const]
  have hsim :
      kos15SubfieldVOLESenderCheckSimGame m κ F (kos15NoPadSimDistAdv m κ F) n =
        (PMF.uniformOfFintype (F n)).map fun v => decide (v = 0) := by
    simp only [kos15SubfieldVOLESenderCheckSimGame, kos15SubfieldVOLEMaliciousSenderCheckSim_eq,
      kos15NoPadSimDistAdv, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    trans (PMF.uniformOfFintype (Fin (κ n) → Fin (m n) → Bool)).bind (fun _ =>
      (PMF.uniformOfFintype (Fin (κ n) → F n)).bind fun _ =>
        (PMF.uniformOfFintype (F n)).bind fun xCheck => PMF.pure (decide (xCheck = 0)))
    · rfl
    · simp only [PMF.bind_const]
      rfl
  have hsimTrue :
      (kos15SubfieldVOLESenderCheckSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hsim, Cslib.Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]
    simp only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  have hsimSucc :
      Game.succProbability
        (kos15SubfieldVOLESenderCheckSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) =
        (Fintype.card (F n) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hsimTrue
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hsimSucc]

/-- Malicious-sender input-recovery distinguisher querying `χ j = if j.val = j₀ n then 1 else 0`
and checking `v.xCheck = target n` (original). -/
@[expose] def kos15NoPadInputSepAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ℕ → ℕ) (target : ∀ n, F n) : ∀ n, KOS15SenderAdv (m n) (κ n) (F n) :=
  fun n =>
    { State := Unit
      chooseKey := pure (fun _ => false, ())
      advChi := fun _ _ j => if j.val = j₀ n then 1 else 0
      dist := fun _ v => pure (decide (v.xCheck = target n)) }

private lemma eval_kos15NoPadInputSep {m κ : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ℕ → ℕ) (target : ∀ n, F n) (r : ∀ n, Fin (m n) → Bool)
    {n : ℕ} (hj₀ : j₀ n < m n) :
    kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r (kos15NoPadInputSepAdv m κ F j₀ target) n =
      PMF.pure (decide (kos15BitVec (r n) ⟨j₀ n, hj₀⟩ = target n)) := by
  let j₀Fin : Fin (m n) := ⟨j₀ n, hj₀⟩
  have hlin : kos15LinComb (fun j : Fin (m n) => if j.val = j₀ n then (1 : F n) else 0)
      (Fin.snoc (kos15BitVec (r n)) 0) = kos15BitVec (r n) j₀Fin := by
    simp only [kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc, zero_add]
    rw [Finset.sum_eq_single j₀Fin
      (fun j _ hj => by
        have hne : j.val ≠ j₀ n := fun h => hj (Fin.ext h)
        simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [j₀Fin]
  simp only [kos15SubfieldVOLENoPadSenderCheckRealGame, kos15NoPadInputSepAdv, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind]
  simp [j₀Fin, hlin, PMF.bind_const]

/-- **Exact advantage-`1` binary-input separation without padding:** whenever `j₀ n < m n`,
`target n = kos15BitVec (r₀ n) ⟨j₀ n, hj₀⟩`, and `r₀ n ⟨j₀ n, hj₀⟩ ≠ r₁ n ⟨j₀ n, hj₀⟩` over a
nontrivial semiring `F n`, `kos15NoPadInputSepAdv` separates
`kos15SubfieldVOLENoPadSenderCheckRealGame r₀` and `kos15SubfieldVOLENoPadSenderCheckRealGame r₁`
with exact advantage `1` (original). -/
theorem advantage_kos15SubfieldVOLENoPadSenderRealGame_eq_one (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ℕ → ℕ) (target : ∀ n, F n) (r₀ r₁ : ∀ n, Fin (m n) → Bool)
    {n : ℕ} [Nontrivial (F n)] (hj₀ : j₀ n < m n)
    (htarget : target n = kos15BitVec (r₀ n) ⟨j₀ n, hj₀⟩)
    (hne : r₀ n ⟨j₀ n, hj₀⟩ ≠ r₁ n ⟨j₀ n, hj₀⟩) :
    Game.advantage
      (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₀
        (kos15NoPadInputSepAdv m κ F j₀ target) n)
      (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₁
        (kos15NoPadInputSepAdv m κ F j₀ target) n) = 1 := by
  have hneBit : kos15BitVec (r₀ n) ⟨j₀ n, hj₀⟩ ≠ (kos15BitVec (r₁ n) ⟨j₀ n, hj₀⟩ : F n) := by
    cases hr₀ : r₀ n ⟨j₀ n, hj₀⟩ <;> cases hr₁ : r₁ n ⟨j₀ n, hj₀⟩
    · exact absurd (hr₀.trans hr₁.symm) hne
    · simp [kos15BitVec, hr₀, hr₁]
    · simp [kos15BitVec, hr₀, hr₁]
    · exact absurd (hr₀.trans hr₁.symm) hne
  rw [eval_kos15NoPadInputSep j₀ target r₀ hj₀, eval_kos15NoPadInputSep j₀ target r₁ hj₀, htarget]
  simp only [decide_true, decide_eq_false hneBit.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

end MaliciousSenderCheckView

end Cslib.Crypto.Protocols.MPC
