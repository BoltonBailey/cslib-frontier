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
# Concrete Security, Parameter Regimes, and Separations for `MPC.KOS15`

This module provides **original** concrete-security game lifts, parameter-regime criteria,
asymptotic recovery, and sharpness / ablation witnesses over the fixed-instance base-OT-hybrid
consistency-check soundness bounds and exact malicious-sender simulation of
`CslibFrontier/Crypto/Protocols/MPC/KOS15.lean` (rather than a registered `[KellerOrsiniScholl2015]`
endpoint):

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
   * Randomized adversaries picking `(T, U, χ, xCheck, tCheck)` with at least `w n` bad columns
     pass `kos15Check` over uniform `Δ` with probability at most `((2 : ℝ≥0)⁻¹) ^ w n`
     (`kos15SelectiveFailure_succWithin`), recovering asymptotic indistinguishability from
     `PMF.pure false` when `n / c ≤ w n` (`kos15SelectiveFailure_indistinguishable`), and matched
     sharply by `kos15SelectiveFailureTightAdv` for all `w n ≤ κ n` over any nontrivial ring `F n`.
3. **Two-stage adaptive malicious-receiver consistency soundness (`kos15MaliciousReceiverGame`,
   `kos15HonestTCheckGame`):**
   * Interactive stateful randomized adversaries committing `(T, U)` before `(Δ, χ)` and
     responding with randomized `(xCheck, tCheck)` after observing `χ` achieve information-theoretic
     base-OT-hybrid consistency-check soundness `kos15SoundnessError (w n) (Fintype.card (F n))`
     (`kos15MaliciousReceiver_succWithin`, asymptotic `kos15MaliciousReceiver_indistinguishable`),
     dropping to `(Fintype.card (F n) : ℝ≥0)⁻¹` when both `tCheck = kos15CheckTags χ T` is honest
     and `Δ n` selects two inconsistent columns (`kos15HonestTCheck_succWithin`,
     `kos15HonestTCheck_indistinguishable`).
   * Sharpness and lower-bound witnesses: `kos15MultiColCheatAdv` attains lower bound
     `|F n|⁻¹ + (|F n| - 1) / (|F n| * 2 ^ w n)` in `kos15MaliciousReceiverGame` (strictly below
     `kos15SoundnessError (w n) |F n|` for `w n ≥ 1`, yet strictly above `|F n|⁻¹` via selective
     failure over uniform `Δ` even with honest `tCheck = kos15CheckTags χ 0 = 0`) and probability
     `1` under fixed challenge `χ = 0` (`kos15ZeroChallengeGame`), while `kos15HonestTCheckTightAdv`
     achieves tight probability `|F n|⁻¹` when `Δ n` selects two distinct columns.
4. **Malicious-sender privacy and no-padding separations (`kos15SenderRealGame`,
   `kos15SenderSimGame`, `kos15NoPadSenderRealGame`):**
   * Stateful malicious senders holding randomized key `Δ`, adaptive `advChi`, and randomized
     distinguisher obtain exact `0`-error simulation (`kos15Sender_indistinguishableWithin`) and
     `0`-error input privacy (`kos15SenderInputPrivacy_indistinguishableWithin`) in the base-OT
     hybrid over arbitrary `{Resource, Within}`.
   * Dropping the uniform padding coordinate (`kos15NoPadSenderRealGame`, `x_pad := 0`) yields
     exact advantage `1 - (Fintype.card (F n) : ℝ≥0)⁻¹` against `kos15SenderSimGame` and exact
     advantage `1` input separation (`advantage_kos15NoPadSenderRealGame_eq_one`).

## Scope and modeling boundaries

* **Column-wise field-VOLE base-OT hybrid (open under `#11047`):** Inherits the `F`-valued column
  model with binary `Δ : Fin κ → Bool` from `CslibFrontier/Crypto/Protocols/MPC/KOS15.lean` (as
  opposed to the binary base-OT matrix + extension-field variant in [KellerOrsiniScholl2015]). Full
  binary-matrix / extension-field OT extension, output-phase correlation-robustness composition,
  and UC simulation remain open under `#11047` (see `MPC/IKNP` for semi-honest binary CR).
* **Arbitrary `{Resource, Within}` bounds:** All positive `Game.SuccWithin` and
  `Game.IndistinguishableWithin` statements hold unconditionally against arbitrary (including
  unbounded) base-OT-hybrid adversaries.
* **Source verification note:** Bibliographic metadata for [KellerOrsiniScholl2015] (CRYPTO 2015,
  LNCS 9215, pp. 724–741) was checked via `references.bib` without opening the paper PDF locally,
  so no section or theorem locator is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15SoundnessError` (original): combined consistency and
  selective-failure concrete error surface `w / q + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.KOS15SelectiveFailureChoice`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailureGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailureTightAdv` (original): selective-failure
  consistency game and exact tightness adversary.
* `Cslib.Crypto.Protocols.MPC.KOS15ReceiverAdv`,
  `Cslib.Crypto.Protocols.MPC.KOS15EveryRefDisagrees`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousReceiverGame`,
  `Cslib.Crypto.Protocols.MPC.kos15MultiColCheatAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15ZeroChallengeGame`,
  `Cslib.Crypto.Protocols.MPC.KOS15HonestTCheckAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheckGame`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheckTightAdv` (original): adaptive malicious-receiver
  consistency games and witnesses.
* `Cslib.Crypto.Protocols.MPC.KOS15SenderAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderSimGame`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadSenderRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadSimDistAdv`,
  `Cslib.Crypto.Protocols.MPC.kos15NoPadInputSepAdv` (original): malicious-sender simulation,
  no-padding variant, and separation distinguishers.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_ge_one_of_card_le_two`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_lt_one_iff`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_pow_two_self`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_pow_two_self_lt_one`,
  `Cslib.Crypto.Protocols.MPC.kos15SoundnessError_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.negligible_kos15SoundnessError_of_schedules` (original): regime
  analysis and negligibility criteria.
* `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailure_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SelectiveFailure_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15SelectiveFailureGame_tight` (original):
  selective-failure consistency bound, asymptotic recovery, and tightness witness.
* `Cslib.Crypto.Protocols.MPC.kos15MaliciousReceiver_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousReceiver_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15MaliciousReceiverGame_cheat`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15ZeroChallengeGame_cheat_eq_one`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheck_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.succProbability_kos15HonestTCheckGame_tight` (original): adaptive
  malicious-receiver consistency-check soundness bounds, asymptotics, and witnesses.
* `Cslib.Crypto.Protocols.MPC.kos15Sender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderInputPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.kos15Sender_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.advantage_kos15NoPadSenderRealSim_eq`,
  `Cslib.Crypto.Protocols.MPC.advantage_kos15NoPadSenderRealGame_eq_one` (original):
  malicious-sender privacy and no-padding breaks.

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015, LNCS 9215, pp. 724–741.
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

/-! ### 2. Selective-failure game, bound, asymptotics, and tightness -/

section SelectiveFailure

/-- Malicious-receiver choice `(T, U, χ, xCheck, tCheck)` for the selective-failure game
(original). -/
structure KOS15SelectiveFailureChoice (m κ : ℕ) (F : Type) where
  /-- Receiver's first base-OT matrix `T`. -/
  T : Fin κ → Fin (m + 1) → F
  /-- Receiver's second base-OT matrix `U`. -/
  U : Fin κ → Fin (m + 1) → F
  /-- Consistency challenge vector `χ`. -/
  chi : Fin m → F
  /-- Reported scalar check value `x_check`. -/
  xCheck : F
  /-- Reported check tag vector `t_check`. -/
  tCheck : Fin κ → F

/-- Concrete selective-failure consistency game against uniform `Δ : Fin (κ n) → Bool`: adversary
`A n` samples `(T, U, χ, xCheck, tCheck)` before `Δ` and wins iff at least `w n` columns are bad
yet `kos15Check` passes (original). -/
@[expose] noncomputable def kos15SelectiveFailureGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let c ← A n
    let Δ ← ProbComp.uniform (Fin (κ n) → Bool)
    return decide
      (w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card ∧
        kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck)

/-- **Concrete base-OT-hybrid selective-failure consistency bound (`Game.SuccWithin`):** over
arbitrary `{Resource, Within}`, every adversary succeeds in `kos15SelectiveFailureGame` with
probability at most `(2⁻¹) ^ w n` (original; information-theoretic consistency check only, open
under `#11047`). -/
theorem kos15SelectiveFailure_succWithin {Resource : Type*} (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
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
    by_cases hbad : w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card
    · have hreal : ((PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
          {Δ | kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck}).toReal ≤
          (2 : ℝ) ^ (-(w n : ℤ)) :=
        (kos15_selectiveFailure_bound c.T c.U c.chi c.xCheck c.tCheck).trans
          (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have houter :
          (PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
              {Δ | kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck} ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(w n : ℤ))) :=
        (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (by positivity)).mpr hreal
      have heq :
          ((PMF.uniformOfFintype (Fin (κ n) → Bool)).bind fun Δ =>
            PMF.pure (decide (w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card ∧
              kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck))) true =
            (PMF.uniformOfFintype (Fin (κ n) → Bool)).toOuterMeasure
              {Δ | kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck} := by
        simpa [hbad] using Cslib.Probability.PMF.bind_pure_decide_apply_true
          (PMF.uniformOfFintype (Fin (κ n) → Bool))
          (fun Δ =>
            w n ≤ (kos15BadCols (kos15ColDiff c.T c.U) c.chi c.xCheck).card ∧
              kos15Check Δ (kos15SenderMatrix Δ c.T c.U) c.chi c.xCheck c.tCheck)
      rw [heq]
      refine houter.trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, zpow_neg, zpow_natCast, inv_pow]
    · simp only [hbad, false_and, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Asymptotic selective-failure consistency-check soundness:** when `n / c ≤ w n` eventually
(`0 < c`), `kos15SelectiveFailureGame` is indistinguishable from `PMF.pure false` in the
information-theoretic base-OT hybrid for every `Admissible` (original; open under `#11047`). -/
theorem kos15SelectiveFailure_indistinguishable {m κ w : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Ring (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n))) → Prop}
    {c : ℕ} (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n) :
    Game.Indistinguishable (kos15SelectiveFailureGame m κ w F) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  negligible eventually hw.mono fun n hn =>
    (kos15SelectiveFailure_succWithin m κ w F (fun _ _ _ => True) n () A trivial).trans
      (pow_le_pow_of_le_one zero_le (by norm_num) hn)

/-- Explicit deterministic cheating strategy placing `1` in the padding slot `Fin.last (m n)` of
the first `w n` columns, leaving `xCheck = 0`, `tCheck = 0`, and `χ = 0` (original). -/
@[expose] def kos15SelectiveFailureTightAdv (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] :
    ∀ n, ProbComp (KOS15SelectiveFailureChoice (m n) (κ n) (F n)) := fun n =>
  pure
    { T := 0
      U := fun i k => if i.val < w n ∧ k = Fin.last (m n) then 1 else 0
      chi := 0
      xCheck := 0
      tCheck := 0 }

private lemma kos15SelectiveFailureTight_check_iff {m κ w : ℕ} {F : Type}
    [Ring F] [Nontrivial F] (Δ : Fin κ → Bool) :
    let U₀ : Fin κ → Fin (m + 1) → F :=
      fun i k => if i.val < w ∧ k = Fin.last m then 1 else 0
    kos15Check Δ (kos15SenderMatrix Δ 0 U₀) 0 0 0 ↔ ∀ i : Fin κ, i.val < w → Δ i = false := by
  intro U₀
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have hi0 := h i
    cases hΔ : Δ i
    · rfl
    · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, U₀, hΔ, hi] at hi0
  · cases hΔ : Δ i
    · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
    · have hnot : ¬ i.val < w := fun hlt => Bool.false_ne_true ((h i hlt).symm.trans hΔ)
      simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, U₀, hΔ, hnot]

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
  let U₀ : Fin (κ n) → Fin (m n + 1) → F n :=
    fun i k => if i.val < w n ∧ k = Fin.last (m n) then 1 else 0
  let S : Finset (Fin (κ n)) := Finset.univ.filter fun i : Fin (κ n) => i.val < w n
  have hS : S.card = w n := Fin.card_filter_val_lt_of_le hw
  have hbadCard : (kos15BadCols (kos15ColDiff 0 U₀) (0 : Fin (m n) → F n) 0).card = w n := by
    have hcols : kos15BadCols (kos15ColDiff (0 : Fin (κ n) → Fin (m n + 1) → F n) U₀)
        (0 : Fin (m n) → F n) 0 = S := by
      ext i; simp [S, kos15BadCols, kos15ColDiff, kos15LinComb, U₀]
    rw [hcols, hS]
  have hmap : kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) n =
      (PMF.uniformOfFintype (Fin (κ n) → Bool)).map
        fun Δ => decide (∀ i ∈ S, Δ i = (fun _ => false) i) := by
    simp only [kos15SelectiveFailureGame, kos15SelectiveFailureTightAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun Δ => congrArg PMF.pure ?_)
    refine decide_eq_decide.mpr ?_
    change w n ≤ (kos15BadCols (kos15ColDiff 0 U₀) (0 : Fin (m n) → F n) 0).card ∧
        kos15Check Δ (kos15SenderMatrix Δ 0 U₀) 0 0 0 ↔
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

/-- Two-stage adaptive malicious-receiver adversary for KOS15 over `(m, κ, F)`. Stage 1 outputs
base-OT column inputs `(T, U)` and private state `st`; Stage 2 sees uniform challenge `χ` and
outputs randomized consistency-check values `(xCheck, tCheck)` (original). -/
structure KOS15ReceiverAdv (m κ : ℕ) (F : Type) where
  /-- Internal adversary state carried across the challenge message `χ`. -/
  State : Type
  /-- Stage 1 randomized commitment to `(T, U, st)`. -/
  commit : ProbComp ((Fin κ → Fin (m + 1) → F) × (Fin κ → Fin (m + 1) → F) × State)
  /-- Stage 2 adaptive randomized response `(xCheck, tCheck)` given `st` and `χ`. -/
  respond : State → (Fin m → F) → ProbComp (F × (Fin κ → F))

/-- Every candidate vector `x_ref : Fin m → F` disagrees on `Fin m` with at least `w` columns of
difference matrix `d` (original). -/
@[expose] def KOS15EveryRefDisagrees {m κ : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (d : Fin κ → Fin (m + 1) → F) : Prop :=
  ∀ x_ref : Fin m → F,
    w ≤ (Finset.univ.filter fun i : Fin κ => ∃ j : Fin m, d i j.castSucc ≠ x_ref j).card

open Classical in
/-- Two-stage adaptive malicious-receiver consistency soundness game: adversary `A n` commits
`(T, U)` before `(Δ, χ)` is drawn uniformly, sees `χ` and responds `(xCheck, tCheck)`, and wins
iff `KOS15EveryRefDisagrees (w n) (kos15ColDiff T U)` and `kos15Check` passes (original). -/
@[expose] noncomputable def kos15MaliciousReceiverGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨T, U, st⟩ ← (A n).commit
    let p ← ProbComp.uniform ((Fin (κ n) → Bool) × (Fin (m n) → F n))
    let ⟨xCheck, tCheck⟩ ← (A n).respond st p.2
    return decide
      (KOS15EveryRefDisagrees (w n) (kos15ColDiff T U) ∧
        kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 xCheck tCheck)

open Classical in
private lemma kos15MaliciousReceiver_support_le {m κ w : ℕ} {F : Type}
    [Field F] [Fintype F] [DecidableEq F]
    {T U : Fin κ → Fin (m + 1) → F}
    (hdis : KOS15EveryRefDisagrees w (kos15ColDiff T U))
    (respond : (Fin m → F) → ProbComp (F × (Fin κ → F))) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
        (ProbComp.eval (respond p.2)).bind fun y =>
          PMF.pure (decide (KOS15EveryRefDisagrees w (kos15ColDiff T U) ∧
            kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 y.1 y.2))) true ≤
      ((kos15SoundnessError w (Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
  let g : (Fin m → F) → F × (Fin κ → F) → PMF Bool := fun χ y =>
    (PMF.uniformOfFintype (Fin κ → Bool)).bind fun Δ =>
      PMF.pure (decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ y.1 y.2))
  let yMax : (Fin m → F) → F × (Fin κ → F) := fun χ =>
    (Cslib.Probability.PMF.exists_bind_apply_le (ProbComp.eval (respond χ)) (g χ) true).choose
  have hyMax : ∀ χ, ((ProbComp.eval (respond χ)).bind (g χ)) true ≤ g χ (yMax χ) true :=
    fun χ =>
      (Cslib.Probability.PMF.exists_bind_apply_le (ProbComp.eval (respond χ))
        (g χ) true).choose_spec.2
  calc
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
        (ProbComp.eval (respond p.2)).bind fun y =>
          PMF.pure (decide (KOS15EveryRefDisagrees w (kos15ColDiff T U) ∧
            kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 y.1 y.2))) true
        = ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
            (ProbComp.eval (respond χ)).bind (g χ)) true := by
            rw [← Probability.PMF.uniformOfFintype_prod]
            congr 1
            simp only [g, hdis, true_and, pmf_norm, Function.comp_def]
            pmf_swap
    _ ≤ ((PMF.uniformOfFintype (Fin m → F)).bind fun χ => g χ (yMax χ)) true :=
        Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun χ _ => hyMax χ
    _ = ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).bind fun p =>
          PMF.pure (decide (kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2
            (yMax p.2).1 (yMax p.2).2))) true := by
          rw [← Probability.PMF.uniformOfFintype_prod]
          congr 1
          simp only [g, pmf_norm, Function.comp_def]
          pmf_swap
    _ = (PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (yMax p.2).1 (yMax p.2).2} :=
        Cslib.Probability.PMF.bind_pure_decide_apply_true _ _
    _ ≤ ((kos15SoundnessError w (Fintype.card F) : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (NNReal.coe_nonneg _)]
        refine (kos15_maliciousReceiver_soundness_of_forall_disagree hdis
          (fun χ => (yMax χ).1) (fun χ => (yMax χ).2)).trans_eq ?_
        rw [kos15SoundnessError]
        push_cast
        simp only [zpow_neg, zpow_natCast, inv_pow]

/-- **Concrete base-OT-hybrid adaptive malicious-receiver consistency-check soundness
(`Game.SuccWithin`):** over arbitrary `{Resource, Within}`, every stateful randomized two-stage
adversary wins `kos15MaliciousReceiverGame` with probability at most
`kos15SoundnessError (w n) (Fintype.card (F n))` (original; information-theoretic consistency check
only, open under `#11047`). -/
theorem kos15MaliciousReceiver_succWithin {Resource : Type*} (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop) :
    Game.SuccWithin (kos15MaliciousReceiverGame m κ w F) Within
      (fun n _ => kos15SoundnessError (w n) (Fintype.card (F n))) := by
  intro n _ A _
  classical
  have hle : (kos15MaliciousReceiverGame m κ w F A n) true ≤
      ((kos15SoundnessError (w n) (Fintype.card (F n)) : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15MaliciousReceiverGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨T, U, st⟩ _
    by_cases hdis : KOS15EveryRefDisagrees (w n) (kos15ColDiff T U)
    · exact kos15MaliciousReceiver_support_le hdis ((A n).respond st)
    · simp only [hdis, false_and, decide_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Asymptotic malicious-receiver consistency-check soundness:** when `n / c ≤ w n` (`0 < c`)
and `2 ^ (n / d) ≤ Fintype.card (F n)` (`0 < d`) eventually, `kos15MaliciousReceiverGame` is
asymptotically indistinguishable from `PMF.pure false` in the information-theoretic base-OT hybrid
for every `Admissible` (original; open under `#11047`). -/
theorem kos15MaliciousReceiver_indistinguishable {m κ w : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {Admissible : (∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) → Prop}
    {c d : ℕ} (hc : 0 < c) (hw : ∀ᶠ n in Filter.atTop, n / c ≤ w n)
    (hd : 0 < d) (hcard : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ Fintype.card (F n)) :
    Game.Indistinguishable (kos15MaliciousReceiverGame m κ w F) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  have hneg : Negligible fun n => kos15SoundnessError (n / c) (Fintype.card (F n)) :=
    negligible_kos15SoundnessError_of_schedules (by fun_prop) hc
      (Filter.Eventually.of_forall fun _ => le_rfl) hd hcard
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (kos15MaliciousReceiverGame m κ w F A n) ≤
        kos15SoundnessError (n / c) (Fintype.card (F n)) := by
    filter_upwards [hw] with n hwn
    have hmono : (kos15MaliciousReceiverGame m κ w F A n) true ≤
        (kos15MaliciousReceiverGame m κ (fun k => k / c) F A n) true := by
      simp only [kos15MaliciousReceiverGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ⟨T, U, st⟩ _ => ?_
      refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun p _ => ?_
      refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun y _ => ?_
      by_cases hchk : kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 y.1 y.2
      · by_cases hdis : KOS15EveryRefDisagrees (w n) (kos15ColDiff T U)
        · have hdis' : KOS15EveryRefDisagrees (n / c) (kos15ColDiff T U) :=
            fun x_ref => hwn.trans (hdis x_ref)
          simp [hdis, hdis', hchk]
        · simp [hdis, hchk]
      · simp [hchk]
    exact (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hmono).trans
      (kos15MaliciousReceiver_succWithin m κ (fun k => k / c) F (fun _ _ _ => True) n () A trivial)
  negligible eventually hle

/-- Multi-column cheating receiver committing `T = 0` and `U i = Pi.single 0 1` on `i < w n` and
`0` elsewhere, then replying `(xCheck, tCheck) = (0, 0)` (original). -/
@[expose] def kos15MultiColCheatAdv (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Zero (F n)] [∀ n, One (F n)] : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    commit := pure (0, (fun i k => if i.val < w n ∧ k = 0 then 1 else 0), ())
    respond := fun _ _ => pure (0, 0) }

private lemma kos15MultiColCheat_disagrees {m κ w : ℕ} {F : Type}
    [Ring F] [Nontrivial F] [DecidableEq F] (hm : 1 ≤ m) (hw : 2 * w ≤ κ) :
    KOS15EveryRefDisagrees w
      (kos15ColDiff (0 : Fin κ → Fin (m + 1) → F)
        fun i k => if i.val < w ∧ k = 0 then 1 else 0) := by
  intro x_ref
  let j0 : Fin m := ⟨0, hm⟩
  by_cases hx0 : x_ref j0 = 0
  · refine (Fin.card_filter_val_lt_of_le (n := κ) (by omega : w ≤ κ)).symm.le.trans
      (Finset.card_le_card fun i hi => ?_)
    have hilt : i.val < w := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, ?_⟩⟩
    simp [kos15ColDiff, j0, Fin.castSucc_mk, hilt, hx0]
  · have hge : w ≤ (Finset.univ.filter fun i : Fin κ => ¬ i.val < w).card := by
      simpa only [not_lt, Cslib.ForMathlib.Fin.card_filter_le_val] using (by omega : w ≤ κ - w)
    refine hge.trans (Finset.card_le_card fun i hi => ?_)
    have hnlt : ¬ i.val < w := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, ?_⟩⟩
    simp [kos15ColDiff, j0, Fin.castSucc_mk, hnlt, Ne.symm hx0]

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
  have hDisj : Disjoint (Finset.univ ×ˢ Sχ0) (SΔ ×ˢ SχNe) := Finset.disjoint_left.mpr fun _ hA hB =>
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
    kos15Check Δ (kos15SenderMatrix Δ 0 (fun i k => if P i ∧ k = 0 then 1 else 0)) χ 0 0 ↔
      χ ⟨0, hm⟩ = 0 ∨ ∀ i : Fin κ, P i → Δ i = false := by
  let U₀ : Fin κ → Fin (m + 1) → F := fun i k => if P i ∧ k = 0 then 1 else 0
  change kos15Check Δ (kos15SenderMatrix Δ 0 U₀) χ 0 0 ↔ _
  have hlast : (Fin.last m : Fin (m + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
  have hlin : ∀ i, kos15LinComb χ (U₀ i) = if P i then χ ⟨0, hm⟩ else 0 := fun i => by
    by_cases hi : P i
    · simp only [kos15LinComb, U₀, hi, true_and, hlast, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single ⟨0, hm⟩
        (fun j _ hj => by
          have hjn : (j.castSucc : Fin (m + 1)) ≠ 0 :=
            fun heq => hj (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [hjn])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    · simp [kos15LinComb, U₀, hi]
  constructor
  · intro h
    by_cases hχ : χ ⟨0, hm⟩ = 0
    · exact Or.inl hχ
    · refine Or.inr fun i hi => Bool.eq_false_iff.mpr fun hΔ => hχ ?_
      simpa [kos15CheckTags, kos15SenderMatrix, hΔ, hlin i, hi] using h i
  · rintro (hχ | hΔf) i
    · cases hΔ : Δ i
      · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
      · simp [kos15CheckTags, kos15SenderMatrix, hΔ, hlin i, hχ]
    · cases hΔ : Δ i
      · simp [kos15CheckTags, kos15SenderMatrix, kos15LinComb, hΔ]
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
whenever `1 ≤ m n` and `2 * w n ≤ κ n`, `kos15MultiColCheatAdv` (which sends honest
`tCheck = kos15CheckTags χ 0 = 0`) survives `kos15MaliciousReceiverGame` with exact probability
`|F n|⁻¹ + (|F n| - 1) / (|F n| * 2 ^ w n)` (original; strictly below
`kos15SoundnessError (w n) |F n|` for `w n ≥ 1`, yet strictly above `|F n|⁻¹`). -/
theorem succProbability_kos15MaliciousReceiverGame_cheat (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {n : ℕ} (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n) :
    Game.succProbability
        (kos15MaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ +
        ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) /
          ((Fintype.card (F n) : ℝ≥0) * (2 : ℝ≥0) ^ w n) := by
  classical
  let P : (Fin (κ n) → Bool) × (Fin (m n) → F n) → Prop :=
    fun p => p.2 ⟨0, hm⟩ = 0 ∨ ∀ i : Fin (κ n), i.val < w n → p.1 i = false
  have hdis := kos15MultiColCheat_disagrees (F := F n) hm hw
  have hmap :
      (kos15MaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) =
        (PMF.uniformOfFintype ((Fin (κ n) → Bool) × (Fin (m n) → F n))).map
          (fun p => decide (P p)) := by
    simp only [kos15MaliciousReceiverGame, kos15MultiColCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun p => congrArg PMF.pure ?_)
    exact decide_eq_decide.mpr
      (by rw [and_iff_right hdis]; exact kos15Slot0ColDiff_check_iff _ hm _ _)
  have hevent :
      (kos15MaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) n) true =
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
/-- Baseline game identical to `kos15MaliciousReceiverGame` except the challenge is fixed to `χ = 0`
instead of sampled uniformly from `Fin (m n) → F n` (original). -/
@[expose] noncomputable def kos15ZeroChallengeGame (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)]
    (A : ∀ n, KOS15ReceiverAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨T, U, st⟩ ← (A n).commit
    let Δ ← ProbComp.uniform (Fin (κ n) → Bool)
    let ⟨xCheck, tCheck⟩ ← (A n).respond st 0
    return decide
      (KOS15EveryRefDisagrees (w n) (kos15ColDiff T U) ∧
        kos15Check Δ (kos15SenderMatrix Δ T U) 0 xCheck tCheck)

/-- **Random-challenge necessity (`χ = 0` collapse):** under fixed `χ = 0`, `kos15MultiColCheatAdv`
succeeds unconditionally with probability `1` whenever `1 ≤ m n`, `2 * w n ≤ κ n`, and `F n` is
nontrivial (original). -/
theorem succProbability_kos15ZeroChallengeGame_cheat_eq_one (m κ w : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)]
    {n : ℕ} [Nontrivial (F n)] (hm : 1 ≤ m n) (hw : 2 * w n ≤ κ n) :
    Game.succProbability
        (kos15ZeroChallengeGame m κ w F (kos15MultiColCheatAdv m κ w F) n) = 1 := by
  classical
  have hdis := kos15MultiColCheat_disagrees (F := F n) hm hw
  rw [Game.succProbability_eq_one_iff]
  simp only [kos15ZeroChallengeGame, kos15MultiColCheatAdv, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
  have hchk : ∀ Δ : Fin (κ n) → Bool,
      decide (KOS15EveryRefDisagrees (w n) (kos15ColDiff (0 : Fin (κ n) → Fin (m n + 1) → F n)
          fun i k => if i.val < w n ∧ k = 0 then (1 : F n) else 0) ∧
        kos15Check Δ (kos15SenderMatrix Δ 0
          fun i k => if i.val < w n ∧ k = 0 then (1 : F n) else 0) 0 0 0) = true := fun Δ =>
    decide_eq_true ⟨hdis, (kos15Slot0ColDiff_check_iff (fun i : Fin (κ n) => i.val < w n)
      hm Δ 0).mpr (Or.inl rfl)⟩
  simp only [hchk, PMF.bind_const]

/-- Two-stage adaptive malicious-receiver adversary restricted to honest check tags
`tCheck = kos15CheckTags χ T` (original). -/
structure KOS15HonestTCheckAdv (m κ : ℕ) (F : Type) where
  /-- Internal adversary state carried across the challenge message `χ`. -/
  State : Type
  /-- Stage 1 randomized commitment to `(T, U, st)`. -/
  commit : ProbComp ((Fin κ → Fin (m + 1) → F) × (Fin κ → Fin (m + 1) → F) × State)
  /-- Stage 2 adaptive randomized scalar choice `xCheck` given `st` and `χ`. -/
  respondX : State → (Fin m → F) → ProbComp F

open Classical in
/-- Concrete soundness game for `kos15_maliciousReceiver_soundness_honestTCheck`: fixed sender key
`Δ n`, randomized `(T, U)`, uniform `χ`, and honest check tags `kos15CheckTags χ T`; adversary
wins iff `Δ n` selects two inconsistent columns and `kos15Check` passes (original). -/
@[expose] noncomputable def kos15HonestTCheckGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    (A : ∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨T, U, st⟩ ← (A n).commit
    let χ ← ProbComp.uniform (Fin (m n) → F n)
    let xCheck ← (A n).respondX st χ
    return decide
      ((∃ (i₁ i₂ : Fin (κ n)) (j₀ : Fin (m n)),
          Δ n i₁ = true ∧ Δ n i₂ = true ∧
          kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc) ∧
        kos15Check (Δ n) (kos15SenderMatrix (Δ n) T U) χ xCheck (kos15CheckTags χ T))

open Classical in
private lemma kos15HonestTCheck_support_le {m κ : ℕ} {F : Type}
    [Field F] [Fintype F]
    {Δ : Fin κ → Bool} {T U : Fin κ → Fin (m + 1) → F}
    {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (respondX : (Fin m → F) → ProbComp F) :
    ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
        (ProbComp.eval (respondX χ)).bind fun x =>
          PMF.pure (decide ((∃ (i₁ i₂ : Fin κ) (j₀ : Fin m),
            Δ i₁ = true ∧ Δ i₂ = true ∧
            kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc) ∧
            kos15Check Δ (kos15SenderMatrix Δ T U) χ x (kos15CheckTags χ T)))) true ≤
      (((Fintype.card F : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hcon : ∃ (a b : Fin κ) (j : Fin m),
      Δ a = true ∧ Δ b = true ∧ kos15ColDiff T U a j.castSucc ≠ kos15ColDiff T U b j.castSucc :=
    ⟨i₁, i₂, j₀, hΔ₁, hΔ₂, hne⟩
  let g : (Fin m → F) → F → PMF Bool := fun χ x =>
    PMF.pure (decide (kos15Check Δ (kos15SenderMatrix Δ T U) χ x (kos15CheckTags χ T)))
  let xMax : (Fin m → F) → F := fun χ =>
    (Cslib.Probability.PMF.exists_bind_apply_le (ProbComp.eval (respondX χ)) (g χ) true).choose
  have hxMax : ∀ χ, ((ProbComp.eval (respondX χ)).bind (g χ)) true ≤ g χ (xMax χ) true :=
    fun χ =>
      (Cslib.Probability.PMF.exists_bind_apply_le (ProbComp.eval (respondX χ))
        (g χ) true).choose_spec.2
  calc
    _ = ((PMF.uniformOfFintype (Fin m → F)).bind fun χ =>
          (ProbComp.eval (respondX χ)).bind (g χ)) true := by
          simp only [g, hcon, true_and]
    _ ≤ ((PMF.uniformOfFintype (Fin m → F)).bind fun χ => g χ (xMax χ)) true :=
        Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun χ _ => hxMax χ
    _ = (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
          {χ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (xMax χ) (kos15CheckTags χ T)} :=
        Cslib.Probability.PMF.bind_pure_decide_apply_true _ _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (NNReal.coe_nonneg _)]
        exact (kos15_maliciousReceiver_soundness_honestTCheck hΔ₁ hΔ₂ hne xMax).trans_eq (by simp)

open Classical in
/-- **Concrete base-OT-hybrid honest-`tCheck` consistency-check soundness (`Game.SuccWithin`):**
over arbitrary `{Resource, Within}`, fixing honest `tCheck = kos15CheckTags χ T` together with fixed
`Δ n` (and requiring `Δ n` to equal `true` on two disagreeing columns) drops the consistency-check
bound to `(Fintype.card (F n) : ℝ≥0)⁻¹` (original; over uniform `Δ`, selective failure via
`kos15MultiColCheatAdv` still exceeds `|F n|⁻¹`; open under `#11047`). -/
theorem kos15HonestTCheck_succWithin {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    (Within : ℕ → Resource → (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop) :
    Game.SuccWithin (kos15HonestTCheckGame m κ F Δ) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (kos15HonestTCheckGame m κ F Δ A n) true ≤
      (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [kos15HonestTCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro ⟨T, U, st⟩ _
    by_cases hincon : ∃ (i₁ i₂ : Fin (κ n)) (j₀ : Fin (m n)),
        Δ n i₁ = true ∧ Δ n i₂ = true ∧
        kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc
    · rcases hincon with ⟨i₁, i₂, j₀, hΔ₁, hΔ₂, hne⟩
      exact kos15HonestTCheck_support_le hΔ₁ hΔ₂ hne ((A n).respondX st)
    · simp only [hincon, false_and, decide_false, PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, zero_le]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Asymptotic honest-`tCheck` consistency-check soundness:** when `2 ^ (n / d) ≤ |F n|`
eventually (`0 < d`), `kos15HonestTCheckGame` is indistinguishable from `PMF.pure false` in the
information-theoretic base-OT hybrid (original; open under `#11047`). -/
theorem kos15HonestTCheck_indistinguishable {m κ : ℕ → ℕ} {F : ℕ → Type}
    (Δ : ∀ n, Fin (κ n) → Bool) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    {Admissible : (∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n)) → Prop}
    {d : ℕ} (hd : 0 < d) (hcard : ∀ᶠ n in Filter.atTop, 2 ^ (n / d) ≤ Fintype.card (F n)) :
    Game.Indistinguishable (kos15HonestTCheckGame m κ F Δ) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.Indistinguishable.of_negligible_succProbability fun A _ => ?_
  negligible eventually hcard.mono fun n hn =>
    (kos15HonestTCheck_succWithin m κ F Δ (fun _ _ _ => True) n () A trivial).trans
      (show (Fintype.card (F n) : ℝ≥0)⁻¹ ≤ ((2 : ℝ≥0)⁻¹) ^ (n / d) by
        have hqpos : (0 : ℝ≥0) < (Fintype.card (F n) : ℝ≥0) := Nat.cast_pos.mpr Fintype.card_pos
        rw [inv_pow, inv_le_inv₀ hqpos (by positivity)]
        exact_mod_cast hn)

/-- Honest-`tCheck` tightness adversary placing `1` at `(i₁ n, 0)` in `U` and `0` elsewhere
(original; indexing `i₁ : ℕ → ℕ` allows schedules with `κ 0 = 0`). -/
@[expose] def kos15HonestTCheckTightAdv (m κ : ℕ → ℕ) (F : ℕ → Type)
    (i₁ : ℕ → ℕ) [∀ n, Zero (F n)] [∀ n, One (F n)] :
    ∀ n, KOS15HonestTCheckAdv (m n) (κ n) (F n) := fun n =>
  { State := Unit
    commit := pure (0, (fun i k => if i.val = i₁ n ∧ k = 0 then 1 else 0), ())
    respondX := fun _ _ => pure 0 }

open Classical in
/-- **Exact `|F n|⁻¹` honest-`tCheck` tightness:** whenever `1 ≤ m n`, `i₁ n < κ n`,
`i₁ n ≠ i₂.val`, and `Δ n ⟨i₁ n, hi₁⟩ = Δ n i₂ = true`, `kos15HonestTCheckTightAdv` succeeds with
exact probability `(Fintype.card (F n) : ℝ≥0)⁻¹` (original). -/
theorem succProbability_kos15HonestTCheckGame_tight (m κ : ℕ → ℕ) (F : ℕ → Type)
    (Δ : ∀ n, Fin (κ n) → Bool) (i₁ : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    {n : ℕ} (hi₁ : i₁ n < κ n) (i₂ : Fin (κ n)) (hm : 1 ≤ m n)
    (hne : i₁ n ≠ i₂.val)
    (hΔ₁ : Δ n ⟨i₁ n, hi₁⟩ = true) (hΔ₂ : Δ n i₂ = true) :
    Game.succProbability
        (kos15HonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ := by
  let U₀ : Fin (κ n) → Fin (m n + 1) → F n :=
    fun i k => if i.val = i₁ n ∧ k = 0 then 1 else 0
  let i₁Fin : Fin (κ n) := ⟨i₁ n, hi₁⟩
  let j0 : Fin (m n) := ⟨0, hm⟩
  have hincon : ∃ (a b : Fin (κ n)) (j : Fin (m n)),
      Δ n a = true ∧ Δ n b = true ∧
      kos15ColDiff 0 U₀ a (Fin.castSucc j) ≠ kos15ColDiff 0 U₀ b (Fin.castSucc j) :=
    ⟨i₁Fin, i₂, j0, hΔ₁, hΔ₂, by
      simp [kos15ColDiff, U₀, i₁Fin, j0, Fin.castSucc_mk, hne.symm]⟩
  have hmap :
      (kos15HonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) =
        (PMF.uniformOfFintype (Fin (m n) → F n)).bind fun χ => PMF.pure (decide (0 = χ j0)) := by
    simp only [kos15HonestTCheckGame, kos15HonestTCheckTightAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun χ => congrArg PMF.pure ?_)
    have htagsZero : kos15CheckTags χ (0 : Fin (κ n) → Fin (m n + 1) → F n) = 0 :=
      funext fun _ => by simp [kos15CheckTags, kos15LinComb]
    refine decide_eq_decide.mpr ?_
    rw [and_iff_right hincon, htagsZero, kos15Slot0ColDiff_check_iff (fun i => i.val = i₁ n) hm]
    exact ⟨fun h => (h.resolve_right fun hf =>
      Bool.false_ne_true ((hf i₁Fin rfl).symm.trans hΔ₁)).symm, fun h => Or.inl h.symm⟩
  have hevent :
      (kos15HonestTCheckGame m κ F Δ (kos15HonestTCheckTightAdv m κ F i₁) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hmap, Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_const j0 (0 : F n), ENNReal.coe_inv
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  ennreal_to_nnreal [Game.succProbability] using hevent

end MaliciousReceiver

/-! ### 4. Malicious-sender privacy (`Game.IndistinguishableWithin`) and no-padding breaks -/

section MaliciousSender

/-- Adaptive stateful malicious-sender adversary for KOS15 over `(m, κ, F)`. Stage 1 samples
base-OT key `Δ` and state `st`; Stage 2 deterministically maps `(st, Q)` to challenge `χ` and runs
randomized distinguisher `dist st` on `KOS15SenderView` (original). -/
structure KOS15SenderAdv (m κ : ℕ) (F : Type) where
  /-- Private state carried across stages. -/
  State : Type
  /-- Stage 1 randomized choice of malicious sender key `Δ` and state. -/
  chooseKey : ProbComp ((Fin κ → Bool) × State)
  /-- Stage 2 adaptive challenge strategy `χ` as a function of `(st, Q)`. -/
  advChi : State → (Fin κ → Fin (m + 1) → F) → (Fin m → F)
  /-- Stage 3 view distinguisher returning a Boolean guess. -/
  dist : State → KOS15SenderView m κ F → ProbComp Bool

/-- Concrete real malicious-sender distinguishing game on receiver input `x` (original). -/
@[expose] noncomputable def kos15SenderRealGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    (x : ∀ n, Fin (m n) → F n) (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15RealSenderView (x n) Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- Concrete simulated malicious-sender distinguishing game (`x`-independent, original). -/
@[expose] noncomputable def kos15SenderSimGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)]
    (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    (kos15MaliciousSenderSim Δ ((A n).advChi st)).bind fun view =>
      ProbComp.eval ((A n).dist st view)

/-- **Concrete `0`-error base-OT-hybrid simulation (`Game.IndistinguishableWithin`):**
over arbitrary `{Resource, Within}`, every stateful malicious sender has `0` advantage separating
real and simulated base-OT-hybrid views (original; open under `#11047`). -/
theorem kos15Sender_indistinguishableWithin {Resource : Type*} (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] (x : ∀ n, Fin (m n) → F n)
    (Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop) :
    Game.IndistinguishableWithin (kos15SenderRealGame m κ F x) (kos15SenderSimGame m κ F)
      Within (fun _ _ => 0) := by
  intro n _ A _
  have heq : kos15SenderRealGame m κ F x A n = kos15SenderSimGame m κ F A n := by
    simp only [kos15SenderRealGame, kos15SenderSimGame, kos15_maliciousSender_private]
  rw [heq, Game.advantage_self]

/-- **Concrete `0`-error receiver input privacy against malicious senders:** real sender views on
arbitrary receiver inputs `x₀` and `x₁` are `0`-error indistinguishable over arbitrary `{Within}`
(original; open under `#11047`). -/
theorem kos15SenderInputPrivacy_indistinguishableWithin {Resource : Type*} (m κ : ℕ → ℕ)
    (F : ℕ → Type) [∀ n, Ring (F n)] [∀ n, Fintype (F n)]
    (x₀ x₁ : ∀ n, Fin (m n) → F n)
    (Within : ℕ → Resource → (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop) :
    Game.IndistinguishableWithin (kos15SenderRealGame m κ F x₀) (kos15SenderRealGame m κ F x₁)
      Within (fun _ _ => 0) := by
  simpa using (kos15Sender_indistinguishableWithin m κ F x₀ Within).trans
    (kos15Sender_indistinguishableWithin m κ F x₁ Within).symm

/-- **Asymptotic base-OT-hybrid malicious-sender privacy:** over arbitrary `Admissible`, real and
simulated malicious-sender games are asymptotically indistinguishable (original; open under
`#11047`). -/
theorem kos15Sender_indistinguishable {m κ : ℕ → ℕ} {F : ℕ → Type}
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] (x : ∀ n, Fin (m n) → F n)
    {Admissible : (∀ n, KOS15SenderAdv (m n) (κ n) (F n)) → Prop} :
    Game.Indistinguishable (kos15SenderRealGame m κ F x) (kos15SenderSimGame m κ F) Admissible := by
  intro A _
  negligible using fun n =>
    kos15Sender_indistinguishableWithin m κ F x (fun _ _ _ => True) n () A trivial

/-- Real malicious-sender distinguishing game without uniform `x_pad` randomization (`x_pad := 0`,
original). -/
@[expose] noncomputable def kos15NoPadSenderRealGame (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    (x : ∀ n, Fin (m n) → F n) (A : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n).chooseKey).bind fun ⟨Δ, st⟩ =>
    ((PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun T =>
      let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (x n) 0)
      let χ := (A n).advChi st Q
      PMF.pure (⟨Q, kos15LinComb χ (Fin.snoc (x n) 0), kos15CheckTags χ T⟩ :
        KOS15SenderView (m n) (κ n) (F n))).bind fun view =>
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
`1 - |F n|⁻¹` between `kos15NoPadSenderRealGame` and `kos15SenderSimGame` (original). -/
theorem advantage_kos15NoPadSenderRealSim_eq (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Ring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (x : ∀ n, Fin (m n) → F n) (n : ℕ) :
    Game.advantage
      (kos15NoPadSenderRealGame m κ F x (kos15NoPadSimDistAdv m κ F) n)
      (kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) =
      1 - (Fintype.card (F n) : ℝ≥0)⁻¹ := by
  classical
  have hreal : kos15NoPadSenderRealGame m κ F x (kos15NoPadSimDistAdv m κ F) n = PMF.pure true := by
    simp only [kos15NoPadSenderRealGame, kos15NoPadSimDistAdv, ProbComp.eval_pure, PMF.pure_bind]
    change ((PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun T =>
      PMF.pure (⟨kos15SenderMatrix (fun _ => false) T (fun i => T i + Fin.snoc (x n) 0),
        kos15LinComb 0 (Fin.snoc (x n) 0), kos15CheckTags 0 T⟩ :
        KOS15SenderView (m n) (κ n) (F n))).bind
      (fun view => PMF.pure (decide (view.xCheck = 0))) = PMF.pure true
    rw [PMF.bind_bind]
    simp [kos15LinComb, PMF.pure_bind, PMF.bind_const]
  have hsim :
      kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n =
        (PMF.uniformOfFintype (F n)).map fun v => decide (v = 0) := by
    simp only [kos15SenderSimGame, kos15MaliciousSenderSim_eq, kos15NoPadSimDistAdv,
      ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_bind]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    change (PMF.uniformOfFintype (F n)).bind (fun xCheck =>
      (PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun _ =>
        PMF.pure (decide (xCheck = 0))) = _
    simp only [PMF.bind_const]
    rfl
  have hsimTrue :
      (kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) true =
        (((Fintype.card (F n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hsim, Cslib.Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]
    simp only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  have hsimSucc :
      Game.succProbability (kos15SenderSimGame m κ F (kos15NoPadSimDistAdv m κ F) n) =
        (Fintype.card (F n) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hsimTrue
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hsimSucc]

/-- Malicious-sender input-recovery distinguisher querying `χ j = if j.val = j₀ n then 1 else 0`
and checking `v.xCheck = target n` (original; indexing `j₀ : ℕ → ℕ` allows schedules with
`m 0 = 0`). -/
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
    (j₀ : ℕ → ℕ) (target : ∀ n, F n) (x : ∀ n, Fin (m n) → F n)
    {n : ℕ} (hj₀ : j₀ n < m n) :
    kos15NoPadSenderRealGame m κ F x (kos15NoPadInputSepAdv m κ F j₀ target) n =
      PMF.pure (decide (x n ⟨j₀ n, hj₀⟩ = target n)) := by
  let j₀Fin : Fin (m n) := ⟨j₀ n, hj₀⟩
  have hlin : kos15LinComb (fun j : Fin (m n) => if j.val = j₀ n then (1 : F n) else 0)
      (Fin.snoc (x n) 0) = x n j₀Fin := by
    simp only [kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc, zero_add]
    rw [Finset.sum_eq_single j₀Fin
      (fun j _ hj => by
        have hne : j.val ≠ j₀ n := fun h => hj (Fin.ext h)
        simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [j₀Fin]
  simp only [kos15NoPadSenderRealGame, kos15NoPadInputSepAdv, ProbComp.eval_pure, PMF.pure_bind]
  change ((PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind fun T =>
    PMF.pure (⟨kos15SenderMatrix (fun _ => false) T (fun i => T i + Fin.snoc (x n) 0),
      kos15LinComb (fun j : Fin (m n) => if j.val = j₀ n then 1 else 0) (Fin.snoc (x n) 0),
      kos15CheckTags (fun j : Fin (m n) => if j.val = j₀ n then 1 else 0) T⟩ :
      KOS15SenderView (m n) (κ n) (F n))).bind
    (fun view => PMF.pure (decide (view.xCheck = target n))) = _
  rw [PMF.bind_bind]
  simp only [j₀Fin, PMF.pure_bind, hlin]
  trans (PMF.uniformOfFintype (Fin (κ n) → Fin (m n + 1) → F n)).bind
      (fun _ => PMF.pure (decide (x n ⟨j₀ n, hj₀⟩ = target n)))
  · refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun _ => ?_)
    exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)
  · exact PMF.bind_const _ _

/-- **Exact advantage-`1` input separation without padding:** whenever `j₀ n < m n`,
`target n = x₀ n ⟨j₀ n, hj₀⟩`, and `x₀ n ⟨j₀ n, hj₀⟩ ≠ x₁ n ⟨j₀ n, hj₀⟩`,
`kos15NoPadInputSepAdv` separates `kos15NoPadSenderRealGame x₀` and `kos15NoPadSenderRealGame x₁`
with exact advantage `1` (original). -/
theorem advantage_kos15NoPadSenderRealGame_eq_one (m κ : ℕ → ℕ) (F : ℕ → Type)
    [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (j₀ : ℕ → ℕ) (target : ∀ n, F n) (x₀ x₁ : ∀ n, Fin (m n) → F n)
    {n : ℕ} (hj₀ : j₀ n < m n) (htarget : target n = x₀ n ⟨j₀ n, hj₀⟩)
    (hne : x₀ n ⟨j₀ n, hj₀⟩ ≠ x₁ n ⟨j₀ n, hj₀⟩) :
    Game.advantage
      (kos15NoPadSenderRealGame m κ F x₀ (kos15NoPadInputSepAdv m κ F j₀ target) n)
      (kos15NoPadSenderRealGame m κ F x₁ (kos15NoPadInputSepAdv m κ F j₀ target) n) = 1 := by
  rw [eval_kos15NoPadInputSep j₀ target x₀ hj₀, eval_kos15NoPadInputSep j₀ target x₁ hj₀, htarget]
  simp only [decide_true, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

end MaliciousSender

end Cslib.Crypto.Protocols.MPC
