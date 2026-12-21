/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.PRG.PolarizingWalk
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.BranchingProgram.FourierGrowth
import CslibFrontier.Probability.SmallBias.Fooling
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarizing Random Walk PRGs for Unknown-Order Permutation & Width-2 ROBPs

Step-level instantiation of the polarizing random walk framework
(`CslibFrontier.Probability.PRG.PolarizingWalk`, after [ChattopadhyayHatamiHosseiniLovett2019],
*Theory of Computing* 15(10), 2019) with the Alon–Goldreich–Håstad–Peralta powering small-bias
spaces (`CslibFrontier.Probability.SmallBias.Powering`, [AlonGoldreichHastadPeralta1992]) and the
unknown-order ROBP Fourier `ℓ₁` growth theorems
(`CslibFrontier.Computability.BranchingProgram.FourierGrowth`, after
[ReingoldSteinkeVadhan2013], *APPROX/RANDOM* 2013, LNCS 8096; and
`CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG`, [ForbesKelley2018]). No
`register_result` source-locator check is claimed here.

## Constructions, seed lengths, and comparison

* **Explicit parameter schedule (`polarizingSteps`, `polarizingHalfBits`, `polarizingSeedLen`,
  `polarizingPoweringGen`):**
  For output length `n`, Fourier `ℓ₁` parameters `B ≥ 0`, `t ≥ 1`, and error `ε > 0`:
  - `m = polarizingSteps n t ε = ⌈64 * t² * log (max 1 (2n / ε))⌉₊ + 1` steps;
  - `k = polarizingHalfBits n B t ε` half-bits per `Powering` step (`2k` bits per step, with
    `polarizingHalfBits_ne_zero` enabling direct instantiation via `exists_field_card_eq_two_pow`
    or `BinaryField.equivBits`);
  - total seed length `polarizingSeedLen n B t ε = m * (2 * k)` bits, satisfying
    `O(t² · log(n / ε) · log(n · t · (B + 1) / ε))` (`polarizingSeedLen_le`).

  **Seed-length deviation from [ChattopadhyayHatamiHosseiniLovett2019]:** Because each step draws
  a full-length AGHP small-bias sample (`SmallBias.Powering`), `polarizingSeedLen` achieves
  `O(t² · log(n / ε) · log(n · t · (B + 1) / ε))`, which is **weaker** than the sharper
  `O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of
  [ChattopadhyayHatamiHosseiniLovett2019] obtained via truncated/almost-`k`-wise fractional PRGs;
  that sharper seed-length objective is tracked in
  [#12049](https://github.com/cslib-community/cslib-frontier/issues/12049).
* **Unknown-order permutation width-`w` ROBPs (`polarizingPRGOfField_fools_permROBP`,
  `polarizingSeedLen_permROBP_le`):**
  Fools EVERY width-`w` permutation ROBP (`ReadOnceProgram.IsPermutation`) under EVERY coordinate
  permutation `π : Equiv.Perm (Fin n)` within error `ε`, with seed length
  `O(w⁴ · log(n / ε) · log(n · w / ε))` bits — strictly independent of variable order `π`,
  complementing the known-order BRRY/KNP generator in `CslibFrontier.Crypto.Primitives.PRG.BRRY`.
  Compared with the library's unknown-order general width-`w` generator
  (`ForbesKelleyPRG.fkGen_fools_evalPerm` / `exists_forbesKelleyPRG_logBound`, seed
  `O(log(n + w + 1 / ε) · log² n)`), the polarizing PRG wins in the regime of constant `w` with
  `w⁴ · log(n / ε) ≪ log² n` (when `ε` is not too tiny, saving up to a `log n` factor).
* **Unknown-order general width-2 ROBPs (`polarizingPRGOfField_fools_widthTwoROBP`,
  `polarizingSeedLen_widthTwo_le`):**
  Fools EVERY width-`≤ 2` ROBP under EVERY coordinate permutation `π` within error `ε`, with seed
  length `O(log²(n / ε))` bits (reusing `ForbesKelleyPRG.fourierLevelL1_evalPerm_bitVal_le_one`
  through `FourierGrowth.fourierL1_restrict_widthTwoROBP_le`).
  *(Note: `ForbesKelleyPRG.lean` already obtains `O(log(n / ε))` seed length for width-2 ROBPs via
  a single small-bias sample; `polarizingPRGOfField_fools_widthTwoROBP` is an explicit
  instantiation showcasing the general polarizing-walk framework rather than improving the width-2
  seed.)*

## Main definitions

* `Cslib.Crypto.PRG.IsUnknownOrderPermROBPTest`,
  `Cslib.Crypto.PRG.IsUnknownOrderReadOnceTest`: unknown-order permutation and general width-`w`
  ROBP test classes.
* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSteps`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingHalfBits`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingBitGen`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPoweringGen`: parameter schedule and concrete
  algebraic `Powering`-backed bit-string polarizing walk generator.

## Main results

* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen_le`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen_permROBP_le`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen_widthTwo_le`: explicit seed-length upper
  bounds.
* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRGOfField_fools_boundedFourierL1`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRGOfField_fools_permROBP`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRGOfField_fools_widthTwoROBP`: concrete algebraic
  (`polarizingPoweringGen`) fooling and `Generator.Secure` theorems parametrized by an additive
  finite-field bit encoding `bits : F ≃+ BitString (polarizingHalfBits ...)`.

## Scope note on model boundary and regularity

* **Distributional / algebraic model boundary:** Matching
  `CslibFrontier.Probability.SmallBias.Powering`,
  `CslibFrontier.Crypto.Primitives.PRG.BRRY`, and
  `CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG`, `polarizingPoweringGen` is an
  algebraic sample-space generator parametrized by an additive finite-field bit encoding `bits`
  and real-valued walk coordinates `Fin n → ℝ` (`roundSign` compares real numbers against `0`).
  All theorems in this file are distributional fooling and `Generator.Secure` bounds and make no
  claim about uniform `MultiTapeTM` evaluation complexity (explicit binary-field arithmetic and
  fixed-point walk discretization).
* **Why permutation rather than general regular ROBPs:** As formalized in
  `CslibFrontier.Computability.BranchingProgram.FourierGrowth.exists_regular_not_isRegular_mask`,
  general regular ROBPs are not closed under coordinate restrictions, whereas permutation ROBPs
  and general width-2 ROBPs are.

## References

* [E. Chattopadhyay, P. Hatami, K. Hosseini, S. Lovett, *Pseudorandom Generators from Polarizing
  Random Walks*, Theory of Computing 15(10), 2019][ChattopadhyayHatamiHosseiniLovett2019]
* [O. Reingold, T. Steinke, S. Vadhan, *Pseudorandomness for Regular Branching Programs via
  Fourier Analysis*, APPROX/RANDOM 2013, LNCS 8096][ReingoldSteinkeVadhan2013]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [M. A. Forbes and Z. Kelley, *Pseudorandom Generators for Read-Once Branching Programs, in Any
  Order*, FOCS 2018][ForbesKelley2018]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.BitString Cslib.BranchingPrograms Cslib.Probability
open Cslib.Probability.PolarizingWalk Finset
open scoped BigOperators NNReal

/-! ### Section 1: Admissible unknown-order ROBP test classes -/

/-- Tests on `BitString L` computed by width-`w` permutation read-once branching programs under
an arbitrary unknown coordinate order `π : Equiv.Perm (Fin L)`. -/
@[expose] def IsUnknownOrderPermROBPTest {L : ℕ} (w : ℕ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ (P : ReadOnceProgram L (Fin w) Bool) (π : Equiv.Perm (Fin L)),
    P.IsPermutation ∧ adversary = fun x => PMF.pure (P.evalPerm π x)

/-- Tests on `BitString L` computed by read-once branching programs of width `w` under an
arbitrary unknown coordinate order `π : Equiv.Perm (Fin L)`. -/
@[expose] def IsUnknownOrderReadOnceTest {L : ℕ} (w : ℕ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ (P : ReadOnceProgram L (Fin w) Bool) (π : Equiv.Perm (Fin L)),
    adversary = fun x => PMF.pure (P.evalPerm π x)

/-- Non-vacuity witness for the admitted unknown-order test classes: the width-2 parity ROBP
under any permutation `π` lies in both `IsUnknownOrderPermROBPTest 2` and
`IsUnknownOrderReadOnceTest 2`, and genuinely depends on its input when `1 ≤ L`. -/
private example {L : ℕ} (hL : 1 ≤ L) (π : Equiv.Perm (Fin L)) :
    let P : ReadOnceProgram L (Fin 2) Bool :=
      { start := 0
        step := fun _ s b => if b then 1 - s else s
        accept := fun s => s == 1 }
    IsUnknownOrderPermROBPTest 2 (fun x => PMF.pure (P.evalPerm π x)) ∧
      IsUnknownOrderReadOnceTest 2 (fun x => PMF.pure (P.evalPerm π x)) ∧
      P.evalPerm π (fun _ => false) ≠ P.evalPerm π (fun i => decide (i = π ⟨0, hL⟩)) := by
  intro P
  have hfold {k} {s : Fin 2} : Fin.foldl k (fun s _ => s) s = s :=
    Nat.rec (Fin.foldl_zero ..) (fun _ ih => (Fin.foldl_succ ..).trans ih) k
  refine ⟨⟨P, π, fun _ => Bool.rec Function.bijective_id
    (Function.Involutive.bijective fun v => by fin_cases v <;> rfl), rfl⟩, ⟨P, π, rfl⟩, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  simp [ReadOnceProgram.evalPerm, ReadOnceProgram.eval, ReadOnceProgram.finalState, P,
    Fin.foldl_succ, show (⟨0, hL⟩ : Fin (m + 1)) = 0 from rfl, Fin.succ_ne_zero, hfold]

namespace UnknownOrderROBP

/-! ### Section 2: Explicit parameter schedule and bit-string packaging -/

/-- Number of polarizing walk steps for length `n`, Fourier growth base `t ≥ 1`, and error
`ε > 0`: `⌈64 * t² * log (max 1 (2n / ε))⌉₊ + 1`. -/
@[expose] noncomputable def polarizingSteps (n : ℕ) (t ε : ℝ) : ℕ :=
  Nat.ceil (64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε))) + 1

/-- Half the seed length per `Powering` small-bias step for length `n`, Fourier parameters `B, t`,
and error `ε > 0`. -/
@[expose] noncomputable def polarizingHalfBits (n : ℕ) (B t ε : ℝ) : ℕ :=
  Nat.clog 2
    (max 2
      (Nat.ceil
        (max (32 * (n : ℝ) * t)
          (2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε))))

/-- Total seed bit length of the `Powering`-backed polarizing random walk PRG:
`polarizingSteps n t ε * (2 * polarizingHalfBits n B t ε)`. -/
@[expose] noncomputable def polarizingSeedLen (n : ℕ) (B t ε : ℝ) : ℕ :=
  polarizingSteps n t ε * (2 * polarizingHalfBits n B t ε)

/-- Bit-string packaged polarizing random walk generator from `m * s` seed bits to `n` output
bits via `blocksEquiv`. -/
@[expose] noncomputable def polarizingBitGen {n m s : ℕ} (α : ℝ)
    (stepGen : Fin m → BitString s → BitString n) :
    Generator (BitString (m * s)) (BitString n) :=
  ⟨fun seed => polarizingWalk α stepGen (blocksEquiv seed)⟩

/-- Concrete algebraic `Powering`-backed polarizing random walk generator from
`polarizingSeedLen n B t ε` seed bits to `n` output bits, parametrized by an additive finite-field
bit encoding `bits : F ≃+ BitString (polarizingHalfBits n B t ε)`.

Matching `Powering.powering` and `ForbesKelleyPRG.fkGen`, this is an algebraic sample-space
construction parametrized by `bits`; theorems about it are distributional PRG bounds and make no
claim about uniform `MultiTapeTM` evaluation complexity. -/
@[expose] noncomputable def polarizingPoweringGen {F : Type*} [Field F]
    (n : ℕ) (B t ε : ℝ) (bits : F ≃+ BitString (polarizingHalfBits n B t ε)) :
    Generator (BitString (polarizingSeedLen n B t ε)) (BitString n) :=
  polarizingBitGen (1 / (2 * t)) fun _ => poweringBits bits n

private theorem polarizingSteps_ge {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) ≤ (polarizingSteps n t ε : ℝ) := by
  have hlog := Real.log_le_log (div_pos (by cast_linarith) hε) (le_max_right 1 (2 * (n : ℝ) / ε))
  have hceil := Nat.le_ceil (64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε)))
  simp only [polarizingSteps]; cast_nlinarith [sq_nonneg t]

/-- `polarizingHalfBits n B t ε` is always nonzero, enabling direct instantiation of
`polarizingPoweringGen` via `exists_field_card_eq_two_pow` or `BinaryField.equivBits`. -/
theorem polarizingHalfBits_ne_zero (n : ℕ) (B t ε : ℝ) :
    polarizingHalfBits n B t ε ≠ 0 :=
  Nat.ne_of_gt (Nat.clog_pos one_lt_two (le_max_left 2 _))

private theorem bias_powering_le_polarizing (n : ℕ) {B t ε : ℝ}
    (hB : 0 ≤ B) (ht : 1 ≤ t) (hε : 0 < ε) :
    ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ polarizingHalfBits n B t ε ≤ (1 / (2 * t)) / 16 ∧
      ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ polarizingHalfBits n B t ε ≤
        ε / (2 * (polarizingSteps n t ε : ℝ) * (B + 1)) := by
  have hpow_nat : Nat.ceil (max (32 * (n : ℝ) * t)
      (2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε)) ≤
      2 ^ polarizingHalfBits n B t ε :=
    (le_max_right 2 _).trans (Nat.le_pow_clog one_lt_two _)
  have hpow : max (32 * (n : ℝ) * t) (2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε) ≤
      (2 : ℝ) ^ polarizingHalfBits n B t ε :=
    (Nat.le_ceil _).trans (by exact_mod_cast hpow_nat)
  have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.sub_le n 1)
  have hm : (0 : ℝ) < polarizingSteps n t ε := Nat.cast_pos.2 (Nat.succ_pos _)
  refine ⟨?_, ?_⟩
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(le_max_left _ _).trans hpow]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(div_le_iff₀ hε).1 ((le_max_right _ _).trans hpow),
      mul_pos hm (by linarith : (0 : ℝ) < B + 1)]

private lemma map_uniformOfFintype_polarizingBitGen {n m s : ℕ} (α : ℝ)
    (stepGen : Fin m → BitString s → BitString n) :
    (PMF.uniformOfFintype (BitString (m * s))).map (polarizingBitGen α stepGen) =
      (PMF.uniformOfFintype (Fin m → BitString s)).map (polarizingWalk α stepGen) := by
  relabel_uniform (blocksEquiv : BitString (m * s) ≃ (Fin m → BitString s))

/-! ### Section 3: Explicit seed-length upper bounds -/

private lemma clog_two_le_add_mul {x c d K : ℕ} (hx : x ≤ 2 ^ c * K ^ d) :
    Nat.clog 2 x ≤ c + d * Nat.clog 2 K := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add, mul_comm d, pow_mul]
  exact hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two K) d))

/-- Upper bound on the step count:
`polarizingSteps n t ε ≤ 64 * t² * log (max 1 (2n / ε)) + 2`. -/
theorem polarizingSteps_le (n : ℕ) (t ε : ℝ) :
    (polarizingSteps n t ε : ℝ) ≤
      64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε)) + 2 := by
  have hlt := Nat.ceil_lt_add_one (mul_nonneg (by positivity : (0 : ℝ) ≤ 64 * t ^ 2)
    (Real.log_nonneg (le_max_left 1 (2 * (n : ℝ) / ε))))
  simp only [polarizingSteps]; cast_linarith

/-- Explicit seed-length upper bound for the abstract `Powering`-backed polarizing PRG:
for `1 ≤ n`, `0 ≤ B`, `1 ≤ t`, `0 < ε ≤ 1`,
`polarizingSeedLen n B t ε = O(t² * log (n / ε) * log (n * t * (B + 1) / ε))`. -/
theorem polarizingSeedLen_le {n : ℕ} (hn : 1 ≤ n) {B t ε : ℝ}
    (hB : 0 ≤ B) (ht : 1 ≤ t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (polarizingSeedLen n B t ε : ℝ) ≤
      (64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (18 + 4 * (Nat.clog 2
          (max 2 (n * Nat.ceil t * Nat.ceil (B + 1) * (Nat.ceil (1 / ε) + 1))) : ℝ)) := by
  have h2ne : 1 ≤ 2 * (n : ℝ) / ε := (one_le_div hε0).2 (by cast_linarith)
  have hsteps : (polarizingSteps n t ε : ℝ) ≤ 64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) + 2 := by
    simpa only [max_eq_right h2ne] using polarizingSteps_le n t ε
  have hm_lin : (polarizingSteps n t ε : ℝ) ≤ 64 * t ^ 2 * (2 * (n : ℝ) / ε) := by
    nlinarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h2ne), sq_nonneg t]
  set K : ℕ := max 2 (n * Nat.ceil t * Nat.ceil (B + 1) * (Nat.ceil (1 / ε) + 1))
  set u : ℝ := (n : ℝ) * t / ε
  have huB : u * (B + 1) ≤ K :=
    calc u * (B + 1) = (n : ℝ) * t * (B + 1) * (1 / ε) := by ring
      _ ≤ (n : ℝ) * Nat.ceil t * Nat.ceil (B + 1) * (Nat.ceil (1 / ε) + 1) := by
          gcongr <;> [exact Nat.le_ceil _; exact Nat.le_ceil _; linarith [Nat.le_ceil (1 / ε)]]
      _ ≤ K := by exact_mod_cast le_max_right 2 _
  have hK2 : 2 ≤ K := le_max_left 2 _
  have huK : u ≤ K := (le_mul_of_one_le_right (by positivity) (by linarith)).trans huB
  have hhalf : polarizingHalfBits n B t ε ≤ 9 + 2 * Nat.clog 2 K := by
    refine clog_two_le_add_mul (max_le (by nlinarith) (Nat.ceil_le.2 ?_))
    push_cast
    have hnt : (n : ℝ) * t ≤ u := (le_div_iff₀ hε0).2 (mul_le_of_le_one_right (by positivity) hε1)
    refine max_le (by cast_nlinarith) ?_
    calc 2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε
        ≤ 2 * (n : ℝ) * (64 * t ^ 2 * (2 * (n : ℝ) / ε)) * (B + 1) / ε := by gcongr
      _ = 256 * (u * (u * (B + 1))) := by ring
      _ ≤ 256 * ((K : ℝ) * K) := by gcongr
      _ ≤ 512 * (K : ℝ) ^ 2 := by nlinarith [sq_nonneg (K : ℝ)]
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / ε) := Real.log_nonneg h2ne
  simpa only [polarizingSeedLen, Nat.cast_mul, Nat.cast_ofNat] using
    mul_le_mul hsteps
      (by cast_linarith : (2 * polarizingHalfBits n B t ε : ℝ) ≤ 18 + 4 * Nat.clog 2 K)
      (by positivity) (by positivity)

/-- Explicit `O(w⁴ * log (n / ε) * log (n * w / ε))` seed-length bound for unknown-order
width-`w` permutation ROBPs (`1 ≤ n`, `1 ≤ w`, `0 < ε ≤ 1`). -/
theorem polarizingSeedLen_permROBP_le {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (polarizingSeedLen n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε : ℝ) ≤
      (64 * (w : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (22 + 8 * (Nat.clog 2 (max 2 (n * w * (Nat.ceil (1 / ε) + 1))) : ℝ)) := by
  set t : ℝ := max 1 ((w : ℝ) ^ 2 / 4)
  set M : ℕ := max 2 (n * w * (Nat.ceil (1 / ε) + 1))
  have ht_le : t ≤ (w : ℝ) ^ 2 := max_le (by cast_nlinarith) (by cast_nlinarith)
  have hceil_t : Nat.ceil t ≤ w * w := Nat.ceil_le.2 (ht_le.trans_eq (by rw [sq, Nat.cast_mul]))
  have hM_ge : n * w * (Nat.ceil (1 / ε) + 1) ≤ M := le_max_right 2 _
  have hwM : w ≤ M :=
    (Nat.le_mul_of_pos_left w hn).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hM_ge)
  have hclog : Nat.clog 2
      (max 2 (n * Nat.ceil t * Nat.ceil ((1 : ℝ) + 1) * (Nat.ceil (1 / ε) + 1))) ≤
      1 + 2 * Nat.clog 2 M := by
    refine clog_two_le_add_mul (max_le (by nlinarith [(le_max_left 2 _ : 2 ≤ M)]) ?_)
    rw [show Nat.ceil ((1 : ℝ) + 1) = 2 by norm_num, pow_one, sq]
    calc n * Nat.ceil t * 2 * (Nat.ceil (1 / ε) + 1)
        ≤ n * (w * w) * 2 * (Nat.ceil (1 / ε) + 1) := by gcongr
      _ = 2 * ((n * w * (Nat.ceil (1 / ε) + 1)) * w) := by ring
      _ ≤ 2 * (M * M) := by gcongr
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / ε) :=
    Real.log_nonneg ((one_le_div hε0).2 (by cast_linarith))
  have ht2 : t ^ 2 ≤ (w : ℝ) ^ 4 := by nlinarith [le_max_left 1 ((w : ℝ) ^ 2 / 4)]
  exact (polarizingSeedLen_le hn zero_le_one (le_max_left 1 _) hε0 hε1).trans
    (mul_le_mul (by gcongr) (by cast_linarith) (by positivity) (by positivity))

/-- Explicit `O(log² (n / ε))` seed-length bound for unknown-order width-2 ROBPs
(`1 ≤ n`, `0 < ε ≤ 1`). -/
theorem polarizingSeedLen_widthTwo_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (polarizingSeedLen n 1 1 ε : ℝ) ≤
      (64 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (22 + 4 * (Nat.clog 2 (max 2 (n * (Nat.ceil (1 / ε) + 1))) : ℝ)) := by
  set M : ℕ := max 2 (n * (Nat.ceil (1 / ε) + 1))
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hclog : Nat.clog 2
      (max 2 (n * Nat.ceil (1 : ℝ) * Nat.ceil ((1 : ℝ) + 1) * (Nat.ceil (1 / ε) + 1))) ≤
      1 + 1 * Nat.clog 2 M := by
    refine clog_two_le_add_mul (max_le (by simp only [pow_one]; omega) ?_)
    rw [show Nat.ceil (1 : ℝ) = 1 by norm_num, show Nat.ceil ((1 : ℝ) + 1) = 2 by norm_num,
      pow_one, pow_one, mul_one, mul_comm n 2, mul_assoc]
    exact Nat.mul_le_mul_left 2 (le_max_right 2 _)
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / ε) :=
    Real.log_nonneg ((one_le_div hε0).2 (by cast_linarith))
  have hbase := polarizingSeedLen_le hn zero_le_one le_rfl hε0 hε1
  simp only [one_pow, mul_one] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left (by cast_linarith) (by positivity))

/-! ### Section 4: Concrete `Powering`-backed Polarizing PRG theorems -/

/-- **Concrete algebraic `Powering`-backed polarizing random walk PRG** (step after
[ChattopadhyayHatamiHosseiniLovett2019]): given any finite field `F` with additive bit encoding
`bits : F ≃+ BitString (polarizingHalfBits n B t ε)`, the explicit generator
`polarizingPoweringGen n B t ε bits` (mapping `polarizingSeedLen n B t ε` bits to `n` bits)
`ε`-fools every `|f| ≤ 1` whose coordinate restrictions `f ∘ ρ.fill` satisfy
`L_{1, k} ≤ B * t ^ k` (`k ≥ 1`).

**Seed-length & model-boundary note:** Because each step draws a full-length AGHP small-bias sample
(`SmallBias.Powering`), `polarizingSeedLen` achieves
`O(t² · log(n / ε) · log(n · t · (B + 1) / ε))` (`polarizingSeedLen_le`), which is weaker than
the sharper `O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of
[ChattopadhyayHatamiHosseiniLovett2019] via truncated/almost-`k`-wise fractional PRGs (tracked in
[#12049](https://github.com/cslib-community/cslib-frontier/issues/12049)). Matching
`Powering.powering`, `BRRY`, and `ForbesKelleyPRG.fkGen`, this is a distributional fooling bound on
an algebraic generator and makes no claim about uniform `MultiTapeTM` evaluation complexity. -/
theorem polarizingPRGOfField_fools_boundedFourierL1 {F : Type*} [Field F]
    (n : ℕ) {B t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n B t ε)) :
    ∀ {f : BitString n → ℝ},
      (∀ x, |f x| ≤ 1) →
      (∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
        fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) →
      Fools ((PMF.uniformOfFintype _).map (polarizingPoweringGen n B t ε bits)) ε f := by
  intro f hf hL1
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Fools,
      show ∀ x : BitString 0, f x = f Fin.elim0 from fun x => congrArg f (Subsingleton.elim _ _),
      ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, Fintype.expect_const, sub_self,
      abs_zero, hε.le]
  · have hB : 0 ≤ B :=
      nonneg_of_mul_nonneg_left
        ((fourierLevelL1_nonneg _ 1).trans (pow_one t ▸ hL1 PartialAssignment.empty 1 le_rfl))
        (by linarith)
    have hbounds := bias_powering_le_polarizing n hB ht hε
    rw [show (PMF.uniformOfFintype _).map (polarizingPoweringGen n B t ε bits) =
        (PMF.uniformOfFintype _).map
          (polarizingWalk (1 / (2 * t)) fun _ => poweringBits bits n) from
      map_uniformOfFintype_polarizingBitGen _ _]
    exact fools_polarizingWalk_of_isSmallBias (Nat.pos_of_ne_zero hn) (Nat.le_add_left 1 _) hf ht hε
      (polarizingSteps_ge (Nat.pos_of_ne_zero hn) t hε) hbounds.1 hbounds.2 _
      (fun _ => isSmallBias_poweringBits bits n) hL1

/-- **Concrete algebraic unknown-order permutation ROBP polarizing PRG** (step after
[ChattopadhyayHatamiHosseiniLovett2019] and [ReingoldSteinkeVadhan2013]): given any additive
finite-field bit encoding
`bits : F ≃+ BitString (polarizingHalfBits n 1 (max 1 (w² / 4)) ε)`, the concrete generator
`polarizingPoweringGen n 1 (max 1 (w² / 4)) ε bits` (seed length
`O(w⁴ · log(n / ε) · log(n · w / ε))` by `polarizingSeedLen_permROBP_le`, with the sharper
[ChattopadhyayHatamiHosseiniLovett2019] seed bound tracked in
[#12049](https://github.com/cslib-community/cslib-frontier/issues/12049)) simultaneously `ε`-fools
EVERY width-`w` permutation read-once branching program under EVERY unknown coordinate permutation
`π : Equiv.Perm (Fin n)` (both in `Fools` and `Generator.Secure` form).

**Model-boundary note:** matching `Powering.powering`, `BRRY`, and `ForbesKelleyPRG.fkGen`, this is
a distributional PRG security bound on an algebraic generator parametrized by `bits` and makes no
claim about uniform `MultiTapeTM` evaluation complexity. -/
theorem polarizingPRGOfField_fools_permROBP {F : Type*} [Field F]
    (n w : ℕ) {ε : ℝ} (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε)) :
    let G := polarizingPoweringGen n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε bits
    (∀ (P : ReadOnceProgram n (Fin w) Bool) (π : Equiv.Perm (Fin n)),
      P.IsPermutation →
      Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x))) ∧
    G.Secure (IsUnknownOrderPermROBPTest w) ⟨ε, hε.le⟩ := by
  intro G
  have hfools (P : ReadOnceProgram n (Fin w) Bool) (π : Equiv.Perm (Fin n))
      (hperm : P.IsPermutation) :
      Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x)) :=
    polarizingPRGOfField_fools_boundedFourierL1 n (B := 1) (t := max 1 ((w : ℝ) ^ 2 / 4))
      (le_max_left 1 _) hε bits (fun x => by cases P.evalPerm π x <;> simp [bitVal]) fun ρ k _ => by
        rw [one_mul]
        exact (fourierL1_restrict_permROBP_le_quarter hperm π ρ k).trans
          (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) k)
  refine ⟨hfools, ?_⟩
  rintro _ ⟨P, π, hperm, rfl⟩
  exact (advantage_pure_le_iff_fools G (P.evalPerm π) ε).2 (hfools P π hperm)

private theorem polarizingPRGOfField_fools_widthTwo_aux {F : Type*} [Field F]
    (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n 1 1 ε))
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ 2)
    (P : ReadOnceProgram n State Bool) (π : Equiv.Perm (Fin n)) :
    Fools ((PMF.uniformOfFintype _).map (polarizingPoweringGen n 1 1 ε bits)) ε
      (fun x => bitVal ℝ (P.evalPerm π x)) :=
  polarizingPRGOfField_fools_boundedFourierL1 n (B := 1) (t := 1) le_rfl hε bits
    (fun x => by cases P.evalPerm π x <;> simp [bitVal]) fun ρ k hk => by
      rw [one_pow, mul_one]
      exact fourierL1_restrict_widthTwoROBP_le hState P π ρ hk

/-- **Concrete algebraic unknown-order general width-2 ROBP polarizing PRG** (step after
[ChattopadhyayHatamiHosseiniLovett2019] and [ForbesKelley2018]): given any additive finite-field
bit encoding `bits : F ≃+ BitString (polarizingHalfBits n 1 1 ε)`, the concrete generator
`polarizingPoweringGen n 1 1 ε bits` (seed length `O(log²(n / ε))` by
`polarizingSeedLen_widthTwo_le`) `ε`-fools EVERY width-`≤ 2` read-once branching program under
EVERY unknown coordinate permutation `π` (reusing
`ForbesKelleyPRG.fourierLevelL1_evalPerm_bitVal_le_one` through
`FourierGrowth.fourierL1_restrict_widthTwoROBP_le`).

**Model-boundary & comparison note:** `ForbesKelleyPRG.lean` already achieves `O(log(n / ε))` seed
length for width-2 ROBPs via a single small-bias sample (`exists_widthTwoPRG_fools_evalPerm`);
this theorem is a concrete instantiation of the polarizing-walk framework rather than an
improvement on width-2 seed length, and matching `Powering.powering`, `BRRY`, and
`ForbesKelleyPRG.fkGen`, it is a distributional PRG security bound making no claim about uniform
`MultiTapeTM` evaluation complexity. -/
theorem polarizingPRGOfField_fools_widthTwoROBP {F : Type*} [Field F]
    (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n 1 1 ε)) :
    let G := polarizingPoweringGen n 1 1 ε bits
    (∀ {State : Type*} [Fintype State], Fintype.card State ≤ 2 →
      ∀ (P : ReadOnceProgram n State Bool) (π : Equiv.Perm (Fin n)),
        Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x))) ∧
    G.Secure (IsUnknownOrderReadOnceTest 2) ⟨ε, hε.le⟩ := by
  intro G
  refine ⟨fun hState P π => polarizingPRGOfField_fools_widthTwo_aux n hε bits hState P π, ?_⟩
  rintro _ ⟨P, π, rfl⟩
  exact (advantage_pure_le_iff_fools G (P.evalPerm π) ε).2
    (polarizingPRGOfField_fools_widthTwo_aux n hε bits (by simp) P π)

end UnknownOrderROBP

end Cslib.Crypto.PRG
