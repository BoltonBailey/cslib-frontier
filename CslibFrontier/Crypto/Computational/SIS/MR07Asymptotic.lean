/-
Copyright (c) 2026 Mayank Rathee, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Micciancio–Regev Worst-Case to Average-Case Reduction (`SIVP` ⇒ `ℓ₂`-SIS ⇒ Ajtai)

This module closes the asymptotic worst-case-to-average-case reduction chain of
[MicciancioRegev2007] (§5.3, Corollary 5.13 and the `SIVP_γ` branch of Theorem 5.16, p. 25)
on top of the finite-parameter strict-PPT reduction `mr07GIVPReduction` in
`CslibFrontier.Crypto.Computational.SIS.MR07Reduction`, the smoothing-parameter bound
`ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum` ([MicciancioRegev2007], Lemma 3.3,
pp. 11–12), and Ajtai's hash-function reduction `SIS.collisionResistantForOn_ajtaiWordHash`
([GoldreichGoldwasserHalevi1996], Theorem 2, pp. 4–5):

1. **Asymptotic `GIVP` reduction (`mr07GIVPReduction_solves_givp_frequently`):** step toward
   [MicciancioRegev2007], Corollary 5.13 (§5.3, p. 25; lifting `mr07Eps` to arbitrary negligible
   `ε(n)` remains open under tracking issue #6861). Any uniform strict-PPT `ℓ₂`-SIS solver `F`
   with non-negligible `sisEll2Advantage` yields an explicit exponent `c : ℕ` such that the
   strict-PPT program `mr07GIVPReduction P c F` solves `GIVP^{η_{mr07Eps}}_{8 β √n}` on every
   full-rank `P.n κ × P.n κ` integer lattice basis with probability at least
   `1 - (1 / 4) * 2 ^ (-κ)` for infinitely many `κ`.
2. **Asymptotic `SIVP` reduction (`mr07GIVPReduction_solves_sivp_frequently`):** combining
   `mr07GIVPReduction_solves_givp_frequently` with Lemma 3.3 and the polynomial bounds on
   `P.n, P.m, P.β` from `MR07ParamPolyTime P`, `mr07GIVPReduction P c F` solves worst-case
   `SIVP_{γ κ}` with probability at least `1 - (1 / 4) * 2 ^ (-κ)` for infinitely many `κ`
   whenever `γ κ = ω(√(log (κ + 2)) · P.β κ · √(P.n κ))`
   ([MicciancioRegev2007], Lemma 3.3 and Theorem 5.16, `SIVP_γ` branch, p. 25).
3. **Worst-case hardness to `SISEll2` and Ajtai collision resistance:** under
   `WorstCaseSIVPHard P.n γ`, we obtain `SISEll2 P` (`SISEll2_of_worstCaseSIVPHard`) and
   `CollisionResistantForOn` for `ajtaiWordHash P`
   (`collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard`).
4. **Concrete `Õ(n)` Ajtai parameter family (`mr07AjtaiParams`):** setting `n κ = κ + 1`,
   `m κ = 16 * n * (Nat.clog 2 n + 2)`, `β κ = Nat.sqrt m + 1`, and `q κ = 16 * n * m` satisfies
   `MR07ParamPolyTime`, the MR07 modulus bound `64 * n² * m * β² ≤ q²`, `√m ≤ β`, strict
   compression `q^n < 2^m`, and `√(log (κ + 2)) · β · √n ≤ 18 · n · log (n + 2)`
   (`mr07AjtaiParams_smoothing_bound`), yielding collision resistance of
   `ajtaiWordHash mr07AjtaiParams` from worst-case `SIVP_γ` for any `γ(n) = ω(n log n)`
   (`collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams`).

## Main definitions

* `Cslib.Crypto.SIS.MR07.IncGDDBasisInput`, `Cslib.Crypto.SIS.MR07.IncGDDBasisInput.enc`:
  structured worst-case `IncGDD` input `(secParam, basisB, basisS, target, rSq)` without internal
  reduction schedules.
* `Cslib.Crypto.SIS.MR07.WorstCaseSIVPHard`: infinitely-often worst-case hardness of `SIVP_γ` on
  full-rank integer lattice bases against uniform strict-PPT algorithms.
* `Cslib.Crypto.SIS.MR07.mr07AjtaiParams`: concrete `Õ(n)` polytime compressing SIS parameter
  family.

## Main results

* `Cslib.Crypto.SIS.MR07.sisEll2_of_no_ppt_incGDDSolver`: asymptotic `SISEll2 P` reduction step
  from worst-case `IncGDD^{η_ε}_{β √n, g}` hardness on full-rank integer bases (step toward
  [MicciancioRegev2007], Theorem 5.9, pp. 22–24).
* `Cslib.Crypto.SIS.MR07.mr07GIVPReduction_solves_givp_frequently`: asymptotic `GIVP` reduction
  step from any non-negligible strict-PPT `ℓ₂`-SIS solver (step toward [MicciancioRegev2007],
  Corollary 5.13, p. 25).
* `Cslib.Crypto.SIS.MR07.mr07GIVPReduction_solves_sivp_frequently`: asymptotic `SIVP` reduction
  via Lemma 3.3 ([MicciancioRegev2007], Theorem 5.16, `SIVP_γ` branch, p. 25).
* `Cslib.Crypto.SIS.MR07.SISEll2_of_worstCaseSIVPHard`,
  `Cslib.Crypto.SIS.MR07.collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard`: average-case
  `ℓ₂`-SIS and Ajtai collision resistance from worst-case `SIVP_γ`.
* `Cslib.Crypto.SIS.MR07.mr07ParamPolyTime_mr07AjtaiParams`,
  `Cslib.Crypto.SIS.MR07.mr07AjtaiParams_compresses`,
  `Cslib.Crypto.SIS.MR07.mr07AjtaiParams_smoothing_bound`,
  `Cslib.Crypto.SIS.MR07.collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams`: concrete
  compressing Ajtai hash family secure under worst-case `SIVP_γ` for any `γ(n) = ω(n log n)`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], Definition 2.5 (§2, p. 7), Lemma 3.3 (pp. 11–12),
  Definitions 5.1 & 5.3 and Lemma 5.2 (p. 17), Theorem 5.9 (pp. 22–24), Lemma 5.10 (p. 24),
  and Corollary 5.13 & Theorem 5.16 (§5.3, p. 25) of the December 27, 2005 author's copy.
* [O. Goldreich, S. Goldwasser, S. Halevi, *Collision-Free Hashing from Lattice
  Problems*][GoldreichGoldwasserHalevi1996], Section 3 and Theorem 2 (pp. 4–5).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open Cslib Cslib.Crypto Cslib.Crypto.SIS Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Turing.MultiTapeTM ComputableInPolyTime Filter ZLattice
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### 1. Asymptotic `GIVP` and `SIVP` Reductions -/

/-- Non-negligible `sisEll2Advantage` yields an exponent `c` and infinitely many `κ ≥ 1` with
`1 / (κ + 1) ^ c ≤ sisEll2Advantage`, automatically forcing `1 ≤ P.m κ` and `1 ≤ P.β κ` from a
positive-probability nonzero `ℓ₂`-SIS witness `z`. -/
private theorem exists_inv_pow_le_sisEll2Advantage_and_pos {P : SISParams} {F : P.Solver}
    (hadv : ¬ Negligible fun κ => sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ)) :
    ∃ c : ℕ, ∃ᶠ κ in atTop,
      1 ≤ P.m κ ∧ 1 ≤ P.β κ ∧
        1 / ((κ + 1 : ℝ) ^ c) ≤ (sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ) : ℝ) := by
  rw [negligible_iff_eventually_lt_inv_pow] at hadv
  push Not at hadv
  obtain ⟨c, hc⟩ := hadv
  refine ⟨c, (hc.and_eventually (eventually_ge_atTop 1)).mono fun κ ⟨hκ, hκ1⟩ => ?_⟩
  have hadv_pos : 0 < sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ) :=
    lt_of_lt_of_le (div_pos zero_lt_one (pow_pos (by exact_mod_cast hκ1) c)) hκ
  have hmem : true ∈ (ProbComp.eval (sisEll2Experiment (P.q κ) (P.β κ : ℝ) (F κ))).support :=
    (PMF.mem_support_iff _ _).mpr fun h0 => by
      simp only [sisEll2Advantage, Game.succProbability, h0, ENNReal.toNNReal_zero,
        lt_self_iff_false] at hadv_pos
  simp only [sisEll2Experiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hmem
  obtain ⟨A, -, z, -, hmem⟩ := hmem
  obtain ⟨hz_ne, hsum, _⟩ := (SIS.isEll2Solution_nat_iff A (P.β κ) z).mp
    (@of_decide_eq_true _ (Classical.propDecidable _) hmem.symm)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz_ne
  have hβ1 : 1 ≤ P.β κ := Nat.pos_of_ne_zero fun hβ0 => not_lt_of_ge
    ((Finset.single_le_sum (f := fun j => z j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (by simpa only [hβ0, Nat.cast_zero, zero_pow two_ne_zero] using hsum))
    (sq_pos_of_ne_zero (by simpa only [Pi.zero_apply] using hi))
  exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt), hβ1,
    (one_div_le_one_div_of_le (pow_pos (by exact_mod_cast hκ1) c)
      (pow_le_pow_left₀ (Nat.cast_nonneg κ) (le_add_of_nonneg_right zero_le_one) c)).trans
      (by exact_mod_cast hκ)⟩

/-- Intermediate step toward [MicciancioRegev2007], Corollary 5.13 (§5.3, p. 25): if `P`
satisfies `MR07ParamPolyTime` and eventually meets `1 ≤ n` and `64 * n² * m * β² ≤ q²`,
then any uniform strict-PPT `ℓ₂`-SIS solver `F` with non-negligible `sisEll2Advantage` yields an
exponent `c : ℕ` for which the strict-PPT reduction `mr07GIVPReduction P c F` solves
`GIVP^{η_{mr07Eps}}_{8 β √n}` on every full-rank `P.n κ × P.n κ` integer lattice basis with
probability at least `1 - (1 / 4) * 2 ^ (-κ)` for infinitely many `κ` (`1 ≤ P.m κ` and
`1 ≤ P.β κ` follow automatically at positive-advantage parameters).

*Deviations from [MicciancioRegev2007], Corollary 5.13:* Corollary 5.13 quantifies over an
arbitrary negligible function `ε(n)` in `η_{ε(n)}`, whereas this step fixes the inverse-polynomial
smoothing-parameter accuracy `ε = mr07Eps (P.m κ) (P.β κ) κ c` (which suffices for the `SIVP_γ`
branch of Theorem 5.16 via Lemma 3.3; lifting to arbitrary negligible `ε(n)` remains open under
tracking issue #6861). In addition, `P.β κ : ℕ` is an integer bound, instances are full-rank
integer bases `B ∈ ℤ^{n×n}` rather than arbitrary rational bases, and the security parameter `κ`
is passed in unary in `GIVPInput.enc`. -/
theorem mr07GIVPReduction_solves_givp_frequently {P : SISParams}
    (hP : MR07ParamPolyTime P)
    (hn : ∀ᶠ κ in atTop, 1 ≤ P.n κ)
    (hq : ∀ᶠ κ in atTop, 64 * (P.n κ) ^ 2 * P.m κ * (P.β κ) ^ 2 ≤ (P.q κ) ^ 2)
    {F : P.Solver} (hF : F.IsPPT)
    (hadv : ¬ Negligible fun κ => sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ)) :
    ∃ c : ℕ,
      IsPPTOn GIVPInput.enc IntTable.enc (mr07GIVPReduction P c F) ∧
      ∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ) (hB : B.det ≠ 0),
        1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) ≤
          ((ProbComp.eval (mr07GIVPReduction P c F ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
            {T | ∃ S : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ, T = RowTable.ofMatrix S ∧
              GIVP.IsSolution
                (fun L => ZLattice.smoothingParameter L (mr07Eps (P.m κ) (P.β κ) κ c))
                (8 * (P.β κ : ℝ) * Real.sqrt (P.n κ)) (intLattice B)
                (intColCast B S hB)}).toReal := by
  obtain ⟨c, hc⟩ := exists_inv_pow_le_sisEll2Advantage_and_pos hadv
  refine ⟨c, isPPTOn_mr07GIVPReduction hP c hF, ?_⟩
  exact (hc.and_eventually (hn.and hq)).mono fun κ ⟨⟨hmκ, hβκ, hadvκ⟩, ⟨hnκ, hqκ⟩⟩ B hB =>
    mr07GIVPReduction_succProb_ge P c F κ hnκ hmκ hβκ hqκ hadvκ B hB

/-- Under `MR07ParamPolyTime P`, the Lemma 3.3 logarithmic smoothing-parameter factor at
`ε = mr07Eps (P.m κ) (P.β κ) κ c` is bounded by `C * √(log (κ + 2))` for a constant `C`
independent of `κ`. -/
private theorem mr07Eps_smoothing_factor_le {P : SISParams} (hP : MR07ParamPolyTime P) (c : ℕ) :
    ∃ C : ℝ, ∀ κ : ℕ, 1 ≤ P.n κ → 1 ≤ P.m κ → 1 ≤ P.β κ →
      Real.sqrt (Real.log (2 * (P.n κ : ℝ) * (1 + 1 / mr07Eps (P.m κ) (P.β κ) κ c)) / Real.pi) ≤
        C * Real.sqrt (Real.log ((κ : ℝ) + 2)) := by
  obtain ⟨an, dn, hbn⟩ := hP.hn.polyBounded_length.exists_le
  obtain ⟨am, dm, hbm⟩ := hP.hm.polyBounded_length.exists_le
  obtain ⟨aβ, dβ, hbβ⟩ := hP.hβ.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hbn hbm hbβ
  set A : ℕ := 2 * an * (1 + 400 * aβ * am ^ 2)
  set D : ℕ := dn + dβ + 2 * dm + c
  set M : ℕ := D + Nat.clog 2 A
  refine ⟨Real.sqrt ((M : ℝ) / Real.pi), fun κ hnκ hmκ hβκ => ?_⟩
  rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
  have := mr07Eps_pos κ c hmκ hβκ
  have : (0 : ℝ) < P.n κ := Nat.cast_pos.mpr hnκ
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  rw [show 1 / mr07Eps (P.m κ) (P.β κ) κ c =
    400 * (P.β κ : ℝ) * (P.m κ : ℝ) ^ 2 * ((κ + 1 : ℝ) ^ c) by unfold mr07Eps; field_simp]
  exact_mod_cast show 2 * P.n κ * (1 + 400 * P.β κ * (P.m κ) ^ 2 * (κ + 1) ^ c) ≤ (κ + 2) ^ M
      from by
    have := hbn κ
    have := hbβ κ
    have := hbm κ
    have h1 : 1 ≤ (κ + 1) ^ (dβ + 2 * dm + c) := Nat.one_le_pow _ _ (Nat.succ_pos κ)
    calc 2 * P.n κ * (1 + 400 * P.β κ * (P.m κ) ^ 2 * (κ + 1) ^ c)
        ≤ 2 * (an * (κ + 1) ^ dn) * ((κ + 1) ^ (dβ + 2 * dm + c) +
            400 * (aβ * (κ + 1) ^ dβ) * (am * (κ + 1) ^ dm) ^ 2 * (κ + 1) ^ c) := by gcongr
      _ = A * (κ + 1) ^ D := by
            rw [mul_pow, ← pow_mul, mul_comm dm 2, show D = dn + (dβ + 2 * dm + c) by omega,
              pow_add, pow_add, pow_add]
            ring
      _ ≤ (κ + 2) ^ Nat.clog 2 A * (κ + 2) ^ D :=
          Nat.mul_le_mul ((Nat.le_pow_clog (by decide) A).trans (Nat.pow_le_pow_left (by omega) _))
            (Nat.pow_le_pow_left (by omega) D)
      _ = (κ + 2) ^ M := by rw [← pow_add, add_comm (Nat.clog 2 A) D]

/-- **Asymptotic `SIVP` reduction from `ℓ₂`-SIS** ([MicciancioRegev2007], Lemma 3.3, Corollary 5.13,
and the `SIVP_γ` branch of Theorem 5.16, §5.3, p. 25): under `MR07ParamPolyTime P`, eventual
parameter bounds `1 ≤ n` and `64 * n² * m * β² ≤ q²`, and any super-constant factor
`γ κ = ω(√(log (κ + 2)) · P.β κ · √(P.n κ))`, any uniform strict-PPT `ℓ₂`-SIS solver `F` with
non-negligible advantage yields an exponent `c : ℕ` for which the strict-PPT program
`mr07GIVPReduction P c F` solves worst-case `SIVP_{γ κ}` on every full-rank `P.n κ × P.n κ`
integer lattice basis with probability at least `1 - (1 / 4) * 2 ^ (-κ)` for infinitely many `κ`.

*Scope and deviations from [MicciancioRegev2007], Theorem 5.16:* only the `SIVP_γ` branch of
Theorem 5.16 is formalized (not `GDD_γ` or `GapCRP_γ`; open under #6861); `P.β κ : ℕ` is an
integer bound; instances are full-rank integer bases `B ∈ ℤ^{n×n}` rather than arbitrary rational
bases; and `GIVPInput.enc` passes the security parameter `κ` in unary, so `IsPPTOn` grants time
`poly(κ, |B|)` (matching `poly(|B|)` whenever `P.n κ` grows polynomially in `κ`). -/
theorem mr07GIVPReduction_solves_sivp_frequently {P : SISParams} {γ : ℕ → ℝ}
    (hP : MR07ParamPolyTime P)
    (hn : ∀ᶠ κ in atTop, 1 ≤ P.n κ)
    (hq : ∀ᶠ κ in atTop, 64 * (P.n κ) ^ 2 * P.m κ * (P.β κ) ^ 2 ≤ (P.q κ) ^ 2)
    (hγ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (P.β κ : ℝ) * Real.sqrt (P.n κ) ≤ γ κ)
    {F : P.Solver} (hF : F.IsPPT)
    (hadv : ¬ Negligible fun κ => sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ)) :
    ∃ c : ℕ,
      IsPPTOn GIVPInput.enc IntTable.enc (mr07GIVPReduction P c F) ∧
      ∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ) (hB : B.det ≠ 0),
        1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) ≤
          ((ProbComp.eval (mr07GIVPReduction P c F ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
            {T | ∃ S : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ, T = RowTable.ofMatrix S ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B S hB)}).toReal := by
  obtain ⟨c, hc⟩ := exists_inv_pow_le_sisEll2Advantage_and_pos hadv
  obtain ⟨C, hC⟩ := mr07Eps_smoothing_factor_le hP c
  refine ⟨c, isPPTOn_mr07GIVPReduction hP c hF,
    (hc.and_eventually ((hn.and hq).and (hγ (8 * C)))).mono
      fun κ ⟨⟨hmκ, hβκ, hadvκ⟩, ⟨hnκ, hqκ⟩, hγκ⟩ B hB =>
      (mr07GIVPReduction_succProb_ge P c F κ hnκ hmκ hβκ hqκ hadvκ B hB).trans
        (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun T ⟨S, hT, hGIVP⟩ => ⟨S, hT, by
          have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
          have : NeZero (P.n κ) := ⟨by omega⟩
          have hlem33 := ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum
            (intLattice B) (mr07Eps (P.m κ) (P.β κ) κ c) (mr07Eps_pos κ c hmκ hβκ)
          rw [finrank_euclideanSpace_fin, ← congrArg (ZLattice.successiveMinimum (intLattice B))
            (finrank_intLattice hB)] at hlem33
          exact SIVP.IsSolution.mono (hGIVP.of_param_le (by positivity) hlem33) <|
            (mul_le_mul_of_nonneg_left (hC κ hnκ hmκ hβκ)
              (by positivity : 0 ≤ 8 * (P.β κ : ℝ) * Real.sqrt (P.n κ))).trans
              ((le_of_eq (show _ = 8 * C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (P.β κ : ℝ) *
                Real.sqrt (P.n κ) by ring)).trans hγκ)⟩)⟩

/-! ### 2. Worst-Case `SIVP` Hardness and Average-Case Consequences -/

/-- Worst-case hardness of `SIVP_γ` on full-rank `n(κ) × n(κ)` integer lattice bases against
uniform strict probabilistic polynomial-time (`IsPPTOn`) algorithms
([MicciancioRegev2007], Definition 2.5 (§2, p. 7) and Theorem 5.16 (p. 25)): no uniform
strict-PPT algorithm reading `GIVPInput.enc` and writing `IntTable.enc` outputs an `SIVP_{γ κ}`
solution on every full-rank integer basis `B ∈ ℤ^{n(κ) × n(κ)}` with probability at least `2 / 3`
for infinitely many `κ`.

*Formal conventions and differences from [MicciancioRegev2007]:*
* **Infinitely-often worst-case hardness:** ruling out solvers succeeding on all full-rank
  `n(κ) × n(κ)` integer bases for infinitely many `κ` is the exact contrapositive matched to
  asymptotic `Negligible` average-case advantage (`SISEll2`, `SIS`).
* **Integer lattice bases vs. rational bases:** instances are full-rank integer matrices
  `B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ` with `B.det ≠ 0` generating `intLattice B`, presented as
  row-major `IntTable`s via `RowTable.ofMatrix B`, rather than arbitrary rational bases.
* **Uniform strict PPT with unary `κ` and BPP threshold `2 / 3`:** solvers satisfy
  `IsPPTOn GIVPInput.enc IntTable.enc`, which passes `κ` in unary alongside `IntTable.enc B`,
  granting running time `poly(κ, |B|)`. This matches `poly(|B|)` when `n(κ)` grows polynomially
  in `κ` (such as `n(κ) = κ + 1`), and is a stronger assumption when `n(κ)` grows subpolynomially.
  Solvers must succeed with BPP probability at least `2 / 3`. The factor must be at least
  one eventually, excluding impossible approximation targets. -/
@[expose] def WorstCaseSIVPHard (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  (∀ᶠ κ in atTop, 1 ≤ γ κ) ∧
  ∀ A : GIVPInput → ProbComp IntTable,
    IsPPTOn GIVPInput.enc IntTable.enc A →
    ¬ (∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
      (2 / 3 : ℝ) ≤
        ((ProbComp.eval (A ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
          {T | ∃ S : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix S ∧
            SIVP.IsSolution (γ κ) (intLattice B) (intColCast B S hB)}).toReal)

/-- **Worst-case `SIVP_γ` hardness implies average-case `ℓ₂`-SIS hardness**
([MicciancioRegev2007], Theorem 5.16, `SIVP_γ` branch, §5.3, p. 25): for any polytime parameter
family `P` eventually satisfying `1 ≤ n` and `64 * n² * m * β² ≤ q²`, and any approximation
factor `γ κ = ω(√(log (κ + 2)) · P.β κ · √(P.n κ))`, `WorstCaseSIVPHard P.n γ` implies `SISEll2 P`
(`1 ≤ P.m κ` and `1 ≤ P.β κ` are automatically discharged at positive-advantage parameters).

*Scope and deviations from [MicciancioRegev2007], Theorem 5.16:* only the `SIVP_γ` branch of
Theorem 5.16 is formalized (not `GDD_γ` or `GapCRP_γ`; open under #6861); `P.β κ : ℕ` is an
integer bound; Theorem 5.16 fixes `m(n) = Θ(n log n)` and chooses `q(n)` sufficiently large for an
arbitrary parameter schedule indexed by `n`, whereas `SISEll2_of_worstCaseSIVPHard` states the
general conditional implication over any `MR07ParamPolyTime P`; and `WorstCaseSIVPHard` uses
full-rank integer bases `B ∈ ℤ^{n×n}` with unary security parameter `κ` in `GIVPInput.enc` and
BPP threshold `2 / 3`. -/
theorem SISEll2_of_worstCaseSIVPHard {P : SISParams} {γ : ℕ → ℝ}
    (hP : MR07ParamPolyTime P)
    (hn : ∀ᶠ κ in atTop, 1 ≤ P.n κ)
    (hq : ∀ᶠ κ in atTop, 64 * (P.n κ) ^ 2 * P.m κ * (P.β κ) ^ 2 ≤ (P.q κ) ^ 2)
    (hγ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (P.β κ : ℝ) * Real.sqrt (P.n κ) ≤ γ κ)
    (hSIVP : WorstCaseSIVPHard P.n γ) :
    SISEll2 P := by
  intro F hF
  by_contra hadv
  obtain ⟨c, hPPT, hfreq⟩ := mr07GIVPReduction_solves_sivp_frequently hP hn hq hγ hF hadv
  refine hSIVP.2 (mr07GIVPReduction P c F) hPPT (hfreq.mono fun κ hκ B hB => ?_)
  have h2 : (2 : ℝ) ^ (-(κ : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact (show (2 / 3 : ℝ) ≤ 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) by linarith).trans (hκ B hB)

/-- **Worst-case `SIVP_γ` hardness implies collision resistance of Ajtai's hash family**
([MicciancioRegev2007], Theorem 5.16, `SIVP_γ` branch, p. 25, and [GoldreichGoldwasserHalevi1996],
Theorem 2, pp. 4–5): combining `SISEll2_of_worstCaseSIVPHard` and `sisAdvantage_le_sisEll2Advantage`
at `β₁ = 1` with `SIS.collisionResistantForOn_ajtaiWordHash` yields `CollisionResistantForOn` for
`ajtaiWordHash P` whenever `√(P.m κ) ≤ P.β κ` eventually.

*Scope and deviations:* inherits the `SIVP_γ`-branch, integer-`β`, and `WorstCaseSIVPHard`
conventions of `SISEll2_of_worstCaseSIVPHard`; additionally, `CollisionResistantForOn` treats
`ajtaiSetup P` as a distribution without certifying PPT key sampling or polytime evaluation of
`ajtaiWordHash` (matching `SIS.collisionResistantForOn_ajtaiWordHash`). -/
theorem collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard {P : SISParams} {γ : ℕ → ℝ}
    (hP : MR07ParamPolyTime P)
    (hn : ∀ᶠ κ in atTop, 1 ≤ P.n κ)
    (hq : ∀ᶠ κ in atTop, 64 * (P.n κ) ^ 2 * P.m κ * (P.β κ) ^ 2 ≤ (P.q κ) ^ 2)
    (hβ_sqrt : ∀ᶠ κ in atTop, Real.sqrt (P.m κ) ≤ (P.β κ : ℝ))
    (hγ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (P.β κ : ℝ) * Real.sqrt (P.n κ) ≤ γ κ)
    (hSIVP : WorstCaseSIVPHard P.n γ) :
    CollisionResistantForOn P.encInput (ajtaiSetup P) (ajtaiWordHash P)
      (fun _ d s => s.length == P.m d.secParam) := by
  have hSISEll2 : SISEll2 P := SISEll2_of_worstCaseSIVPHard hP hn hq hγ hSIVP
  let P₁ : SISParams := { P with β := fun _ => 1 }
  have hSIS : SIS P₁ := fun S hS =>
    negligible_of_eventually_le
      (hSISEll2 S (hS.congr_enc (fun x => ⟨x.secParam, x.matrix⟩) (fun _ => rfl) fun _ => rfl))
      (hβ_sqrt.mono fun κ hκ =>
        sisAdvantage_le_sisEll2Advantage (P.q κ) (by simpa [P₁] using hκ) (S κ))
  have hCR₁ := SIS.collisionResistantForOn_ajtaiWordHash (P := P₁) hP.hm (fun _ => le_rfl) hSIS
  refine CollisionResistantForOn.of_negligible fun F hF => ?_
  let F₁ : CollisionFinderFor P₁.Input := fun κ x => F κ ⟨x.secParam, x.matrix⟩
  have hF₁ : IsPPTOn (encProd encUnary P₁.encInput) (encProd encBits encBits)
      fun p => F₁ p.1 p.2 :=
    hF.congr_enc (fun p => (p.1, ⟨p.2.secParam, p.2.matrix⟩)) (fun _ => rfl) fun _ => rfl
  refine negligible_of_le (hCR₁ F₁ hF₁) fun κ => le_of_eq ?_
  rw [Game.advantage_pure_false]
  congr 1
  simp only [collisionGameFor, Game.withSetup, collisionExperiment, ajtaiSetup, isCollisionFor,
    ajtaiWordHash, PMF.bind_map, Function.comp_def, F₁, P₁]
  rfl

/-! ### 3. Concrete `Õ(n)` Compressing Ajtai Parameter Family -/

/-- Concrete `Õ(n)` compressing Ajtai/SIS parameter family at security parameter `κ`:
* `n κ = κ + 1`,
* `m κ = 16 * (κ + 1) * (Nat.clog 2 (κ + 1) + 2)`,
* `β κ = Nat.sqrt (m κ) + 1`,
* `q κ = 16 * (κ + 1) * m κ`.

It satisfies `MR07ParamPolyTime`, `64 * n² * m * β² ≤ q²`, `√m ≤ β`, strict compression
`q^n < 2^m`, and the `O(n log n)` smoothing-factor bound `mr07AjtaiParams_smoothing_bound`,
supporting collision resistance from worst-case `SIVP_γ` for any `γ(n) = ω(n log n)`. -/
@[expose] def mr07AjtaiParams : SISParams where
  n κ := κ + 1
  m κ := 16 * (κ + 1) * (Nat.clog 2 (κ + 1) + 2)
  q κ := 16 * (κ + 1) * (16 * (κ + 1) * (Nat.clog 2 (κ + 1) + 2))
  β κ := Nat.sqrt (16 * (κ + 1) * (Nat.clog 2 (κ + 1) + 2)) + 1
  hq κ := ⟨by positivity⟩

/-- `mr07AjtaiParams` is polynomial-time computable in the unary/binary MR07 schedule. -/
theorem mr07ParamPolyTime_mr07AjtaiParams : MR07ParamPolyTime mr07AjtaiParams := by
  have hn : ComputableInPolyTime mr07AjtaiParams.n encUnary encUnary := unary_add' id' (const 1)
  have hm : ComputableInPolyTime mr07AjtaiParams.m encUnary encUnary :=
    unary_mul' (unary_mul' (const 16) hn)
      (unary_add' (binary_clog_two.comp (unary_to_binary.comp hn)) (const 2))
  have hq : ComputableInPolyTime mr07AjtaiParams.q encUnary encNat :=
    binary_mul' (binary_mul' (const 16) (unary_to_binary.comp hn)) (unary_to_binary.comp hm)
  have hβ : ComputableInPolyTime mr07AjtaiParams.β encUnary encUnary :=
    unary_add' (unary_sqrt.comp hm) (const 1)
  exact ⟨hn, hm, hβ, hq⟩

/-- Shared upper bound `mr07AjtaiParams.β κ ≤ 2 * Nat.sqrt (mr07AjtaiParams.m κ)`. -/
private lemma mr07AjtaiParams_β_le_two_mul_sqrt (κ : ℕ) :
    mr07AjtaiParams.β κ ≤ 2 * Nat.sqrt (mr07AjtaiParams.m κ) := by
  have hm1 : 1 ≤ mr07AjtaiParams.m κ :=
    Nat.succ_le_of_lt (by dsimp only [mr07AjtaiParams]; positivity)
  have hsq1 : 1 ≤ Nat.sqrt (mr07AjtaiParams.m κ) := Nat.sqrt_pos.mpr hm1
  change Nat.sqrt (mr07AjtaiParams.m κ) + 1 ≤ 2 * Nat.sqrt (mr07AjtaiParams.m κ)
  omega

/-- Every `κ : ℕ` satisfies the MR07 modulus lower bound `64 * n² * m * β² ≤ q²` for
`mr07AjtaiParams`. -/
theorem mr07AjtaiParams_hq_bound (κ : ℕ) :
    64 * (mr07AjtaiParams.n κ) ^ 2 * mr07AjtaiParams.m κ * (mr07AjtaiParams.β κ) ^ 2 ≤
      (mr07AjtaiParams.q κ) ^ 2 := by
  set n := mr07AjtaiParams.n κ
  set m := mr07AjtaiParams.m κ
  have hβ_sq : (mr07AjtaiParams.β κ) ^ 2 ≤ 4 * m := by
    calc (mr07AjtaiParams.β κ) ^ 2 ≤ (2 * Nat.sqrt m) ^ 2 :=
          Nat.pow_le_pow_left (mr07AjtaiParams_β_le_two_mul_sqrt κ) 2
      _ = 4 * (Nat.sqrt m * Nat.sqrt m) := by ring
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 (Nat.sqrt_le m)
  calc 64 * n ^ 2 * m * (mr07AjtaiParams.β κ) ^ 2
      ≤ 64 * n ^ 2 * m * (4 * m) := Nat.mul_le_mul_left _ hβ_sq
    _ = (16 * n * m) ^ 2 := by ring

/-- `mr07AjtaiParams.β κ` exceeds `√(mr07AjtaiParams.m κ)` for every `κ`. -/
theorem mr07AjtaiParams_sqrt_m_le_β (κ : ℕ) :
    Real.sqrt (mr07AjtaiParams.m κ) ≤ (mr07AjtaiParams.β κ : ℝ) := by
  set m := mr07AjtaiParams.m κ
  have hlt : (m : ℝ) < ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' m
  have hle : Real.sqrt (m : ℝ) ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt hlt.le).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  simpa [mr07AjtaiParams, m] using hle

/-- Strict compression of `ajtaiWordHash mr07AjtaiParams`: `q^n < 2^m` for every `κ : ℕ`, so the
hash domain `{0, 1}^m` is strictly larger than the codomain `ℤ_q^n` and collisions always exist. -/
theorem mr07AjtaiParams_compresses (κ : ℕ) :
    (mr07AjtaiParams.q κ) ^ (mr07AjtaiParams.n κ) < 2 ^ (mr07AjtaiParams.m κ) := by
  set n := κ + 1
  set L := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) n
  have hL_le : L + 2 ≤ 2 ^ (L + 1) := Nat.lt_two_pow_self
  have hq_le : mr07AjtaiParams.q κ ≤ 2 ^ (3 * L + 9) := by
    calc mr07AjtaiParams.q κ = 2 ^ 8 * n ^ 2 * (L + 2) := by
          dsimp only [mr07AjtaiParams, n, L]; ring
      _ ≤ 2 ^ 8 * (2 ^ L) ^ 2 * 2 ^ (L + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le 2)) hL_le
      _ = 2 ^ (3 * L + 9) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hexp_lt : n * (3 * L + 9) < mr07AjtaiParams.m κ := by
    change n * (3 * L + 9) < 16 * n * (L + 2)
    rw [mul_comm 16 n, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (show 3 * L + 9 < 16 * (L + 2) by omega) (Nat.succ_pos κ)
  calc (mr07AjtaiParams.q κ) ^ n ≤ (2 ^ (3 * L + 9)) ^ n := Nat.pow_le_pow_left hq_le n
    _ = 2 ^ (n * (3 * L + 9)) := by rw [← pow_mul, Nat.mul_comm]
    _ < 2 ^ (mr07AjtaiParams.m κ) := Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt

/-- Pointwise `O(n log n)` smoothing-factor bound for `mr07AjtaiParams`: for every `κ : ℕ`,
`√(log (κ + 2)) · β κ · √(n κ) ≤ 18 · n κ · log (n κ + 2)`. -/
theorem mr07AjtaiParams_smoothing_bound (κ : ℕ) :
    Real.sqrt (Real.log ((κ : ℝ) + 2)) * (mr07AjtaiParams.β κ : ℝ) *
      Real.sqrt (mr07AjtaiParams.n κ) ≤
    18 * (mr07AjtaiParams.n κ : ℝ) * Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) := by
  set n : ℕ := κ + 1
  set m : ℕ := mr07AjtaiParams.m κ
  have hn1 : 1 ≤ n := Nat.succ_pos κ
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have hlogn : (1 : ℝ) < Real.log ((n : ℝ) + 2) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast Nat.add_le_add_right hn1 2))
  have hclog_le : ((Nat.clog 2 n + 2 : ℕ) : ℝ) ≤ 5 * Real.log ((n : ℝ) + 2) := by
    rcases eq_or_lt_of_le hn1 with hn_eq | hn2
    · rw [← hn_eq, Nat.clog_one_right]
      norm_num
      linarith only [hlog3]
    · have hk1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) hn2
      have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((n : ℝ) + 2) := by
        simpa only [Real.log_pow] using Real.log_lt_log (by positivity)
          (show (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) + 2 by
            exact_mod_cast (Nat.pow_pred_clog_lt_self 2 (by omega)).trans (by omega : n < n + 2))
      have hhalf := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ Real.log 2 by
        linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n - 1))
      rw [show ((Nat.clog 2 n + 2 : ℕ) : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 3 by
        exact_mod_cast (show Nat.clog 2 n + 2 = (Nat.clog 2 n - 1) + 3 by omega)]
      linarith only [hhalf, hlog_lt, hlogn]
  have hm_sqrt : Real.sqrt (m : ℝ) ≤
      9 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9), ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hm_eq : (m : ℝ) = 16 * (n : ℝ) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      dsimp only [m, mr07AjtaiParams, n]
      push_cast
      ring
    have hm_le := mul_le_mul_of_nonneg_left hclog_le (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ))
    have hnn : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hlogn.le)
    linarith only [hm_eq, hm_le, hnn]
  have hsq_le : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m : ℝ) :=
    (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (show (Nat.sqrt m : ℝ) ^ 2 ≤ (m : ℝ) by exact_mod_cast Nat.sqrt_le' m))
  have hβ_le : (mr07AjtaiParams.β κ : ℝ) ≤
      2 * (9 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 2))) :=
    ((Nat.cast_le.mpr (mr07AjtaiParams_β_le_two_mul_sqrt κ)).trans
      ((by simp only [Nat.cast_mul, Nat.cast_ofNat] :
          ((2 * Nat.sqrt m : ℕ) : ℝ) = 2 * (Nat.sqrt m : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left hsq_le two_pos.le))).trans (by gcongr)
  have hlog_mono : Real.sqrt (Real.log ((κ : ℝ) + 2)) ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.le_succ κ) 2))
  calc Real.sqrt (Real.log ((κ : ℝ) + 2)) * (mr07AjtaiParams.β κ : ℝ) * Real.sqrt (n : ℝ)
      ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) *
          (2 * (9 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 2)))) *
          Real.sqrt (n : ℝ) := by gcongr
    _ = 18 * (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2 := by ring
    _ = 18 * (n : ℝ) * Real.log ((n : ℝ) + 2) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (zero_le_one.trans hlogn.le)]

/-- **Ajtai hash collision resistance from worst-case `SIVP_γ` at `γ(n) = ω(n log n)`**
([MicciancioRegev2007], Theorem 5.16, `SIVP_γ` branch, p. 25, and [GoldreichGoldwasserHalevi1996],
Theorem 2, pp. 4–5): for the concrete compressing parameter family `mr07AjtaiParams` (`q^n < 2^m`),
worst-case hardness of `SIVP_γ` for any `γ(n) = ω(n log n)` implies collision resistance of
`ajtaiWordHash mr07AjtaiParams` on `m`-bit words.

*Scope and deviations:* inherits the `SIVP_γ`-branch, integer-`β`, and `WorstCaseSIVPHard`
conventions of `collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard`; additionally,
`mr07AjtaiParams` fixes one concrete compressing schedule (`β = Nat.sqrt m + 1 < √m · q^{n/m}`,
below Lemma 5.2's existence threshold while `q^n < 2^m` still guarantees `0/1` pigeonhole
solutions of norm `≤ √m ≤ β`) rather than quantifying `∀ m(n) = Θ(n log n), ∃ q`, does not
separately register `SISEll2 mr07AjtaiParams` (which follows from `SISEll2_of_worstCaseSIVPHard`),
and does not certify PPT key sampling for `ajtaiSetup` or polytime evaluation of `ajtaiWordHash`. -/
theorem collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * (mr07AjtaiParams.n κ : ℝ) * Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) ≤ γ κ)
    (hSIVP : WorstCaseSIVPHard mr07AjtaiParams.n γ) :
    CollisionResistantForOn mr07AjtaiParams.encInput (ajtaiSetup mr07AjtaiParams)
      (ajtaiWordHash mr07AjtaiParams)
      (fun _ d s => s.length == mr07AjtaiParams.m d.secParam) := by
  refine collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard
    mr07ParamPolyTime_mr07AjtaiParams (Eventually.of_forall Nat.succ_pos)
    (Eventually.of_forall mr07AjtaiParams_hq_bound)
    (Eventually.of_forall mr07AjtaiParams_sqrt_m_le_β) (fun C => ?_) hSIVP
  filter_upwards [hγ (18 * max C 0)] with κ hκ
  have h0 : 0 ≤ max C 0 := le_max_right C 0
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0)
    (by positivity : 0 ≤ Real.sqrt (Real.log ((κ : ℝ) + 2)) * (mr07AjtaiParams.β κ : ℝ) *
      Real.sqrt (mr07AjtaiParams.n κ))
  have h2 := mul_le_mul_of_nonneg_left (mr07AjtaiParams_smoothing_bound κ) h0
  exact ((mul_assoc C _ _).symm ▸ (mul_assoc C _ _).symm ▸ h1).trans
    ((h2.trans_eq (by ring)).trans hκ)

/-! ### 3. Asymptotic `IncGDD`-to-`ℓ₂`-SIS Step (Theorem 5.9) -/

/-- Worst-case `IncGDD` problem input on full-rank integer lattice bases, carrying only the
security parameter and the problem instance `(basisB, basisS, target, rSq)` (with no internal
reduction schedules). -/
structure IncGDDBasisInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis of the outer lattice `L(B)`. -/
  basisB : IntTable
  /-- Row-major integer basis of the sublattice `L(S) ⊆ L(B)`. -/
  basisS : IntTable
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  /-- Exact rational squared radius `r² > 0`. -/
  rSq : ℚ
  deriving DecidableEq, Repr

namespace IncGDDBasisInput

/-- Framing encoding of `IncGDDBasisInput`. -/
enc_structure enc : IncGDDBasisInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  basisS : IntTable.enc,
  target : (encList encRat),
  rSq : encRat

end IncGDDBasisInput

attribute [local irreducible] IncGDDBasisInput.enc GIVPInput.enc IncGDDInput.enc
open scoped IncGDDBasisInput GIVPInput IncGDDInput

private theorem eventually_le_mr07Eps {P : SISParams} (hP : MR07ParamPolyTime P) (c : ℕ)
    {ε : ℕ → ℝ≥0} (hε_neg : Negligible ε) :
    ∀ᶠ κ in atTop,
      1 ≤ P.m κ → 1 ≤ P.β κ → (ε κ : ℝ) ≤ mr07Eps (P.m κ) (P.β κ) κ c := by
  have hmP := hP.hm.polynomiallyBounded
  have hβP := hP.hβ.polynomiallyBounded
  let denom : ℕ → ℕ := fun κ => 400 * (P.β κ + 1) * (P.m κ + 1) ^ 2 * (κ + 1) ^ c
  have hdenP : PolynomiallyBounded denom :=
    ((((PolynomiallyBounded.const 400).mul (hβP.add (.const 1))).mul
      ((hmP.add (.const 1)).pow 2)).mul ((PolynomiallyBounded.id.add (.const 1)).pow c))
  refine (hε_neg.eventually_le_inv_polynomial hdenP
      (fun κ => by dsimp only [denom]; positivity)).mono fun κ hκ hmκ hβκ => ?_
  have hle : (400 * (P.β κ : ℝ) * (P.m κ : ℝ) ^ 2 * ((κ + 1 : ℝ) ^ c)) ≤ (denom κ : ℝ) := by
    dsimp only [denom]
    push_cast
    gcongr <;> linarith
  refine le_trans (by exact_mod_cast hκ) ?_
  dsimp only [mr07Eps]
  have hm0 : 0 < P.m κ := hmκ
  have hβ0 : 0 < P.β κ := hβκ
  exact one_div_le_one_div_of_le (by positivity) hle

private def mr07IncGDDInput (P : SISParams) (c : ℕ) (inp : IncGDDBasisInput) : IncGDDInput :=
  let L := mr07ErrBits (P.n inp.secParam) (P.m inp.secParam) (P.β inp.secParam) inp.secParam c
  ⟨inp.secParam, inp.basisB, inp.basisS, inp.target, inp.rSq, 1, L,
    mr07Prec (P.n inp.secParam) (P.m inp.secParam) (P.β inp.secParam) inp.secParam c,
    mr07MaxTrials (P.n inp.secParam) (P.m inp.secParam) (P.β inp.secParam) inp.secParam c, L⟩

attribute [local irreducible] mr07ErrBits in
private theorem computableInPolyTime_mr07IncGDDInput {P : SISParams} (hP : MR07ParamPolyTime P)
    (c : ℕ) :
    ComputableInPolyTime (mr07IncGDDInput P c) IncGDDBasisInput.enc IncGDDInput.enc := by
  obtain ⟨_, hL, hPrec, hMaxT, _⟩ := computableInPolyTime_mr07GIVPSchedules hP c
  have hid := id' (encIn := IncGDDBasisInput.enc)
  have hsec := IncGDDBasisInput.enc_secParam_polyTime hid
  have hB := IncGDDBasisInput.enc_basisB_polyTime hid
  have hG : ComputableInPolyTime (fun inp : IncGDDBasisInput =>
      (⟨inp.secParam, inp.basisB⟩ : GIVPInput)) IncGDDBasisInput.enc GIVPInput.enc :=
    GIVPInput.enc_mk_polyTime hsec hB
  exact IncGDDInput.enc_mk_polyTime hsec hB
    (IncGDDBasisInput.enc_basisS_polyTime hid) (IncGDDBasisInput.enc_target_polyTime hid)
    (IncGDDBasisInput.enc_rSq_polyTime hid)
    (const 1) (hL.comp hG) (hPrec.comp hG) (hMaxT.comp hG) (hL.comp hG)

/-- **Asymptotic `IncGDD`-to-`ℓ₂`-SIS reduction step.** Step toward `[MicciancioRegev2007]`
Theorem 5.9 (§5.2, pp. 22–24), not the cited endpoint: this formalizes uniform strict-PPT
solvers on full-rank integer lattice bases `IncGDDBasisInput` for a `κ`-indexed `MR07ParamPolyTime`
family `P` (rather than arbitrary real/rational bases indexed by dimension `n`).

If no uniform strict-PPT algorithm on `IncGDDBasisInput` solves
`IncGDD^{η_{ε κ}}_{P.β κ · √(P.n κ), g}` on all valid full-rank integer-basis instances with
inverse-polynomial probability `1 / (κ + 1)^d` for infinitely many `κ`, then `SISEll2 P` holds. -/
theorem sisEll2_of_no_ppt_incGDDSolver {P : SISParams} (hP : MR07ParamPolyTime P)
    (hn : ∀ᶠ κ in atTop, 1 ≤ P.n κ)
    {g : ℝ} (hg : 0 < g)
    (hq : ∀ᶠ κ in atTop, g * (P.n κ : ℝ) * Real.sqrt (P.m κ) * (P.β κ : ℝ) ≤ (P.q κ : ℝ))
    {ε : ℕ → ℝ≥0} (hε_pos : ∀ᶠ κ in atTop, 0 < ε κ) (hε_neg : Negligible ε)
    (hHard : ∀ A : IncGDDBasisInput → ProbComp (List ℤ),
      IsPPTOn IncGDDBasisInput.enc (encList encIntBin) A →
      ∀ d : ℕ, ∀ᶠ κ in atTop,
        ∃ (B S : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ) (hB : B.det ≠ 0),
          S.det ≠ 0 ∧ intLattice S ≤ intLattice B ∧
          ∃ (t : List ℚ) (rSq : ℚ), 0 < rSq ∧
            IncGDD.IsValidInstance (fun L => ZLattice.smoothingParameter L (ε κ : ℝ))
              ((P.β κ : ℝ) * Real.sqrt (P.n κ)) (intLattice B) (intColCast B S hB)
              (Real.sqrt (rSq : ℝ)) ∧
            ((ProbComp.eval
              (A ⟨κ, RowTable.ofMatrix B, RowTable.ofMatrix S, t, rSq⟩)).toOuterMeasure
              {v | IncGDD.IsSolution g (intLattice B) (intColCast B S hB)
                (ratListToEuclidean (P.n κ) t) (Real.sqrt (rSq : ℝ))
                (listToEuclidean (P.n κ) v)}).toReal < 1 / ((κ + 1 : ℝ) ^ d)) :
    SISEll2 P := by
  intro F hF
  by_contra hadv
  obtain ⟨c, hc⟩ := exists_inv_pow_le_sisEll2Advantage_and_pos hadv
  obtain ⟨C, d₀, hCd⟩ := polynomiallyBounded_iff_le.mp
    ((((PolynomiallyBounded.const 24).mul hP.hβ.polynomiallyBounded).mul
      hP.hm.polynomiallyBounded).mul ((PolynomiallyBounded.id.add (.const 1)).pow c))
  have hev := ((((hn.and hq).and hε_pos).and (eventually_le_mr07Eps hP c hε_neg)).and
    (hHard (fun inp => singleIncGDDCall P F (mr07IncGDDInput P c inp))
      ((isPPTOn_singleIncGDDCall hP hF).preprocess (computableInPolyTime_mr07IncGDDInput hP c))
      (d₀ + C))).and (eventually_ge_atTop 1)
  obtain ⟨κ, ⟨hmκ, hβκ, hadvκ⟩, ⟨⟨⟨⟨hnκ, hqκ⟩, hεκ⟩, hε_le⟩,
      ⟨B, S, hB, hS, hSB, t, rSq, hrSq, hval, hlt⟩⟩, hκ1⟩ := (hc.and_eventually hev).exists
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  set ε₀ := mr07Eps (P.m κ) (P.β κ) κ c
  have hε₀_pos : 0 < ε₀ := mr07Eps_pos κ c hmκ hβκ
  have hη_le :=
    ZLattice.smoothingParameter_anti (intLattice B) (by exact_mod_cast hεκ) (hε_le hmκ hβκ)
  have hr_pos : 0 < Real.sqrt (rSq : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hrSq)
  have hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
      (innerₗ (EuclideanSpace ℝ (Fin (P.n κ)))) (intLattice B))
      (2 / (2 * Real.sqrt (rSq : ℝ) / ((P.β κ : ℝ) * Real.sqrt (P.n κ)))) 0 - 1 ≤ ε₀ := by
    rw [show 2 / (2 * Real.sqrt (rSq : ℝ) / ((P.β κ : ℝ) * Real.sqrt (P.n κ))) =
      1 / (Real.sqrt (rSq : ℝ) / ((P.β κ : ℝ) * Real.sqrt (P.n κ))) by field_simp]
    exact (ZLattice.smoothingParameter_le_iff (intLattice B) (by positivity) hε₀_pos).mp
      ((le_div_iff₀' (by positivity)).mpr ((mul_le_mul_of_nonneg_left hη_le (by positivity)).trans
        hval.radius_gt.le))
  obtain ⟨hε₀_le, hpSingle⟩ := mr07_singleCall_succProb_ge (m := P.m κ) (β := P.β κ) κ c
    hmκ hβκ hadvκ (mr07_singleCall_eta_le κ c hnκ hmκ hβκ)
  have hε₀_half : ε₀ ≤ 1 / 2 := hε₀_le.trans <|
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 400)
      (by linarith [le_max_left (1 : ℝ) (Real.sqrt (P.m κ))])).trans (by norm_num)
  let inp := mr07IncGDDInput P c ⟨κ, RowTable.ofMatrix B, RowTable.ofMatrix S, t, rSq⟩
  have hclose := closeTo_eval_singleIncGDDCall_idealIncGDDStep P F inp hnκ hmκ hβκ hrSq
    (by dsimp only [inp, mr07IncGDDInput, mr07ErrBits]; omega) (mr07_hprec_ok κ c hnκ hmκ hβκ)
    B S hB hS hSB rfl rfl hε₀_pos.le hε₀_half hdual
  have hsucc := incGDD_succProb_of_closeTo_idealIncGDDStep hnκ hmκ B S hB hS hSB
    (by exact_mod_cast hβκ) hg hr_pos hε₀_pos.le hε₀_le
    (mr07SingleCallErr_nonneg _ _ _ _ _ _ hε₀_pos.le hε₀_half) hqκ hdual
    (ratListToEuclidean (P.n κ) t) (F κ)
    ((ProbComp.eval (singleIncGDDCall P F inp)).map (listToEuclidean (P.n κ))) hclose
  rw [Nat.floor_natCast, PMF.toOuterMeasure_map_apply] at hsucc
  have hpow_le :
      12 * (2 * (P.β κ : ℝ) * (P.m κ : ℝ)) * ((κ + 1 : ℝ) ^ c) ≤ (κ + 1 : ℝ) ^ (d₀ + C) := by
    have h3R : (24 * P.β κ * P.m κ * (κ + 1) ^ c : ℕ) ≤ (κ + 1) ^ (d₀ + C) :=
      (hCd κ).trans <| (pow_add (κ + 1) d₀ C).symm ▸ (mul_comm C ((κ + 1) ^ d₀) ▸
        Nat.mul_le_mul_left ((κ + 1) ^ d₀)
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ κ + 1 by omega) C)))
    linarith [show (24 : ℝ) * (P.β κ : ℝ) * (P.m κ : ℝ) * ((κ + 1 : ℝ) ^ c) ≤
      (κ + 1 : ℝ) ^ (d₀ + C) by exact_mod_cast h3R]
  exact not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) hpow_le).trans
    (hpSingle.trans hsucc)) hlt

end Cslib.Crypto.SIS.MR07
