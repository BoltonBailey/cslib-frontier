/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# The expected inverse group order is negligible under CDH and DDH

If a prime-order group family satisfies `CDH` or `DDH` for a setup distribution, then the expected
inverse group order `n ↦ ∑' d, setup n d * (F.order d)⁻¹` is negligible, with no separate
lower-bound hypothesis on the group orders. Under `CDH`, the adversary always outputs the identity
element `0` and succeeds whenever `a = 0` or `b = 0` (so at least when `a = 0`, which occurs with
probability `1 / q`). Under `DDH`, the distinguisher tests whether the candidate shared element is
the identity: it succeeds with probability `1 / q + (q - 1) / q²` on real triples and `1 / q` on
random ones, so the expected inverse order is at most twice its advantage. The DDH bound is not
derived from the CDH bound, because `DDH.cdh`, which turns DDH into CDH, itself needs a negligible
inverse-order bound as a hypothesis.

Clients can use these bounds without importing Naor–Reingold or ElGamal.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ddhZeroDistinguisher`: PPT DDH distinguisher testing whether
  the candidate shared group element `w` is `0`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_inv_order`: `F.DDH` implies that the expected
  inverse group order (and along a deterministic schedule `d`, `(F.order (d n) : ℝ≥0)⁻¹`) is
  negligible.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.toCDH`: unconditional `F.DDH setup → F.CDH setup`
  without a uniform group-order lower-bound floor.
* `Cslib.Crypto.PrimeOrderGroupFamily.CDH.negligible_expected_inv_order`: `F.CDH setup` implies
  that the expected inverse group order is negligible.
* `Cslib.Crypto.PrimeOrderGroupFamily.CDH.negligible_inv_order`: deterministic-schedule corollary
  in the `(F.order (d n) : ℝ≥0)⁻¹` form.
* `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_ne_top`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_le_mul_expected_inv_order`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_bind_le_mul_expected_inv_order`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_le_expected_inv_order`: finiteness and
  averaging a pointwise `a + b / F.order d`, `c / F.order d`, or `(F.order d)⁻¹` advantage or
  success-probability bound over `setup` yields the corresponding expected inverse group-order
  bound.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_cdhGame_le_advantage_ddh_add_inv_order`:
  quantitative setup-averaged CDH-to-DDH reduction without a uniform group-order floor.
* `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_le_mul_advantage_bind`,
  `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_le_two_mul_advantage_of_inv_sq`: bounding
  the expected inverse group order from a pointwise acceptance gap on supported group descriptions.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhZeroDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_le_two_mul_advantage_ddh`: PPT witness for
  `ddhZeroDistinguisher` and concrete inverse-order bound by `2 * Game.advantage`.

## References

* [BonehShoup2023], Attack Game 10.5 (`CDH`), Attack Game 10.6 (`DDH`), and Section 12.6.2,
  p. 500 (`1 / q` negligible under `CDH`). The expected-order bounds over arbitrary setup laws are
  original.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.PMF Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Test whether the candidate shared element is the identity (original). -/
def ddhZeroDistinguisher (F : PrimeOrderGroupFamily) : F.DDHDistinguisher :=
  fun _ _ _ _ w => pure (decide (w = 0))

/-- Uniform strict-PPT witness for `ddhZeroDistinguisher F` (original). -/
theorem isPPT_ddhZeroDistinguisher (F : PrimeOrderGroupFamily) :
    (ddhZeroDistinguisher F).IsPPT := by
  refine (ComputableInPolyTime.isPPTOn (f := fun x : F.DDHInput =>
    decide (F.encode x.groupParameters x.candidateShared = F.encode x.groupParameters 0))
    (by fun_prop)).congr fun x => ?_
  simp [ddhZeroDistinguisher, (F.encode_injective _).eq_iff]

/-- If `f d` accepts with probability exceeding `g d` by at least `(c * F.order d)⁻¹` (written
without division as `(c : ℝ≥0∞) * g d true + (F.order d : ℝ≥0∞)⁻¹ ≤ (c : ℝ≥0∞) * f d true`) on
every supported group description `d`, then the expected inverse group order
`(∑' d, setup d * (F.order d)⁻¹).toNNReal` is at most
`c * Game.advantage (setup.bind f) (setup.bind g)` (original). -/
theorem expected_inv_order_le_mul_advantage_bind (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (f g : F.Desc → Game) (c : ℝ≥0)
    (h : ∀ d ∈ setup.support,
      (c : ℝ≥0∞) * g d true + (F.order d : ℝ≥0∞)⁻¹ ≤ (c : ℝ≥0∞) * f d true) :
    (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      c * Game.advantage (setup.bind f) (setup.bind g) := by
  set E := ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹
  have hsum : (c : ℝ≥0∞) * (setup.bind g) true + E ≤ (c : ℝ≥0∞) * (setup.bind f) true := by
    simp only [PMF.bind_apply, E, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ setup.support
    · calc (c : ℝ≥0∞) * (setup d * g d true) + setup d * (F.order d : ℝ≥0∞)⁻¹
          = setup d * ((c : ℝ≥0∞) * g d true + (F.order d : ℝ≥0∞)⁻¹) := by ring
        _ ≤ setup d * ((c : ℝ≥0∞) * f d true) := mul_le_mul_of_nonneg_left (h d hd) zero_le
        _ = (c : ℝ≥0∞) * (setup d * f d true) := by ring
    · simp [(PMF.apply_eq_zero_iff setup d).mpr hd]
  have hf_top : (c : ℝ≥0∞) * (setup.bind f) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hg_top : (c : ℝ≥0∞) * (setup.bind g) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hE_top : E ≠ ⊤ := ne_top_of_le_ne_top hf_top (le_add_self.trans hsum)
  have hnn : c * Game.succProbability (setup.bind g) + E.toNNReal ≤
      c * Game.succProbability (setup.bind f) := by
    have hmono := ENNReal.toNNReal_mono hf_top hsum
    rwa [ENNReal.toNNReal_add hg_top hE_top, ENNReal.toNNReal_mul, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_coe] at hmono
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Game.coe_advantage]
  have hreal : (c : ℝ) * Game.succProbability (setup.bind g) + E.toNNReal ≤
      (c : ℝ) * Game.succProbability (setup.bind f) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul] using NNReal.coe_le_coe.mpr hnn
  refine (le_sub_iff_add_le'.mpr hreal).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (NNReal.coe_nonneg c)

/-- Specialization of `expected_inv_order_le_mul_advantage_bind` to an identity test that accepts
with probability `(F.order d)⁻¹` in `f d` and `(F.order d)⁻¹ * (F.order d)⁻¹` in `g d` (original).
-/
theorem expected_inv_order_le_two_mul_advantage_of_inv_sq (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (f g : F.Desc → Game)
    (hf : ∀ d, f d true = (F.order d : ℝ≥0∞)⁻¹)
    (hg : ∀ d, g d true = (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹) :
    (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage (setup.bind f) (setup.bind g) := by
  refine F.expected_inv_order_le_mul_advantage_bind setup f g 2 fun d _ => ?_
  rw [hf d, hg d, ENNReal.coe_ofNat, ← mul_assoc]
  have h2inv : (2 : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (F.prime_order d).two_le) zero_le).trans
      (ENNReal.mul_inv_le_one _)
  exact (add_le_add ((mul_le_mul_of_nonneg_right h2inv zero_le).trans_eq (one_mul _))
    le_rfl).trans_eq (two_mul _).symm

/-- For any setup distribution `setup`, the expected inverse group order
`∑' d, setup n d * (F.order d)⁻¹` is at most twice the DDH advantage of testing whether the
candidate shared element is the identity (original). -/
theorem expected_inv_order_le_two_mul_advantage_ddh (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage (F.ddhRealGame setup (ddhZeroDistinguisher F) n)
        (F.ddhRandomGame setup (ddhZeroDistinguisher F) n) := by
  rw [F.ddhRealGame_eq, F.ddhRandomGame_eq]
  refine F.expected_inv_order_le_mul_advantage_bind (setup n) _ _ 2 fun d _ => ?_
  let _ : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  have hreal : ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
      (ddhZeroDistinguisher F n d)) true =
      (2 * (F.order d : ℝ≥0∞) - 1) / (F.order d : ℝ≥0∞) ^ 2 := by
    simpa only [ddhRealExperiment, ddhZeroDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, smul_eq_zero, F.generator_ne_zero, or_false, mul_eq_zero,
      ZMod.card] using
      uniformOfFintype_bind_decide_or_eq_apply_true (0 : ZMod (F.order d)) (0 : ZMod (F.order d))
  have hideal : ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
      (ddhZeroDistinguisher F n d)) true = (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [ddhRandomExperiment, ddhZeroDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, smul_eq_zero, F.generator_ne_zero, or_false, PMF.bind_const]
    simpa only [eq_comm, ZMod.card] using uniformOfFintype_bind_decide_eq_apply_true
      (0 : ZMod (F.order d))
  rw [hreal, hideal]
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hq0 : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : (F.order d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h21 : 2 * (F.order d : ℝ≥0∞) - 1 = ((2 * F.order d - 1 : ℕ) : ℝ≥0∞) := by
    refine (ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_).symm
    norm_cast
    omega
  have hnum : 3 * (F.order d : ℝ≥0∞) ≤ 2 * (2 * (F.order d : ℝ≥0∞) - 1) := by
    rw [h21]
    exact_mod_cast (by omega : 3 * F.order d ≤ 2 * (2 * F.order d - 1))
  calc ((2 : ℝ≥0) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ + (F.order d : ℝ≥0∞)⁻¹
      = (3 * (F.order d : ℝ≥0∞)) / (F.order d : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.coe_ofNat, div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop),
          mul_assoc, ← mul_assoc (F.order d : ℝ≥0∞) _ _, ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
        ring
    _ ≤ (2 * (2 * (F.order d : ℝ≥0∞) - 1)) / (F.order d : ℝ≥0∞) ^ 2 :=
        ENNReal.div_le_div_right hnum _
    _ = ((2 : ℝ≥0) : ℝ≥0∞) * ((2 * (F.order d : ℝ≥0∞) - 1) / (F.order d : ℝ≥0∞) ^ 2) := by
        rw [ENNReal.coe_ofNat, mul_div_assoc']

/-- **Expected inverse group order is negligible under `DDH`** (original): if `F.DDH setup` holds,
then `n ↦ (∑' d, setup n d * (F.order d)⁻¹).toNNReal` is negligible. -/
theorem DDH.negligible_expected_inv_order {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
  negligible_of_le
    ((hDDH (ddhZeroDistinguisher F) (isPPT_ddhZeroDistinguisher F)).const_mul 2)
    (expected_inv_order_le_two_mul_advantage_ddh F setup)

/-- Along a deterministic group-parameter schedule `d : ℕ → F.Desc`, `F.DDH` at
`fun n => PMF.pure (d n)` implies that `(F.order (d n) : ℝ≥0)⁻¹` is negligible (original). -/
theorem DDH.negligible_inv_order {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n))) :
    Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
  refine hDDH.negligible_expected_inv_order.congr fun n => ?_
  simp [PMF.pure_apply]

/-- Constant-identity CDH adversary that always outputs `0 : F.Carrier d` (original). -/
private def cdhZeroAdversary (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ _ _ _ => pure 0

private theorem isPPT_cdhZeroAdversary (F : PrimeOrderGroupFamily) :
    (cdhZeroAdversary F).IsPPT := by
  refine (ComputableInPolyTime.isPPTOn (f := fun x : F.CDHInput =>
    F.encode x.groupParameters 0) (by fun_prop)).congr fun x => ?_
  simp [cdhZeroAdversary]

/-- For any setup distribution `setup`, the expected inverse group order
`∑' d, setup n d * (F.order d)⁻¹` is at most the CDH success probability of `cdhZeroAdversary`
(original). -/
private theorem expected_inv_order_le_succProbability_cdhZeroAdversary
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (n : ℕ) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.succProbability (F.cdhGame setup (cdhZeroAdversary F) n) := by
  have hcdh (d : F.Desc) :
      (F.order d : ℝ≥0∞)⁻¹ ≤
        (ProbComp.eval (cdhExperiment (F.order d) (F.generator d)
          (cdhZeroAdversary F n d))) true := by
    simp only [cdhExperiment, cdhZeroAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (F.order d)))
    simp [PMF.bind_const, PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card]
  have hsum :
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤
        (F.cdhGame setup (cdhZeroAdversary F) n) true := by
    simp only [cdhGame, Game.withSetup, PMF.bind_apply]
    exact tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hcdh d) zero_le
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hsum

/-- **Expected inverse group order is negligible under `CDH`** (original): if `F.CDH setup` holds,
then `n ↦ (∑' d, setup n d * (F.order d)⁻¹).toNNReal` is negligible. -/
theorem CDH.negligible_expected_inv_order {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.CDH setup) :
    Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
  negligible_of_le (hCDH (cdhZeroAdversary F) (isPPT_cdhZeroAdversary F))
    (expected_inv_order_le_succProbability_cdhZeroAdversary F setup)

/-- Along a deterministic group-parameter schedule `d : ℕ → F.Desc`, `F.CDH` at
`fun n => PMF.pure (d n)` implies that `(F.order (d n) : ℝ≥0)⁻¹` is negligible
([BonehShoup2023], §12.6.2, p. 500). -/
theorem CDH.negligible_inv_order {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hCDH : F.CDH (fun n => PMF.pure (d n))) :
    Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
  refine hCDH.negligible_expected_inv_order.congr fun n => ?_
  simp [PMF.pure_apply]

/-- For any setup distribution `setup`, the expected inverse group order
`∑' d, setup d * (F.order d)⁻¹` is finite (`≠ ⊤`). -/
theorem expected_inv_order_ne_top (F : PrimeOrderGroupFamily) (setup : PMF F.Desc) :
    ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (tsum_le_tsum fun d => mul_le_of_le_one_right zero_le
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)))

/-- If `Game.advantage (f d) (g d) ≤ a + b * (F.order d)⁻¹` on every supported group description
`d`, then averaging over `setup` yields advantage at most
`a + b * (∑' d, setup d * (F.order d)⁻¹).toNNReal`. -/
theorem advantage_bind_le_add_mul_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (a b : ℝ≥0) (f g : F.Desc → Game)
    (h : ∀ d ∈ setup.support, Game.advantage (f d) (g d) ≤ a + b * (F.order d : ℝ≥0)⁻¹) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      a + b * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (F.expected_inv_order_ne_top setup)]
  exact Game.coe_advantage_bind_le_affine_tsum setup f g fun d hd => by
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hq0, ENNReal.coe_natCast] using
      ENNReal.coe_le_coe.mpr (h d hd)

/-- If `Game.advantage (f d) (g d) ≤ c / F.order d` on every supported group description `d`, then
averaging over `setup` yields advantage at most
`c * (∑' d, setup d * (F.order d)⁻¹).toNNReal`. -/
theorem advantage_bind_le_mul_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (c : ℝ≥0) (f g : F.Desc → Game)
    (h : ∀ d ∈ setup.support, Game.advantage (f d) (g d) ≤ c / (F.order d : ℝ≥0)) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      c * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  simpa only [zero_add] using
    F.advantage_bind_le_add_mul_expected_inv_order setup 0 c f g fun d hd => by
      simpa only [zero_add, div_eq_mul_inv] using h d hd

/-- If `Game.succProbability (f d) ≤ c / F.order d` on every supported group description `d`, then
averaging over `setup` yields success probability at most
`c * (∑' d, setup d * (F.order d)⁻¹).toNNReal`. -/
theorem succProbability_bind_le_mul_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (c : ℝ≥0) (f : F.Desc → Game)
    (h : ∀ d ∈ setup.support, Game.succProbability (f d) ≤ c / (F.order d : ℝ≥0)) :
    Game.succProbability (setup.bind f) ≤
      c * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hbind := F.advantage_bind_le_mul_expected_inv_order setup c f (fun _ => PMF.pure false)
    fun d hd => by simpa only [Game.advantage_pure_false] using h d hd
  simpa only [PMF.bind_const, Game.advantage_pure_false] using hbind

/-- If `Game.advantage (f d) (g d) ≤ (F.order d)⁻¹` for every group description `d`, then
averaging over `setup` yields advantage at most `(∑' d, setup d * (F.order d)⁻¹).toNNReal`. -/
theorem advantage_bind_le_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (f g : F.Desc → Game)
    (h : ∀ d, Game.advantage (f d) (g d) ≤ (F.order d : ℝ≥0)⁻¹) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  simpa only [one_mul] using
    F.advantage_bind_le_mul_expected_inv_order setup 1 f g fun d _ => by
      simpa only [one_div] using h d

/-- **Quantitative setup-averaged reduction from CDH to DDH**: without any uniform group-order
lower bound, any CDH adversary's success probability at parameter `n` is at most the DDH
distinguishing advantage of `cdhToDDHDistinguisher adversary` plus the expected inverse group order
`(∑' d, setup n d * (F.order d)⁻¹).toNNReal`. -/
theorem succProbability_cdhGame_le_advantage_ddh_add_inv_order
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (adversary : F.CDHAdversary) (n : ℕ) :
    Game.succProbability (F.cdhGame setup adversary n) ≤
      Game.advantage (F.ddhRealGame setup (F.cdhToDDHDistinguisher adversary) n)
        (F.ddhRandomGame setup (F.cdhToDDHDistinguisher adversary) n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hrand : Game.succProbability
      (F.ddhRandomGame setup (F.cdhToDDHDistinguisher adversary) n) ≤
      1 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    refine F.succProbability_bind_le_mul_expected_inv_order (setup n) 1 _ fun d _ => ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    exact probability_ddhRandomExperiment_cdhToDDH_le _ _ (F.smul_generator_injective d) _
  rw [one_mul] at hrand
  rw [← Game.advantage_pure_false, ← F.ddhRealGame_cdhToDDHDistinguisher setup adversary n]
  exact (Game.advantage_triangle _
    (F.ddhRandomGame setup (F.cdhToDDHDistinguisher adversary) n) _).trans
    (add_le_add_right (by simpa only [Game.advantage_pure_false] using hrand) _)

/-- Unconditional **DDH implies CDH** over an arbitrary setup distribution `setup`: combines
`DDH.negligible_expected_inv_order` with `succProbability_cdhGame_le_advantage_ddh_add_inv_order`,
avoiding any uniform group-order lower-bound hypothesis (original). -/
theorem DDH.toCDH {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) :
    F.CDH setup := fun A hA =>
  negligible_of_le
    ((hDDH _ (F.isPPT_cdhToDDHDistinguisher hA)).add hDDH.negligible_expected_inv_order)
    (F.succProbability_cdhGame_le_advantage_ddh_add_inv_order setup A)

end Cslib.Crypto.PrimeOrderGroupFamily
