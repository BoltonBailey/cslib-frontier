/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Game.Statistical
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import CslibFrontier.Languages.Probabilistic.UniformNat
import Mathlib.Data.Nat.Size

/-!
# All-event approximation for bounded modular sampling

The existing finite statistical-distance bound for `ProbComp.sampleModNat` also controls
all events after arbitrary postprocessing. The sampler remains the existing bounded fair-bit
program; no exact uniform sampler for arbitrary moduli is asserted.

## Main results

* `closeTo_uniform_sampleModNat`: uniform residues are close to the actual sampled residues.
* `closeTo_uniform_sampleModNat_residue`: `(Q.size + prec)`-bit residue specialization with bound
  `1 / 2 ^ prec`.
* `Cslib.Crypto.Game.advantage_bind_sampleModNat_fin_le`: replacing a uniform draw on `Fin M` by
  `ProbComp.sampleModNat width M` changes the advantage of any continuation by at most
  `M / 2 ^ width`.
* `Cslib.Crypto.Game.advantage_bind_sampleModNat_fin_fin_le`: the same for two successive draws,
  with bound `(M + N) / 2 ^ width`.
* `Cslib.Crypto.Game.advantage_sampleModNat_zmod_le`: replacing a uniform draw on `ZMod K` by
  `ProbComp.sampleModNat (n + (encNat K).length) K` changes the advantage of any continuation by at
  most `1 / 2 ^ n`.
* `Cslib.Crypto.Game.advantage_sampleModNat_pair_zmod_le`: replacing two independent uniform draws
  on `ZMod q` by `ProbComp.sampleModNat sampleWidth q` changes the advantage of any continuation by
  at most `2 * (q / 2 ^ sampleWidth)`.
-/

public section

namespace Cslib.Probability

open scoped ENNReal NNReal Cslib.Probability.PMF

/-- `sampleModNat width q` read in `ZMod q` is within `q / 2 ^ width` of uniform in `CloseTo`. -/
theorem closeTo_uniform_sampleModNat (width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (ZMod q))
      ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q))
      ((q : ℝ≥0∞) / 2 ^ width) := by
  have hd := ProbComp.dist_map_natCast_eval_sampleModNat_le width q
  rw [dist_comm] at hd
  have hc := closeTo_of_dist_le (ε := (q : ℝ≥0) / 2 ^ width) hd
  rwa [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat] at hc

/-- Rejection-free residue modulo `q` of `ProbComp.sampleModNat (q.size + prec) q` is
`(1 / 2 ^ prec)`-close to uniform on `ZMod q`. -/
theorem closeTo_uniform_sampleModNat_residue (q prec : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (ZMod q))
      ((ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map (Nat.cast : ℕ → ZMod q))
      ((1 : ℝ≥0∞) / 2 ^ prec) :=
  (closeTo_uniform_sampleModNat (q.size + prec) q).mono <| by
    rw [pow_add, mul_comm (2 ^ q.size), ← ENNReal.mul_div_mul_right 1 (2 ^ prec)
      (show (2 : ℝ≥0∞) ^ q.size ≠ 0 by positivity) (by finiteness), one_mul]
    exact ENNReal.div_le_div_right (by exact_mod_cast (Nat.lt_size_self q).le) _

end Cslib.Probability

namespace Cslib.Crypto

open ProbComp Probability
open scoped NNReal Cslib.Probability.PMF

/-- Replacing an exact uniform draw on `Fin M` by `ProbComp.sampleModNat width M` changes
`Game.advantage` of any Boolean continuation by at most `(M : ℝ≥0) / 2 ^ width`. -/
theorem Game.advantage_bind_sampleModNat_fin_le (width M : ℕ) [NeZero M] (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (sampleModNat width M)).bind k)
      ((PMF.uniformOfFintype (Fin M)).bind fun i => k i.val) ≤
      (M : ℝ≥0) / 2 ^ width := by
  have hmod :
      (ProbComp.eval (sampleModNat width M)).bind k =
        ((ProbComp.eval (sampleModNat width M)).map (Nat.cast : ℕ → ZMod M)).bind
          (fun r : ZMod M => k r.val) := by
    rw [PMF.bind_map, eval_sampleModNat, PMF.bind_map, PMF.bind_map]
    congr 1 with x : 1
    simp only [Function.comp_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt x.val (NeZero.pos M))]
  rw [← NNReal.coe_le_coe, hmod, Probability.PMF.uniformOfFintype_fin_bind,
    Game.advantage_eq_nnDist, coe_nnDist]
  exact (PMF.dist_bind_le
    ((ProbComp.eval (sampleModNat width M)).map (Nat.cast : ℕ → ZMod M))
    (PMF.uniformOfFintype (ZMod M)) (fun r : ZMod M => k r.val)).trans
    (by simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using
      ProbComp.dist_map_natCast_eval_sampleModNat_le width M)

/-- Replacing exact uniform draws on `Fin M` and then `Fin N` by two `sampleModNat width` draws
changes `Game.advantage` of any Boolean continuation by at most `(M + N) / 2 ^ width`. -/
theorem Game.advantage_bind_sampleModNat_fin_fin_le (width M N : ℕ) [NeZero M] [NeZero N]
    (k : ℕ → ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (sampleModNat width M)).bind fun i =>
        (ProbComp.eval (sampleModNat width N)).bind fun j => k i j)
      ((PMF.uniformOfFintype (Fin M)).bind fun i =>
        (PMF.uniformOfFintype (Fin N)).bind fun j => k i.val j.val) ≤
      ((M + N : ℕ) : ℝ≥0) / 2 ^ width := by
  refine (Game.advantage_triangle _ ((PMF.uniformOfFintype (Fin M)).bind fun i =>
      (ProbComp.eval (sampleModNat width N)).bind fun j => k i.val j) _).trans ?_
  rw [Nat.cast_add, add_div]
  exact add_le_add
    (advantage_bind_sampleModNat_fin_le width M fun i =>
      (ProbComp.eval (sampleModNat width N)).bind fun j => k i j)
    (Game.advantage_bind_le_nnreal _ _ _ fun i =>
      advantage_bind_sampleModNat_fin_le width N fun j => k i.val j)

/-- Replacing an exact uniform draw on `ZMod K` by `ProbComp.sampleModNat (n + (encNat K).length) K`
changes `Game.advantage` of any Boolean continuation by at most `1 / 2 ^ n`. -/
theorem Game.advantage_sampleModNat_zmod_le (K n : ℕ) [NeZero K] (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (sampleModNat (n + (Turing.MultiTapeTM.encNat K).length) K)).bind k)
      ((PMF.uniformOfFintype (ZMod K)).bind fun x => k x.val) ≤
      1 / 2 ^ n := by
  have h1 := Game.advantage_bind_sampleModNat_fin_le
    (n + (Turing.MultiTapeTM.encNat K).length) K k
  rw [Probability.PMF.uniformOfFintype_fin_bind] at h1
  refine h1.trans ?_
  rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm ((2 : ℝ≥0) ^ n)]
  gcongr
  exact_mod_cast (Nat.lt_size_self K).le

/-- Replacing two independent `ProbComp.sampleModNat sampleWidth q` draws (cast to `ZMod q`) by
two independent exact uniform draws on `ZMod q` changes Boolean game advantage by at most
`2 * (q / 2 ^ sampleWidth)`. -/
theorem Game.advantage_sampleModNat_pair_zmod_le {q : ℕ} [NeZero q] (sampleWidth : ℕ)
    (k : ZMod q → ZMod q → Game) :
    Game.advantage
      ((ProbComp.eval (sampleModNat sampleWidth q)).bind fun a =>
        (ProbComp.eval (sampleModNat sampleWidth q)).bind fun b =>
          k (a : ZMod q) (b : ZMod q))
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b => k a b) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  have h1 := Game.advantage_bind_sampleModNat_fin_fin_le sampleWidth q q
    (fun a b => k (a : ZMod q) (b : ZMod q))
  have h2 :
      ((PMF.uniformOfFintype (Fin q)).bind fun i =>
        (PMF.uniformOfFintype (Fin q)).bind fun j =>
          k (i.val : ZMod q) (j.val : ZMod q)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b => k a b := by
    rw [Probability.PMF.uniformOfFintype_fin_bind (M := q) (f := fun a : ℕ =>
      (PMF.uniformOfFintype (Fin q)).bind fun j => k (a : ZMod q) (j.val : ZMod q))]
    refine congrArg _ (funext fun a => ?_)
    rw [Probability.PMF.uniformOfFintype_fin_bind (M := q) (f := fun b : ℕ =>
      k (a.val : ZMod q) (b : ZMod q))]
    simp only [ZMod.natCast_zmod_val]
  rw [h2] at h1
  refine h1.trans_eq ?_
  rw [Nat.cast_add, ← two_mul, mul_div_assoc]

end Cslib.Crypto
