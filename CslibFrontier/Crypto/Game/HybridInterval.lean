/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Probability.PMF.Option.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.HybridStep

/-!
# Hybrid hops at an index drawn by bounded rejection sampling

A reduction that guesses which of `L` adjacent hybrids to attack draws a uniform index below `L`.
A strict-PPT reduction draws it with `ProbComp.sampleUniformInterval L t`, which retries a
rejection sampler at most `t` times and fails with probability at most `2^-t`. When the reduction
outputs `false` on failure in both of its experiments, the endpoints are at most `L` times its
advantage apart, plus `2^-t`: given success, the index is uniform, and
`Game.advantage_hybrid_average` telescopes the hops.

## Main results

* `Cslib.Crypto.Game.advantage_hybrid_interval_le`: `adv(G 0, G L) ≤ L · adv + 2^-t`, where `adv`
  compares the experiments that run `G j` and `G (j + 1)` at the drawn index `j`.
* `Cslib.Crypto.Game.eval_bind_sampleUniformInterval_elim`: commutes an outer draw `p` with a
  `ProbComp.sampleUniformInterval d n` branch into the form expected by
  `advantage_hybrid_interval_le`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- **Averaging adjacent hybrids at a bounded-rejection index.** If a reduction draws its index `j`
by `ProbComp.sampleUniformInterval L t` and runs `G j` or `G (j + 1)`, with `false` when the
sampler fails, then the endpoints `G 0` and `G L` are at most `L` times the reduction's advantage
apart, plus the failure bound `2^-t`. -/
theorem advantage_hybrid_interval_le (L t : ℕ) (games : ℕ → Game) :
    advantage (games 0) (games L) ≤ (L : ℝ≥0) * advantage
      ((ProbComp.eval (ProbComp.sampleUniformInterval L t)).bind fun j? =>
        j?.elim (PMF.pure false) games)
      ((ProbComp.eval (ProbComp.sampleUniformInterval L t)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => games (j + 1)) + ((2 : ℝ≥0) ^ t)⁻¹ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have : NeZero L := ⟨hL.ne'⟩
  set μ := ProbComp.eval (ProbComp.sampleUniformInterval L t)
  set s := ProbComp.intervalSuccess L t
  set U := PMF.uniformOfFintype (Fin L)
  have hsplit (k : Option ℕ → Game) (b : Bool) :=
    Probability.PMF.bind_option_apply_of_some μ (U.map Fin.val) s
      (fun v => ProbComp.eval_sampleUniformInterval_some_eq L t v) k b
  have hmass : (μ none).toReal + s = 1 := by
    have h := hsplit (fun _ => PMF.pure true) true
    simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte, mul_one] at h
    ennreal_to_real at h
    linarith
  have havg (H : ℕ → Game) :
      (succProbability (μ.bind fun j? => j?.elim (PMF.pure false) H) : ℝ) =
        s * succProbability (U.bind fun i => H i.val) := by
    simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal, hsplit, Option.elim_none,
      Option.elim_some, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
      ENNReal.toReal_mul, ENNReal.coe_toReal, PMF.bind_map, Function.comp_def]
  set a := (advantage (U.bind fun i => games i.val) (U.bind fun i => games (i.val + 1)) : ℝ)
  have hend : (advantage (games 0) (games L) : ℝ) = L * a := by
    dsimp only [a, U]
    hybrid_step
  have hred : (advantage (μ.bind fun j? => j?.elim (PMF.pure false) games)
      (μ.bind fun j? => j?.elim (PMF.pure false) fun j => games (j + 1)) : ℝ) = s * a := by
    rw [coe_advantage, havg, havg, ← mul_sub, abs_mul, abs_of_nonneg s.coe_nonneg, ← coe_advantage]
  have hfail : (μ none).toReal ≤ ((2 : ℝ) ^ t)⁻¹ := by
    have h := ProbComp.eval_sampleUniformInterval_none_le hL t
    ennreal_to_real at h
    simpa [inv_pow] using h
  have hle : (L : ℝ) * a ≤ 1 := hend ▸ (by exact_mod_cast advantage_le_one _ _)
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, hend, hred, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := μ none))]

/-- Commuting an outer PMF `p` with a `ProbComp.sampleUniformInterval d n` index draw into the
form expected by `Game.advantage_hybrid_interval_le`. -/
theorem eval_bind_sampleUniformInterval_elim {α : Type*} {d : ℕ} (n : ℕ)
    (p : PMF α) (k : Option ℕ → α → ProbComp Bool) (g : ℕ → Game)
    (hnone : ∀ a, ProbComp.eval (k none a) = PMF.pure false)
    (hsome : ∀ j : Fin d, p.bind (fun a => ProbComp.eval (k (some j.val) a)) = g j.val) :
    (p.bind (fun a => ProbComp.eval (ProbComp.sampleUniformInterval d n >>= fun j? => k j? a)) :
        Game) =
    (ProbComp.eval (ProbComp.sampleUniformInterval d n)).bind fun j? =>
      j?.elim (PMF.pure false) g := by
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp [hnone, PMF.bind_const]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simpa only [Option.elim_some] using hsome ⟨j, hj⟩

end Cslib.Crypto.Game
