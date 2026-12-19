/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Auxiliary-Input Random Oracle Model (`AI-ROM`): Presampling and OWF / Preimage Inversion

This module re-exports the core `AI-ROM` / `BF-ROM` bit-fixing presampling engine
(`CslibFrontier.Crypto.Models.AIROM.Core`) and proves concrete `BF-ROM` and `AI-ROM` upper bounds
for random-target preimage search and one-way function (OWF) inversion, together with the matching
zero-query full-table preprocessing attack when advice suffices to store the lookup table `R → D`.

## Main definitions

* `Cslib.Crypto.AIROM.roPreimageExp`, `Cslib.Crypto.AIROM.roInvertExp`: random-target preimage
  search and random-oracle OWF inversion experiments.
* `Cslib.Crypto.AIROM.roPreimageGame`, `Cslib.Crypto.AIROM.roInvertGame`: the corresponding
  `AI-ROM` games.
* `Cslib.Crypto.AIROM.fullTableAdversary`: zero-query full-table preprocessing inverter whenever
  `Fintype.card (R → D) ≤ 2 ^ S`.

## Main results

* `Cslib.Crypto.AIROM.pointUpdate_sensitivity_le`: single-point oracle update sensitivity bound
  for `k`-query Boolean oracle programs.
* `Cslib.Crypto.AIROM.bfrom_roPreimage_le`, `Cslib.Crypto.AIROM.bfrom_roInvert_le`: concrete
  `(P, T)`-`BF-ROM` upper bounds `(P + T + 1) / |R|` and `(P + T + 1) / |D| + (P + T + 1) / |R|`.
* `Cslib.Crypto.AIROM.airom_roPreimage_le`, `Cslib.Crypto.AIROM.airom_roInvert_le`,
  `Cslib.Crypto.AIROM.airom_roInvert_le_two`: concrete `(S, T)`-`AI-ROM` preimage and OWF
  inversion upper bounds.
* `Cslib.Crypto.AIROM.succProbability_roInvertGame_fullTable`: zero-query full-table break with
  inversion probability `1`.
* `Cslib.Crypto.AIROM.negligible_airom_roPreimage`, `Cslib.Crypto.AIROM.negligible_airom_roInvert`,
  `Cslib.Crypto.AIROM.negligible_airom_distinguish`: asymptotic `Negligible` lifts for `AI-ROM`
  preimage search, OWF inversion, and distinguishing games under polynomially bounded `(S, T)`.

## References

* [D. Unruh, *Random Oracles and Auxiliary Input*][Unruh2007] (locator not verified)
* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (locator not verified)
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Application: Random-Target Preimage Search and OWF Inversion in `BF-ROM` and `AI-ROM` -/

/-- Random-target preimage search experiment: sample `y ← $ᵗ R`, run `x' ← B y`, query `H x'`, and
accept iff `H x' = y`. -/
@[expose] noncomputable def roPreimageExp {D R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (B : R → ProbOracleComp (fun _ : D => R) D) : ProbOracleComp (fun _ : D => R) Bool := do
  let y ← ProbOracleComp.sample ($ᵗ R)
  let x' ← B y
  let y' ← ProbOracleComp.query x'
  return decide (y' = y)

/-- Random-oracle OWF inversion experiment: sample `x ← $ᵗ D`, compute `y := H x`, run `x' ← B y`,
query `H x'`, and accept iff `H x' = y`. -/
@[expose] noncomputable def roInvertExp {D R : Type} [Fintype D] [Nonempty D] [DecidableEq R]
    (B : R → ProbOracleComp (fun _ : D => R) D) : ProbOracleComp (fun _ : D => R) Bool := do
  let x ← ProbOracleComp.sample ($ᵗ D)
  let y ← ProbOracleComp.query x
  let x' ← B y
  let y' ← ProbOracleComp.query x'
  return decide (y' = y)

/-- `roPreimageExp` amplifies a `T`-query inverter to a `(T + 1)`-query experiment. -/
theorem isQueryBounded_roPreimageExp {D R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    {T : ℕ} {B : R → ProbOracleComp (fun _ : D => R) D} (hB : ∀ y, (B y).IsQueryBounded T) :
    (roPreimageExp B).IsQueryBounded (T + 1) := by
  unfold roPreimageExp
  simpa using (IsQueryBounded.sample ($ᵗ R)).bind fun y =>
    (hB y).bind fun x' => (IsQueryBounded.query x').bind fun _ => .pure _ 0

/-- `roInvertExp` amplifies a `T`-query inverter to a `(T + 2)`-query experiment. -/
theorem isQueryBounded_roInvertExp {D R : Type} [Fintype D] [Nonempty D] [DecidableEq R]
    {T : ℕ} {B : R → ProbOracleComp (fun _ : D => R) D} (hB : ∀ y, (B y).IsQueryBounded T) :
    (roInvertExp B).IsQueryBounded (T + 2) := by
  unfold roInvertExp
  refine ((IsQueryBounded.sample ($ᵗ D)).bind fun x =>
    (IsQueryBounded.query x).bind fun y =>
      (hB y).bind fun x' => (IsQueryBounded.query x').bind fun _ => .pure _ 0).mono (by omega)

/-- The `AI-ROM` random-target preimage search game. -/
@[expose] noncomputable def roPreimageGame {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (A : AIROMAdversary D R S R D) : Game :=
  airomGame roPreimageExp A

/-- The `AI-ROM` random-oracle OWF inversion game. -/
@[expose] noncomputable def roInvertGame {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (A : AIROMAdversary D R S R D) : Game :=
  airomGame roInvertExp A

/-- Unfold `roPreimageGame` into `airomGame roPreimageExp`. -/
@[simp, scoped grind =]
theorem roPreimageGame_eq {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    [DecidableEq R] {S : ℕ} (A : AIROMAdversary D R S R D) :
    roPreimageGame A = airomGame roPreimageExp A := rfl

/-- Unfold `roInvertGame` into `airomGame roInvertExp`. -/
@[simp, scoped grind =]
theorem roInvertGame_eq {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D] [Fintype R]
    [Nonempty R] [DecidableEq R] {S : ℕ} (A : AIROMAdversary D R S R D) :
    roInvertGame A = airomGame roInvertExp A := rfl

private theorem sum_mul_scalar_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (c : ℝ) (f : ι → κ → ℝ) :
    (∑ i : ι, a i * (c * ∑ j : κ, f i j)) = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
  calc (∑ i : ι, a i * (c * ∑ j : κ, f i j))
      = ∑ i : ι, ∑ j : κ, c * (a i * f i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : κ, ∑ i : ι, c * (a i * f i j) := Finset.sum_comm
    _ = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private theorem inv_mul_sum_fin_le (m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ} (h : ∀ a, f a ≤ B) :
    ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), f a ≤ B :=
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), f a
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _a : Fin (m + 1), B := by
        gcongr with a
        exact h a
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]

/-- Point-update sensitivity of any `k`-query Boolean oracle program: summing the output shift over
all single-point updates `Function.update H x y` is at most `k`. -/
theorem pointUpdate_sensitivity_le {D R : Type} [Fintype D] [DecidableEq D]
    {prog : ProbOracleComp (fun _ : D => R) Bool} {k : ℕ}
    (hprog : prog.IsQueryBounded k) (H : D → R) (y : R) :
    ∑ x : D, |Pr[ProbOracleComp.run prog fun q => pure (Function.update H x y q)] -
      Pr[ProbOracleComp.run prog fun q => pure (H q)]| ≤ (k : ℝ) := by
  induction hprog with
  | pure b n => simp
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      calc ∑ x : D, |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
              fun q => pure (Function.update H x y q)] -
            Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) fun q => pure (H q)]|
          = ∑ x : D, |((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
              Pr[ProbOracleComp.run (cont a) fun q => pure (Function.update H x y q)] -
            ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
              Pr[ProbOracleComp.run (cont a) fun q => pure (H q)]| :=
            Finset.sum_congr rfl fun x _ => by rw [prob_run_query_inl, prob_run_query_inl]
        _ ≤ ∑ x : D, ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
              |Pr[ProbOracleComp.run (cont a) fun q => pure (Function.update H x y q)] -
                Pr[ProbOracleComp.run (cont a) fun q => pure (H q)]| := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), ∑ x : D,
              |Pr[ProbOracleComp.run (cont a) fun q => pure (Function.update H x y q)] -
                Pr[ProbOracleComp.run (cont a) fun q => pure (H q)]| := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (n : ℝ) := inv_mul_sum_fin_le m _ ih
    | inr q =>
      have heq :
          ∑ x : D, |Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
              fun q => pure (Function.update H x y q)] -
            Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) fun q => pure (H q)]| =
          ∑ x : D, |Pr[ProbOracleComp.run (cont (Function.update H x y q))
              fun d => pure (Function.update H x y d)] -
            Pr[ProbOracleComp.run (cont (H q)) fun d => pure (H d)]| :=
        Finset.sum_congr rfl fun x _ => by rw [prob_run_query_inr, prob_run_query_inr]
      rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
      simp only [Sum.elim_inr]
      have hq_le : |Pr[ProbOracleComp.run (cont (Function.update H q y q))
            fun d => pure (Function.update H q y d)] -
          Pr[ProbOracleComp.run (cont (H q)) fun d => pure (H d)]| ≤ 1 := by
        simpa only [Game.coe_advantage, Game.coe_succProbability] using
          NNReal.coe_le_one.mpr (Game.advantage_le_one
            (ProbComp.eval (ProbOracleComp.run (cont (Function.update H q y q))
              fun d => pure (Function.update H q y d)))
            (ProbComp.eval (ProbOracleComp.run (cont (H q)) fun d => pure (H d))))
      have hrest :
          ∑ x ∈ Finset.univ.erase q,
            |Pr[ProbOracleComp.run (cont (Function.update H x y q))
                fun d => pure (Function.update H x y d)] -
              Pr[ProbOracleComp.run (cont (H q)) fun d => pure (H d)]| ≤ (n : ℝ) := by
        calc _ = ∑ x ∈ Finset.univ.erase q,
              |Pr[ProbOracleComp.run (cont (H q)) fun d => pure (Function.update H x y d)] -
                Pr[ProbOracleComp.run (cont (H q)) fun d => pure (H d)]| :=
              Finset.sum_congr rfl fun x hx => by
                rw [Function.update_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))]
          _ ≤ ∑ x : D,
              |Pr[ProbOracleComp.run (cont (H q)) fun d => pure (Function.update H x y d)] -
                Pr[ProbOracleComp.run (cont (H q)) fun d => pure (H d)]| :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
          _ ≤ (n : ℝ) := ih (H q)
      cast_linarith

section PreimageBounds

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]

private noncomputable def hitTargetProg (y : R) (p : ProbOracleComp (fun _ : D => R) D) :
    ProbOracleComp (fun _ : D => R) Bool := do
  let x' ← p
  let y' ← ProbOracleComp.query x'
  return decide (y' = y)

omit [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] in
private theorem hitTargetProg_bind {α : Type} (y : R) (p : ProbOracleComp (fun _ : D => R) α)
    (cont : α → ProbOracleComp (fun _ : D => R) D) :
    hitTargetProg y (p >>= cont) = p >>= fun a => hitTargetProg y (cont a) := by
  simp [hitTargetProg, bind_assoc]

private theorem bfrom_roPreimage_eq_avg {P : ℕ} (O : BitFixingOracle D R P)
    (B : R → ProbOracleComp (fun _ : D => R) D) :
    (Game.succProbability (bfromGame O roPreimageExp B) : ℝ) =
      (Fintype.card R : ℝ)⁻¹ * ∑ y : R, Pr[evalAgainstOracle O.toPMF (hitTargetProg y (B y))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : D → R) :
      Pr[(roPreimageExp B).run fun x => pure (H x)] =
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R, Pr[(hitTargetProg y (B y)).run fun x => pure (H x)] := by
    unfold roPreimageExp hitTargetProg
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  exact sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card R : ℝ)⁻¹
    (fun H y => Pr[(hitTargetProg y (B y)).run fun x => pure (H x)])

private theorem cylinderAcc_hitTarget_le {P : ℕ} (O : BitFixingOracle D R P) {y : R}
    (hyI : ∀ x ∈ O.fixed, O.vals x ≠ y) {p : ProbOracleComp (fun _ : D => R) D} {k : ℕ}
    (hp : p.IsQueryBounded k) :
    ∀ (J : Finset D), Disjoint J O.fixed → ∀ (z : D → R), (∀ x ∈ J, z x ≠ y) →
      cylinderAcc O.toPMF J z (hitTargetProg y p) ≤
        (((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure x' n =>
    intro J hJI z hyJ
    rw [show hitTargetProg y (pure x') =
        OracleComp.query (Sum.inr x') >>= fun y' => pure (decide (y' = y)) by
      simp [hitTargetProg, ProbOracleComp.query]]
    by_cases hxI : x' ∈ O.fixed
    · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun H hH => (O.mem_support_toPMF_iff H).mp hH)
        hxI, decide_eq_false (hyI x' hxI), cylinderAcc_pure_false]
      positivity
    · by_cases hxJ : x' ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ, decide_eq_false (hyJ x' hxJ),
          cylinderAcc_pure_false]
        positivity
      · rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.sum_eq_single y]
        · have hJI' : Disjoint (insert x' J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩
          rw [decide_eq_true rfl, cylinderAcc_pure_true,
            O.toPMF_cylinder_toReal hJI' (Function.update z x' y),
            Finset.card_insert_of_notMem hxJ, pow_succ,
            show 1 / ((Fintype.card R : ℝ) ^ J.card * (Fintype.card R : ℝ)) =
              (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) by ring]
          have h1le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          gcongr
        · exact fun r _ hne => by rw [decide_eq_false hne, cylinderAcc_pure_false]
        · exact fun h => absurd (Finset.mem_univ _) h
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    cases q with
    | inl m =>
      rw [hitTargetProg_bind, cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      exact inv_mul_sum_fin_le m _ fun a => ih a J hJI z hyJ
    | inr q =>
      rw [hitTargetProg_bind]
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z hyJ).trans (by gcongr; omega)
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih (z q) J hJI z hyJ).trans (by gcongr; omega)
        · rw [cylinderAcc_split_coord O.toPMF z hqJ fun r => hitTargetProg y (cont r),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
          have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
          have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
          have hy_le : cylinderAcc O.toPMF (insert q J) (Function.update z q y)
              (hitTargetProg y (cont y)) ≤ 1 / (Fintype.card R : ℝ) ^ (J.card + 1) := by
            simpa only [O.toPMF_cylinder_toReal hJI', hcard'] using
              cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q y)
                (hitTargetProg y (cont y))
          have hrest : ∑ r ∈ Finset.univ.erase y,
              cylinderAcc O.toPMF (insert q J) (Function.update z q r) (hitTargetProg y (cont r)) ≤
                (Fintype.card R : ℝ) * ((((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
                  (1 / (Fintype.card R : ℝ) ^ (J.card + 1))) := by
            calc _ ≤ ∑ _r ∈ Finset.univ.erase y, (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
                    (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hry : r ≠ y := Finset.ne_of_mem_erase hr
                  rw [← hcard']
                  refine ih r (insert q J) hJI' (Function.update z q r) fun x hx => ?_
                  rcases Finset.mem_insert.mp hx with rfl | hxJ
                  · simp [hry]
                  · simp [show x ≠ q from fun h => hqJ (h ▸ hxJ), hyJ x hxJ]
              _ ≤ ∑ _r : R, (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
                    (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          refine (add_le_add hy_le hrest).trans_eq ?_
          rw [pow_succ]
          push_cast
          field_simp [hR_pos.ne']
          ring

/-- **BF-ROM Random-Target Preimage Bound.** Against any `P`-bit-fixing oracle `O`, every
`T`-query algorithm finds a preimage of a uniform target `y ← $ᵗ R` with probability at most
`(P + T + 1) / |R|`. -/
theorem bfrom_roPreimage_le {P T : ℕ} (O : BitFixingOracle D R P)
    (B : R → ProbOracleComp (fun _ : D => R) D) (hB : ∀ y, (B y).IsQueryBounded T) :
    (Game.succProbability (bfromGame O roPreimageExp B) : ℝ) ≤
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [bfrom_roPreimage_eq_avg]
  let img : Finset R := O.fixed.image O.vals
  calc (Fintype.card R : ℝ)⁻¹ * ∑ y : R, Pr[evalAgainstOracle O.toPMF (hitTargetProg y (B y))]
      ≤ (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
          ((if y ∈ img then (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
        gcongr with y
        by_cases hy : y ∈ img
        · rw [ite_eq_left hy]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hy, zero_add]
          simpa only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] using
            cylinderAcc_hitTarget_le O (fun x hx hEq => hy (Finset.mem_image.mpr ⟨x, hx, hEq⟩))
              (hB y) ∅ (Finset.disjoint_empty_left _) O.vals
              (fun _ hx => absurd hx (Finset.notMem_empty _))
    _ = ((img.card : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hR_pos.ne', inv_mul_eq_div]
    _ ≤ ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        gcongr
        cast_linarith [(Finset.card_image_le (f := O.vals)).trans O.card_le]

private theorem expected_pointUpdate_sensitivity_le {P T : ℕ} (O : BitFixingOracle D R P)
    (B : R → ProbOracleComp (fun _ : D => R) D) (hB : ∀ y, (B y).IsQueryBounded T) :
    ∑ x : D, (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : D → R, (O.toPMF H).toReal *
      |Pr[(hitTargetProg y (B y)).run fun q => pure (Function.update H x y q)] -
        Pr[(hitTargetProg y (B y)).run fun q => pure (H q)]| ≤ ((T + 1 : ℕ) : ℝ) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc _ = (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : D → R, (O.toPMF H).toReal *
          ∑ x : D, |Pr[(hitTargetProg y (B y)).run fun q => pure (Function.update H x y q)] -
            Pr[(hitTargetProg y (B y)).run fun q => pure (H q)]| := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun H _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (Fintype.card R : ℝ)⁻¹ * ∑ _y : R, ∑ H : D → R, (O.toPMF H).toReal * ((T + 1 : ℕ) : ℝ) := by
        gcongr with y _ H _
        exact pointUpdate_sensitivity_le (by
          unfold hitTargetProg
          simpa using (hB y).bind fun x' => (IsQueryBounded.query x').bind fun _ => .pure _ 0) H y
    _ = ((T + 1 : ℕ) : ℝ) := by
        simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul]

/-- **BF-ROM OWF Inversion Bound.** Against any `P`-bit-fixing oracle `O`, every `T`-query
algorithm inverts `y = H x` (`x ← $ᵗ D`) with probability at most
`(P + T + 1) / |D| + (P + T + 1) / |R|`. -/
theorem bfrom_roInvert_le [Nonempty D] {P T : ℕ} (O : BitFixingOracle D R P)
    (B : R → ProbOracleComp (fun _ : D => R) D) (hB : ∀ y, (B y).IsQueryBounded T) :
    (Game.succProbability (bfromGame O roInvertExp B) : ℝ) ≤
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
        ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  let sens (x : D) : ℝ :=
    (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : D → R, (O.toPMF H).toReal *
      |Pr[(hitTargetProg y (B y)).run fun q => pure (Function.update H x y q)] -
        Pr[(hitTargetProg y (B y)).run fun q => pure (H q)]|
  have hsplit : (Game.succProbability (bfromGame O roInvertExp B) : ℝ) =
      (Fintype.card D : ℝ)⁻¹ * ∑ x : D, ∑ H : D → R, (O.toPMF H).toReal *
        Pr[(hitTargetProg (H x) (B (H x))).run fun q => pure (H q)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : D → R) :
        Pr[(roInvertExp B).run fun q => pure (H q)] =
          (Fintype.card D : ℝ)⁻¹ * ∑ x : D,
            Pr[(hitTargetProg (H x) (B (H x))).run fun q => pure (H q)] := by
      unfold roInvertExp hitTargetProg
      simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
      rw [← Finset.mul_sum]
    simp_rw [hrun]
    exact sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card D : ℝ)⁻¹ _
  rw [hsplit]
  have hpre_eq := bfrom_roPreimage_eq_avg O B
  have hterm (x : D) :
      (∑ H : D → R, (O.toPMF H).toReal *
          Pr[(hitTargetProg (H x) (B (H x))).run fun q => pure (H q)]) ≤
      (if x ∈ O.fixed then (1 : ℝ) else 0) +
        (Game.succProbability (bfromGame O roPreimageExp B) : ℝ) + sens x := by
    by_cases hx : x ∈ O.fixed
    · rw [ite_eq_left hx]
      have hle1 : (∑ H : D → R, (O.toPMF H).toReal *
          Pr[(hitTargetProg (H x) (B (H x))).run fun q => pure (H q)]) ≤ 1 :=
        (Probability.PMF.bind_apply_toReal ..).symm.trans_le
          (Probability.PMF.toReal_apply_le_one _ _)
      have hnn : 0 ≤ sens x := by
        dsimp only [sens]
        positivity
      linarith [NNReal.coe_nonneg (Game.succProbability (bfromGame O roPreimageExp B))]
    · have hprob := congrArg (fun ν : PMF (D → R) =>
        Pr[ν.bind fun H => ProbComp.eval ((hitTargetProg (H x) (B (H x))).run fun q => pure (H q))])
        (O.toPMF_bind_update_uniform hx).symm
      simp only [pmf_norm, Function.update_self, Probability.PMF.bind_apply_toReal,
        Probability.PMF.uniformOfFintype_apply_toReal] at hprob
      rw [ite_eq_right hx, zero_add, hprob]
      simp_rw [← Finset.mul_sum]
      rw [sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card R : ℝ)⁻¹ _, hpre_eq,
        ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun H _ => by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        linarith [le_abs_self
          (Pr[(hitTargetProg y (B y)).run fun q => pure (Function.update H x y q)] -
            Pr[(hitTargetProg y (B y)).run fun q => pure (H q)])]
  calc _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ x : D,
          ((if x ∈ O.fixed then (1 : ℝ) else 0) +
            (Game.succProbability (bfromGame O roPreimageExp B) : ℝ) + sens x) := by
        gcongr with x
        exact hterm x
    _ ≤ (O.fixed.card : ℝ) / (Fintype.card D : ℝ) +
          (Game.succProbability (bfromGame O roPreimageExp B) : ℝ) +
          ((T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul,
          inv_mul_eq_div]
        gcongr
        exact expected_pointUpdate_sensitivity_le O B hB
    _ ≤ ((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
          ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        have hcomb : (O.fixed.card : ℝ) / (Fintype.card D : ℝ) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) ≤
            ((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) := by
          rw [← add_div]
          gcongr
          cast_linarith [O.card_le]
        linarith [bfrom_roPreimage_le O B hB]

/-- **AI-ROM Random-Target Preimage Bound.** Every `(S, T)`-`AI-ROM` adversary finds a preimage of
a uniform target `y ← $ᵗ R` with probability at most
`exp(log 2 * (S + slack) * (T + 1) / P) * ((P + T + 1) / |R|) + 2 ^ (-slack)`. -/
theorem airom_roPreimage_le {S T P : ℕ} (A : AIROMAdversary D R S R D) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (roPreimageGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          (((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [roPreimageGame_eq]
  exact airom_to_bfrom_search_of_le roPreimageExp (fun _ hB => isQueryBounded_roPreimageExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_roPreimage_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM OWF Inversion Bound.** Every `(S, T)`-`AI-ROM` adversary inverts `y = H x` (`x ← $ᵗ D`)
with probability at most
`exp(log 2 * (S + slack) * (T + 2) / P) * ((P + T + 1) / |D| + (P + T + 1) / |R|) + 2 ^ (-slack)`.
-/
theorem airom_roInvert_le [Nonempty D] {S T P : ℕ} (A : AIROMAdversary D R S R D)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (roInvertGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          (((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
            ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [roInvertGame_eq]
  exact airom_to_bfrom_search_of_le roInvertExp (fun _ hB => isQueryBounded_roInvertExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_roInvert_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM OWF Inversion Bound in the Standard Regime `(S + slack) * (T + 2) ≤ P`.** -/
theorem airom_roInvert_le_two [Nonempty D] {S T P : ℕ} (A : AIROMAdversary D R S R D)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (roInvertGame A) : ℝ) ≤
      2 * (((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
            ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc D R P T roInvertExp : ℝ) ≤
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
        ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    let bound : ℝ≥0 :=
      ((P + T + 1 : ℕ) : ℝ≥0) / (Fintype.card D : ℝ≥0) +
        ((P + T + 1 : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)
    have hle : bfromMaxSucc D R P T roInvertExp ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_roInvert_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  rw [roInvertGame_eq]
  exact (airom_to_bfrom_search_two roInvertExp (fun _ hB => isQueryBounded_roInvertExp hB)
    A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

end PreimageBounds

/-! ### Trivial Full-Table Preprocessing Attack -/

/-- Zero-query full-table preprocessing adversary for OWF inversion: when the advice length `S`
suffices to store a preimage lookup table `R → D` (`Fintype.card (R → D) ≤ 2 ^ S`), `preprocess H`
encodes for each `y : R` a preimage of `y` under `H` (when one exists), and `online` returns the
stored preimage with zero oracle queries. -/
noncomputable def fullTableAdversary {D R : Type} [Fintype D] [Nonempty D]
    [Fintype R] [DecidableEq R] {S : ℕ} (hS : Fintype.card (R → D) ≤ 2 ^ S) :
    AIROMAdversary D R S R D :=
  open scoped Classical in
  let hcard : Fintype.card (R → D) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (R → D) ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let dec : BitString S → (R → D) := Function.invFun emb
  let preimageTable (H : D → R) : R → D :=
    Function.extend H id fun _ => Classical.choice ‹Nonempty D›
  { preprocess := fun H => emb (preimageTable H)
    online := fun σ y => pure (dec σ y) }

/-- `fullTableAdversary` makes zero online oracle queries. -/
@[simp]
theorem fullTableAdversary_isQueryBounded {D R : Type} [Fintype D] [Nonempty D]
    [Fintype R] [DecidableEq R] {S : ℕ} (hS : Fintype.card (R → D) ≤ 2 ^ S) :
    (fullTableAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Full-table preprocessing break.** Whenever `|R → D| ≤ 2 ^ S`, the zero-query
`fullTableAdversary` inverts the random oracle with probability `1`. -/
theorem succProbability_roInvertGame_fullTable {D R : Type} [Fintype D] [Nonempty D]
    [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (R → D) ≤ 2 ^ S) :
    Game.succProbability (roInvertGame (fullTableAdversary hS)) = 1 := by
  classical
  have hcard : Fintype.card (R → D) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (R → D) ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hgame : roInvertGame (fullTableAdversary hS) = PMF.pure true := by
    unfold roInvertGame airomGame roInvertExp fullTableAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun emb.injective
      (Function.extend H id fun _ => Classical.choice ‹Nonempty D›)
    change PMF.pure (decide (H (Function.invFun (⇑emb) (emb
      (Function.extend H id fun _ => Classical.choice ‹Nonempty D›)) (H x)) = H x)) = PMF.pure true
    rw [hinv, Function.extend_def]
    have hex : ∃ x₀ : D, H x₀ = H x := ⟨x, rfl⟩
    simp only [dite_eq_left hex, id_eq, Classical.choose_spec hex, decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Asymptotic `AI-ROM` Concrete-to-Asymptotic Bridges -/

private theorem negligible_of_airom_dyadic_bound {c k : ℕ} {S T : ℕ → ℕ}
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    {g : ℕ → Game}
    (hbound : ∀ n, (Game.succProbability (g n) : ℝ) ≤
      (c : ℝ) * ((((S n + (n + 1)) * (T n + k) + T n + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n)) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + k)
  have hP : PolynomiallyBounded P :=
    (hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add (.const k))
  have hle : ∀ n, Game.succProbability (g n) ≤
      (c : ℝ≥0) * (((P n + T n + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)) +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    have hb := hbound n
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    simpa [P] using hb
  negligible using hle

/-- **Asymptotic `AI-ROM` Random-Target Preimage Security.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded advice `S` and online queries `T` has negligible success
probability in `roPreimageGame` whenever `2 ^ n ≤ |R n|`. -/
theorem negligible_airom_roPreimage
    {D R : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (D n) (R n) (S n) (R n) (D n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (roPreimageGame (A n))) := by
  refine negligible_of_airom_dyadic_bound (c := 2) (k := 1) hS hT fun n => ?_
  set P : ℕ := (S n + (n + 1)) * (T n + 1)
  have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := airom_roPreimage_le (A n) (hA n) hP_pos hslack
  have hexp : Real.exp (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((T n + 1 : ℕ) : ℝ) / (P : ℝ)) = 2 := by
    have hP_eq : (P : ℝ) = ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) := by
      dsimp only [P]
      push_cast
      ring
    have hP_ne : (P : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, ← hP_eq, mul_div_cancel_right₀ _ hP_ne, Real.exp_log two_pos]
  have hcardR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
  rw [hexp] at h
  refine h.trans (add_le_add ?_ le_rfl)
  push_cast
  gcongr

/-- **Asymptotic `AI-ROM` OWF Inversion Security.** Any family of `(S n, T n)`-`AI-ROM` adversaries
with polynomially bounded advice `S` and online queries `T` has negligible inversion probability in
`roInvertGame` whenever `2 ^ n ≤ |D n|` and `2 ^ n ≤ |R n|`. -/
theorem negligible_airom_roInvert
    {D R : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardD : ∀ n, 2 ^ n ≤ Fintype.card (D n))
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (D n) (R n) (S n) (R n) (D n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (roInvertGame (A n))) := by
  refine negligible_of_airom_dyadic_bound (c := 4) (k := 2) hS hT fun n => ?_
  set P : ℕ := (S n + (n + 1)) * (T n + 2)
  have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 2 : ℕ) : ℝ) ≤ (P : ℝ) := by
    dsimp only [P]
    cast_linarith
  have h := airom_roInvert_le_two (A n) (hA n) hslack hregime
  have hcardD' : (2 : ℝ) ^ n ≤ (Fintype.card (D n) : ℝ) := by exact_mod_cast hcardD n
  have hcardR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
  have hD : ((P + T n + 1 : ℕ) : ℝ) / (Fintype.card (D n) : ℝ) ≤
      ((P + T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  have hR : ((P + T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
      ((P + T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  rw [Nat.cast_ofNat]
  linarith

/-- **Asymptotic `AI-ROM` Distinguishing Bridge.** Lifting `airom_to_bfrom_distinguish` directly:
if `S, T_exp` are polynomially bounded, `P` satisfies `1 ≤ P n` and `Negligible (fun n => (P n)⁻¹)`,
and the `(P n, T n)`-`BF-ROM` distinguishing advantage between `exp₀ n` and `exp₁ n` is negligible,
then any `(S n, T n)`-`AI-ROM` adversary has negligible distinguishing advantage. -/
theorem negligible_airom_distinguish
    {D R γ α : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T T_exp P : ℕ → ℕ} (hS : PolynomiallyBounded S) (hTexp : PolynomiallyBounded T_exp)
    (hP_pos : ∀ n, 1 ≤ P n) (hP_neg : Negligible (fun n => ((P n : ℝ≥0))⁻¹))
    (exp₀ exp₁ : ∀ n, (γ n → ProbOracleComp (fun _ : D n => R n) (α n)) →
      ProbOracleComp (fun _ : D n => R n) Bool)
    (hexp₀ : ∀ n (B : γ n → ProbOracleComp (fun _ : D n => R n) (α n)),
      (∀ c, (B c).IsQueryBounded (T n)) → (exp₀ n B).IsQueryBounded (T_exp n))
    (hexp₁ : ∀ n (B : γ n → ProbOracleComp (fun _ : D n => R n) (α n)),
      (∀ c, (B c).IsQueryBounded (T n)) → (exp₁ n B).IsQueryBounded (T_exp n))
    (hbf : Negligible (fun n => bfromMaxAdvantage (D n) (R n) (P n) (T n) (exp₀ n) (exp₁ n)))
    (A : ∀ n, AIROMAdversary (D n) (R n) (S n) (γ n) (α n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (airomGame (exp₀ n) (A n))
      (airomGame (exp₁ n) (A n))) := by
  let c : ℝ≥0 := Real.toNNReal (2 * Real.log 2)
  have hle : ∀ n,
      Game.advantage (airomGame (exp₀ n) (A n)) (airomGame (exp₁ n) (A n)) ≤
        bfromMaxAdvantage (D n) (R n) (P n) (T n) (exp₀ n) (exp₁ n) +
          c * (((S n + (n + 1)) * T_exp n : ℕ) : ℝ≥0) / (P n : ℝ≥0) +
          ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := airom_to_bfrom_distinguish (exp₀ n) (exp₁ n) (hexp₀ n) (hexp₁ n)
      (A n) (hA n) (hP_pos n) hslack
    have hc_eq : (c : ℝ) = 2 * Real.log 2 :=
      Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
    refine h.trans_eq ?_
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    push_cast [hc_eq]
    ring
  negligible using hle

/-! ### Checked Concrete Non-Vacuity and Boundary Witnesses -/

/-- Non-vacuity witness on `BitString 10`: concrete parameters `(S, T, slack, P) = (2, 1, 2, 12)`
satisfy `(S + slack) * (T + 1) / P < 1` and yield OWF inversion probability `< 1 / 2`. -/
private example
    (A : AIROMAdversary (BitString 10) (BitString 10) 2 (BitString 10) (BitString 10))
    (hA : A.IsQueryBounded 1) :
    (((2 : ℝ) + 2) * ((1 + 1 : ℕ) : ℝ) / (12 : ℝ) < 1) ∧
    (Game.succProbability (roInvertGame A) : ℝ) < 1 / 2 := by
  refine ⟨by norm_num, ?_⟩
  have hbound := airom_roInvert_le_two A hA (P := 12) (slack := 2) (by norm_num) (by norm_num)
  have hcard : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hcard, h2pow] at hbound
  linarith [show (2 : ℝ) * (((12 + 1 + 1 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ) +
      ((12 + 1 + 1 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ)) + 1 / 4 < 1 / 2 by norm_num]

/-- Non-vacuity witness for `airom_to_bfrom_distinguish`: at `(S, T, T_exp, slack, P) =
(2, 1, 2, 2, 32)` on `BitString 10`, the distinguishing presampling overhead is strictly `< 1`. -/
private example
    (exp₀ exp₁ :
      (BitString 10 → ProbOracleComp (fun _ : BitString 10 => BitString 10) (BitString 10)) →
        ProbOracleComp (fun _ : BitString 10 => BitString 10) Bool)
    (hexp₀ : ∀ B, (∀ c, (B c).IsQueryBounded 1) → (exp₀ B).IsQueryBounded 2)
    (hexp₁ : ∀ B, (∀ c, (B c).IsQueryBounded 1) → (exp₁ B).IsQueryBounded 2)
    (A : AIROMAdversary (BitString 10) (BitString 10) 2 (BitString 10) (BitString 10))
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (airomGame exp₀ A) (airomGame exp₁ A) : ℝ) <
      (bfromMaxAdvantage (BitString 10) (BitString 10) 32 1 exp₀ exp₁ : ℝ) + 1 := by
  have h := airom_to_bfrom_distinguish exp₀ exp₁ hexp₀ hexp₁ A hA (P := 32) (by decide)
    (slack := 2) (by norm_num)
  have hlog : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow] at h
  linarith

/-- Concrete zero-query full-table break on `BitString 2`: `S = 8` advice bits suffice for
`Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8` and yield inversion probability `1`. -/
private example :
    ∃ (hS : Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8),
      (fullTableAdversary hS).IsQueryBounded 0 ∧
        Game.succProbability (roInvertGame (fullTableAdversary hS)) = 1 := by
  have hS : Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8 := by simp [BitString]
  exact ⟨hS, fullTableAdversary_isQueryBounded hS, succProbability_roInvertGame_fullTable hS⟩

/-- Smoke check for `IsDense` and the `scoped grind_pattern` on `BitFixingOracle.card_le`. -/
private example (O : BitFixingOracle (BitString 4) (BitString 4) 5) :
    IsDense 5 0 O.toPMF ∧ O.fixed.card ≤ 5 :=
  ⟨bitFixingOracle_isDense_zero O, by grind⟩

end Cslib.Crypto.AIROM
