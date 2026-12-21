/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano
public import CslibFrontier.Languages.Probabilistic.Repeat
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic failure-rate bounds for ideal-random-set Piano PIR

This module proves the probabilistic correctness failure-rate bounds for the ideal-random-set Piano
client-preprocessing PIR scheme `pianoIdealScheme`
(`CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano`), after
[Zhou, Park, Zheng and Shi, Theorem 3.3, Lemma C.2 & Theorem C.3][ZhouParkZhengShi2024].

* **Marginal primary-table uniformity** (`eval_primarySets_runOnlineSteps_pianoIdealScheme`):
  starting from `(pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db` and executing any
  deterministic query list `xs`, the primary hint table `(t.runOnlineSteps db xs).1.primarySets`
  remains uniformly distributed on `Fin M₁ → Chunk → Offset`.
* **Single-step miss probability** (`toOuterMeasure_noHint_uniform_toReal`): a uniformly drawn
  primary table of `M₁` chunked sets misses query `x : Chunk × Offset` with probability
  `((|Offset| - 1) / |Offset|) ^ M₁`.
* **Deterministic chunk-capped multi-query failure**
  (`toOuterMeasure_not_canAnswerSeq_pianoIdealScheme_le`,
  `toOuterMeasure_runQueries_pianoIdealScheme_ne_le`): for any fixed query list `xs` hitting each
  chunk at most `M₂` times, `HintTable.CanAnswerSeq` fails—and
  `(pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs` differs from `xs.map db`—with
  probability at most `xs.length * ((|Offset| - 1) / |Offset|) ^ M₁`.
* **Joint `(M₁, M₂)` bound over i.i.d. uniform queries**
  (`toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le`,
  `toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp`): over `Q` i.i.d. uniform
  queries drawn via `OracleComp.replicate` and independent ideal preprocessing, combining a
  multiplicative Chernoff bound (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul`) per chunk with a
  union bound over `Chunk` yields the joint failure bound over `(M₁, M₂)`, together with an
  explicit exponential parameter instantiation giving failure probability `≤ Real.exp (-κ)`.

## Main results

In namespace `Cslib.Crypto.Protocols.PIR.Preprocessing.Piano`:

* `eval_primarySets_runOnlineSteps_pianoIdealScheme`
* `toOuterMeasure_noHint_uniform_toReal`
* `toOuterMeasure_not_canAnswerSeq_pianoIdealScheme_le`
* `toOuterMeasure_runQueries_pianoIdealScheme_ne_le`
* `toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le`
* `toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp`

## What is not proved

* These bounds hold in the ideal-random-set model (`pianoIdealScheme`, truly uniform primary,
  replacement, and backup sets) for fixed queries or `Q` independent uniform queries with
  replacement. The ideal-random-set adaptive primary-table uniformity conditional on seen server
  messages (Lemma C.2) is proved in `CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano`, and
  its adaptive single-step miss corollary and the distinct without-replacement query bound after a
  random-permutation hybrid (Theorem C.3) are proved in
  `CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoAvailability`.
* PRF/PRP-instantiated Theorem 3.3, the computational PRF privacy reduction of Theorems 3.2 and
  C.1 (an honest-answer word-channel step toward it is proved in
  `CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoPRF`), pipelining, the Appendix A server
  algorithm, and Theorem 3.4 storage and runtime bounds remain open (#6041).

## References

* [M. Zhou, A. Park, W. Zheng, E. Shi, *Piano: Extremely Simple, Single-Server PIR with Sublinear
  Server Computation*][ZhouParkZhengShi2024], Section 3.1–3.2 (Figure 1, p. 6; Theorem 3.3,
  pp. 8–9) and Appendix C (Lemma C.2, pp. 24–26; Theorem C.3, pp. 26–27) of the full ePrint
  version (`2023/452`).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

open Probability
open scoped BigOperators ENNReal NNReal

section DeterministicFailure

variable {M₁ M₂ : ℕ} {Chunk Offset : Type}

/-! ### Projected primary-table dynamics and resampling invariance -/

private def runTableSets [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) (bak : Chunk → Fin M₂ → Chunk → Offset)
    (u : Chunk → ℕ) : List (Chunk × Offset) → (Fin M₁ → Chunk → Offset) × (Chunk → ℕ)
  | [] => (T, u)
  | x :: xs =>
    if hk : u x.1 < M₂ then
      runTableSets (pianoStepSets x (T, bak x.1 ⟨u x.1, hk⟩)).1 bak
        (Function.update u x.1 (u x.1 + 1)) xs
    else
      runTableSets T bak u xs

private def CanAnswerSeqProj [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) (bak : Chunk → Fin M₂ → Chunk → Offset)
    (u : Chunk → ℕ) : List (Chunk × Offset) → Prop
  | [] => True
  | x :: xs =>
    (∃ i : Fin M₁, T i x.1 = x.2) ∧
      ∃ hk : u x.1 < M₂,
        CanAnswerSeqProj (pianoStepSets x (T, bak x.1 ⟨u x.1, hk⟩)).1 bak
          (Function.update u x.1 (u x.1 + 1)) xs

private theorem onlineStep_primarySets_used [Fintype Chunk] [DecidableEq Chunk]
    [DecidableEq Offset] (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (x : Chunk × Offset) (hk : t.used x.1 < M₂) :
    (t.onlineStep db x).1.primarySets =
        (pianoStepSets x (t.primarySets, t.backupSets x.1 ⟨t.used x.1, hk⟩)).1 ∧
      (t.onlineStep db x).1.used = Function.update t.used x.1 (t.used x.1 + 1) ∧
      (t.onlineStep db x).1.backupSets = t.backupSets := by
  simp only [HintTable.onlineStep, pianoStepSets, hk, ↓reduceDIte]
  cases findHint t.primarySets x <;> simp

private theorem runOnlineSteps_primarySets_eq [Fintype Chunk] [DecidableEq Chunk]
    [DecidableEq Offset] (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (xs : List (Chunk × Offset)) :
    (t.runOnlineSteps db xs).1.primarySets =
      (runTableSets t.primarySets t.backupSets t.used xs).1 := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    by_cases hk : t.used x.1 < M₂
    · obtain ⟨hp, hu, hb⟩ := onlineStep_primarySets_used db t x hk
      simp only [HintTable.runOnlineSteps, runTableSets, hk, ↓reduceDIte]
      rw [ih (t.onlineStep db x).1, hp, hu, hb]
    · have hstep : (t.onlineStep db x).1 = t := by simp [HintTable.onlineStep, hk]
      simp only [HintTable.runOnlineSteps, runTableSets, hk, ↓reduceDIte, hstep]
      exact ih t

private theorem canAnswerSeq_iff_proj [Fintype Chunk] [DecidableEq Chunk] [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (t : HintTable M₁ M₂ Chunk Offset)
    (xs : List (Chunk × Offset)) :
    t.CanAnswerSeq db xs ↔ CanAnswerSeqProj t.primarySets t.backupSets t.used xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [HintTable.CanAnswerSeq, HintTable.CanAnswer, CanAnswerSeqProj]
    refine ⟨fun ⟨⟨hex, hk⟩, htail⟩ => ?_, fun ⟨hex, hk, htail⟩ => ?_⟩
    · obtain ⟨hp, hu, hb⟩ := onlineStep_primarySets_used db t x hk
      exact ⟨hex, hk, by rwa [← hp, ← hu, ← hb, ← ih _]⟩
    · obtain ⟨hp, hu, hb⟩ := onlineStep_primarySets_used db t x hk
      exact ⟨⟨hex, hk⟩, by rwa [ih _, hp, hu, hb]⟩

private theorem countP_step_le [DecidableEq Chunk] {u : Chunk → ℕ} {x : Chunk × Offset}
    {xs : List (Chunk × Offset)}
    (hcap : ∀ j : Chunk, u j + (x :: xs).countP (fun y => decide (y.1 = j)) ≤ M₂) :
    u x.1 < M₂ ∧
      ∀ j : Chunk, Function.update u x.1 (u x.1 + 1) j +
        xs.countP (fun y => decide (y.1 = j)) ≤ M₂ := by
  refine ⟨?_, fun j => ?_⟩
  · have h := hcap x.1
    simp only [List.countP_cons, decide_true, ↓reduceIte] at h
    omega
  · have h := hcap j
    by_cases hj : x.1 = j
    · subst hj
      simp only [Function.update_self, List.countP_cons, decide_true, ↓reduceIte] at h ⊢
      omega
    · simp only [Function.update_of_ne (Ne.symm hj), List.countP_cons, decide_eq_false hj,
        Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢
      omega

private theorem runTableSets_congr [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) {bak₁ bak₂ : Chunk → Fin M₂ → Chunk → Offset}
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hbak : ∀ j (i : Fin M₂), u j ≤ i.val → bak₁ j i = bak₂ j i) :
    runTableSets T bak₁ u xs = runTableSets T bak₂ u xs := by
  induction xs generalizing T u with
  | nil => rfl
  | cons x xs ih =>
    simp only [runTableSets]
    split_ifs with hk
    · rw [hbak x.1 ⟨u x.1, hk⟩ le_rfl]
      exact ih _ _ fun j i hi => hbak j i (le_of_update_succ_le hi)
    · exact ih T u hbak

private theorem canAnswerSeqProj_congr [DecidableEq Chunk] [DecidableEq Offset]
    (T : Fin M₁ → Chunk → Offset) {bak₁ bak₂ : Chunk → Fin M₂ → Chunk → Offset}
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hbak : ∀ j (i : Fin M₂), u j ≤ i.val → bak₁ j i = bak₂ j i) :
    CanAnswerSeqProj T bak₁ u xs ↔ CanAnswerSeqProj T bak₂ u xs := by
  induction xs generalizing T u with
  | nil => rfl
  | cons x xs ih =>
    simp only [CanAnswerSeqProj]
    refine and_congr_right fun _ => exists_congr fun hk => ?_
    rw [hbak x.1 ⟨u x.1, hk⟩ le_rfl]
    exact ih _ _ fun j i hi => hbak j i (le_of_update_succ_le hi)

private theorem uniform_bind_pianoStepSets_fst [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset] {ε : Type*}
    (x : Chunk × Offset) (i₀ : Fin M₂)
    (K : (Fin M₁ → Chunk → Offset) → (Chunk → Fin M₂ → Chunk → Offset) → PMF ε)
    (hignore : ∀ T bak a,
      K T (Function.update bak x.1 (Function.update (bak x.1) i₀ a)) = K T bak) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
      (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak =>
        K (pianoStepSets x (T, bak x.1 i₀)).1 bak) =
      (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T' =>
        (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).bind fun bak => K T' bak := by
  have h := uniform_bind_pianoStepSets_entry (M₁ := M₁) x i₀ (fun tq _ bak => K tq.1 bak)
    (fun _ _ _ _ => rfl) (fun tq _ bak a => hignore tq.1 bak a)
  simp only [pianoStepSets_fst_replaceInChunk, PMF.bind_const] at h
  exact h.trans (PMF.bind_comm _ _ _)

private theorem runTableSets_uniform [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (u : Chunk → ℕ) (xs : List (Chunk × Offset)) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).bind fun T =>
      (PMF.uniformOfFintype (Chunk → Fin M₂ → Chunk → Offset)).map fun bak =>
        (runTableSets T bak u xs).1) =
      PMF.uniformOfFintype (Fin M₁ → Chunk → Offset) := by
  induction xs generalizing u with
  | nil =>
    simp only [runTableSets, PMF.map]
    exact (congrArg _ (funext fun _ => PMF.bind_const _ _)).trans (PMF.bind_pure _)
  | cons x xs ih =>
    by_cases hk : u x.1 < M₂
    · set idx : Fin M₂ := ⟨u x.1, hk⟩
      set u' : Chunk → ℕ := Function.update u x.1 (u x.1 + 1)
      have hstep := uniform_bind_pianoStepSets_fst (M₁ := M₁) x idx
        (fun T bak => PMF.pure (runTableSets T bak u' xs).1) (fun T bak a => by
          congr 2
          exact runTableSets_congr T u' xs (update_entry_eq_of_le bak u x.1 hk a))
      simp only [runTableSets, hk, ↓reduceDIte, PMF.map, Function.comp_def]
      rw [hstep]
      exact ih u'
    · simp only [runTableSets, hk, ↓reduceDIte]
      exact ih u

/-! ### Marginal primary-table uniformity across online steps -/

/-- Marginal primary-table uniformity for `pianoIdealScheme` (marginal step after
[Zhou, Park, Zheng and Shi, Theorem 3.3 & Lemma C.2][ZhouParkZhengShi2024]; unlike Lemma C.2, this
establishes marginal uniformity for a fixed query sequence `xs` rather than adaptive uniformity
conditional on seen server messages, and uses ideal random sets rather than PRF-generated sets,
#6041): starting from `(pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db` and executing any
deterministic query sequence `xs`, the resulting primary hint table
`(t.runOnlineSteps db xs).1.primarySets` is uniformly distributed on
`Fin M₁ → Chunk → Offset`. -/
theorem eval_primarySets_runOnlineSteps_pianoIdealScheme [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (db : Chunk × Offset → Bool) (xs : List (Chunk × Offset)) :
    ProbComp.eval (do
      let t ← (pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db
      pure (t.runOnlineSteps db xs).1.primarySets) =
      PMF.uniformOfFintype (Fin M₁ → Chunk → Offset) := by
  simp only [pianoIdealScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  have hproj : ∀ (T : Fin M₁ → Chunk → Offset) (repl : Chunk → Fin M₂ → Offset)
      (bak : Chunk → Fin M₂ → Chunk → Offset),
      ((streamPreprocess db T repl bak).runOnlineSteps db xs).1.primarySets =
        (runTableSets T bak (fun _ => 0) xs).1 := fun T repl bak =>
    runOnlineSteps_primarySets_eq db _ xs
  simp only [hproj, PMF.bind_const]
  exact runTableSets_uniform (fun _ => 0) xs

/-! ### Single-step miss probability -/

/-- Exact single-step primary-hint miss probability: for a uniformly sampled table of `M₁` chunked
sets and any query `x : Chunk × Offset`, no primary hint contains `x` with probability
`((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_noHint_uniform_toReal [Fintype (Chunk → Offset)]
    [Fintype Offset] [Nonempty Offset] (M₁ : ℕ) (x : Chunk × Offset) :
    ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).toOuterMeasure
      {T | ¬ ∃ i : Fin M₁, T i x.1 = x.2}).toReal =
      (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  classical
  have hmap :
      (PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).map (fun T i => T i x.1) =
        PMF.uniformOfFintype (Fin M₁ → Offset) := by
    rw [← Probability.PMF.pi_uniformOfFintype (α := fun _ : Fin M₁ => Chunk → Offset)]
    refine (Probability.PMF.pi_map (fun _ : Fin M₁ => PMF.uniformOfFintype (Chunk → Offset))
      (fun _ S => S x.1)).symm.trans ?_
    have hfun : (PMF.uniformOfFintype (Chunk → Offset)).map (fun S : Chunk → Offset => S x.1) =
        PMF.uniformOfFintype Offset := by
      let p := (PMF.uniformOfFintype (Chunk → Offset)).map (fun S : Chunk → Offset => S x.1)
      let y₀ : Offset := Classical.arbitrary Offset
      have hconst (y : Offset) : p y = p y₀ := by
        let e : Equiv.Perm (Chunk → Offset) :=
          Function.Involutive.toPerm (fun S => Function.update S x.1 (Equiv.swap y₀ y (S x.1)))
            fun S => by simp [Function.update_idem, Function.update_eq_self]
        have hswap : p.map (Equiv.swap y₀ y) = p := by
          change ((PMF.uniformOfFintype (Chunk → Offset)).map (fun S => S x.1)).map
              (Equiv.swap y₀ y) = _
          rw [PMF.map_comp,
            show Equiv.swap y₀ y ∘ (fun S : Chunk → Offset => S x.1) = (fun S => S x.1) ∘ e from
              funext fun S => by dsimp only [e, Function.Involutive.toPerm]; simp,
            ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
        have hval := congrArg (· y₀) hswap
        simpa only [PMF.map_apply, eq_comm (a := y₀), ← Equiv.eq_symm_apply, Equiv.symm_swap,
          Equiv.swap_apply_left, tsum_ite_eq] using hval
      have hmul := (tsum_fintype p).symm.trans p.tsum_coe
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmul
      have hne0 : (Fintype.card Offset : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      ext y
      rw [hconst y, PMF.uniformOfFintype_apply, ← one_mul (p y₀),
        ← ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), mul_assoc, hmul, mul_one]
    simp only [hfun]
    exact Probability.PMF.pi_uniformOfFintype
  have hev :
      ((PMF.uniformOfFintype (Fin M₁ → Chunk → Offset)).toOuterMeasure
        {T | ¬ ∃ i : Fin M₁, T i x.1 = x.2}) =
        (PMF.uniformOfFintype (Fin M₁ → Offset)).toOuterMeasure
          {f | ∀ i : Fin M₁, f i ≠ x.2} := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists]
  rw [hev, Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt :
      Finset.univ.filter (· ∈ {f : Fin M₁ → Offset | ∀ i : Fin M₁, f i ≠ x.2}) =
        Fintype.piFinset (fun _ : Fin M₁ => Finset.univ.erase x.2) := by
    ext f; simp
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ x.2), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    div_pow]

/-! ### Multi-query union bound over deterministic chunk-capped queries -/

private theorem toOuterMeasure_eq_of_map_decide {α β : Type*} (p : PMF α) (q : PMF β)
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (h : p.map (fun a => decide (P a)) = q.map (fun b => decide (Q b))) :
    p.toOuterMeasure {a | P a} = q.toOuterMeasure {b | Q b} := by
  have htrue := congrArg (· true) h
  rwa [Probability.PMF.map_decide_apply_true, Probability.PMF.map_decide_apply_true] at htrue

private theorem toOuterMeasure_not_canAnswerSeqProj_le [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (u : Chunk → ℕ) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, u j + xs.countP (fun y => decide (y.1 = j)) ≤ M₂) :
    ((PMF.uniformOfFintype
      ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))).toOuterMeasure
      {p | ¬ CanAnswerSeqProj p.1 p.2 u xs}).toReal ≤
      xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  classical
  induction xs generalizing u with
  | nil => simp [CanAnswerSeqProj]
  | cons x xs ih =>
    obtain ⟨hk, hcap'⟩ := countP_step_le hcap
    set idx : Fin M₂ := ⟨u x.1, hk⟩
    set u' : Chunk → ℕ := Function.update u x.1 (u x.1 + 1)
    let μ := PMF.uniformOfFintype
      ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))
    have hsplit : ∀ p : (Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset),
        ¬ CanAnswerSeqProj p.1 p.2 u (x :: xs) →
          (¬ ∃ i : Fin M₁, p.1 i x.1 = x.2) ∨
            ¬ CanAnswerSeqProj (pianoStepSets x (p.1, p.2 x.1 idx)).1 p.2 u' xs := by
      rintro ⟨T, bak⟩ hnot
      by_cases hex : ∃ i : Fin M₁, T i x.1 = x.2
      · exact Or.inr fun htail => hnot ⟨hex, hk, htail⟩
      · exact Or.inl hex
    have hhead :
        (μ.toOuterMeasure {p | ¬ ∃ i : Fin M₁, p.1 i x.1 = x.2}).toReal =
          (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
      rw [← toOuterMeasure_noHint_uniform_toReal (Chunk := Chunk) M₁ x,
        ← Probability.PMF.uniformOfFintype_prod_map_fst (α := Fin M₁ → Chunk → Offset)
          (β := Chunk → Fin M₂ → Chunk → Offset), PMF.toOuterMeasure_map_apply]
      rfl
    have hmeq :
        μ.toOuterMeasure
            {p | ¬ CanAnswerSeqProj (pianoStepSets x (p.1, p.2 x.1 idx)).1 p.2 u' xs} =
          μ.toOuterMeasure {p | ¬ CanAnswerSeqProj p.1 p.2 u' xs} := by
      refine toOuterMeasure_eq_of_map_decide μ μ ?_
      dsimp only [μ]
      rw [← Probability.PMF.uniformOfFintype_bind_map
            (fun T bak =>
              decide (¬ CanAnswerSeqProj (pianoStepSets x (T, bak x.1 idx)).1 bak u' xs)),
          ← Probability.PMF.uniformOfFintype_bind_map
            (fun T bak => decide (¬ CanAnswerSeqProj T bak u' xs))]
      exact uniform_bind_pianoStepSets_fst (M₁ := M₁) x idx
        (fun T bak => PMF.pure (decide (¬ CanAnswerSeqProj T bak u' xs))) (fun T bak a => by
          simp only [idx, decide_not,
            canAnswerSeqProj_congr T u' xs (update_entry_eq_of_le bak u x.1 hk a)])
    have hsum :
        (μ.toOuterMeasure {p | ¬ CanAnswerSeqProj p.1 p.2 u (x :: xs)}).toReal ≤
          (μ.toOuterMeasure {p | ¬ ∃ i : Fin M₁, p.1 i x.1 = x.2}).toReal +
            (μ.toOuterMeasure
              {p | ¬ CanAnswerSeqProj (pianoStepSets x (p.1, p.2 x.1 idx)).1 p.2 u' xs}).toReal :=
      Probability.PMF.toOuterMeasure_toReal_le_add μ hsplit
    rw [hhead, hmeq] at hsum
    simp only [List.length_cons, Nat.cast_add_one]
    linarith [ih u' hcap']

/-- Ideal-random-set multi-query availability failure bound for `pianoIdealScheme` on deterministic
chunk-capped queries (ideal-random-set step after
[Zhou, Park, Zheng and Shi, Theorem 3.3 & Theorem C.3][ZhouParkZhengShi2024]; this is **not**
Theorem 3.3 for PRF-generated sets or adaptive queries, #6041): for any query list `xs` hitting
each chunk at most `M₂` times, `HintTable.CanAnswerSeq` fails over random preprocessing with
probability at most `xs.length * ((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_not_canAnswerSeq_pianoIdealScheme_le [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (db : Chunk × Offset → Bool) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂) :
    ((ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db)).toOuterMeasure
      {t | ¬ t.CanAnswerSeq db xs}).toReal ≤
      xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  classical
  have hmeq :
      (ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db)).toOuterMeasure
          {t | ¬ t.CanAnswerSeq db xs} =
        (PMF.uniformOfFintype
          ((Fin M₁ → Chunk → Offset) × (Chunk → Fin M₂ → Chunk → Offset))).toOuterMeasure
          {p | ¬ CanAnswerSeqProj p.1 p.2 (fun _ => 0) xs} := by
    refine toOuterMeasure_eq_of_map_decide _ _ ?_
    have hcongr : ∀ (T : Fin M₁ → Chunk → Offset) (repl : Chunk → Fin M₂ → Offset)
        (bak : Chunk → Fin M₂ → Chunk → Offset),
        decide (¬ (streamPreprocess db T repl bak).CanAnswerSeq db xs) =
          decide (¬ CanAnswerSeqProj T bak (fun _ => 0) xs) := fun T repl bak =>
      decide_eq_decide.mpr (not_congr (canAnswerSeq_iff_proj db _ xs))
    rw [← PMF.uniformOfFintype_prod]
    simp only [pianoIdealScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, hcongr, PMF.bind_const]
  rw [hmeq]
  exact toOuterMeasure_not_canAnswerSeqProj_le (fun _ => 0) xs (fun j => by simpa using hcap j)

/-- Ideal-random-set multi-query correctness failure bound for `pianoIdealScheme` on deterministic
chunk-capped queries (ideal-random-set step after
[Zhou, Park, Zheng and Shi, Theorem 3.3 & Theorem C.3][ZhouParkZhengShi2024]; this is **not**
Theorem 3.3 for PRF-generated sets or adaptive queries, #6041): for any query list `xs` hitting
each chunk at most `M₂` times, `(pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs` fails to
output `xs.map db` with probability at most `xs.length * ((|Offset| - 1) / |Offset|) ^ M₁`. -/
theorem toOuterMeasure_runQueries_pianoIdealScheme_ne_le [Fintype Chunk] [DecidableEq Chunk]
    [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (db : Chunk × Offset → Bool) (xs : List (Chunk × Offset))
    (hcap : ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂) :
    ((ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs)).toOuterMeasure
      {βs | βs ≠ xs.map db}).toReal ≤
      xs.length * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ := by
  have hfail := Scheme.toOuterMeasure_runQueries_ne_le_of_good
    (P := pianoIdealScheme M₁ M₂ Chunk Offset) db xs {t | t.CanAnswerSeq db xs}
    fun t hsupp hcan =>
      (HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq
        (HintTable.valid_of_mem_support_preprocess hsupp) hcan).1
  simp only [Set.compl_ofPred] at hfail
  exact hfail.trans (toOuterMeasure_not_canAnswerSeq_pianoIdealScheme_le db xs hcap)

end DeterministicFailure

section UniformQueriesFailure

variable {Chunk Offset : Type} [Fintype Chunk] [DecidableEq Chunk] [Nonempty Chunk]
  [Fintype Offset] [Nonempty Offset]

/-! ### Joint `(M₁, M₂)` bound over `Q` i.i.d. uniform queries -/

private theorem sum_uniform_indicator_fst (j : Chunk) :
    ∑ x : Chunk × Offset,
      (PMF.uniformOfFintype (Chunk × Offset) x).toReal * (if x.1 = j then (1 : ℝ) else 0) =
      1 / Fintype.card Chunk := by
  rw [Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hc : (Fintype.card Chunk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ho : (Fintype.card Offset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp

private theorem toOuterMeasure_replicate_countP_gt_le (Q M₂ : ℕ) (j : Chunk)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset)))).toOuterMeasure
      {xs | M₂ < xs.countP (fun x => decide (x.1 = j))}).toReal ≤
      Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
        ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simpa [OracleComp.replicate_zero] using (Real.exp_pos _).le
  rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, ProbComp.eval_replicateFin,
    ProbComp.eval_uniform, PMF.toOuterMeasure_map_apply]
  let score : Fin Q → Chunk × Offset → ℝ := fun _ x => if x.1 = j then 1 else 0
  have hmean :
      (∑ i : Fin Q, ∑ x : Chunk × Offset,
        (PMF.uniformOfFintype (Chunk × Offset) x).toReal * score i x) =
        (Q : ℝ) / Fintype.card Chunk := by
    simp only [score, sum_uniform_indicator_fst, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  let μ : ℝ := (Q : ℝ) / Fintype.card Chunk
  let δ : ℝ := ((M₂ : ℝ) + 1 - μ) / μ
  have hμ_pos : 0 < μ :=
    div_pos (by exact_mod_cast hQ) (by exact_mod_cast Fintype.card_pos (α := Chunk))
  have hmul : (1 + δ) * μ = (M₂ : ℝ) + 1 := by
    simp [δ, add_mul, div_mul_cancel₀ _ hμ_pos.ne']
  have hev :
      List.ofFn ⁻¹' {xs : List (Chunk × Offset) | M₂ < xs.countP (fun x => decide (x.1 = j))} =
        {qVec : Fin Q → Chunk × Offset | (1 + δ) * μ ≤ ∑ i : Fin Q, score i (qVec i)} := by
    ext qVec
    have hcnt : ((List.ofFn qVec).countP (fun x => decide (x.1 = j)) : ℝ) =
        ∑ i : Fin Q, score i (qVec i) := by
      simp [score, List.countP_ofFn, Finset.sum_boole]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmul, ← hcnt]
    exact ⟨fun h => by exact_mod_cast (Nat.succ_le_of_lt h), fun h =>
      Nat.lt_of_succ_le (by exact_mod_cast h)⟩
  rw [hev]
  exact (Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin Q => PMF.uniformOfFintype (Chunk × Offset)) score
    (fun _ x _ => by by_cases hx : x.1 = j <;> simp [score, hx])
    hmean.le (div_nonneg (sub_nonneg.mpr hM₂) hμ_pos.le)).trans_eq
    (congrArg (fun x => Real.exp (-x))
      (Probability.PMF.chernoff_ratio_exponent_eq hμ_pos (hμ_pos.le.trans hM₂)))

omit [Nonempty Chunk] in
/-- Shared union-bound step for ideal-random-set Piano failure over any length-`Q` query-list
distribution `queryDist` whose per-chunk overflow probability (`M₂ < countP (·.1 = j)`) is at most
`chunkTail` for every chunk `j`. -/
theorem toOuterMeasure_runQueries_dist_pianoIdealScheme_ne_le [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (Q M₁ M₂ : ℕ)
    (queryDist : ProbComp (List (Chunk × Offset))) {chunkTail : ℝ}
    (hlen : ∀ xs ∈ (ProbComp.eval queryDist).support, xs.length = Q)
    (htail : ∀ j : Chunk,
      ((ProbComp.eval queryDist).toOuterMeasure
        {xs | M₂ < xs.countP (fun x => decide (x.1 = j))}).toReal ≤ chunkTail) :
    ((ProbComp.eval (do
      let xs ← queryDist
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal ≤
      Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk * chunkTail := by
  let pre : Set (List (Chunk × Offset)) :=
    {xs | ∀ j : Chunk, xs.countP (fun x => decide (x.1 = j)) ≤ M₂}
  have hbound := Scheme.toOuterMeasure_runQueries_queryDist_ne_le
    (P := pianoIdealScheme M₁ M₂ Chunk Offset) db queryDist pre
    (err := Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁)
    (mul_nonneg (Nat.cast_nonneg Q)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := Offset)))
        (Nat.cast_nonneg _)) M₁))
    fun xs hsupp hpre => by
      simpa only [hlen xs hsupp] using toOuterMeasure_runQueries_pianoIdealScheme_ne_le db xs hpre
  have hcompl : ((ProbComp.eval queryDist).toOuterMeasure preᶜ).toReal ≤
      Fintype.card Chunk * chunkTail := by
    refine (Probability.PMF.toOuterMeasure_toReal_le_card_mul (ProbComp.eval queryDist)
      (Finset.univ : Finset Chunk)
      (fun j => {xs | M₂ < xs.countP (fun x => decide (x.1 = j))})
      (fun xs hxs => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, pre] at hxs
        obtain ⟨j, hj⟩ := hxs
        exact ⟨j, Finset.mem_univ j, hj⟩)
      (fun j _ => htail j)).trans_eq (by simp)
  linarith [hbound, hcompl]

omit [DecidableEq Chunk] in
/-- Pure threshold-to-exponential inequality behind the joint `(M₁, M₂)` Piano failure bounds:
whenever `M₁ ≥ |Offset| * (κ + log (Q + |Chunk|))` and
`M₂ + 1 ≥ Q / |Chunk| + (κ + log (Q + |Chunk|)) + √(2 * (Q / |Chunk|) * (κ + log (Q + |Chunk|)))`,
the sum of the primary-miss and Chernoff chunk-overflow terms is at most `Real.exp (-κ)`. -/
private theorem piano_joint_failure_le_exp {Q M₁ M₂ : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hM₁ : Fintype.card Offset * (κ + Real.log (Q + Fintype.card Chunk)) ≤ M₁)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk + (κ + Real.log (Q + Fintype.card Chunk)) +
      Real.sqrt (2 * ((Q : ℝ) / Fintype.card Chunk) *
        (κ + Real.log (Q + Fintype.card Chunk))) ≤ (M₂ : ℝ) + 1) :
    Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
      Fintype.card Chunk *
        Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
          ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) ≤
      Real.exp (-κ) := by
  have hc1 : (1 : ℝ) ≤ Fintype.card Chunk := by exact_mod_cast Fintype.card_pos (α := Chunk)
  have ho_ge1 : (1 : ℝ) ≤ Fintype.card Offset := by exact_mod_cast Fintype.card_pos (α := Offset)
  have ho_pos : (0 : ℝ) < Fintype.card Offset := by linarith
  have hsum_ge1 : (1 : ℝ) ≤ Q + Fintype.card Chunk := by linarith
  set μ : ℝ := (Q : ℝ) / Fintype.card Chunk
  set t : ℝ := κ + Real.log (Q + Fintype.card Chunk)
  have hμ_nn : 0 ≤ μ := by positivity
  have ht_nn : 0 ≤ t := add_nonneg hκ (Real.log_nonneg hsum_ge1)
  set r : ℝ := Real.sqrt (2 * μ * t)
  have hterm1 :
      (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ ≤ Real.exp (-t) := by
    rw [show ((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset =
        1 - 1 / Fintype.card Offset by field_simp]
    refine Real.one_sub_pow_le_exp (div_le_one_of_le₀ ho_ge1 ho_pos.le) ?_
    rw [mul_one_div, le_div_iff₀ ho_pos]
    simpa only [mul_comm] using hM₁
  have hterm2 :
      Real.exp (-(((M₂ : ℝ) + 1 - μ) ^ 2 / ((M₂ : ℝ) + 1 + μ))) ≤ Real.exp (-t) := by
    refine Real.exp_le_exp.mpr ?_
    set Δ : ℝ := (M₂ : ℝ) + 1 - μ with hΔ
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hΔ_ge : t + r ≤ Δ := by linarith [hΔ]
    have hpoly : 0 ≤ (Δ - (t + r)) * (Δ + r) + t * r :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hΔ_ge) (by linarith)) (mul_nonneg ht_nn hr_nn)
    have hmul : t * ((M₂ : ℝ) + 1 + μ) ≤ Δ ^ 2 := by
      linarith [hpoly, Real.sq_sqrt (show 0 ≤ 2 * μ * t by positivity),
        show (M₂ : ℝ) + 1 + μ = 2 * μ + Δ by linarith [hΔ],
        show Δ ^ 2 - t * (2 * μ + Δ) = ((Δ - (t + r)) * (Δ + r) + t * r) + (r ^ 2 - 2 * μ * t) by
          ring]
    linarith [(le_div_iff₀ (show 0 < (M₂ : ℝ) + 1 + μ by positivity)).mpr hmul]
  calc
    Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - μ) ^ 2 / ((M₂ : ℝ) + 1 + μ)))
        ≤ (Q + Fintype.card Chunk : ℝ) * Real.exp (-t) := by
          nlinarith [hterm1, hterm2, Nat.cast_nonneg (α := ℝ) Q]
    _ = Real.exp (-κ) := by
          simp only [t, neg_add, Real.exp_add, Real.exp_neg,
            Real.exp_log (by linarith : (0 : ℝ) < Q + Fintype.card Chunk)]
          field_simp

omit [DecidableEq Chunk] in
/-- Combines a conditional `(M₁, M₂)` joint failure bound with `piano_joint_failure_le_exp`,
discharging the mean condition `Q / |Chunk| ≤ M₂ + 1` from the square-root threshold hypothesis. -/
theorem piano_joint_failure_le_exp_of_bound {Q M₁ M₂ : ℕ} {κ p : ℝ} (hκ : 0 ≤ κ)
    (hM₁ : Fintype.card Offset * (κ + Real.log (Q + Fintype.card Chunk)) ≤ M₁)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk + (κ + Real.log (Q + Fintype.card Chunk)) +
      Real.sqrt (2 * ((Q : ℝ) / Fintype.card Chunk) *
        (κ + Real.log (Q + Fintype.card Chunk))) ≤ (M₂ : ℝ) + 1)
    (hbound : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1 →
      p ≤ Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
            ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk)))) :
    p ≤ Real.exp (-κ) := by
  have hc1 : (1 : ℝ) ≤ Fintype.card Chunk := by exact_mod_cast Fintype.card_pos (α := Chunk)
  have ht_nn : 0 ≤ κ + Real.log (Q + Fintype.card Chunk) :=
    add_nonneg hκ (Real.log_nonneg (by linarith))
  have hM₂_base : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1 := by
    linarith [Real.sqrt_nonneg (2 * ((Q : ℝ) / Fintype.card Chunk) *
      (κ + Real.log (Q + Fintype.card Chunk)))]
  exact (hbound hM₂_base).trans
    (piano_joint_failure_le_exp (Chunk := Chunk) (Offset := Offset) hκ hM₁ hM₂)

/-- Ideal-random-set joint `(M₁, M₂)` correctness failure bound over `Q` i.i.d. uniform queries
for `pianoIdealScheme` (ideal-random-set with-replacement step after
[Zhou, Park, Zheng and Shi, Theorem 3.3 & Theorem C.3][ZhouParkZhengShi2024]; unlike Theorem C.3,
this covers independent uniform queries with replacement and truly random hint tables rather than
distinct without-replacement queries and PRF/PRP sets, #6041): when `Q / |Chunk| ≤ M₂ + 1`,
executing `Q` i.i.d. uniform queries on `pianoIdealScheme M₁ M₂ Chunk Offset` produces an incorrect
bit sequence with probability at most `Q * ((|Offset| - 1) / |Offset|) ^ M₁ +`
`|Chunk| * exp (-((M₂ + 1 - Q / |Chunk|) ^ 2 / (M₂ + 1 + Q / |Chunk|)))`. -/
theorem toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le [DecidableEq Offset]
    (db : Chunk × Offset → Bool) (Q M₁ M₂ : ℕ)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal ≤
      Q * (((Fintype.card Offset : ℝ) - 1) / Fintype.card Offset) ^ M₁ +
        Fintype.card Chunk *
          Real.exp (-(((M₂ : ℝ) + 1 - Q / Fintype.card Chunk) ^ 2 /
            ((M₂ : ℝ) + 1 + Q / Fintype.card Chunk))) := by
  refine toOuterMeasure_runQueries_dist_pianoIdealScheme_ne_le db Q M₁ M₂ _ (fun xs hsupp => ?_)
    (fun j => toOuterMeasure_replicate_countP_gt_le Q M₂ j hM₂)
  have hrep : ProbComp.eval (OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))) =
      (Probability.PMF.pi (fun _ : Fin Q =>
        PMF.uniformOfFintype (Chunk × Offset))).map List.ofFn := by
    simp only [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map,
      ProbComp.eval_replicateFin, ProbComp.eval_uniform]
  rw [hrep, PMF.support_map] at hsupp
  rcases hsupp with ⟨qVec, -, rfl⟩
  exact List.length_ofFn

/-- Explicit exponential parameter instantiation of
`toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le` (ideal-random-set with-replacement
step after [Zhou, Park, Zheng and Shi, Theorem 3.3 & Theorem C.3][ZhouParkZhengShi2024]; unlike
Theorem C.3, this covers independent uniform queries with replacement and truly random hint tables
rather than distinct without-replacement queries and PRF/PRP sets, #6041): for any `κ ≥ 0`, whenever
`M₁ ≥ |Offset| * (κ + log (Q + |Chunk|))` and
`M₂ + 1 ≥ Q / |Chunk| + κ + log (Q + |Chunk|) +`
`√(2 * (Q / |Chunk|) * (κ + log (Q + |Chunk|)))`,
the joint correctness failure probability over `Q` i.i.d. uniform queries is at most
`Real.exp (-κ)`. -/
theorem toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp [DecidableEq Offset]
    (db : Chunk × Offset → Bool) {Q M₁ M₂ : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hM₁ : Fintype.card Offset * (κ + Real.log (Q + Fintype.card Chunk)) ≤ M₁)
    (hM₂ : (Q : ℝ) / Fintype.card Chunk + (κ + Real.log (Q + Fintype.card Chunk)) +
      Real.sqrt (2 * ((Q : ℝ) / Fintype.card Chunk) *
        (κ + Real.log (Q + Fintype.card Chunk))) ≤ (M₂ : ℝ) + 1) :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate Q (ProbComp.uniform (Chunk × Offset))
      let βs ← (pianoIdealScheme M₁ M₂ Chunk Offset).runQueries db xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map db}).toReal ≤
      Real.exp (-κ) :=
  piano_joint_failure_le_exp_of_bound (Chunk := Chunk) (Offset := Offset) hκ hM₁ hM₂
    (toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le db Q M₁ M₂)

end UniformQueriesFailure

end Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
