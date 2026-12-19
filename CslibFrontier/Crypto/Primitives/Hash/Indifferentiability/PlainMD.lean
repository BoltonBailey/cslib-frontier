/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Plain Merkle–Damgård Length-Extension Attack

This module formalizes unpadded block-level Merkle–Damgård iteration (`mdIter`, `mdEval`) over a
compression oracle `H × B → H`, and proves the non-indifferentiability lower bound against plain
(non-prefix-free) Merkle–Damgård (after [CoronDodisMalinaudPuniya2005]).

The explicit distinguisher `mdIndiffLenExtDistinguisher` samples a **uniformly random** first
block `m₁ ← U_B`, queries `h₁ ← H([m₁])`, `h₂ ← P(h₁, m₂)`, `h₂' ← H([m₁, m₂])`, and outputs
`decide (h₂ = h₂')`. Each fixed guess for `m₁` succeeds with probability `1 / |B|`, which is one
for a singleton block space. The lower bound against every `qS`-query simulator is
`1 - qS / |B| - 1 / |H|`.

## Scope

* **Unpadded block-level construction:** `mdIter iv` operates directly on block lists `List B`
  without length strengthening or padding; padding/prefix-free encodings are treated separately in
  `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD`.
* **Information-theoretic / query-bounded model:** `le_indiffAdvantage_mdIter` is an
  **unregistered query-bounded step** toward the cited endpoint theorem. The bound is positive
  exactly when `qS / |B| + 1 / |H| < 1`. For example, when `|B| = |H| = 2` and `qS = 1`, the
  bound is zero even though `qS < |B|`. The inequality holds unconditionally for
  every simulator `S` making at most `qS` ideal `F`-queries on its initial call `(h₁, m₂)` from
  `S.init` (`∀ h₁, ProbOracleComp.IsQueryBounded (S.sim (h₁, m₂) S.init) qS`, covering
  `S.QueryBounded qS` as well as stateful simulators whose per-call queries depend on history size),
  with no computational runtime bound on `S`. Likewise, `mdIndiffLenExtDistinguisher` is
  `noncomputable` and carries no machine runtime bound (only query/cost bounds `IsQueryBounded 3`
  and `CostBounded _ 4`).
* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted
  (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.mdIter`, `Cslib.Crypto.mdEval`: oracle and functional Merkle–Damgård iteration.
* `Cslib.Crypto.mdIndiffLenExtDistinguisher`: randomized length-extension distinguisher.

## Main results

* `Cslib.Crypto.mdIndiffLenExtDistinguisher_isQueryBounded`,
  `Cslib.Crypto.mdIndiffLenExtDistinguisher_costBounded`: explicit query and block-cost upper
  bounds (`IsQueryBounded 3` and `CostBounded _ 4`) for `mdIndiffLenExtDistinguisher`.
* `Cslib.Crypto.mdIndiffLenExt_real_eq_pure_true`: real-world acceptance probability is `1`.
* `Cslib.Crypto.le_indiffAdvantage_mdIter`: length-extension lower bound
  `1 - qS / |B| - 1 / |H|` against any `qS`-query simulator.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Unpadded block-level Merkle–Damgård iteration -/

/-- Oracle-level unpadded Merkle–Damgård iteration starting from `iv` over a list of blocks. -/
@[expose] def mdIter {H B : Type} (iv : H) : List B → OracleComp (fun _ : H × B => H) H
  | [] => pure iv
  | b :: bs => do
    let h ← OracleComp.query (iv, b)
    mdIter h bs

/-- Deterministic Merkle–Damgård fold for a fixed compression function `f : H × B → H`. -/
@[expose] def mdEval {H B : Type} (f : H × B → H) (iv : H) (bs : List B) : H :=
  bs.foldl (fun h b => f (h, b)) iv

@[simp] theorem mdEval_nil {H B : Type} (f : H × B → H) (iv : H) : mdEval f iv [] = iv := rfl

@[simp] theorem mdEval_cons {H B : Type} (f : H × B → H) (iv : H) (b : B) (bs : List B) :
    mdEval f iv (b :: bs) = mdEval f (f (iv, b)) bs := rfl

theorem mdEval_concat {H B : Type} (f : H × B → H) (iv : H) (bs : List B) (b : B) :
    mdEval f iv (bs ++ [b]) = f (mdEval f iv bs, b) :=
  List.foldl_concat _ _ _ _

/-- Interpreting `mdIter iv bs` against a deterministic compression function `f` yields
`PMF.pure (mdEval f iv bs)`. -/
theorem interpret_mdIter_pure {H B : Type} (f : H × B → H) (iv : H) (bs : List B) :
    interpret (fun p => PMF.pure (f p)) (mdIter iv bs) = PMF.pure (mdEval f iv bs) := by
  induction bs generalizing iv with
  | nil => rfl
  | cons b bs ih =>
    simp only [mdIter, mdEval_cons, interpret_bind, interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ih]

/-! ### Plain Merkle–Damgård Length-Extension Attack -/

/-- Randomized length-extension distinguisher for unpadded Merkle–Damgård (`noncomputable`, with
no machine runtime bound — only query/cost bounds): samples `m₁ ← U_B` uniformly at random,
queries `h₁ ← H([m₁])`, `h₂ ← P(h₁, m₂)`, `h₂' ← H([m₁, m₂])`, and outputs `decide (h₂ = h₂')`.
Each fixed block equals the uniform sample `m₁` with probability `1 / |B|`. -/
@[expose] noncomputable def mdIndiffLenExtDistinguisher {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    ProbOracleComp (IndiffSpec (List B) H (H × B) H) Bool := do
  let m₁ ← ProbOracleComp.sample (ProbComp.uniform B)
  let h₁ ← indiffQueryH [m₁]
  let h₂ ← indiffQueryP (h₁, m₂)
  let h₂' ← indiffQueryH [m₁, m₂]
  return decide (h₂ = h₂')

/-- `mdIndiffLenExtDistinguisher m₂` makes `3` external oracle calls (`2` to `H`, `1` to `P`). -/
theorem mdIndiffLenExtDistinguisher_isQueryBounded {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    ProbOracleComp.IsQueryBounded (mdIndiffLenExtDistinguisher (H := H) m₂) 3 := by
  let spec := IndiffSpec (List B) H (H × B) H
  unfold mdIndiffLenExtDistinguisher indiffQueryH indiffQueryP
  refine .mono ?_ (by decide : 0 + (1 + (1 + (1 + 0))) ≤ 3)
  exact (ProbOracleComp.IsQueryBounded.sample (spec := spec) (ProbComp.uniform B)).bind
    fun m₁ =>
      (ProbOracleComp.IsQueryBounded.query (spec := spec) (.inl [m₁])).bind fun h₁ =>
        (ProbOracleComp.IsQueryBounded.query (spec := spec) (.inr (h₁, m₂))).bind fun h₂ =>
          (ProbOracleComp.IsQueryBounded.query (spec := spec) (.inl [m₁, m₂])).bind fun h₂' =>
            .pure (decide (h₂ = h₂')) 0

/-- Under block-length weighting (`H(ms) ↦ ms.length`, `P(h, b) ↦ 1`),
`mdIndiffLenExtDistinguisher m₂` has compression cost `4`. -/
theorem mdIndiffLenExtDistinguisher_costBounded {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    IndiffDistinguisher.CostBounded (fun | .inl ms => ms.length | .inr _ => 1)
      (mdIndiffLenExtDistinguisher (H := H) m₂) 4 := by
  let spec := IndiffSpec (List B) H (H × B) H
  let cost : List B ⊕ H × B → ℕ := fun | .inl ms => ms.length | .inr _ => 1
  unfold mdIndiffLenExtDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine .mono ?_ (by decide : 0 + (1 + (1 + (2 + 0))) ≤ 4)
  exact (ProbOracleComp.isCostBounded_sample (spec := spec) cost (ProbComp.uniform B)).bind
    fun m₁ =>
      (ProbOracleComp.isCostBounded_query (spec := spec) cost (.inl [m₁])).bind fun h₁ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) cost (.inr (h₁, m₂))).bind fun h₂ =>
          (ProbOracleComp.isCostBounded_query (spec := spec) cost (.inl [m₁, m₂])).bind
            fun h₂' => .pure (decide (h₂ = h₂')) 0

/-- In the real world `(mdIter iv, f)`, `mdIndiffLenExtDistinguisher` always outputs `true`. -/
theorem mdIndiffLenExt_real_eq_pure_true {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₂ : B) :
    indiffRealGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
      (mdIndiffLenExtDistinguisher m₂) = PMF.pure true := by
  rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle]
  have hfixed (f : H × B → H) :
      indiffRealFixed (mdIter iv) f (mdIndiffLenExtDistinguisher m₂) = PMF.pure true := by
    unfold indiffRealFixed mdIndiffLenExtDistinguisher
    simp only [interpret_bind, ProbOracleComp.interpret_sample, indiffQueryH, indiffQueryP,
      ProbOracleComp.interpret_query, interpret_mdIter_pure,
      interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [ProbComp.interpret_unifOracle, ProbComp.eval_uniform]
    have hall : (fun m₁ : B => PMF.pure (decide (f (mdEval f iv [m₁], m₂) =
        mdEval f iv [m₁, m₂]))) = fun _ => PMF.pure true := by
      funext m₁
      simp [mdEval]
    rw [hall]
    exact PMF.bind_const _ _
  simp [hfixed]

section PlainMDLowerBound

private noncomputable def lenExtStep1 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) (q : List B) (c : RandomOracle.Cache (fun _ : List B => H)) :
    PMF (H × (RandomOracle.Cache (fun _ : List B => H) × Bool)) :=
  if q = [m₁] then PMF.pure (h₁, (c, true))
  else (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q c).map
    fun (y, c') => (y, (c', decide (q = [m₁, m₂])))

private noncomputable def lenExtStep2 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (q : List B) (c : RandomOracle.Cache (fun _ : List B => H)) :
    PMF (H × (RandomOracle.Cache (fun _ : List B => H) × Bool)) :=
  (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q c).map
    fun (y, c') => (y, (c', decide (q = [m₁] ∨ q = [m₁, m₂])))

private theorem lenExtH1_map_state {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) (prog : ProbOracleComp (fun _ : List B => H) α) :
    (ProbOracleComp.runWith (withBadFlag (lenExtStep1 m₁ m₂ h₁)) prog (fun _ => none, false)).map
        (fun (a, st) => (a, Function.update st.1 [m₁] (some h₁))) =
      ProbOracleComp.runWith (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)) prog
        (Function.update (fun _ => none) [m₁] (some h₁)) := by
  refine ProbOracleComp.runWith_map_state (withBadFlag (lenExtStep1 m₁ m₂ h₁))
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))
    (fun st => Function.update st.1 [m₁] (some h₁))
    (fun q ⟨c, b⟩ => ?_) prog _
  by_cases hq : q = [m₁]
  · subst hq
    simp [withBadFlag, lenExtStep1, RandomOracle.answer, PMF.pure_map]
  · simp only [withBadFlag, lenExtStep1, hq, ↓reduceIte, RandomOracle.answer,
      Function.update_of_ne hq]
    cases hc : c q with
    | none =>
      simp only [PMF.map_comp, Function.comp_def]
      congr 1 with y : 1
      exact Prod.ext rfl (Function.update_comm hq _ _ c)
    | some y => simp [PMF.pure_map]

private def lenExtTranscriptHit {H B : Type} [DecidableEq B] (m₁ m₂ : B)
    (tr : Transcript (fun _ : List B => H)) : Bool :=
  tr.any fun e => decide (e.1 = [m₁] ∨ e.1 = [m₁, m₂])

private theorem lenExt_withTranscript_eq_h2 {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (prog : ProbOracleComp (fun _ : List B => H) α) :
    (ProbOracleComp.runWith
        (withTranscript (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
        prog (fun _ => none, [])).map
        (fun (a, (c, tr)) => (a, (c, lenExtTranscriptHit m₁ m₂ tr))) =
      ProbOracleComp.runWith (withBadFlag (lenExtStep2 m₁ m₂)) prog (fun _ => none, false) := by
  refine ProbOracleComp.runWith_map_state
    (withTranscript (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
    (withBadFlag (lenExtStep2 m₁ m₂))
    (fun (c, tr) => (c, lenExtTranscriptHit m₁ m₂ tr)) (fun q ⟨c, tr⟩ => ?_) prog _
  simp only [withTranscript, withBadFlag, lenExtStep2, PMF.map_comp, Function.comp_def]
  congr 1 with ⟨y, c'⟩ : 1
  simp [lenExtTranscriptHit, Bool.or_comm]

private theorem lenExt_avg_bad_le {H B α : Type} [Fintype H] [Nonempty H]
    [Fintype B] [Nonempty B] [DecidableEq B] (m₂ : B) (qS : ℕ)
    (prog : ProbOracleComp (fun _ : List B => H) α)
    (hprog : ProbOracleComp.IsQueryBounded prog qS) :
    ((PMF.uniformOfFintype B).bind fun m₁ =>
      (ProbOracleComp.runWith (withBadFlag (lenExtStep2 (H := H) m₁ m₂)) prog
        (fun _ => none, false)).map fun (_, (_, hit)) => hit) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let runT := ProbOracleComp.runWith
    (withTranscript (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H)))
    prog (fun _ => none, [])
  have hmap (m₁ : B) :
      (ProbOracleComp.runWith (withBadFlag (lenExtStep2 (H := H) m₁ m₂)) prog
        (fun _ => none, false)).map (fun (_, (_, hit)) => hit) =
        runT.map fun (_, (_, tr)) => lenExtTranscriptHit m₁ m₂ tr := by
    rw [← lenExt_withTranscript_eq_h2 m₁ m₂ prog, PMF.map_comp]
    rfl
  simp_rw [hmap]
  refine Probability.PMF.bind_uniformOfFintype_map_true_le runT
    (fun m₁ (_, (_, tr)) => lenExtTranscriptHit m₁ m₂ tr) _ fun ⟨_, _, tr⟩ hmem => ?_
  let extract : (q : List B) × H → Option B := fun e =>
    match e.1 with
    | [x] => some x
    | [x, y] => if y = m₂ then some x else none
    | _ => none
  refine Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_filterMap tr extract (fun _ => 1)
    _ qS (fun m₁ hm₁ => ?_) (fun _ _ _ _ => le_rfl) (by
      simpa using hprog.length_transcript_le _ hmem)
  simp only [Set.mem_ofPred_eq, lenExtTranscriptHit, List.any_eq_true, decide_eq_true_eq] at hm₁
  obtain ⟨⟨q, r⟩, he, rfl | rfl⟩ := hm₁ <;> exact ⟨⟨_, r⟩, he, by simp [extract]⟩

private theorem lenExt_inner_ideal_le {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [DecidableEq B] (S : IndiffSimulator (List B) H (H × B) H) (m₁ m₂ : B) (h₁ : H) :
    ((ProbOracleComp.runWith (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))
        (S.sim (h₁, m₂) S.init) (Function.update (fun _ => none) [m₁] (some h₁))).bind fun x =>
      ((RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂] x.2).map
        fun y => decide (x.1.1 = y.1))) true ≤
      ((ProbOracleComp.runWith (withBadFlag (lenExtStep2 (H := H) m₁ m₂))
          (S.sim (h₁, m₂) S.init) (fun _ => none, false)).map fun (_, (_, hit)) => hit) true +
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
  let prog := S.sim (h₁, m₂) S.init
  let r1 := ProbOracleComp.runWith (withBadFlag (lenExtStep1 (H := H) m₁ m₂ h₁)) prog
    (fun _ => none, false)
  let r2 := ProbOracleComp.runWith (withBadFlag (lenExtStep2 (H := H) m₁ m₂)) prog
    (fun _ => none, false)
  let next : (H × S.State) × (RandomOracle.Cache (fun _ : List B => H) × Bool) → PMF Bool :=
    fun ((ans, _), (c, _)) => (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂]
      (Function.update c [m₁] (some h₁))).map fun y => decide (ans = y.1)
  rw [← lenExtH1_map_state m₁ m₂ h₁ prog, PMF.bind_map]
  change (r1.bind next) true ≤
    (r2.map fun (_, (_, hit)) => hit) true + (Fintype.card H : ℝ≥0∞)⁻¹
  have hiub : ProbOracleComp.IdenticalUntilBad
      (withBadFlag (lenExtStep1 (H := H) m₁ m₂ h₁))
      (withBadFlag (lenExtStep2 (H := H) m₁ m₂)) FlagBad :=
    ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q c a c' => by
      by_cases h1 : q = [m₁]
      · simp [lenExtStep1, lenExtStep2, h1, PMF.map_apply]
      · by_cases h2 : q = [m₁, m₂]
        · simp [lenExtStep1, lenExtStep2, h2, PMF.map_apply]
        · simp [lenExtStep1, lenExtStep2, h1, h2]
  rw [← PMF.toOuterMeasure_apply_singleton (r1.bind next) true]
  refine (Probability.PMF.toOuterMeasure_bind_le_add r1 next {x | FlagBad x.2} {true}
    (Fintype.card H : ℝ≥0∞)⁻¹ ?_).trans_eq ?_
  · rintro ⟨a, c, hit⟩ hmem hnot
    obtain rfl : hit = false := Bool.eq_false_iff.mpr hnot
    have hmem2 : (a, (c, false)) ∈ r2.support := by
      rwa [PMF.mem_support_iff, ← hiub.run_apply prog _ a (c, false) hnot, ← PMF.mem_support_iff]
    dsimp only [r2] at hmem2
    rw [← lenExt_withTranscript_eq_h2 m₁ m₂ prog, PMF.mem_support_map_iff] at hmem2
    obtain ⟨⟨a', c', tr⟩, htr, heq⟩ := hmem2
    rcases Prod.mk.inj heq with ⟨rfl, hst⟩
    rcases Prod.mk.inj hst with ⟨rfl, hhit⟩
    have hnot_mem : ∀ e ∈ tr, e.1 ≠ [m₁, m₂] := by
      intro e he hq
      have : lenExtTranscriptHit m₁ m₂ tr = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [hq]⟩
      simp [hhit] at this
    have hupd : Function.update c' [m₁] (some h₁) [m₁, m₂] = none := by
      rw [Function.update_of_ne (by simp)]
      exact RandomOracle.answer_cache_none_of_not_mem_transcript _ prog htr [m₁, m₂] rfl hnot_mem
    rw [PMF.toOuterMeasure_apply_singleton,
      RandomOracle.answer_decide_eq_true _ _ [m₁, m₂] a'.1 hupd, PMF.uniformOfFintype_apply]
  · rw [hiub.bad_eq, Probability.PMF.map_apply_eq_toOuterMeasure]

private theorem lenExt_ideal_eq {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (S : IndiffSimulator (List B) H (H × B) H) (m₂ : B) :
    indiffIdealGame (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) =
      (PMF.uniformOfFintype B).bind fun m₁ =>
        (PMF.uniformOfFintype H).bind fun h₁ =>
          (ProbOracleComp.runWith (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))
              (S.sim (h₁, m₂) S.init) (Function.update (fun _ => none) [m₁] (some h₁))).bind
            fun x =>
              (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂] x.2).map
                fun y => decide (x.1.1 = y.1) := by
  unfold indiffIdealGame indiffIdealHandler mdIndiffLenExtDistinguisher
  simp_rw [← ProbOracleComp.runWith_eq_run_interpret]
  simp only [indiffLazyUniformRO, indiffQueryH, indiffQueryP, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    ProbComp.eval_uniform, sumHandler, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_map,
    Function.comp_def]
  congr 1 with m₁ : 1
  rw [RandomOracle.answer_of_none (fun _ : List B => PMF.uniformOfFintype H)
    (fun _ => none) [m₁] rfl]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem lenExt_ideal_true_le {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (m₂ : B)
    (S : IndiffSimulator (List B) H (H × B) H) (qS : ℕ)
    (hS : ∀ h₁ : H, ProbOracleComp.IsQueryBounded (S.sim (h₁, m₂) S.init) qS) :
    indiffIdealGame (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
  rw [lenExt_ideal_eq]
  refine le_trans (Probability.PMF.bind_apply_le_add_const_on_support _ true fun m₁ _ =>
    Probability.PMF.bind_apply_le_add_const_on_support _ true fun h₁ _ =>
      lenExt_inner_ideal_le S m₁ m₂ h₁) ?_
  refine add_le_add ?_ le_rfl
  rw [PMF.bind_comm]
  exact Probability.PMF.bind_apply_le_on_support _ fun h₁ _ =>
    lenExt_avg_bad_le m₂ qS _ (hS h₁)

/-- **Unregistered query-bounded step** (not the full cited endpoint separation; after
[CoronDodisMalinaudPuniya2005], tracking issue `#5293`): unconditional length-extension
distinguishing lower bound for unpadded block-level Merkle–Damgård (`mdIter`). Against
`mdIndiffLenExtDistinguisher m₂` (which is `noncomputable` and carries no machine runtime bound,
only query/cost bounds `IsQueryBounded 3` and block-cost `CostBounded _ 4`), every simulator `S`
making at most `qS` ideal queries on its initial call `(h₁, m₂)` from `S.init` has distinguishing
advantage at least `1 - qS / |B| - 1 / |H|`. This lower bound is positive exactly when
`qS / |B| + 1 / |H| < 1`. There is no computational runtime bound on `S`. -/
theorem le_indiffAdvantage_mdIter {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (iv : H) (m₂ : B)
    (S : IndiffSimulator (List B) H (H × B) H) (qS : ℕ)
    (hS : ∀ h₁ : H, ProbOracleComp.IsQueryBounded (S.sim (h₁, m₂) S.init) qS) :
    1 - (qS : ℝ) / Fintype.card B - 1 / Fintype.card H ≤
      indiffAdvantage (mdIter iv) (indiffEagerUniformFunc (H × B) H)
        (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) := by
  rw [indiffAdvantage_eq, mdIndiffLenExt_real_eq_pure_true iv m₂]
  have hid : indiffIdealGame (indiffLazyUniformRO (List B) H) S
      (mdIndiffLenExtDistinguisher m₂) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ :=
    lenExt_ideal_true_le m₂ S qS hS
  have hB : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at hid
  rw [← div_eq_mul_inv, ← one_div] at hid
  have hreal : (PMF.pure true true).toReal = 1 := by simp
  have habs := le_abs_self (1 - (indiffIdealGame (indiffLazyUniformRO (List B) H) S
    (mdIndiffLenExtDistinguisher m₂) true).toReal)
  rw [hreal]
  linarith

end PlainMDLowerBound

end Cslib.Crypto
