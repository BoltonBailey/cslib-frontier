/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
public import CslibFrontier.Languages.Probabilistic.Transcript
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# The visible effect of overwritten oracle entries

The result of a memoized oracle computation can change only if it queries a key where two initial
caches disagree (`closeTo_run_interpret_memoize_cons` for a single prepended entry). When the
differing key set `S a` depends on a secret `a ← μ` whose per-query hitting probability is at most
`ε`, any `qMax`-query randomized program shifts by at most `qMax * ε`
(`closeTo_runWith_answer_of_hit_le`).

## Main results

* `closeTo_runWith_answer_of_hit_le`: visible-output closeness against a randomly chosen hidden
  differing set `S a` with per-query hitting probability at most `ε`.
* `closeTo_run_interpret_memoize_cons`: visible-output closeness after prepending one entry.
* `entry_mem_iff_lookup_isSome`: transcript query membership agrees with key lookup on the pair
  projection.
* `coe_advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le`,
  `advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le`,
  `advantage_lazyProgramHandler_overwriteProgramHandler_le`,
  `advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le`: `Game.advantage`
  corollaries of the min-entropy adaptive random-oracle programming hop.

This is an original application of the existing identical-until-bad and random-oracle laws.
-/

public section

namespace Cslib.RandomOracle

open Crypto Probability OracleComp Interactive
open scoped ENNReal NNReal

variable {Query Value α : Type} [DecidableEq Query]

omit [DecidableEq Query] in
private theorem visible_closeTo_of_untilBad {State : Type}
    {first second : Query → StateT State PMF Value} {bad : State → Prop}
    (h : IdenticalUntilBad first second bad) (program : OracleComp (fun _ : Query => Value) α)
    (state : State) :
    CloseTo (((interpret first program).run state).map Prod.fst)
      (((interpret second program).run state).map Prod.fst)
      (((interpret second program).run state).toOuterMeasure {out | bad out.2}) := by
  rw [← h.bad_eq]
  exact (h.closeTo_run program state).map Prod.fst

private noncomputable def effectiveCache (S : Set Query)
    (base₁ : Cache (fun _ : Query => Value))
    (state : Cache (fun _ : Query => Value) × Transcript (fun _ : Query => Value)) :
    Cache (fun _ : Query => Value) :=
  letI := Classical.decPred (· ∈ S)
  fun k => if k ∈ S ∧ ∀ e ∈ state.2, e.1 ≠ k then base₁ k else state.1 k

private noncomputable def overrideAnswer (distribution : Query → PMF Value)
    (S : Set Query) (base₁ : Cache (fun _ : Query => Value)) (q : Query) :
    StateT (Cache (fun _ : Query => Value) × Transcript (fun _ : Query => Value)) PMF Value :=
  letI := Classical.decPred (· ∈ S)
  fun state =>
    let c0 := if q ∈ S then effectiveCache S base₁ state else state.1
    (answer distribution q c0).map fun (v, c') => (v, (c', ⟨q, v⟩ :: state.2))

private theorem effectiveCache_step_mem (S : Set Query) (base₁ : Cache (fun _ : Query => Value))
    (state : Cache (fun _ : Query => Value) × Transcript (fun _ : Query => Value))
    (q : Query) (v : Value) (c' : Cache (fun _ : Query => Value))
    (hother : ∀ k, k ≠ q → c' k = effectiveCache S base₁ state k) :
    effectiveCache S base₁ (c', ⟨q, v⟩ :: state.2) = c' := by
  classical
  funext k
  simp only [effectiveCache]
  by_cases hkq : k = q
  · subst hkq
    simp
  · split_ifs with h
    · have h' : k ∈ S ∧ ∀ e ∈ state.2, e.1 ≠ k :=
        ⟨h.1, fun e he => h.2 e (List.mem_cons_of_mem _ he)⟩
      rw [hother k hkq]
      dsimp only [effectiveCache]
      rw [ite_eq_left h']
    · rfl

private theorem overrideAnswer_map (distribution : Query → PMF Value)
    (S : Set Query) (base₁ : Cache (fun _ : Query => Value)) (q : Query)
    (state : Cache (fun _ : Query => Value) × Transcript (fun _ : Query => Value)) :
    (overrideAnswer distribution S base₁ q state).map
        (fun out => (out.1, effectiveCache S base₁ out.2)) =
      answer distribution q (effectiveCache S base₁ state) := by
  classical
  by_cases hq : q ∈ S
  · simp only [overrideAnswer, hq, ↓reduceIte, PMF.map_comp, Function.comp_def]
    cases hlk : effectiveCache S base₁ state q with
    | some v =>
      simp only [answer, hlk, PMF.pure_map]
      congr 1
      exact Prod.ext rfl (effectiveCache_step_mem S base₁ state q v _ (fun _ _ => rfl))
    | none =>
      simp only [answer, hlk, PMF.map_comp, Function.comp_def]
      congr 1 with v : 1
      exact Prod.ext rfl (effectiveCache_step_mem S base₁ state q v _ (fun k hk =>
        Function.update_of_ne hk _ _))
  · simp only [overrideAnswer, hq, ↓reduceIte, PMF.map_comp, Function.comp_def]
    have hqeq : effectiveCache S base₁ state q = state.1 q := by
      simp [effectiveCache, hq]
    have heff_cons (v : Value) :
        effectiveCache S base₁ (state.1, ⟨q, v⟩ :: state.2) = effectiveCache S base₁ state := by
      funext k
      simp only [effectiveCache]
      by_cases hkS : k ∈ S
      · have hne : q ≠ k := fun h => hq (h ▸ hkS)
        simp [hkS, hne]
      · simp [hkS]
    cases hlk : state.1 q with
    | some v =>
      simp only [answer, hqeq, hlk, PMF.pure_map, heff_cons]
    | none =>
      simp only [answer, hqeq, hlk, PMF.map_comp, Function.comp_def]
      congr 1 with v : 1
      refine Prod.ext rfl (funext fun k => ?_)
      simp only [effectiveCache]
      by_cases hkq : k = q
      · subst hkq
        simp [hq]
      · by_cases hkS : k ∈ S
        · have hne : q ≠ k := Ne.symm hkq
          simp [effectiveCache, hkS, hne, Function.update_of_ne hkq]
        · simp [effectiveCache, hkS, Function.update_of_ne hkq]

private theorem effectiveCache_init (S : Set Query)
    {base₁ base₂ : Cache (fun _ : Query => Value)} (hagree : ∀ q, q ∉ S → base₁ q = base₂ q) :
    effectiveCache S base₁ (base₂, []) = base₁ := by
  classical
  funext k
  simp only [effectiveCache, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  split_ifs with hk
  · rfl
  · exact (hagree k hk).symm

omit [DecidableEq Query] in
private theorem transcript_absorb
    (handler : Query →
      StateT (Cache (fun _ : Query => Value) × Transcript (fun _ : Query => Value)) PMF Value)
    (S : Set Query) (q : Query) (state : Cache (fun _ : Query => Value) ×
      Transcript (fun _ : Query => Value))
    (hstep : ∀ out ∈ (handler q state).support, ∃ v, out.2.2 = ⟨q, v⟩ :: state.2)
    (h : ∃ entry ∈ state.2, entry.1 ∈ S) :
    ∀ out ∈ (handler q state).support, ∃ entry ∈ out.2.2, entry.1 ∈ S := by
  intro out hout
  obtain ⟨v, hv⟩ := hstep out hout
  obtain ⟨entry, he, hS⟩ := h
  exact ⟨entry, hv ▸ List.mem_cons_of_mem _ he, hS⟩

private theorem overrideAnswer_untilBad (distribution : Query → PMF Value)
    (S : Set Query) (base₁ : Cache (fun _ : Query => Value)) :
    IdenticalUntilBad
      (overrideAnswer distribution S base₁)
      (withTranscript (answer distribution))
      (fun state => ∃ entry ∈ state.2, entry.1 ∈ S) where
  agree q state _ reply next hgood := by
    classical
    by_cases hq : q ∈ S
    · have hzero : ∀ (h : Query →
          StateT (Cache (fun _ : Query => Value) × Transcript (fun _ : Query => Value)) PMF Value),
          (∀ out ∈ (h q state).support, out.2.2 = ⟨q, out.1⟩ :: state.2) →
          h q state (reply, next) = 0 := fun h htr => by
        by_contra hnz
        have hmem : (reply, next) ∈ (h q state).support := (PMF.mem_support_iff _ _).mpr hnz
        exact hgood ⟨⟨q, reply⟩, htr _ hmem ▸ List.mem_cons_self, hq⟩
      rw [hzero (overrideAnswer distribution S base₁) (fun out hout => by
            supp_cases hout [overrideAnswer] with ⟨⟨_, _⟩, _, rfl⟩
            rfl),
          hzero (withTranscript (answer distribution)) (fun out hout => by
            supp_cases hout [withTranscript] with ⟨⟨_, _⟩, _, rfl⟩
            rfl)]
    · simp only [overrideAnswer, withTranscript, hq, ↓reduceIte]
  absorb_first q state hs := transcript_absorb _ S q state (fun out hout => by
      supp_cases hout [overrideAnswer] with ⟨⟨v, _⟩, _, rfl⟩
      exact ⟨v, rfl⟩) hs
  absorb_second q state hs := transcript_absorb _ S q state (fun out hout => by
      supp_cases hout [withTranscript] with ⟨⟨v, _⟩, _, rfl⟩
      exact ⟨v, rfl⟩) hs

/-- Running an `OracleComp` under `answer distribution` from two caches that agree off `S` changes
the visible output marginal by at most the probability that the unmodified run queries `S`. -/
private theorem closeTo_answer_of_agree_off (distribution : Query → PMF Value)
    (S : Set Query) {base₁ base₂ : Cache (fun _ : Query => Value)}
    (hagree : ∀ q, q ∉ S → base₁ q = base₂ q)
    (program : OracleComp (fun _ : Query => Value) α) :
    CloseTo
      (((interpret (answer distribution) program).run base₁).map Prod.fst)
      (((interpret (answer distribution) program).run base₂).map Prod.fst)
      (((interpret (withTranscript (answer distribution)) program).run (base₂, [])).toOuterMeasure
        {(_, _, trace) | ∃ entry ∈ trace, entry.1 ∈ S}) := by
  have h := visible_closeTo_of_untilBad (overrideAnswer_untilBad distribution S base₁)
    program (base₂, [])
  have hl := congrArg (PMF.map Prod.fst)
    (run_interpret_map_state (overrideAnswer distribution S base₁) (answer distribution)
      (effectiveCache S base₁) (overrideAnswer_map distribution S base₁) program (base₂, []))
  have hr := congrArg (PMF.map Prod.fst)
    (run_interpret_withTranscript (answer distribution) program base₂ [])
  simp only [PMF.map_comp, Function.comp_def, effectiveCache_init S hagree] at hl hr
  rwa [hl, hr] at h

/-- Running a `ProbOracleComp` under `answer distribution` from two caches that agree off `S`
changes the visible output marginal by at most the probability that the unmodified run queries `S`.
-/
private theorem closeTo_runWith_answer_of_agree_off (distribution : Query → PMF Value)
    (S : Set Query) {base₁ base₂ : Cache (fun _ : Query => Value)}
    (hagree : ∀ q, q ∉ S → base₁ q = base₂ q)
    (program : ProbOracleComp (fun _ : Query => Value) α) :
    CloseTo
      ((ProbOracleComp.runWith (answer distribution) program base₁).map Prod.fst)
      ((ProbOracleComp.runWith (answer distribution) program base₂).map Prod.fst)
      ((ProbOracleComp.runWith (withTranscript (answer distribution)) program
        (base₂, [])).toOuterMeasure {(_, _, trace) | ∃ entry ∈ trace, entry.1 ∈ S}) := by
  have hub := (overrideAnswer_untilBad distribution S base₁).probOracleComp
  have h : CloseTo
      ((ProbOracleComp.runWith (overrideAnswer distribution S base₁) program
        (base₂, [])).map Prod.fst)
      ((ProbOracleComp.runWith (withTranscript (answer distribution)) program
        (base₂, [])).map Prod.fst)
      ((ProbOracleComp.runWith (withTranscript (answer distribution)) program
        (base₂, [])).toOuterMeasure {(_, _, trace) | ∃ entry ∈ trace, entry.1 ∈ S}) := by
    rw [← hub.bad_eq]
    exact (hub.closeTo_run program (base₂, [])).map Prod.fst
  have hl := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_map_state (overrideAnswer distribution S base₁) (answer distribution)
      (effectiveCache S base₁) (overrideAnswer_map distribution S base₁) program (base₂, []))
  have hr := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.run_interpret_withTranscript (answer distribution) program base₂ [])
  simp only [PMF.map_comp, Function.comp_def, effectiveCache_init S hagree] at hl hr
  rwa [hl, hr] at h

/-- If a random cache `base₁ a` (`a ← μ`) agrees with `base₂` outside a secret set `S a` whose
single-query hitting probability is at most `ε`, then any `qMax`-query `ProbOracleComp` changes
its visible output marginal by at most `qMax * ε`. -/
theorem closeTo_runWith_answer_of_hit_le {β : Type} (distribution : Query → PMF Value)
    (μ : PMF β) (base₁ : β → Cache (fun _ : Query => Value))
    (base₂ : Cache (fun _ : Query => Value)) (S : β → Set Query) (ε : ℝ≥0∞)
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, μ.toOuterMeasure {a | q ∈ S a} ≤ ε)
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) α)
    (hq : program.IsQueryBounded qMax) :
    CloseTo
      (μ.bind fun a =>
        (ProbOracleComp.runWith (answer distribution) program (base₁ a)).map Prod.fst)
      ((ProbOracleComp.runWith (answer distribution) program base₂).map Prod.fst)
      ((qMax : ℝ≥0∞) * ε) := by
  let ν := ProbOracleComp.runWith (withTranscript (answer distribution)) program (base₂, [])
  have hmix := CloseTo.bind_right_tsum μ fun a ha =>
    closeTo_runWith_answer_of_agree_off distribution (S a) (hagree a ha) program
  rw [PMF.bind_const] at hmix
  refine hmix.mono ?_
  have hton :
      (∑' a, μ a * ν.toOuterMeasure {(_, _, trace) | ∃ e ∈ trace, e.1 ∈ S a}) =
      ∑' out, ν out * μ.toOuterMeasure {a | ∃ e ∈ out.2.2, e.1 ∈ S a} := by
    simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ⟨_, _, trace⟩ => tsum_congr fun a => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp [mul_comm]
  rw [hton]
  calc ∑' out, ν out * μ.toOuterMeasure {a | ∃ e ∈ out.2.2, e.1 ∈ S a}
      ≤ ∑' out, ν out * ((qMax : ℝ≥0∞) * ε) := by
        refine PMF.tsum_mul_mono_support ν fun out hout => ?_
        have hlen : out.2.2.length ≤ qMax := hq.length_transcript_le (answer distribution) hout
        have hsub : {a | ∃ e ∈ out.2.2, e.1 ∈ S a} ⊆
            ⋃ i : Fin out.2.2.length, {a | (out.2.2[i]).1 ∈ S a} := by
          intro a ⟨e, he, hS⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hS⟩
        calc μ.toOuterMeasure {a | ∃ e ∈ out.2.2, e.1 ∈ S a}
            ≤ μ.toOuterMeasure (⋃ i : Fin out.2.2.length, {a | (out.2.2[i]).1 ∈ S a}) :=
              μ.toOuterMeasure.mono hsub
          _ ≤ ∑ i : Fin out.2.2.length, μ.toOuterMeasure {a | (out.2.2[i]).1 ∈ S a} :=
              MeasureTheory.measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin out.2.2.length, ε := Finset.sum_le_sum fun i _ => hhit _
          _ = (out.2.2.length : ℝ≥0∞) * ε := by simp [Finset.sum_const]
          _ ≤ (qMax : ℝ≥0∞) * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) zero_le
    _ = (qMax : ℝ≥0∞) * ε := by rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]

/-- Prepending one entry changes the visible result law by at most the probability that the
unmodified execution queries its key. The final private caches are not compared. -/
theorem closeTo_run_interpret_memoize_cons (distribution : Query → PMF Value)
    (target : Query) (value : Value) (program : OracleComp (fun _ : Query => Value) α)
    (cache : List (Query × Value)) :
    CloseTo
      (((interpret (memoize distribution) program).run ((target, value) :: cache)).map Prod.fst)
      (((interpret (memoize distribution) program).run cache).map Prod.fst)
      (((interpret (withTranscript (memoize distribution)) program).run (cache, [])).toOuterMeasure
        {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}) := by
  classical
  have h :
      CloseTo
        (((interpret (answer distribution) program).run
          (Function.update (ofList cache) target (some value))).map Prod.fst)
        (((interpret (answer distribution) program).run (ofList cache)).map Prod.fst)
        (((interpret (withTranscript (answer distribution)) program).run
          (ofList cache, [])).toOuterMeasure
          {out | ∃ entry ∈ out.2.2, entry.1 = target}) :=
    closeTo_answer_of_agree_off distribution {target}
      (fun _ hq => Function.update_of_ne hq _ _) program
  have hl := congrArg (PMF.map Prod.fst)
    (run_interpret_memoize distribution program ((target, value) :: cache))
  have hr := congrArg (PMF.map Prod.fst) (run_interpret_memoize distribution program cache)
  simp only [PMF.map_comp, Function.comp_def, ofList_cons] at hl hr
  have htrace :
      ((interpret (withTranscript (memoize distribution)) program).run (cache, [])).map
        (fun out => (out.1, ofList out.2.1, out.2.2)) =
      (interpret (withTranscript (answer distribution)) program).run (ofList cache, []) :=
    run_interpret_map_state (withTranscript (memoize distribution))
      (withTranscript (answer distribution)) (fun state => (ofList state.1, state.2))
      (fun q state => by
        have hq := run_interpret_memoize distribution (OracleComp.query q) state.1
        simp only [run_interpret_query] at hq
        simpa only [withTranscript, PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map fun out => (out.1, out.2, ⟨q, out.1⟩ :: state.2)) hq) program _
  have he := congrArg (·.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1 = target}) htrace
  rw [PMF.toOuterMeasure_map_apply] at he
  rwa [← hl, ← hr, ← he] at h

/-- Transcript query membership agrees with key lookup on the pair projection. -/
theorem entry_mem_iff_lookup_isSome {Query Value : Type} [DecidableEq Query]
    (tr : List (Σ _ : Query, Value)) (target : Query) :
    (∃ entry ∈ tr, entry.1 = target) ↔
      ((tr.map fun entry : (Σ _ : Query, Value) => (entry.1, entry.2)).lookup target).isSome := by
  refine ⟨fun ⟨entry, hmem, he⟩ => ?_, fun h => ?_⟩
  · subst he
    exact List.lookup_isSome_iff.mpr ⟨(entry.1, entry.2), List.mem_map.mpr ⟨entry, hmem, rfl⟩,
      beq_self_eq_true _⟩
  · obtain ⟨_, hp, he⟩ := List.lookup_isSome_iff.mp h
    obtain ⟨entry, hmem, rfl⟩ := List.mem_map.mp hp
    exact ⟨entry, hmem, (eq_of_beq he).symm⟩

/-! ### `Game.advantage` bounds for adaptive random-oracle programming -/

section AdvantageProgramming

variable {Req Digest Log : Type} {Reply : Req → Type} {Coins : Req → Type}

omit [DecidableEq Query] in
/-- **Sharpened adaptive RO programming `Game.advantage` bound in `ℝ≥0∞` (`OracleComp`)**:
postprocessing `lazyProgramHandler` vs. `overwriteProgramHandler` by `next` changes the game's
acceptance probability by at most `(q_S * cache.length + q_S * q_H + q_S.choose 2) * δ`. -/
theorem coe_advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0∞} (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ δ)
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    (Game.advantage
      (((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next)
      (((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next) : ℝ≥0∞) ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ :=
  Game.coe_advantage_bind_le_of_closeTo
    (closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two dist active inactive
      samplePre point finish hminEnt hqS hqH cache log) next

omit [DecidableEq Query] in
/-- **Sharpened adaptive RO programming `Game.advantage` bound in `ℝ≥0` (`OracleComp`)**. -/
theorem advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ (δ : ℝ≥0∞))
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Game.advantage
      (((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next)
      (((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next) ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ := by
  ennreal_to_nnreal using coe_advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    dist active inactive samplePre point finish hminEnt hqS hqH cache log next

omit [DecidableEq Query] in
/-- **Rectangular adaptive RO programming `Game.advantage` bound in `ℝ≥0` (`OracleComp`)**:
`(q_S * (cache.length + q_S + q_H)) * δ` form. -/
theorem advantage_lazyProgramHandler_overwriteProgramHandler_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ (δ : ℝ≥0∞))
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Game.advantage
      (((interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next)
      (((interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next) ≤
      (q_S * (cache.length + q_S + q_H) : ℕ) * δ := by
  ennreal_to_nnreal using Game.coe_advantage_bind_le_of_closeTo
    (closeTo_run_lazyProgramHandler_overwriteProgramHandler
      dist active inactive samplePre point finish hminEnt hqS hqH cache log) next

omit [DecidableEq Query] in
/-- **Sharpened adaptive RO programming `Game.advantage` bound in `ℝ≥0`
(`ProbOracleComp.runWith`)**. -/
theorem advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ (δ : ℝ≥0∞))
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Game.advantage
      ((ProbOracleComp.runWith
        (lazyProgramHandler dist active inactive samplePre point finish) program
          (cache, log)).bind next)
      ((ProbOracleComp.runWith
        (overwriteProgramHandler dist active inactive samplePre point finish) program
          (cache, log)).bind next) ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ := by
  ennreal_to_nnreal using Game.coe_advantage_bind_le_of_closeTo
    (closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two dist active inactive
      samplePre point finish hminEnt hqS hqH cache log) next

end AdvantageProgramming

end Cslib.RandomOracle
