/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Basic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.SampledParameter
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.SuppCases

/-!
# Bellare–Rogaway guessing and lazy-target-embedding helpers for hash-and-sign

Shared lazy-vs-upfront single-target embedding (`embedTrackHandler`) and Bellare–Rogaway
direct-hash index guessing (`runWith_uniform_guess_stateHitCheck`,
`embedTrack_uniform_guess_le_targetInv`) used by both the salted (`HashAndSign.Salted`) and
deterministic unsalted (`HashAndSign.Det`) classical-ROM EUF-CMA reductions.

## Main definitions

* `checkWithHashIndex`, `stateHitCheck`: pair final forgery verification with the direct-hash
  index that supplied its digest and check whether it hits the guessed index `jStar`.
* `EmbedTrackState`, `SignStepPreserves`, `embedTrackHandler`, `embedViewHandler`: tracked
  stateful oracle handler embedding a distinguished target distribution at fresh direct-hash
  index `jStar`.

## Main results

* `stateHitCheck_le`, `cache_cons_indexed`, `cache_cons_unindexed`: cache-invariant and hit-check
  bounds for indexed direct-hash queries.
* `embedTrack_map_eq_bind_runState`, `embedTrackHandler_step_map_view`,
  `embedTrackHandler_step_map_view_indep`: state-projection identities coupling lazy target
  embedding with upfront target-parameterized `ProbComp` handlers.
* `embedTrack_uniform_guess_le_targetInv`, `runWith_uniform_guess_stateHitCheck`: shared
  Bellare–Rogaway guessing identity and target-inversion reduction inequality.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols
open scoped ENNReal NNReal

/-- Pair the final verification result with the hash-query index that supplied its digest, or the
next index if none was recorded. A cache miss draws a fresh digest. -/
@[expose] noncomputable def checkWithHashIndex {Target : Type} [Fintype Target] [Nonempty Target]
    (accept : Target → Bool) (q_H hCount : ℕ) (hit : Option (Target × Option ℕ)) :
    PMF (Bool × Fin (q_H + 1)) :=
  match hit with
  | some (y, idxOpt) => PMF.pure (accept y, Fin.ofNat (q_H + 1) (idxOpt.getD hCount))
  | none => (PMF.uniformOfFintype Target).map fun y => (accept y, Fin.ofNat (q_H + 1) hCount)

/-- Check that a candidate forgery verifies on an unsigned message and hits the guessed direct-hash
index `jStar`. -/
@[expose] noncomputable def stateHitCheck {M Query Target Preimage Payload : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Target] [Nonempty Target]
    (check : Target → Option Preimage → Bool) (q_H : ℕ) (jStar : Fin (q_H + 1))
    (mStar : M) (qStar : Query) (sigStar : Option Preimage)
    (cache : List (Query × (Target × Payload × Option ℕ)))
    (signed : List M) (hCount : ℕ) : PMF Bool :=
  (checkWithHashIndex (fun y => check y sigStar && !signed.contains mStar) q_H hCount
    ((cache.lookup qStar).map fun (y, _, idxOpt) => (y, idxOpt))).map
      fun p => p.1 && decide (p.2 = jStar)

/-- Pointwise upper bound on `stateHitCheck` from cache-tag invariants and the matching-index or
cache-miss verification bounds. -/
theorem stateHitCheck_le {M Query Target Preimage Payload : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Target] [Nonempty Target]
    (check : Target → Option Preimage → Bool) {q_H : ℕ} (jStar : Fin (q_H + 1))
    (mStar : M) (qStar : Query) (sigStar : Option Preimage)
    (cache : List (Query × (Target × Payload × Option ℕ)))
    (signed : List M) (hCount : ℕ) (rhs : ℝ≥0)
    (hcount_le : hCount ≤ q_H)
    (hsign : ∀ y p, (qStar, (y, p, none)) ∈ cache → mStar ∈ signed)
    (hlt : ∀ y p k, (qStar, (y, p, some k)) ∈ cache → k < hCount)
    (hsome : ∀ y p, (qStar, (y, p, some jStar.val)) ∈ cache →
      mStar ∉ signed → check y sigStar = true → 1 ≤ rhs)
    (hnone : hCount = jStar.val →
      Game.succProbability ((PMF.uniformOfFintype Target).map fun y => check y sigStar) ≤ rhs) :
    Game.succProbability (stateHitCheck check q_H jStar mStar qStar sigStar cache signed hCount) ≤
      rhs := by
  rw [Game.succProbability_le_iff_apply_true_le]
  dsimp only [stateHitCheck]
  cases hlu : cache.lookup qStar with
  | some ypk =>
    rcases ypk with ⟨y, p, idxOpt⟩
    have hmem := List.mem_of_lookup_eq_some hlu
    simp only [Option.map_some, checkWithHashIndex, pmf_norm]
    by_cases hwin : ((check y sigStar && !signed.contains mStar) &&
        decide (Fin.ofNat (q_H + 1) (idxOpt.getD hCount) = jStar)) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at hwin
      obtain ⟨⟨hchk, hnot_s⟩, hidx_eq⟩ := hwin
      cases idxOpt with
      | none => exact absurd (hsign y p hmem) hnot_s
      | some k =>
        have hk_lt : k < q_H + 1 := by grind
        obtain rfl : k = jStar.val := by
          simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hk_lt] using congrArg Fin.val hidx_eq
        have h1 : (1 : ℝ≥0∞) ≤ (rhs : ℝ≥0∞) := by exact_mod_cast hsome y p hmem hnot_s hchk
        simpa [hchk, hnot_s, hidx_eq] using h1
    · rw [Bool.eq_false_iff.mpr hwin]
      simp
  | none =>
    simp only [Option.map_none, checkWithHashIndex, PMF.map_comp, Function.comp_def]
    by_cases hidx_eq : Fin.ofNat (q_H + 1) hCount = jStar
    · have hcnt_eq : hCount = jStar.val := by
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hcount_le)] using
          congrArg Fin.val hidx_eq
      simp only [hidx_eq, decide_true, Bool.and_true]
      exact (PMF.map_true_mono _ fun y _ h => (Bool.and_eq_true_iff.mp h).1).trans
        (Game.succProbability_le_iff_apply_true_le.mp (hnone hcnt_eq))
    · simp only [decide_eq_false hidx_eq, Bool.and_false, PMF.map_apply, Bool.true_eq_false,
        ↓reduceIte, tsum_zero]
      exact zero_le

/-- Prepending a fresh direct-hash cache entry tagged `some hCount` preserves both the signing-log
and strict index-bound cache invariants when `hCount` increments. -/
theorem cache_cons_indexed {M Query Target Payload : Type}
    {keyMsg : Query → M}
    {cache : List (Query × (Target × Payload × Option ℕ))} {signed : List M} {hCount : ℕ}
    (q : Query) (y : Target) (p : Payload)
    (hsign : ∀ q' y' p', (q', (y', p', none)) ∈ cache → keyMsg q' ∈ signed)
    (hlt : ∀ q' y' p' k, (q', (y', p', some k)) ∈ cache → k < hCount) :
    (∀ q' y' p', (q', (y', p', none)) ∈ (q, (y, p, some hCount)) :: cache → keyMsg q' ∈ signed) ∧
    (∀ q' y' p' k, (q', (y', p', some k)) ∈ (q, (y, p, some hCount)) :: cache →
      k < hCount + 1) := by
  refine ⟨fun q' y' p' hm => ?_, fun q' y' p' k hm => ?_⟩ <;> grind

/-- Prepending a signing-origin cache entry tagged `none` preserves the signing-log invariant when
`keyMsg q` is added to `signed`. -/
theorem cache_cons_unindexed {M Query Target Payload : Type}
    {keyMsg : Query → M}
    {cache : List (Query × (Target × Payload × Option ℕ))} {signed : List M}
    (q : Query) (y : Target) (p : Payload)
    (hsign : ∀ q' y' p', (q', (y', p', none)) ∈ cache → keyMsg q' ∈ signed) :
    ∀ q' y' p', (q', (y', p', none)) ∈ (q, (y, p, none)) :: cache →
      keyMsg q' ∈ keyMsg q :: signed := by
  intro q' y' p' hm
  grind

section EmbedTrack

variable {M Query Sig Target Payload : Type}

/-- Shared tracked state for lazy-vs-upfront single-target embedding at fresh direct-hash index
`jStar` (instantiated for both `saltedScheme` and `detScheme`). -/
structure EmbedTrackState (M Query Target Payload : Type) where
  /-- Association cache storing `(target, payload, optional direct-hash index)`. -/
  cache : List (Query × (Target × Payload × Option ℕ))
  /-- List of signed messages. -/
  signed : List M
  /-- Number of fresh direct-hash queries answered so far. -/
  hCount : ℕ
  /-- Target sampled at direct-hash index `jStar`, once reached. -/
  yAtJ : Option Target

private noncomputable def embedRelate (μStar : PMF Target)
    (st : EmbedTrackState M Query Target Payload) :
    PMF (EmbedTrackState M Query Target Payload × Target) :=
  match st.yAtJ with
  | some y => PMF.pure (st, y)
  | none => μStar.map (st, ·)

private theorem embedRelate_proj_state {α : Type}
    (dist : PMF (α × EmbedTrackState M Query Target Payload)) (μ : PMF Target) :
    (dist.bind (fun (out, st) => (embedRelate μ st).map (out, ·))).map
      (fun (out, (st, _)) => (out, (st.cache, st.signed, st.hCount))) =
    dist.map (fun (out, st) => (out, (st.cache, st.signed, st.hCount))) := by
  rw [PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ _ => ?_).trans
    (PMF.bind_pure_comp _ _).symm
  cases hyj : st.yAtJ with
  | some y => simp [embedRelate, hyj, PMF.pure_map]
  | none =>
    simp only [embedRelate, hyj, PMF.map_comp, Function.comp_def]
    exact PMF.map_const _ _

private def EmbedTrackInv (keyMsg : Query → M) (jStar : ℕ)
    (st : EmbedTrackState M Query Target Payload) : Prop :=
  (st.hCount ≤ jStar → st.yAtJ = none) ∧
  (∀ q y p, (q, (y, p, none)) ∈ st.cache → keyMsg q ∈ st.signed) ∧
  (∀ q y p k, (q, (y, p, some k)) ∈ st.cache → k < st.hCount) ∧
  (∀ q y p, (q, (y, p, some jStar)) ∈ st.cache → st.yAtJ = some y)

/-- Signing-step invariant preservation: any new `none`-tagged cache entry has its message logged in
`signed`, and no new `some k`-tagged entries are introduced. -/
@[expose] def SignStepPreserves (keyMsg : Query → M)
    (signStep : M → List (Query × (Target × Payload × Option ℕ)) → List M →
      PMF (Sig × List (Query × (Target × Payload × Option ℕ)) × List M)) : Prop :=
  ∀ m cache signed sig cache' signed',
    (sig, cache', signed') ∈ (signStep m cache signed).support →
      ((∀ q y p, (q, (y, p, none)) ∈ cache → keyMsg q ∈ signed) →
        ∀ q y p, (q, (y, p, none)) ∈ cache' → keyMsg q ∈ signed') ∧
      (∀ q y p k, (q, (y, p, some k)) ∈ cache' → (q, (y, p, some k)) ∈ cache)

section Handlers

variable [DecidableEq Query]
  (signStep : M → List (Query × (Target × Payload × Option ℕ)) → List M →
    PMF (Sig × List (Query × (Target × Payload × Option ℕ)) × List M))
  (embedPayload : Payload) (otherHash : PMF (Target × Payload))

/-- Tracked stateful oracle handler embedding `μStar` at fresh direct-hash index `jStar` and
answering other fresh direct-hash queries from `otherHash`. -/
@[expose] noncomputable def embedTrackHandler (jStar : ℕ) (μStar : PMF Target) :
    (q : M ⊕ Query) →
      StateT (EmbedTrackState M Query Target Payload) PMF
        (ROMSignature.ForgerSpec M Query Sig Target q)
  | .inl m => fun st =>
      (signStep m st.cache st.signed).map fun (sig, cache', signed') =>
        (sig, { st with cache := cache', signed := signed' })
  | .inr q => fun st =>
      match st.cache.lookup q with
      | some (y, _, _) => PMF.pure (y, st)
      | none =>
        if st.hCount = jStar then
          μStar.map fun y =>
            (y, { st with
              cache := (q, (y, embedPayload, some st.hCount)) :: st.cache
              hCount := st.hCount + 1
              yAtJ := some y })
        else
          otherHash.map fun (y, p) =>
            (y, { st with
              cache := (q, (y, p, some st.hCount)) :: st.cache
              hCount := st.hCount + 1 })

private noncomputable def embedUpfrontHandler (jStar : ℕ) (q : M ⊕ Query)
    (stY : EmbedTrackState M Query Target Payload × Target) :
    PMF (ROMSignature.ForgerSpec M Query Sig Target q ×
      (EmbedTrackState M Query Target Payload × Target)) :=
  (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure stY.2) q stY.1).map
    fun (a, st') => (a, (st', stY.2))

private theorem embedTrackInv_step (keyMsg : Query → M)
    (hsignStep : SignStepPreserves keyMsg signStep) (jStar : ℕ) (μStar : PMF Target) :
    ∀ q (st : EmbedTrackState M Query Target Payload), EmbedTrackInv keyMsg jStar st →
      ∀ a st',
        (a, st') ∈ (embedTrackHandler signStep embedPayload otherHash jStar μStar q st).support →
          EmbedTrackInv keyMsg jStar st' := by
  rintro (m | hq) st ⟨hnone, hsign, hlt, hyj⟩ a st' hstep <;>
    dsimp only [embedTrackHandler] at hstep
  · supp_cases hstep with ⟨⟨sig, cache', signed'⟩, hsupp, rfl, rfl⟩
    obtain ⟨hsign', hsome⟩ := hsignStep m st.cache st.signed sig cache' signed' hsupp
    exact ⟨hnone, hsign' hsign,
      fun q y p k hm => hlt q y p k (hsome q y p k hm),
      fun q y p hm => hyj q y p (hsome q y p jStar hm)⟩
  · cases hlu : st.cache.lookup hq with
    | some _ =>
      supp_cases hstep [hlu]
      exact ⟨hnone, hsign, hlt, hyj⟩
    | none =>
      supp_cases hstep [hlu] with ⟨heq, y, -, rfl, rfl⟩ | ⟨heq, yp, -, rfl, rfl⟩
      · obtain ⟨hsign', hlt'⟩ := cache_cons_indexed hq y embedPayload hsign hlt
        refine ⟨by grind, hsign', hlt', fun q' y' p' hm => ?_⟩
        rcases hm with _ | ⟨_, htl⟩
        · rfl
        · have := hlt q' y' p' jStar htl
          omega
      · obtain ⟨hsign', hlt'⟩ := cache_cons_indexed hq yp.1 yp.2 hsign hlt
        refine ⟨by grind, hsign', hlt', fun q' y' p' hm => ?_⟩
        rcases hm with _ | ⟨_, htl⟩
        · exact absurd rfl heq
        · exact hyj q' y' p' htl

private theorem embedTrack_sim_embedUpfront {α : Type} (keyMsg : Query → M)
    (hsignStep : SignStepPreserves keyMsg signStep) (jStar : ℕ) (μStar : PMF Target)
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) α) :
    (ProbOracleComp.runWith
      (embedTrackHandler signStep embedPayload otherHash jStar μStar) prog
      ⟨[], [], 0, none⟩).bind
      (fun (out, st) => (embedRelate μStar st).map (out, ·)) =
    μStar.bind fun yStar =>
      ProbOracleComp.runWith
        (embedUpfrontHandler signStep embedPayload otherHash jStar) prog
        (⟨[], [], 0, none⟩, yStar) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (embedTrackHandler signStep embedPayload otherHash jStar μStar)
    (embedUpfrontHandler signStep embedPayload otherHash jStar)
    (embedRelate μStar) (EmbedTrackInv keyMsg jStar)
    (embedTrackInv_step signStep embedPayload otherHash keyMsg hsignStep jStar μStar)
    (fun q st hinv => by
      rcases q with m | hq
      · cases hyj : st.yAtJ <;>
          simp only [embedRelate, hyj, embedUpfrontHandler, embedTrackHandler,
            PMF.map, Function.comp_def, pmf_norm]
        exact PMF.bind_comm _ _ _
      · cases hlu : st.cache.lookup hq with
        | some _ =>
          cases hyj : st.yAtJ <;>
            simp only [embedRelate, hyj, embedUpfrontHandler, embedTrackHandler, hlu,
              PMF.map, Function.comp_def, pmf_norm]
        | none =>
          by_cases heq : st.hCount = jStar
          · simp only [embedRelate, hinv.1 heq.le, embedUpfrontHandler, embedTrackHandler,
              hlu, heq, ↓reduceIte, PMF.map, Function.comp_def, pmf_norm]
          · cases hyj : st.yAtJ <;>
              simp only [embedRelate, hyj, embedUpfrontHandler, embedTrackHandler,
                hlu, heq, ↓reduceIte, PMF.map, Function.comp_def, pmf_norm]
            exact PMF.bind_comm _ _ _)
    prog ⟨[], [], 0, none⟩ (by simp [EmbedTrackInv])
  simpa only [embedRelate, PMF.bind_map, Function.comp_def] using hsim

private theorem embedUpfrontHandler_yStar_step (jStar : ℕ) (yStar : Target)
    (q : M ⊕ Query) (s : EmbedTrackState M Query Target Payload × Target) (hyS : s.2 = yStar)
    (a : ROMSignature.ForgerSpec M Query Sig Target q)
    (s' : EmbedTrackState M Query Target Payload × Target)
    (hstep : (a, s') ∈
      (embedUpfrontHandler signStep embedPayload otherHash jStar q s).support) :
    s'.2 = yStar := by
  supp_cases hstep [embedUpfrontHandler]
  exact hyS

private theorem embedUpfront_map_state_eq_runState {σ α : Type} (jStar : ℕ) (yStar : Target)
    (invH : (q : M ⊕ Query) → StateT σ ProbComp (ROMSignature.ForgerSpec M Query Sig Target q))
    (proj : EmbedTrackState M Query Target Payload → σ)
    (hstep : ∀ q (st : EmbedTrackState M Query Target Payload),
      (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure yStar) q st).map
        (fun (a, st') => (a, proj st')) =
      ProbComp.eval (invH q (proj st)))
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) α) :
    (ProbOracleComp.runWith
      (embedUpfrontHandler signStep embedPayload otherHash jStar) prog
      (⟨[], [], 0, none⟩, yStar)).map (fun (out, (st, _)) => (out, proj st)) =
    ProbComp.eval ((prog.runState invH).run (proj ⟨[], [], 0, none⟩)) := by
  rw [ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state_of_invariant
    (embedUpfrontHandler signStep embedPayload otherHash jStar)
    (fun q s => ProbComp.eval (invH q s))
    (fun (st, _) => proj st) (fun (_, yS) => yS = yStar)
    (embedUpfrontHandler_yStar_step signStep embedPayload otherHash jStar yStar)
    (fun q ⟨st, _⟩ hyS => by
      subst hyS
      simpa only [embedUpfrontHandler, PMF.map_comp, Function.comp_def] using hstep q st)
    prog (⟨[], [], 0, none⟩, yStar) rfl

/-- Projecting `embedTrackHandler` onto `(cache, signed, hCount)` coincides with drawing
`yStar ← μStar` upfront and running a matching `ProbComp` handler `simH yStar`. -/
theorem embedTrack_map_eq_bind_runState {α : Type} (keyMsg : Query → M)
    (hsignStep : SignStepPreserves keyMsg signStep) (jStar : ℕ) (μStar : PMF Target)
    (simH : Target → (q : M ⊕ Query) →
      StateT (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ) ProbComp
        (ROMSignature.ForgerSpec M Query Sig Target q))
    (hstep : ∀ yStar q (st : EmbedTrackState M Query Target Payload),
      (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure yStar) q st).map
        (fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))) =
      ProbComp.eval (simH yStar q (st.cache, st.signed, st.hCount)))
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) α) :
    (ProbOracleComp.runWith
      (embedTrackHandler signStep embedPayload otherHash jStar μStar) prog
      ⟨[], [], 0, none⟩).map
      (fun (out, st) => (out, (st.cache, st.signed, st.hCount))) =
    μStar.bind fun yStar => ProbComp.eval ((prog.runState (simH yStar)).run ([], [], 0)) := by
  have hsim := congrArg (PMF.map fun (out, (st, _)) => (out, (st.cache, st.signed, st.hCount)))
    (embedTrack_sim_embedUpfront signStep embedPayload otherHash keyMsg hsignStep jStar μStar prog)
  rw [embedRelate_proj_state, PMF.map_bind] at hsim
  rw [hsim]
  exact PMF.bind_congr_on_support _ _ _ fun yStar _ =>
    embedUpfront_map_state_eq_runState signStep embedPayload otherHash jStar yStar (simH yStar)
      (fun st => (st.cache, st.signed, st.hCount)) (hstep yStar) prog

/-- Visible-state projection of `embedTrackHandler` dropping the hidden `yAtJ` slot. -/
@[expose] noncomputable def embedViewHandler (jStar : ℕ) (μStar : PMF Target)
    (q : M ⊕ Query) :
    List (Query × (Target × Payload × Option ℕ)) × List M × ℕ →
    PMF (ROMSignature.ForgerSpec M Query Sig Target q ×
      (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ))
  | (cache, signed, hCount) =>
    (embedTrackHandler signStep embedPayload otherHash jStar μStar q
      ⟨cache, signed, hCount, none⟩).map
      fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))

/-- One step of `embedTrackHandler` projects directly to `embedViewHandler`. -/
theorem embedTrackHandler_step_map_view (jStar : ℕ) (μStar : PMF Target)
    (q : M ⊕ Query) (st : EmbedTrackState M Query Target Payload) :
    (embedTrackHandler signStep embedPayload otherHash jStar μStar q st).map
      (fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))) =
    embedViewHandler signStep embedPayload otherHash jStar μStar q
      (st.cache, st.signed, st.hCount) := by
  rcases q with m | hq
  · simp [embedTrackHandler, embedViewHandler, pmf_norm]
  · dsimp only [embedTrackHandler, embedViewHandler]
    cases st.cache.lookup hq with
    | some _ => simp [pmf_norm]
    | none => by_cases hcnt : st.hCount = jStar <;> simp [hcnt, pmf_norm]

/-- When `otherHash` draws targets from the same distribution `μ` with payload `embedPayload`,
the visible projection of `embedTrackHandler` is independent of the guessed index `j`. -/
theorem embedTrackHandler_step_map_view_indep (μ : PMF Target) (j : ℕ)
    (q : M ⊕ Query) (st : EmbedTrackState M Query Target Payload) :
    (embedTrackHandler signStep embedPayload (μ.map (·, embedPayload)) j μ q st).map
      (fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))) =
    embedViewHandler signStep embedPayload (μ.map (·, embedPayload)) 0 μ q
      (st.cache, st.signed, st.hCount) := by
  rw [embedTrackHandler_step_map_view]
  rcases q with m | hq
  · rfl
  · dsimp only [embedViewHandler, embedTrackHandler]
    cases st.cache.lookup hq with
    | some _ => rfl
    | none => split_ifs <;> simp [pmf_norm]

/-- Shared target-embedding inequality for both `saltedScheme` and `detScheme`: guessing `jStar`
and checking `stateHitCheck` under `embedTrackHandler` with uniform embedded target is bounded by
the target-inversion probability of any `ProbComp` stateful inverter handler `invH` to which
`embedTrackHandler` projects. -/
theorem embedTrack_uniform_guess_le_targetInv {PK SK Preimage σ : Type}
    [DecidableEq M] [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) {q_H : ℕ}
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) (M × Sig))
    (hhash : IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.hashCost) prog q_H)
    (keyMsg : Query → M) (forgeryQuery : M → Sig → Query) (sigPreimage : Sig → Option Preimage)
    (hkeyMsg : ∀ m sig, keyMsg (forgeryQuery m sig) = m)
    (hsignStep : SignStepPreserves keyMsg signStep)
    (invH : ℕ → Target → (q : M ⊕ Query) →
      StateT σ ProbComp (ROMSignature.ForgerSpec M Query Sig Target q))
    (proj : EmbedTrackState M Query Target Payload → σ)
    (hstep : ∀ jStar yStar q st,
      (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure yStar) q st).map
        (fun (a, st') => (a, proj st')) =
      ProbComp.eval (invH jStar yStar q (proj st))) :
    Game.succProbability
      ((PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
        (ProbOracleComp.runWith
          (embedTrackHandler signStep embedPayload otherHash jStar.val
            (PMF.uniformOfFintype Target))
          prog ⟨[], [], 0, none⟩).bind
        fun ((mStar, sig), st) =>
          stateHitCheck (sys.check pk) q_H jStar mStar (forgeryQuery mStar sig) (sigPreimage sig)
            st.cache st.signed st.hCount) ≤
    Game.succProbability
      ((PMF.uniformOfFintype Target).bind fun yStar =>
        (PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
          (ProbComp.eval ((prog.runState (invH jStar.val yStar)).run
            (proj ⟨[], [], 0, none⟩))).bind fun (out, _) =>
              PMF.pure (sys.check pk yStar (sigPreimage out.2))) := by
  rw [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal]
  rw [PMF.bind_comm (PMF.uniformOfFintype Target)]
  refine PMF.bind_apply_mono_on_support _ _ fun jStar _ => ?_
  have hinv (yStar : Target) :
      (ProbOracleComp.runWith
        (embedUpfrontHandler signStep embedPayload otherHash jStar.val) prog
        (⟨[], [], 0, none⟩, yStar)).map (fun (out, _) => sigPreimage out.2) =
      (ProbComp.eval ((prog.runState (invH jStar.val yStar)).run
        (proj ⟨[], [], 0, none⟩))).map fun (out, _) => sigPreimage out.2 := by
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun (out, _) => sigPreimage out.2)
        (embedUpfront_map_state_eq_runState signStep embedPayload otherHash jStar.val yStar
          (invH jStar.val yStar) proj (hstep jStar.val yStar) prog)
  have hrhs := ProbOracleComp.runWith_map_of_sampled_parameter prog
    (embedUpfrontHandler signStep embedPayload otherHash jStar.val) ⟨[], [], 0, none⟩
    (fun out : M × Sig => sigPreimage out.2) (sys.check pk)
    (embedTrack_sim_embedUpfront signStep embedPayload otherHash keyMsg hsignStep jStar.val
      (PMF.uniformOfFintype Target) prog)
    hinv (embedUpfrontHandler_yStar_step signStep embedPayload otherHash jStar.val)
  conv at hrhs =>
    lhs
    simp only [PMF.map, Function.comp_def, pmf_norm]
  rw [hrhs]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨mStar, sig⟩, st⟩ hmem => ?_
  have hcount_le : st.hCount ≤ q_H := by
    simpa using ProbOracleComp.IsCostBounded.measure_runWith_le hhash _ EmbedTrackState.hCount
      (fun q s a s' hx => by
        rcases q with m | hq <;> dsimp only [embedTrackHandler, ROMSignature.hashCost] at hx ⊢
        · supp_cases hx
          exact le_rfl
        · cases hlu : s.cache.lookup hq <;> supp_cases hx [hlu] <;> simp) hmem
  obtain ⟨hnone, hsign, hlt, hyj⟩ :=
    ProbOracleComp.runWith_invariant _ (EmbedTrackInv keyMsg jStar.val)
      (embedTrackInv_step signStep embedPayload otherHash keyMsg hsignStep jStar.val
        (PMF.uniformOfFintype Target))
      prog ⟨[], [], 0, none⟩ (by simp [EmbedTrackInv]) (mStar, sig) st hmem
  have hle := stateHitCheck_le (sys.check pk) jStar mStar (forgeryQuery mStar sig)
    (sigPreimage sig) st.cache st.signed st.hCount
    (Game.succProbability ((embedRelate (PMF.uniformOfFintype Target) st).map
      fun p => sys.check pk p.2 (sigPreimage sig)))
    hcount_le
    (fun y p hm => hkeyMsg mStar sig ▸ hsign _ y p hm) (hlt _)
    (fun y p hm _ hchk => by
      rw [embedRelate, hyj _ y p hm]
      simp [Game.succProbability, hchk])
    (fun hcnt => by
      rw [embedRelate, hnone hcnt.le]
      simp [pmf_norm])
  simpa only [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal] using hle

end Handlers

end EmbedTrack

/-- Shared Bellare–Rogaway guessing identity: if `track j` has visible state independent of `j`
and projects to `baseH`, then verifying against `baseH` equals `(q_H + 1)` times guessing
`jStar ← Fin (q_H + 1)` and checking `stateHitCheck` on `track jStar`. -/
theorem runWith_uniform_guess_stateHitCheck
    {M Query Sig Target Preimage Payload BaseVal S : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Target] [Nonempty Target]
    (check : Target → Option Preimage → Bool)
    (forgeryQuery : M → Sig → Query) (sigPreimage : Sig → Option Preimage)
    (baseTarget : BaseVal → Target) (projVal : Target × Payload × Option ℕ → BaseVal)
    (hprojTarget : ∀ v, baseTarget (projVal v) = v.1)
    {q_H : ℕ}
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) (M × Sig))
    (baseH : (q : M ⊕ Query) →
      StateT (List (Query × BaseVal) × List M) PMF (ROMSignature.ForgerSpec M Query Sig Target q))
    (track : ℕ → (q : M ⊕ Query) →
      StateT S PMF (ROMSignature.ForgerSpec M Query Sig Target q))
    (init : S)
    (view : S → List (Query × (Target × Payload × Option ℕ)) × List M × ℕ)
    (oracle : (q : M ⊕ Query) →
      StateT (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ) PMF
        (ROMSignature.ForgerSpec M Query Sig Target q))
    (hinit : match view init with | (cache, signed, _) => cache = [] ∧ signed = [])
    (hstep_indep : ∀ (j : Fin (q_H + 1)) q st,
      (track j.val q st).map (fun (a, t) => (a, view t)) = oracle q (view st))
    (hproj_base : ∀ q st,
      (track 0 q st).map (fun (a, t) =>
        match view t with
        | (cache, signed, _) => (a, (cache.map fun e => (e.1, projVal e.2), signed))) =
      match view st with
      | (cache, signed, _) => baseH q (cache.map fun e => (e.1, projVal e.2), signed))
    (postBase : (M × Sig) × (List (Query × BaseVal) × List M) → PMF Bool)
    (hpost : ∀ mStar sig cache signed,
      postBase ((mStar, sig), (cache, signed)) =
        (match cache.lookup (forgeryQuery mStar sig) with
        | some v => PMF.pure (baseTarget v)
        | none => PMF.uniformOfFintype Target).map fun y =>
          check y (sigPreimage sig) && !signed.contains mStar) :
    Game.succProbability ((ProbOracleComp.runWith baseH prog ([], [])).bind postBase) =
    (q_H + 1 : ℝ≥0) *
      Game.succProbability
        ((PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
          (ProbOracleComp.runWith (track jStar.val) prog init).bind fun ((mStar, sig), st) =>
            match view st with
            | (cache, signed, hCount) =>
              stateHitCheck check q_H jStar mStar (forgeryQuery mStar sig) (sigPreimage sig)
                cache signed hCount) := by
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
  let postTrack : (M × Sig) ×
      (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ) → PMF (Bool × Fin (q_H + 1)) :=
    fun ((mStar, sig), (cache, signed, hCount)) =>
      checkWithHashIndex (fun y => check y (sigPreimage sig) && !signed.contains mStar)
        q_H hCount
        ((cache.lookup (forgeryQuery mStar sig)).map fun (y, _, idxOpt) => (y, idxOpt))
  have hguess := ProbOracleComp.runWith_map_state_uniform_guess (0 : Fin (q_H + 1))
    (fun j => track j.val) view oracle prog init postTrack hstep_indep
  simp only [Fintype.card_fin, Fin.val_zero, Nat.cast_add_one] at hguess
  have hproj := ProbOracleComp.runWith_map_state (track 0) baseH
    (fun st => match view st with
      | (cache, signed, _) => (cache.map fun e => (e.1, projVal e.2), signed))
    hproj_base prog init
  rcases hvi : view init with ⟨c₀, s₀, n₀⟩
  simp only [hvi] at hinit hproj
  simp only [hinit.1, hinit.2, List.map_nil] at hproj
  have hmatch :
      (ProbOracleComp.runWith baseH prog ([], [])).bind postBase =
      (((ProbOracleComp.runWith (track 0) prog init).map
        fun p => (p.1, view p.2)).bind postTrack).map Prod.fst := by
    rw [← hproj]
    simp only [postTrack, checkWithHashIndex, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sig⟩, st⟩ _ => ?_
    rcases view st with ⟨cache, signed, hCount⟩
    rw [hpost, List.lookup_map_snd (f := projVal)]
    cases cache.lookup (forgeryQuery mStar sig) with
    | some v => simp only [Option.map_some, hprojTarget, pmf_norm]
    | none => simp only [Option.map_none, pmf_norm]
  rw [hmatch, hguess]
  congr 2
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  simp only [postTrack, stateHitCheck, pmf_norm]

/-- Reduce an `Experiment.succProbability (psExperimentSim sys D) ≤ (q + 1) * rhs` bound to a
pointwise inequality on each generated key pair. -/
theorem psExperimentSim_succProbability_le_mul {PK SK Target Preimage : Type}
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (D : PSDistinguisher PK Target Preimage) {q : ℕ}
    (rhs : PK × SK → ProbComp Bool)
    (h : ∀ keys : PK × SK,
      Experiment.succProbability ((D keys.1).run fun _ => sys.sampleSimPair keys.1) ≤
        (q + 1 : ℝ≥0) * Experiment.succProbability (rhs keys)) :
    Experiment.succProbability (psExperimentSim sys D) ≤
      (q + 1 : ℝ≥0) * Experiment.succProbability (sys.keyGen >>= rhs) := by
  rw [Experiment.succProbability, Game.succProbability_le_iff_apply_true_le]
  simp only [psExperimentSim, Experiment.succProbability, Game.coe_succProbability_ennreal,
    ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, ProbComp.eval_bind]
  refine PMF.bind_apply_le_mul_bind_apply _ fun keys => ?_
  simpa only [Experiment.succProbability, Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one] using
    Game.succProbability_le_iff_apply_true_le.mp (h keys)

end Cslib.Crypto.UOV.HashAndSign
