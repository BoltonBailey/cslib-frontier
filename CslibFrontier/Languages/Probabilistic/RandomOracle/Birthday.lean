/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union

/-!
# Random-function output-collision birthday bounds

An adaptive `q`-query `OracleComp` or `ProbOracleComp` interacting with
`memoize (fun _ => PMF.uniformOfFintype Digest)` from an empty cache observes two distinct queried
keys with the same digest (`HasOutputCollision`, equivalent on duplicate-free key caches to
`¬(cache.map Prod.snd).Nodup`) with probability at most `q.choose 2 / Fintype.card Digest`.

## Main definitions

* `Cslib.RandomOracle.HasOutputCollision`: existence of two cache entries with distinct keys and
  equal digests.

## Main results

* `Cslib.RandomOracle.nodup_fst_of_mem_support_run_memoize`,
  `Cslib.RandomOracle.hasOutputCollision_iff_not_nodup_snd`,
  `Cslib.RandomOracle.toOuterMeasure_not_nodup_snd_memoize_le`,
  `Cslib.RandomOracle.toOuterMeasure_not_nodup_snd_runWith_memoize_le`,
  `Cslib.RandomOracle.toOuterMeasure_collision_memoize_uniform_le`,
  `Cslib.RandomOracle.toOuterMeasure_collision_runWith_memoize_uniform_le`,
  `Cslib.RandomOracle.toOuterMeasure_hasOutputCollision_memoize_uniform_le`,
  `Cslib.RandomOracle.toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le`: `q`-query
  random-oracle output-collision birthday bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

public section

namespace Cslib.RandomOracle

open Probability OracleComp
open scoped ENNReal

section Birthday

/-- A random-oracle association-list cache contains an *output collision* when two entries with
distinct keys map to the same digest. -/
@[expose] def HasOutputCollision {Query Digest : Type*} (cache : List (Query × Digest)) : Prop :=
  ∃ e₁ ∈ cache, ∃ e₂ ∈ cache, e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2

/-- `memoize` preserves key distinctness `(cache.map Prod.fst).Nodup` across every adaptive
execution, because cache hits reuse existing entries without prepending a duplicate key. -/
theorem nodup_fst_of_mem_support_run_memoize {Query Digest α : Type}
    [BEq Query] [LawfulBEq Query] (distribution : Query → PMF Digest)
    (program : OracleComp (fun _ : Query => Digest) α)
    {cache cache' : List (Query × Digest)} (hcache : (cache.map Prod.fst).Nodup)
    {result : α}
    (hmem : (result, cache') ∈ ((interpret (memoize distribution) program).run cache).support) :
    (cache'.map Prod.fst).Nodup :=
  run_interpret_invariant (memoize distribution) (fun c => (c.map Prod.fst).Nodup)
    (fun q _ hc _ _ hstep => nodup_fst_of_mem_support_memoize distribution q hc hstep)
    program cache hcache result cache' hmem

/-- On any cache with distinct keys (`(cache.map Prod.fst).Nodup`), `HasOutputCollision cache` is
equivalent to `¬(cache.map Prod.snd).Nodup`. -/
theorem hasOutputCollision_iff_not_nodup_snd {Query Digest : Type*}
    {cache : List (Query × Digest)} (hfst : (cache.map Prod.fst).Nodup) :
    HasOutputCollision cache ↔ ¬(cache.map Prod.snd).Nodup := by
  rw [List.nodup_map_iff_inj_on (hfst.of_map Prod.fst)]
  have hinj := (List.nodup_map_iff_inj_on (hfst.of_map Prod.fst)).mp hfst
  refine ⟨fun ⟨e₁, he₁, e₂, he₂, hne, heq⟩ h => hne (congrArg Prod.fst (h e₁ he₁ e₂ he₂ heq)),
    fun h => ?_⟩
  push Not at h
  obtain ⟨e₁, he₁, e₂, he₂, heq, hne⟩ := h
  exact ⟨e₁, he₁, e₂, he₂, fun hk => hne (hinj e₁ he₁ e₂ he₂ hk), heq⟩

private theorem step_not_nodup_snd_memoize_le {Query Digest : Type} [BEq Query]
    (dist : PMF Digest) {δ : ℝ≥0∞} (hdist : ∀ y, dist y ≤ δ)
    (key : Query) (cache : List (Query × Digest)) (hgood : ¬¬(cache.map Prod.snd).Nodup) :
    (memoize (fun _ => dist) key cache).toOuterMeasure
      {x | ¬(x.2.map Prod.snd).Nodup} ≤ cache.length * δ := by
  have hnodup := not_not.mp hgood
  cases hlookup : cache.lookup key with
  | some v => simp [memoize_of_some _ _ _ _ hlookup, PMF.monad_pure_eq_pure, hnodup]
  | none =>
    rw [memoize_of_none _ _ _ hlookup]
    change (dist.map fun value => (value, (key, value) :: cache)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    trans dist.toOuterMeasure {y | y ∈ cache.map Prod.snd}
    · exact MeasureTheory.measure_mono fun y hy =>
        Classical.not_not.mp fun hnot => hy (List.nodup_cons.mpr ⟨hnot, hnodup⟩)
    · simpa only [List.length_map, id_eq] using PMF.toOuterMeasure_mem_list_le dist id
        (fun d => by
          simpa only [id_eq, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using
            hdist d)
        (cache.map Prod.snd)

/-- **Min-entropy random-oracle output-collision bound (`OracleComp`)**: if `∀ y, dist y ≤ δ` and
`program` makes at most `q` queries starting from `cache` with `(cache.map Prod.snd).Nodup`, then
`¬(cache'.map Prod.snd).Nodup` occurs with probability at most
`(q * cache.length + q.choose 2) * δ`. -/
theorem toOuterMeasure_not_nodup_snd_memoize_le {Query Digest α : Type} [BEq Query]
    (dist : PMF Digest) {δ : ℝ≥0∞} (hdist : ∀ y, dist y ≤ δ)
    {program : OracleComp (fun _ : Query => Digest) α} {q : ℕ} (hq : IsQueryBounded program q)
    {cache : List (Query × Digest)} (hcache : (cache.map Prod.snd).Nodup) :
    ((interpret (memoize (fun _ => dist)) program).run cache).toOuterMeasure
      {x | ¬(x.2.map Prod.snd).Nodup} ≤ (q * cache.length + q.choose 2 : ℕ) * δ :=
  OracleComp.toOuterMeasure_bad_choose_two_le
    (bad := fun c : List (Query × Digest) => ¬(c.map Prod.snd).Nodup) List.length δ
    (step_not_nodup_snd_memoize_le dist hdist)
    (fun key c _ _ hx _ => length_le_of_mem_support_memoize _ key c hx)
    hq (not_not.mpr hcache)

/-- **Min-entropy random-oracle output-collision bound (`ProbOracleComp.runWith`)**: lifts
`toOuterMeasure_not_nodup_snd_memoize_le` to adversaries with private randomness. -/
theorem toOuterMeasure_not_nodup_snd_runWith_memoize_le {Query Digest α : Type} [BEq Query]
    (dist : PMF Digest) {δ : ℝ≥0∞} (hdist : ∀ y, dist y ≤ δ)
    {program : ProbOracleComp (fun _ : Query => Digest) α} {q : ℕ}
    (hq : program.IsQueryBounded q)
    {cache : List (Query × Digest)} (hcache : (cache.map Prod.snd).Nodup) :
    (ProbOracleComp.runWith (memoize (fun _ => dist)) program cache).toOuterMeasure
      {x | ¬(x.2.map Prod.snd).Nodup} ≤ (q * cache.length + q.choose 2 : ℕ) * δ :=
  ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (bad := fun c : List (Query × Digest) => ¬(c.map Prod.snd).Nodup) List.length δ
    (step_not_nodup_snd_memoize_le dist hdist)
    (fun key c _ _ hx _ => length_le_of_mem_support_memoize _ key c hx)
    hq (not_not.mpr hcache)

/-- **Random-oracle birthday bound (`OracleComp`, `Nodup` form)**: a `q`-query adaptive program
against `memoize (fun _ => PMF.uniformOfFintype Digest)` starting from `[]` produces duplicate
stored digests with probability at most `q.choose 2 / Fintype.card Digest`. -/
theorem toOuterMeasure_collision_memoize_uniform_le {Query Digest α : Type} [BEq Query]
    [Fintype Digest] [Nonempty Digest]
    {program : OracleComp (fun _ : Query => Digest) α} {q : ℕ} (hq : IsQueryBounded program q) :
    ((interpret (memoize (fun _ : Query => PMF.uniformOfFintype Digest)) program).run
      []).toOuterMeasure {x | ¬(x.2.map Prod.snd).Nodup} ≤
      (q.choose 2 : ℝ≥0∞) / Fintype.card Digest := by
  simpa only [List.length_nil, mul_zero, zero_add, div_eq_mul_inv] using
    toOuterMeasure_not_nodup_snd_memoize_le (PMF.uniformOfFintype Digest)
      (fun y => le_of_eq (PMF.uniformOfFintype_apply y)) hq (cache := []) List.nodup_nil

/-- **Random-oracle birthday bound (`ProbOracleComp.runWith`, `Nodup` form)**: a `q`-query adaptive
randomized program against `memoize (fun _ => PMF.uniformOfFintype Digest)` starting from `[]`
produces duplicate stored digests with probability at most `q.choose 2 / Fintype.card Digest`. -/
theorem toOuterMeasure_collision_runWith_memoize_uniform_le {Query Digest α : Type} [BEq Query]
    [Fintype Digest] [Nonempty Digest]
    {program : ProbOracleComp (fun _ : Query => Digest) α} {q : ℕ}
    (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (memoize (fun _ : Query => PMF.uniformOfFintype Digest)) program
      []).toOuterMeasure {x | ¬(x.2.map Prod.snd).Nodup} ≤
      (q.choose 2 : ℝ≥0∞) / Fintype.card Digest := by
  simpa only [List.length_nil, mul_zero, zero_add, div_eq_mul_inv] using
    toOuterMeasure_not_nodup_snd_runWith_memoize_le (PMF.uniformOfFintype Digest)
      (fun y => le_of_eq (PMF.uniformOfFintype_apply y)) hq (cache := []) List.nodup_nil

private theorem toOuterMeasure_hasOutputCollision_eq_not_nodup_snd {Query Digest α : Type}
    (μ : PMF (α × List (Query × Digest)))
    (hnodup : ∀ res cache', (res, cache') ∈ μ.support → (cache'.map Prod.fst).Nodup) :
    μ.toOuterMeasure {x | HasOutputCollision x.2} =
      μ.toOuterMeasure {x | ¬(x.2.map Prod.snd).Nodup} :=
  Cslib.Probability.PMF.toOuterMeasure_congr_on_support μ fun ⟨res, cache'⟩ hmem =>
    hasOutputCollision_iff_not_nodup_snd (hnodup res cache' hmem)

/-- **Random-oracle birthday bound (`OracleComp`, distinct-key `HasOutputCollision` form)**: a
`q`-query adaptive program against `memoize (fun _ => PMF.uniformOfFintype Digest)` from `[]`
observes two distinct queried keys with the same digest with probability at most
`q.choose 2 / Fintype.card Digest`. -/
theorem toOuterMeasure_hasOutputCollision_memoize_uniform_le {Query Digest α : Type}
    [BEq Query] [LawfulBEq Query] [Fintype Digest] [Nonempty Digest]
    {program : OracleComp (fun _ : Query => Digest) α} {q : ℕ} (hq : IsQueryBounded program q) :
    ((interpret (memoize (fun _ : Query => PMF.uniformOfFintype Digest)) program).run
      []).toOuterMeasure {x | HasOutputCollision x.2} ≤
      (q.choose 2 : ℝ≥0∞) / Fintype.card Digest :=
  (toOuterMeasure_hasOutputCollision_eq_not_nodup_snd _ fun _ _ hmem =>
    nodup_fst_of_mem_support_run_memoize _ program (cache := []) List.nodup_nil hmem).trans_le
    (toOuterMeasure_collision_memoize_uniform_le hq)

/-- **Random-oracle birthday bound (`ProbOracleComp.runWith`, distinct-key `HasOutputCollision`
form)**: a `q`-query adaptive randomized program against
`memoize (fun _ => PMF.uniformOfFintype Digest)` from `[]` observes two distinct queried keys with
the same digest with probability at most `q.choose 2 / Fintype.card Digest`. -/
theorem toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le {Query Digest α : Type}
    [BEq Query] [LawfulBEq Query] [Fintype Digest] [Nonempty Digest]
    {program : ProbOracleComp (fun _ : Query => Digest) α} {q : ℕ}
    (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (memoize (fun _ : Query => PMF.uniformOfFintype Digest)) program
      []).toOuterMeasure {x | HasOutputCollision x.2} ≤
      (q.choose 2 : ℝ≥0∞) / Fintype.card Digest :=
  (toOuterMeasure_hasOutputCollision_eq_not_nodup_snd _ fun res cache' hmem =>
    ProbOracleComp.runWith_invariant (memoize (fun _ => PMF.uniformOfFintype Digest))
      (fun c => (c.map Prod.fst).Nodup)
      (fun q _ hc _ _ hstep => nodup_fst_of_mem_support_memoize _ q hc hstep)
      program [] List.nodup_nil res cache' hmem).trans_le
    (toOuterMeasure_collision_runWith_memoize_uniform_le hq)

end Birthday

end Cslib.RandomOracle
