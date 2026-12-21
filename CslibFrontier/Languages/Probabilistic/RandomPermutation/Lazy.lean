/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Basic
public import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.SuppCases

/-!
# Exact and forgetful lazy bidirectional permutation samplers

Defines the exact without-replacement lazy permutation sampler (`answer`), its uniform completion
to a full permutation (`complete`), the forgetful with-replacement sampler (`forgetfulAnswer`),
and their bad-flag-instrumented coupled versions (`exactWithBad`, `forgetfulWithBad`) together with
step-level preservation, marginal-projection, identical-until-bad, and single-step collision bounds.

## Main definitions

* `Cslib.RandomPermutation.answer`, `Cslib.RandomPermutation.complete`: exact without-replacement
  lazy bidirectional permutation sampler and uniform completion.
* `Cslib.RandomPermutation.forgetfulAnswer`: forgetful with-replacement lazy bidirectional
  permutation sampler ([BonehShoup2023], Section 4.7).
* `Cslib.RandomPermutation.exactWithBad`, `Cslib.RandomPermutation.forgetfulWithBad`: coupled
  bad-flag handlers for the switching lemma.

## Main results

* `Cslib.RandomPermutation.complete_nil`, `Cslib.RandomPermutation.complete_of_nonempty`,
  `Cslib.RandomPermutation.complete_eq_of_extPerms_eq`: characterization of uniform completion.
* `Cslib.RandomPermutation.answer_preserve_isPartialBijection`,
  `Cslib.RandomPermutation.exactWithBad_preserve_isPartialBijection`: partial-bijection
  preservation.
* `Cslib.RandomPermutation.exactWithBad_map_fst`,
  `Cslib.RandomPermutation.forgetfulWithBad_map_fst`: dropping the bad flag recovers `answer` and
  `forgetfulAnswer`.
* `Cslib.RandomPermutation.identicalUntilBad_exactWithBad_forgetfulWithBad`: identical-until-bad
  coupling between `exactWithBad` and `forgetfulWithBad`.
* `Cslib.RandomPermutation.toOuterMeasure_bad_forgetfulWithBad_step_le`: single-step collision
  probability bound `cache.length * |α|⁻¹`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.7.
-/

public section

namespace Cslib.RandomPermutation

open Probability OracleComp
open scoped ENNReal

variable {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]

/-- Exact without-replacement lazy bidirectional permutation oracle: return cached answers on hits,
and sample uniformly from `unusedRange cache` (for `.forward`) or `unusedDomain cache` (for
`.inverse`) on misses. -/
noncomputable def answer (q : PermQuery α) : StateT (Cache α) PMF α :=
  cacheStepPMF (fun cache q =>
    if h : (freshAnswers cache q).Nonempty then
      PMF.uniformOfFinset (freshAnswers cache q) h
    else
      PMF.uniformOfFintype α) q

/-- Uniformly sample a full permutation `π : Equiv.Perm α` extending `cache`. -/
@[expose] noncomputable def complete (cache : Cache α) : PMF (Equiv.Perm α) :=
  if h : (extPerms cache).Nonempty then
    PMF.uniformOfFinset (extPerms cache) h
  else
    PMF.uniformOfFintype (Equiv.Perm α)

omit [Nonempty α] in
/-- Completing the empty cache samples a uniformly random permutation on `α`. -/
@[simp] theorem complete_nil :
    complete ([] : Cache α) = PMF.uniformOfFintype (Equiv.Perm α) := by
  ext π
  simp [complete, PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]

omit [Nonempty α] in
/-- Completing a nonempty extension set samples uniformly from `extPerms cache`. -/
theorem complete_of_nonempty {cache : Cache α} (h : (extPerms cache).Nonempty) :
    complete cache = PMF.uniformOfFinset (extPerms cache) h :=
  dite_eq_left h

omit [Nonempty α] in
/-- Two caches with the same set of extending permutations induce the same `complete`
distribution. -/
theorem complete_eq_of_extPerms_eq {c₁ c₂ : Cache α} (h : extPerms c₁ = extPerms c₂) :
    complete c₁ = complete c₂ := by
  simp only [complete, h]

/-- `answer` returns a recorded answer and leaves the cache unchanged. -/
theorem answer_of_cachedAnswer_eq_some {q : PermQuery α} {cache : Cache α} {a : α}
    (h : cachedAnswer cache q = some a) : answer q cache = PMF.pure (a, cache) :=
  cacheStepPMF_of_some _ h

/-- On a query that misses the cache, `answer` samples a fresh answer uniformly and records it. -/
theorem answer_of_cachedAnswer_eq_none {q : PermQuery α} {cache : Cache α}
    (h : cachedAnswer cache q = none) (hne : (freshAnswers cache q).Nonempty) :
    answer q cache = (PMF.uniformOfFinset _ hne).map fun a =>
      (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache) := by
  rw [answer, cacheStepPMF_of_none _ h, dite_eq_left hne]

/-- On a query that misses the cache with no fresh answers left, `answer` falls back to sampling
uniformly from `α` and records the entry. -/
theorem answer_of_cachedAnswer_eq_none_of_not_nonempty {q : PermQuery α} {cache : Cache α}
    (h : cachedAnswer cache q = none) (hne : ¬(freshAnswers cache q).Nonempty) :
    answer q cache = (PMF.uniformOfFintype α).map fun a =>
      (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache) := by
  rw [answer, cacheStepPMF_of_none _ h, dite_eq_right hne]

/-- On a forward cache hit `cache.lookup x = some y`, `answer` returns `PMF.pure (y, cache)`. -/
theorem answer_forward_of_some {x y : α} {cache : Cache α} (h : cache.lookup x = some y) :
    answer (.forward x) cache = PMF.pure (y, cache) :=
  answer_of_cachedAnswer_eq_some h

/-- On a forward cache miss `cache.lookup x = none`, `answer` samples uniformly from
`unusedRange cache` (falling back to `α` if empty) and prepends `(x, y)` to `cache`. -/
theorem answer_forward_of_none {x : α} {cache : Cache α} (h : cache.lookup x = none) :
    answer (.forward x) cache =
      (if hne : (unusedRange cache).Nonempty then
        PMF.uniformOfFinset (unusedRange cache) hne
      else
        PMF.uniformOfFintype α).map fun y => (y, (x, y) :: cache) :=
  cacheStepPMF_of_none _ (q := .forward x) h

/-- On an inverse cache hit `invLookup cache y = some x`, `answer` returns `PMF.pure (x, cache)`. -/
theorem answer_inverse_of_some {y x : α} {cache : Cache α} (h : invLookup cache y = some x) :
    answer (.inverse y) cache = PMF.pure (x, cache) :=
  answer_of_cachedAnswer_eq_some h

/-- On an inverse cache miss `invLookup cache y = none`, `answer` samples uniformly from
`unusedDomain cache` (falling back to `α` if empty) and prepends `(x, y)` to `cache`. -/
theorem answer_inverse_of_none {y : α} {cache : Cache α} (h : invLookup cache y = none) :
    answer (.inverse y) cache =
      (if hne : (unusedDomain cache).Nonempty then
        PMF.uniformOfFinset (unusedDomain cache) hne
      else
        PMF.uniformOfFintype α).map fun x => (x, (x, y) :: cache) :=
  cacheStepPMF_of_none _ (q := .inverse y) h

omit [Fintype α] [Nonempty α] in
private theorem mem_support_cacheStepPMF {onMiss : Cache α → PermQuery α → PMF α}
    {q : PermQuery α} {cache : Cache α} {r : α × Cache α}
    (h : r ∈ (cacheStepPMF onMiss q cache).support) :
    (cachedAnswer cache q = some r.1 ∧ r.2 = cache) ∨
      (cachedAnswer cache q = none ∧ r.2 = PermQuery.toCacheEntry ⟨q, r.1⟩ :: cache) := by
  cases hc : cachedAnswer cache q <;> supp_cases h [cacheStepPMF, hc]
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- A supported `answer` step either answers from `cache` and leaves it unchanged, or misses and
prepends the entry recording its answer. -/
theorem mem_support_answer {q : PermQuery α} {cache : Cache α} {r : α × Cache α}
    (h : r ∈ (answer q cache).support) :
    (cachedAnswer cache q = some r.1 ∧ r.2 = cache) ∨
      (cachedAnswer cache q = none ∧ r.2 = PermQuery.toCacheEntry ⟨q, r.1⟩ :: cache) :=
  mem_support_cacheStepPMF h

/-- A supported `answer` step records its answer entry in the resulting cache. -/
theorem toCacheEntry_mem_of_mem_support_answer {q : PermQuery α} {cache cache' : Cache α} {a : α}
    (h : (a, cache') ∈ (answer q cache).support) :
    PermQuery.toCacheEntry ⟨q, a⟩ ∈ cache' := by
  rcases mem_support_answer h with ⟨hc, h'⟩ | ⟨_, h'⟩ <;> dsimp only at h' <;> subst h'
  · exact toCacheEntry_mem_of_cachedAnswer_eq_some hc
  · exact List.mem_cons_self

/-- A supported `answer` step is monotone on the cache (every prior entry remains present). -/
theorem subset_of_mem_support_answer {q : PermQuery α} {cache cache' : Cache α} {a : α}
    (h : (a, cache') ∈ (answer q cache).support) :
    ∀ e ∈ cache, e ∈ cache' := by
  rcases mem_support_answer h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> dsimp only at h' <;> subst h'
  · exact fun _ he => he
  · exact fun _ => List.mem_cons_of_mem _

/-- `answer` preserves `IsPartialBijection` on every supported transition. -/
theorem answer_preserve_isPartialBijection (q : PermQuery α) (cache : Cache α)
    (hcache : IsPartialBijection cache) (a : α) (cache' : Cache α)
    (hmem : (a, cache') ∈ (answer q cache).support) :
    IsPartialBijection cache' := by
  cases hq : cachedAnswer cache q
  · supp_cases hmem [answer_of_cachedAnswer_eq_none hq (hcache.freshAnswers_nonempty hq),
      PMF.mem_support_uniformOfFinset_iff]
    exact hcache.cons_toCacheEntry hq ‹_›
  · supp_cases hmem [answer_of_cachedAnswer_eq_some hq]
    exact hcache

/-- **Forgetful lazy bidirectional permutation oracle** ([BonehShoup2023], Section 4.7): return the
cached image/preimage on a hit, and sample uniformly from all of `α` (with replacement) on a
miss. -/
@[expose] noncomputable def forgetfulAnswer (q : PermQuery α) : StateT (Cache α) PMF α :=
  cacheStepPMF (fun _ _ => PMF.uniformOfFintype α) q

/-- On a cache hit `cachedAnswer cache q = some a`, `forgetfulAnswer` returns `(a, cache)`. -/
theorem forgetfulAnswer_of_cachedAnswer_eq_some {q : PermQuery α} {cache : Cache α} {a : α}
    (h : cachedAnswer cache q = some a) :
    forgetfulAnswer q cache = PMF.pure (a, cache) :=
  cacheStepPMF_of_some (fun _ _ => PMF.uniformOfFintype α) h

/-- On a cache miss `cachedAnswer cache q = none`, `forgetfulAnswer` samples uniformly from `α`
and prepends `PermQuery.toCacheEntry ⟨q, a⟩` to `cache`. -/
theorem forgetfulAnswer_of_cachedAnswer_eq_none {q : PermQuery α} {cache : Cache α}
    (h : cachedAnswer cache q = none) :
    forgetfulAnswer q cache =
      (PMF.uniformOfFintype α).map fun a => (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache) :=
  cacheStepPMF_of_none (fun _ _ => PMF.uniformOfFintype α) h

/-- On a forward cache hit `cache.lookup x = some y`, `forgetfulAnswer` returns `(y, cache)`. -/
theorem forgetfulAnswer_forward_of_some {x y : α} {cache : Cache α}
    (h : cache.lookup x = some y) :
    forgetfulAnswer (.forward x) cache = PMF.pure (y, cache) :=
  forgetfulAnswer_of_cachedAnswer_eq_some h

/-- On a forward cache miss `cache.lookup x = none`, `forgetfulAnswer` samples `y` uniformly from
`α` and prepends `(x, y)` to `cache`. -/
theorem forgetfulAnswer_forward_of_none {x : α} {cache : Cache α}
    (h : cache.lookup x = none) :
    forgetfulAnswer (.forward x) cache =
      (PMF.uniformOfFintype α).map fun y => (y, (x, y) :: cache) :=
  forgetfulAnswer_of_cachedAnswer_eq_none h

/-- On an inverse cache hit `invLookup cache y = some x`, `forgetfulAnswer` returns `(x, cache)`. -/
theorem forgetfulAnswer_inverse_of_some {y x : α} {cache : Cache α}
    (h : invLookup cache y = some x) :
    forgetfulAnswer (.inverse y) cache = PMF.pure (x, cache) :=
  forgetfulAnswer_of_cachedAnswer_eq_some h

/-- On an inverse cache miss `invLookup cache y = none`, `forgetfulAnswer` samples `x` uniformly
from `α` and prepends `(x, y)` to `cache`. -/
theorem forgetfulAnswer_inverse_of_none {y : α} {cache : Cache α}
    (h : invLookup cache y = none) :
    forgetfulAnswer (.inverse y) cache =
      (PMF.uniformOfFintype α).map fun x => (x, (x, y) :: cache) :=
  forgetfulAnswer_of_cachedAnswer_eq_none h

/-- A supported `forgetfulAnswer` step either answers from `cache` and leaves it unchanged, or
misses and prepends the entry recording its answer. -/
theorem mem_support_forgetfulAnswer {q : PermQuery α} {cache : Cache α} {r : α × Cache α}
    (h : r ∈ (forgetfulAnswer q cache).support) :
    (cachedAnswer cache q = some r.1 ∧ r.2 = cache) ∨
      (cachedAnswer cache q = none ∧ r.2 = PermQuery.toCacheEntry ⟨q, r.1⟩ :: cache) :=
  mem_support_cacheStepPMF h

/-- Forgetful lazy handler instrumented with a `bad` flag that records whether a fresh draw fell
outside `freshAnswers`: a forward draw collided with `ran(cache)` or an inverse draw collided with
`dom(cache)`. -/
@[expose] noncomputable def forgetfulWithBad (q : PermQuery α) :
    StateT (Cache α × Bool) PMF α := fun (cache, bad) =>
  match cachedAnswer cache q with
  | some a => PMF.pure (a, (cache, bad))
  | none =>
    (PMF.uniformOfFintype α).map fun a =>
      (a, (PermQuery.toCacheEntry ⟨q, a⟩ :: cache, bad || decide (a ∉ freshAnswers cache q)))

/-- Coupled exact lazy handler with a `bad` flag: draw a candidate uniformly from `α`; if it lies in
`freshAnswers` (`unusedRange` for a forward query, `unusedDomain` for an inverse one), use it
directly, and otherwise set `bad := true` and resample with `answer`. -/
noncomputable def exactWithBad (q : PermQuery α) :
    StateT (Cache α × Bool) PMF α := fun (cache, bad) =>
  match cachedAnswer cache q with
  | some a => PMF.pure (a, (cache, bad))
  | none => do
    let a₀ ← PMF.uniformOfFintype α
    if a₀ ∈ freshAnswers cache q then
      PMF.pure (a₀, (PermQuery.toCacheEntry ⟨q, a₀⟩ :: cache, bad))
    else
      (answer q cache).map fun (a, cache') => (a, (cache', true))

/-- Dropping the bad flag after one step of `forgetfulWithBad` recovers `forgetfulAnswer`. -/
theorem forgetfulWithBad_map_fst (q : PermQuery α) (st : Cache α × Bool) :
    (forgetfulWithBad q st).map (fun (a, st') => (a, st'.1)) = forgetfulAnswer q st.1 := by
  cases h : cachedAnswer st.1 q <;>
    simp [forgetfulWithBad, forgetfulAnswer, cacheStepPMF, h, pmf_norm]

/-- Dropping the final bad flag after running `program` under `forgetfulWithBad` recovers the run
under `forgetfulAnswer`. -/
theorem run_interpret_forgetfulWithBad_map_fst {β : Type}
    (program : OracleComp (PermOracleSpec α) β) (cache : Cache α) (bad : Bool) :
    ((OracleComp.interpret forgetfulWithBad program).run (cache, bad)).map
      (fun (a, st') => (a, st'.1)) =
    (OracleComp.interpret forgetfulAnswer program).run cache :=
  OracleComp.run_interpret_map_state forgetfulWithBad forgetfulAnswer Prod.fst
    forgetfulWithBad_map_fst program (cache, bad)

/-- A supported `forgetfulWithBad` step either answers from `c` without modifying `(c, b)`, or
misses, prepends the fresh answer entry, and updates `b` with whether `a ∉ freshAnswers c q`. -/
theorem mem_support_forgetfulWithBad {q : PermQuery α} {c c' : Cache α}
    {b b' : Bool} {a : α} (h : (a, (c', b')) ∈ (forgetfulWithBad q (c, b)).support) :
    (cachedAnswer c q = some a ∧ c' = c ∧ b' = b) ∨
      (cachedAnswer c q = none ∧ c' = PermQuery.toCacheEntry ⟨q, a⟩ :: c ∧
        b' = (b || decide (a ∉ freshAnswers c q))) := by
  cases hq : cachedAnswer c q <;> supp_cases h [forgetfulWithBad, hq]
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- A supported `exactWithBad` step either answers from `c` without modifying `(c, b)`, draws a
fresh answer in `freshAnswers c q` and prepends it while keeping `b`, or resamples via `answer`
and sets `b' = true`. -/
theorem mem_support_exactWithBad {q : PermQuery α} {c c' : Cache α}
    {b b' : Bool} {a : α} (h : (a, (c', b')) ∈ (exactWithBad q (c, b)).support) :
    (cachedAnswer c q = some a ∧ c' = c ∧ b' = b) ∨
      (cachedAnswer c q = none ∧ a ∈ freshAnswers c q ∧
        c' = PermQuery.toCacheEntry ⟨q, a⟩ :: c ∧ b' = b) ∨
      (cachedAnswer c q = none ∧ (a, c') ∈ (answer q c).support ∧ b' = true) := by
  cases hq : cachedAnswer c q
  · supp_cases h [exactWithBad, hq] with
      ⟨a₀, ⟨hfresh, rfl, rfl, rfl⟩ | ⟨_, ⟨a₁, c₁⟩, hans, rfl, rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, hfresh, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, hans, rfl⟩)
  · supp_cases h [exactWithBad, hq] with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl⟩

/-- `exactWithBad` preserves `IsPartialBijection` on every supported transition. -/
theorem exactWithBad_preserve_isPartialBijection (q : PermQuery α) (st : Cache α × Bool)
    (hst : IsPartialBijection st.1) (a : α) (st' : Cache α × Bool)
    (hmem : (a, st') ∈ (exactWithBad q st).support) :
    IsPartialBijection st'.1 := by
  rcases st, st' with ⟨⟨cache, bad⟩, ⟨cache', bad'⟩⟩
  rcases mem_support_exactWithBad hmem with ⟨_, rfl, _⟩ | ⟨hq, hfresh, rfl, _⟩ | ⟨_, hmem', _⟩
  · exact hst
  · exact hst.cons_toCacheEntry hq hfresh
  · exact answer_preserve_isPartialBijection q cache hst a cache' hmem'

/-- Dropping the bad flag after one step of `exactWithBad` recovers `answer`. -/
theorem exactWithBad_map_fst (q : PermQuery α) (st : Cache α × Bool) :
    (exactWithBad q st).map (fun (a, st') => (a, st'.1)) = answer q st.1 := by
  cases hq : cachedAnswer st.1 q with
  | some a => simp [exactWithBad, answer_of_cachedAnswer_eq_some hq, hq, PMF.pure_map]
  | none =>
    simp only [exactWithBad, hq, pmf_norm]
    by_cases hne : (freshAnswers st.1 q).Nonempty
    · have hans := answer_of_cachedAnswer_eq_none hq hne
      conv_rhs =>
        rw [hans, ← PMF.unifOn_rehash_eq (Finset.subset_univ _) Finset.univ_nonempty hne,
          PMF.map_bind]
      refine congrArg _ (funext fun a₀ => ?_)
      by_cases ha₀ : a₀ ∈ freshAnswers st.1 q
      · simp [ha₀, pmf_norm]
      · simp [ha₀, hans, pmf_norm]
    · have hnot : ∀ a₀, a₀ ∉ freshAnswers st.1 q := fun a₀ ha₀ => hne ⟨a₀, ha₀⟩
      simp only [hnot, ↓reduceIte, pmf_norm, PMF.bind_const]
      exact PMF.map_id _

/-- Dropping the final bad flag after running `program` under `exactWithBad` recovers the run
under `answer`. -/
theorem run_interpret_exactWithBad_map_fst {β : Type}
    (program : OracleComp (PermOracleSpec α) β) (cache : Cache α) (bad : Bool) :
    ((OracleComp.interpret exactWithBad program).run (cache, bad)).map
      (fun (a, st') => (a, st'.1)) =
    (OracleComp.interpret answer program).run cache :=
  OracleComp.run_interpret_map_state exactWithBad answer Prod.fst
    exactWithBad_map_fst program (cache, bad)

/-- `exactWithBad` and `forgetfulWithBad` are identical until `bad = true`. -/
theorem identicalUntilBad_exactWithBad_forgetfulWithBad :
    IdenticalUntilBad (spec := PermOracleSpec α) exactWithBad forgetfulWithBad
      (fun st : Cache α × Bool => st.2 = true) :=
  IdenticalUntilBad.of_flag
    (fun _ _ ⟨_, _, _⟩ hp => by
      rcases mem_support_exactWithBad hp with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun _ _ ⟨_, _, _⟩ hp => by
      rcases mem_support_forgetfulWithBad hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)
    fun q cache a cache' => by
      cases hq : cachedAnswer cache q with
      | some b => simp only [exactWithBad, forgetfulWithBad, hq]
      | none =>
        simp only [exactWithBad, forgetfulWithBad, hq, pmf_norm, PMF.bind_apply, PMF.map_apply]
        refine tsum_congr fun a₀ => ?_
        by_cases ha₀ : a₀ ∈ freshAnswers cache q
        · simp [ha₀, PMF.pure_apply]
        · have h0 : ((answer q cache).map fun p => (p.1, p.2, true)) (a, cache', false) = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr fun h => by supp_cases h
          simp [ha₀, h0]

/-- One step of `forgetfulWithBad` from `(cache, false)` raises the bad flag with probability at
most `cache.length * |α|⁻¹`. -/
theorem toOuterMeasure_bad_forgetfulWithBad_step_le (q : PermQuery α) (cache : Cache α) :
    (forgetfulWithBad q (cache, false)).toOuterMeasure
      {x : α × (Cache α × Bool) | let (_, _, bad) := x; bad = true} ≤
      (cache.length : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  cases hq : cachedAnswer cache q with
  | some a => simp [forgetfulWithBad, hq, PMF.toOuterMeasure_pure_apply]
  | none =>
    simp only [forgetfulWithBad, hq, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq,
      Bool.false_or, decide_eq_true_eq, PMF.toOuterMeasure_uniformOfFintype]
    gcongr
    exact Nat.cast_le.mpr (card_notMem_freshAnswers_le cache q)

end Cslib.RandomPermutation
