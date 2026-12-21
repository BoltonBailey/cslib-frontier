/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.IdealCipher
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.SuppCases

/-!
# The Domain Separation Lemma for the ideal cipher

Fix finite sets `U`, `V`, `X` and a function `f : U → V`. An adversary makes adaptive forward and
inverse queries `(μ, d, z)` with key `μ : U`; in Lean such a query is an `IdealCipher.Query U X`,
with `PermQuery.forward z` for `d = +1` and `PermQuery.inverse z` for `d = -1`. In the *coalesced*
experiment the keys of one fiber of `f` share one random permutation of `X`; in the *split*
experiment every key has its own, and the challenger records for each key `μ` the sampled domain
`Dom_μ^(+1)` and sampled range `Dom_μ^(-1)` of its permutation. Boneh and Shoup's Domain Separation
Lemma bounds the distance between the two experiments by the probability of the failure event `Z`:
two distinct keys with the same image under `f` share a point of their sampled domains or of their
sampled ranges.

## Main definitions

* `QueryDomains`, `recordQueryDomain`: the sets `(Dom_μ^(+1), Dom_μ^(-1))` of Attack Game 4.5 and
  their update after a query: the query's input goes into the set of its direction and the answer
  into the other.
* `DomainOverlap`: the domain separation failure event `Z`.
* `coalescedExperiment`, `splitPermStep`, `splitExperiment`: Experiments 0 and 1 of Attack Game 4.5.

## Main results

* `coalescedExperiment_closeTo_splitExperiment`: Theorem 4.15. The output distributions of the
  two experiments are `CloseTo` within the probability of `Z` in the split experiment, for every
  adversary.

## Differences from the source

* The source takes `U`, `V` and `X` nonempty. Here `U` and `V` may be empty; `X` is nonempty
  because the lazy sampler `IdealCipher.answer` needs a fallback answer.
* Each experiment samples only the permutation family it reads. The source samples both families
  in both experiments; the adversary's view is the same.
* The adversary is any `ProbOracleComp (IdealCipher.Spec U X) α`: it may use private coins, make
  any number of adaptive queries and return a value of any type, where the source's adversary
  outputs a bit.
* The conclusion is closeness on every event of the output, which for a bit output gives the
  source's bound on `|Pr[W₀] - Pr[W₁]|` through `Crypto.Game.closeTo_iff_coe_advantage_le`.

The lemma is information-theoretic: there is no query bound, and nothing is claimed about running
time.

## Proof

Both experiments are simulated lazily with one cache per key: Game 1 answers key `μ` from the
pooled cache of the fiber of `f μ` (the coalesced experiment), Game 2 from the cache of `μ` alone
(the split experiment). The handlers agree until a bad flag, which Game 2 raises exactly when the
recorded query sets overlap; `ProbOracleComp.IdenticalUntilBad.closeTo_run` gives the bound.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.7.4, Attack Game 4.5 (p. 160) and Theorem 4.15 (p. 161).
-/

public section

namespace Cslib.IdealCipher

open Cslib.RandomPermutation Cslib.Probability Cslib.OracleComp Cslib.ProbOracleComp
open scoped ENNReal

variable {U V X α : Type}
  [DecidableEq U] [Fintype U]
  [DecidableEq V] [Fintype V]
  [DecidableEq X] [Fintype X] [Nonempty X]

/-! ### Attack Game 4.5 and the failure event `Z` -/

/-- The sets `(Dom_μ^(+1), Dom_μ^(-1))` of Attack Game 4.5, the sampled domain and sampled range
of the permutation of each key `μ`. -/
abbrev QueryDomains (U X : Type) := U → Finset X × Finset X

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
/-- Records the query `q = (μ, pq)` answered with `a`: as in Experiment 1 of Attack Game 4.5, the
query's input is added to the set of its direction and the answer to the set of the other
direction. -/
@[expose] def recordQueryDomain (dom : QueryDomains U X) (q : IdealCipher.Query U X) (a : X) :
    QueryDomains U X :=
  let e := PermQuery.toCacheEntry ⟨q.2, a⟩
  Function.update dom q.1 (insert e.1 (dom q.1).1, insert e.2 (dom q.1).2)

omit [Fintype U] [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X] [Nonempty X] in
/-- The domain separation failure event `Z` of Attack Game 4.5: there are distinct keys `μ ≠ μ'`
with `f μ = f μ'` whose sampled domains, or whose sampled ranges, intersect. -/
@[expose] def DomainOverlap (f : U → V) (dom : QueryDomains U X) : Prop :=
  ∃ μ μ', μ ≠ μ' ∧ f μ = f μ' ∧
    (((dom μ).1 ∩ (dom μ').1).Nonempty ∨ ((dom μ).2 ∩ (dom μ').2).Nonempty)

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
/-- Inserting a pair `e` into key `μ₀`'s domain and range creates a `DomainOverlap` iff either an
overlap already existed or another key `μ' ≠ μ₀` in the same `f`-fiber already contains `e.1` in
its domain or `e.2` in its range. -/
private theorem domainOverlap_insert_iff {f : U → V} {dom : QueryDomains U X} {μ₀ : U} {e : X × X} :
    DomainOverlap f (Function.update dom μ₀ (insert e.1 (dom μ₀).1, insert e.2 (dom μ₀).2)) ↔
      DomainOverlap f dom ∨
        ∃ μ', μ' ≠ μ₀ ∧ f μ' = f μ₀ ∧ (e.1 ∈ (dom μ').1 ∨ e.2 ∈ (dom μ').2) := by
  simp only [DomainOverlap, Finset.Nonempty, Finset.mem_inter, Function.update_apply]
  constructor
  · rintro ⟨μ₁, μ₂, hne, hf, hov⟩
    by_cases h1 : μ₁ = μ₀ <;> by_cases h2 : μ₂ = μ₀ <;>
      simp only [h1, h2, ↓reduceIte, Finset.mem_insert] at hov
    · exact (hne (h1.trans h2.symm)).elim
    · grind
    · grind
    · exact Or.inl ⟨μ₁, μ₂, hne, hf, hov⟩
  · rintro (⟨μ₁, μ₂, hne, hf, hov⟩ | ⟨μ', hne, hf, hx | hy⟩)
    · exact ⟨μ₁, μ₂, hne, hf, by split_ifs at * <;> grind⟩
    · exact ⟨μ₀, μ', hne.symm, hf.symm, Or.inl ⟨e.1, by simp [hne, hx]⟩⟩
    · exact ⟨μ₀, μ', hne.symm, hf.symm, Or.inr ⟨e.2, by simp [hne, hy]⟩⟩

omit [DecidableEq U] [Fintype U] in
/-- Experiment 0 (the coalesced experiment) of Attack Game 4.5: sample independent uniform
permutations `P ν` of `X` for `ν : V` and answer each query `(μ, pq)` with `P (f μ)`. -/
@[expose] noncomputable def coalescedExperiment (f : U → V)
    (A : ProbOracleComp (IdealCipher.Spec U X) α) : PMF α := do
  let P ← PMF.pi (fun _ : V => PMF.uniformOfFintype (Equiv.Perm X))
  OracleComp.evalWith
    (sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm (P (f q.1)) q.2))) A

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
/-- The query handler of Experiment 1 for fixed permutations `πFam`: answer `(μ, pq)` with
`πFam μ` and record the query in the sets `(Dom_μ^(+1), Dom_μ^(-1))`. -/
@[expose] noncomputable def splitPermStep (πFam : U → Equiv.Perm X)
    (q : IdealCipher.Query U X) : StateT (QueryDomains U X) PMF X := fun dom =>
  let a := evalPerm (πFam q.1) q.2
  PMF.pure (a, recordQueryDomain dom q a)

omit [DecidableEq V] [Fintype V] in
/-- Experiment 1 (the split experiment) of Attack Game 4.5: sample independent uniform
permutations `πFam μ` of `X` for `μ : U`, run `A` against them, and return its output together
with the final sets `(Dom_μ^(+1), Dom_μ^(-1))`. -/
@[expose] noncomputable def splitExperiment (A : ProbOracleComp (IdealCipher.Spec U X) α) :
    PMF (α × QueryDomains U X) := do
  let πFam ← PMF.pi (fun _ : U => PMF.uniformOfFintype (Equiv.Perm X))
  ProbOracleComp.runWith (splitPermStep πFam) A (fun _ => (∅, ∅))

/-! ### Caches, fiber caches and partial bijections -/

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- `IdealCipher.answer` on a query whose answer is recorded in the key's cache. -/
private lemma answer_eq_pure_of_cachedAnswer_eq_some {q : IdealCipher.Query U X}
    {st : U → Cache X} {a : X} (h : cachedAnswer (st q.1) q.2 = some a) :
    IdealCipher.answer q st = PMF.pure (a, st) := by
  simp [IdealCipher.answer, RandomPermutation.answer_of_cachedAnswer_eq_some h, PMF.pure_map]

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- `IdealCipher.answer` on a query that misses the key's cache. -/
private lemma answer_eq_map_of_cachedAnswer_eq_none {q : IdealCipher.Query U X}
    {st : U → Cache X} (h : cachedAnswer (st q.1) q.2 = none)
    (hne : (freshAnswers (st q.1) q.2).Nonempty) :
    IdealCipher.answer q st = (PMF.uniformOfFinset _ hne).map fun a =>
      (a, Function.update st q.1 (PermQuery.toCacheEntry ⟨q.2, a⟩ :: st q.1)) := by
  simp [IdealCipher.answer, RandomPermutation.answer_of_cachedAnswer_eq_none h hne, PMF.map_comp,
    Function.comp_def]

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
/-- The domain and range of the entries of a cache. -/
private def cacheDomains (cache : Cache X) : Finset X × Finset X :=
  (cache.toFinset.image Prod.fst, cache.toFinset.image Prod.snd)

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
private lemma mem_cacheDomains_fst {cache : Cache X} {x : X} :
    x ∈ (cacheDomains cache).1 ↔ ∃ y, (x, y) ∈ cache := by
  simp [cacheDomains]

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
private lemma mem_cacheDomains_snd {cache : Cache X} {y : X} :
    y ∈ (cacheDomains cache).2 ↔ ∃ x, (x, y) ∈ cache := by
  simp [cacheDomains]

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
private lemma cacheDomains_cons {cache : Cache X} {e : X × X} :
    cacheDomains (e :: cache) =
      (insert e.1 (cacheDomains cache).1, insert e.2 (cacheDomains cache).2) := by
  ext z <;> simp [cacheDomains]

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
private lemma mem_cacheDomains_fst_iff {cache : Cache X} {x : X} :
    x ∈ (cacheDomains cache).1 ↔ cache.lookup x ≠ none := by
  simp [mem_cacheDomains_fst]

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
private lemma mem_cacheDomains_snd_iff {cache : Cache X} {y : X} :
    y ∈ (cacheDomains cache).2 ↔ invLookup cache y ≠ none := by
  simp [mem_cacheDomains_snd, invLookup_eq_none_iff]

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] [Nonempty X] in
/-- The flag condition of Game 2 on a miss: the entry recording the answer `c` to `q` has its input
in the recorded domain of `cache` or its output in the recorded range. -/
private lemma cachedAnswer_ne_none_or_not_mem_freshAnswers_iff {cache : Cache X}
    {q : PermQuery X} {c : X} :
    (cachedAnswer cache q ≠ none ∨ c ∉ freshAnswers cache q) ↔
      ((PermQuery.toCacheEntry ⟨q, c⟩).1 ∈ (cacheDomains cache).1 ∨
        (PermQuery.toCacheEntry ⟨q, c⟩).2 ∈ (cacheDomains cache).2) := by
  cases q <;> simp [cachedAnswer, freshAnswers, mem_cacheDomains_fst_iff,
    mem_cacheDomains_snd_iff, or_comm]

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype X] [Nonempty X] in
private lemma recordQueryDomain_of_cacheDomains_mem {uCache : U → Cache X}
    {q : IdealCipher.Query U X} {a : X}
    (hmem : PermQuery.toCacheEntry ⟨q.2, a⟩ ∈ uCache q.1) :
    recordQueryDomain (fun μ => cacheDomains (uCache μ)) q a =
      fun μ => cacheDomains (uCache μ) := by
  have h1 : (PermQuery.toCacheEntry ⟨q.2, a⟩).1 ∈ (cacheDomains (uCache q.1)).1 :=
    mem_cacheDomains_fst.mpr ⟨_, hmem⟩
  have h2 : (PermQuery.toCacheEntry ⟨q.2, a⟩).2 ∈ (cacheDomains (uCache q.1)).2 :=
    mem_cacheDomains_snd.mpr ⟨_, hmem⟩
  simp only [recordQueryDomain, Finset.insert_eq_of_mem h1, Finset.insert_eq_of_mem h2,
    Prod.mk.eta, Function.update_eq_self]

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Any supported transition `(a, u')` of `IdealCipher.answer q uCache` updates the per-key cache
domains via `recordQueryDomain`. -/
private lemma cacheDomains_of_mem_support_answer {q : IdealCipher.Query U X}
    {uCache : U → Cache X}
    {a : X} {u' : U → Cache X} (hmem : (a, u') ∈ (IdealCipher.answer q uCache).support) :
    (fun μ => cacheDomains (u' μ)) =
      recordQueryDomain (fun μ => cacheDomains (uCache μ)) q a := by
  supp_cases hmem [IdealCipher.answer] with ⟨⟨b, c'⟩, hc', rfl, rfl⟩
  rcases RandomPermutation.mem_support_answer hc' with ⟨hhit, hc⟩ | ⟨-, hc⟩ <;> dsimp only at hc
  · rw [hc, Function.update_eq_self]
    exact (recordQueryDomain_of_cacheDomains_mem
      (toCacheEntry_mem_of_cachedAnswer_eq_some hhit)).symm
  · funext μ
    by_cases hμ : μ = q.1 <;> simp [hc, recordQueryDomain, cacheDomains_cons, hμ]

omit [DecidableEq U] [Fintype V] [DecidableEq X] [Fintype X] [Nonempty X] in
/-- The pooled cache of all keys `μ` in the fiber `f⁻¹(ν)`. -/
private noncomputable def fiberCache (f : U → V) (uCache : U → Cache X) (ν : V) : Cache X :=
  (Finset.univ.filter fun μ => f μ = ν).toList.flatMap uCache

omit [DecidableEq U] [Fintype V] [DecidableEq X] [Fintype X] [Nonempty X] in
private lemma mem_fiberCache_iff {f : U → V} {uCache : U → Cache X} {ν : V} {e : X × X} :
    e ∈ fiberCache f uCache ν ↔ ∃ μ, f μ = ν ∧ e ∈ uCache μ := by
  simp [fiberCache]

omit [DecidableEq U] [Fintype V] [DecidableEq X] [Fintype X] [Nonempty X] in
private lemma agreesWith_fiberCache_iff {f : U → V} {uCache : U → Cache X} {ν : V}
    {π : Equiv.Perm X} :
    AgreesWith (fiberCache f uCache ν) π ↔ ∀ μ, f μ = ν → AgreesWith (uCache μ) π := by
  simp only [AgreesWith, mem_fiberCache_iff]
  exact ⟨fun h μ hμ e he => h e ⟨μ, hμ, he⟩, fun h e ⟨μ, hμ, he⟩ => h μ hμ e he⟩

omit [DecidableEq U] [Fintype V] [Fintype X] [Nonempty X] in
/-- The recorded domain and range of a pooled cache are the unions over the fiber. -/
private lemma mem_cacheDomains_fiberCache {f : U → V} {uCache : U → Cache X} {ν : V} {x : X} :
    (x ∈ (cacheDomains (fiberCache f uCache ν)).1 ↔
        ∃ μ, f μ = ν ∧ x ∈ (cacheDomains (uCache μ)).1) ∧
      (x ∈ (cacheDomains (fiberCache f uCache ν)).2 ↔
        ∃ μ, f μ = ν ∧ x ∈ (cacheDomains (uCache μ)).2) := by
  simp only [mem_cacheDomains_fst, mem_cacheDomains_snd, mem_fiberCache_iff]
  exact ⟨⟨fun ⟨y, μ, hμ, h⟩ => ⟨μ, hμ, y, h⟩, fun ⟨μ, hμ, y, h⟩ => ⟨y, μ, hμ, h⟩⟩,
    ⟨fun ⟨y, μ, hμ, h⟩ => ⟨μ, hμ, y, h⟩, fun ⟨μ, hμ, y, h⟩ => ⟨y, μ, hμ, h⟩⟩⟩

omit [DecidableEq U] [Fintype V] [Fintype X] [Nonempty X] in
private lemma cachedAnswer_fiber_of_uCache {f : U → V} {uCache : U → Cache X}
    (hbij : ∀ ν, IsPartialBijection (fiberCache f uCache ν))
    {μ : U} {q : PermQuery X} {a : X}
    (h : cachedAnswer (uCache μ) q = some a) :
    cachedAnswer (fiberCache f uCache (f μ)) q = some a := by
  obtain ⟨π, hπ⟩ := hbij (f μ)
  have ha := (agreesWith_fiberCache_iff.mp hπ μ rfl).evalPerm_eq_of_cachedAnswer_eq_some h
  cases hfv : cachedAnswer (fiberCache f uCache (f μ)) q with
  | some b => rw [← ha, hπ.evalPerm_eq_of_cachedAnswer_eq_some hfv]
  | none =>
    have hmem : PermQuery.toCacheEntry ⟨q, a⟩ ∈ fiberCache f uCache (f μ) :=
      mem_fiberCache_iff.mpr ⟨μ, rfl, toCacheEntry_mem_of_cachedAnswer_eq_some h⟩
    cases q with
    | forward x => exact (lookup_eq_none_iff.mp hfv _ hmem rfl).elim
    | inverse y => exact (invLookup_eq_none_iff.mp hfv _ hmem rfl).elim

omit [DecidableEq U] [Fintype V] [Nonempty X] in
private lemma freshAnswers_fiber_subset {f : U → V} {uCache : U → Cache X}
    {μ : U} {q : PermQuery X} :
    freshAnswers (fiberCache f uCache (f μ)) q ⊆ freshAnswers (uCache μ) q := by
  intro a ha
  cases q <;> simp only [freshAnswers, mem_unusedRange_iff, invLookup_eq_none_iff,
    mem_unusedDomain_iff, lookup_eq_none_iff] at ha ⊢ <;>
    exact fun e he => ha e (mem_fiberCache_iff.mpr ⟨μ, rfl, he⟩)

omit [Fintype V] [DecidableEq X] [Fintype X] [Nonempty X] in
/-- Recording an entry under the key `μ` adds it to the pooled cache of the fiber of `f μ` and
leaves the other pooled caches unchanged, up to the order of entries. -/
private lemma mem_fiberCache_update_iff {f : U → V} {uCache : U → Cache X} {μ : U}
    {e e' : X × X} {ν : V} :
    e' ∈ fiberCache f (Function.update uCache μ (e :: uCache μ)) ν ↔
      e' ∈ Function.update (fiberCache f uCache) (f μ) (e :: fiberCache f uCache (f μ)) ν := by
  have hupd (μ' : U) : e' ∈ Function.update uCache μ (e :: uCache μ) μ' ↔
      (μ' = μ ∧ e' = e) ∨ e' ∈ uCache μ' := by
    by_cases h : μ' = μ <;> simp [h]
  by_cases hν : ν = f μ
  · simp only [hν, mem_fiberCache_iff, Function.update_self, List.mem_cons, hupd]
    grind
  · simp only [mem_fiberCache_iff, Function.update_of_ne hν, hupd]
    grind

omit [Fintype V] [Nonempty X] in
private lemma isPartialBijection_fiber_update {f : U → V} {uCache : U → Cache X}
    (hbij : ∀ ν, IsPartialBijection (fiberCache f uCache ν))
    {μ : U} {q : PermQuery X}
    (hq : cachedAnswer (fiberCache f uCache (f μ)) q = none)
    {a : X} (ha : a ∈ freshAnswers (fiberCache f uCache (f μ)) q) (ν : V) :
    IsPartialBijection
      (fiberCache f (Function.update uCache μ (PermQuery.toCacheEntry ⟨q, a⟩ :: uCache μ)) ν) := by
  obtain ⟨π, hπ⟩ : IsPartialBijection (Function.update (fiberCache f uCache) (f μ)
      (PermQuery.toCacheEntry ⟨q, a⟩ :: fiberCache f uCache (f μ)) ν) := by
    rcases eq_or_ne ν (f μ) with rfl | hν
    · simpa only [Function.update_self] using (hbij _).cons_toCacheEntry hq ha
    · simpa only [Function.update_of_ne hν] using hbij ν
  exact ⟨π, fun e he => hπ e (mem_fiberCache_update_iff.mp he)⟩

omit [Nonempty X] in
private lemma complete_fiber_update_eq {f : U → V} {uCache : U → Cache X}
    {μ : U} {e : X × X} :
    IdealCipher.complete (fiberCache f (Function.update uCache μ (e :: uCache μ))) =
      IdealCipher.complete
        (Function.update (fiberCache f uCache) (f μ) (e :: fiberCache f uCache (f μ))) :=
  congrArg PMF.pi <| funext fun _ => RandomPermutation.complete_eq_of_extPerms_eq <| by
    ext π
    simp only [mem_extPerms_iff, AgreesWith, mem_fiberCache_update_iff]

/-! ### The coupled handlers of Game 1 and Game 2 -/

omit [Fintype V] in
/-- Game 1: a lazy handler whose answers have the law of `coalescedExperiment`. It raises the bad
flag when a query of `μ` misses the cache of `μ` but hits the pooled cache of the fiber of `f μ`,
or when the answer sampled fresh for `μ` is not fresh for the fiber and is resampled. -/
private noncomputable def game1Step (f : U → V) (q : IdealCipher.Query U X)
    (uCache : U → Cache X) : PMF (X × ((U → Cache X) × Bool)) :=
  match cachedAnswer (uCache q.1) q.2 with
  | some a => PMF.pure (a, (uCache, false))
  | none =>
    match cachedAnswer (fiberCache f uCache (f q.1)) q.2 with
    | some a => PMF.pure (a, (uCache, true))
    | none =>
      let vc := fiberCache f uCache (f q.1)
      let Sᵤ := freshAnswers (uCache q.1) q.2
      let Sᵥ := freshAnswers vc q.2
      if hSᵤ : Sᵤ.Nonempty then
        (PMF.uniformOfFinset Sᵤ hSᵤ).bind fun a =>
          if a ∈ Sᵥ then
            PMF.pure (a, (Function.update uCache q.1
              (PermQuery.toCacheEntry ⟨q.2, a⟩ :: uCache q.1), false))
          else if hSᵥ : Sᵥ.Nonempty then
            (PMF.uniformOfFinset Sᵥ hSᵥ).map fun a' =>
              (a', (Function.update uCache q.1
                (PermQuery.toCacheEntry ⟨q.2, a'⟩ :: uCache q.1), true))
          else
            (PMF.uniformOfFintype X).map fun a' =>
              (a', (Function.update uCache q.1
                (PermQuery.toCacheEntry ⟨q.2, a'⟩ :: uCache q.1), true))
      else
        (PMF.uniformOfFintype X).map fun a =>
          (a, (Function.update uCache q.1
            (PermQuery.toCacheEntry ⟨q.2, a⟩ :: uCache q.1), true))

omit [Fintype V] in
/-- Game 2: the lazy split handler `IdealCipher.answer`, with a bad flag raised exactly when a
query of `μ` that misses the cache of `μ` creates an overlap with another key of its fiber. -/
private noncomputable def game2Step (f : U → V) (q : IdealCipher.Query U X)
    (uCache : U → Cache X) : PMF (X × ((U → Cache X) × Bool)) :=
  (IdealCipher.answer q uCache).map fun (a, uCache') =>
    let badStep :=
      if cachedAnswer (uCache q.1) q.2 = none then
        decide (cachedAnswer (fiberCache f uCache (f q.1)) q.2 ≠ none ∨
          a ∉ freshAnswers (fiberCache f uCache (f q.1)) q.2)
      else false
    (a, (uCache', badStep))

/-! ### Game 1 simulates the coalesced experiment -/

omit [Fintype V] in
private lemma game1Step_preserve_isPartialBijection {f : U → V} (q : IdealCipher.Query U X)
    (st : (U → Cache X) × Bool)
    (hst : ∀ ν, IsPartialBijection (fiberCache f st.1 ν))
    (a : X) (st' : (U → Cache X) × Bool)
    (hmem : (a, st') ∈ (withBadFlag (game1Step f) q st).support)
    (ν : V) : IsPartialBijection (fiberCache f st'.1 ν) := by
  supp_cases hmem [withBadFlag] with ⟨⟨a', u', b'⟩, hmem', rfl, rfl⟩
  dsimp only [game1Step] at hmem'
  cases hqu : cachedAnswer (st.1 q.1) q.2 with
  | some b =>
    supp_cases hmem' [hqu]
    exact hst ν
  | none =>
    cases hqv : cachedAnswer (fiberCache f st.1 (f q.1)) q.2 with
    | some b =>
      supp_cases hmem' [hqu, hqv]
      exact hst ν
    | none =>
      have hv_ne := (hst (f q.1)).freshAnswers_nonempty hqv
      have hu_ne := hv_ne.mono freshAnswers_fiber_subset
      supp_cases hmem' [hqu, hqv, hu_ne, hv_ne, PMF.mem_support_uniformOfFinset_iff] <;>
        exact isPartialBijection_fiber_update hst hqv ‹_› ν

private lemma game1Step_simulate {f : U → V} (q : IdealCipher.Query U X)
    (st : (U → Cache X) × Bool)
    (hst : ∀ ν, IsPartialBijection (fiberCache f st.1 ν)) :
    (withBadFlag (game1Step f) q st).bind
        (fun (a, st') => (IdealCipher.complete (fiberCache f st'.1)).map (a, ·)) =
      (IdealCipher.complete (fiberCache f st.1)).bind
        (fun P => (fun x => (x, P)) <$> PMF.pure (evalPerm (P (f q.1)) q.2)) := by
  refine Eq.trans ?_ (IdealCipher.answer_complete (f q.1, q.2) (fiberCache f st.1) hst)
  simp only [withBadFlag, game1Step, pmf_norm]
  cases hqu : cachedAnswer (st.1 q.1) q.2 with
  | some a =>
    simp [answer_eq_pure_of_cachedAnswer_eq_some (q := (f q.1, q.2))
      (cachedAnswer_fiber_of_uCache hst hqu)]
  | none =>
    cases hqv : cachedAnswer (fiberCache f st.1 (f q.1)) q.2 with
    | some a => simp [answer_eq_pure_of_cachedAnswer_eq_some (q := (f q.1, q.2)) hqv]
    | none =>
      have hv_ne := (hst (f q.1)).freshAnswers_nonempty hqv
      have hu_ne := hv_ne.mono freshAnswers_fiber_subset
      rw [dite_eq_left hu_ne, answer_eq_map_of_cachedAnswer_eq_none (q := (f q.1, q.2)) hqv hv_ne,
        PMF.bind_map, Function.comp_def,
        ← Probability.PMF.unifOn_rehash_eq freshAnswers_fiber_subset hu_ne hv_ne]
      simp only [PMF.bind_bind]
      refine congrArg _ (funext fun a => ?_)
      by_cases ha : a ∈ freshAnswers (fiberCache f st.1 (f q.1)) q.2 <;>
        simp [ha, hv_ne, pmf_norm, complete_fiber_update_eq]

private lemma coalescedExperiment_eq_game1 (f : U → V)
    (A : ProbOracleComp (IdealCipher.Spec U X) α) :
    coalescedExperiment f A =
      (runWith (withBadFlag (game1Step f)) A (fun _ => [], false)).map Prod.fst := by
  let target : (q : IdealCipher.Query U X) → StateT (V → Equiv.Perm X) PMF X :=
    fun q P => (PMF.pure (evalPerm (P (f q.1)) q.2)).map (·, P)
  have hsim := runWith_map_fst_simulation_of_invariant (withBadFlag (game1Step f)) target
    (fun st => IdealCipher.complete (fiberCache f st.1))
    (fun st => ∀ ν, IsPartialBijection (fiberCache f st.1 ν))
    game1Step_preserve_isPartialBijection
    (fun q st hst => by simpa [target] using game1Step_simulate q st hst)
    A (fun _ => [], false)
    (fun ν => ⟨1, agreesWith_fiberCache_iff.mpr fun _ _ => agreesWith_nil 1⟩)
  have hfiber_nil : fiberCache f (fun _ : U => ([] : Cache X)) = fun _ => [] :=
    funext fun _ => by simp [fiberCache]
  rw [hsim, coalescedExperiment, hfiber_nil, IdealCipher.complete_nil, PMF.monad_bind_eq_bind]
  refine congrArg _ (funext fun P => ?_)
  rw [ProbOracleComp.runWith_readOnly]
  exact (PMF.map_map_eq_self _ fun _ => rfl).symm

/-! ### Game 2 simulates the split experiment -/

omit [Fintype V] in
private lemma game2Step_map_fst (f : U → V) (q : IdealCipher.Query U X)
    (uCache : U → Cache X) :
    (game2Step f q uCache).map (Prod.map id Prod.fst) = IdealCipher.answer q uCache :=
  PMF.map_map_eq_self _ fun ⟨_, _⟩ => rfl

omit [Fintype V] in
private lemma game2_map_fst (f : U → V) (A : ProbOracleComp (IdealCipher.Spec U X) α) :
    (runWith (withBadFlag (game2Step f)) A (fun _ => [], false)).map (Prod.map id Prod.fst) =
      runWith IdealCipher.answer A (fun _ => []) :=
  runWith_withBadFlag_map_fst (game2Step f) IdealCipher.answer (game2Step_map_fst f)
    A (fun _ => []) false

omit [DecidableEq V] [Fintype V] in
private lemma splitExperiment_eq_answer (A : ProbOracleComp (IdealCipher.Spec U X) α) :
    (runWith IdealCipher.answer A (fun _ => [])).map
        (fun (a, uCache) => (a, fun μ => cacheDomains (uCache μ))) =
      splitExperiment A := by
  let target : (q : IdealCipher.Query U X) →
      StateT ((U → Equiv.Perm X) × QueryDomains U X) PMF X :=
    fun q st =>
      PMF.pure (evalPerm (st.1 q.1) q.2,
        (st.1, recordQueryDomain st.2 q (evalPerm (st.1 q.1) q.2)))
  have hsim := congrArg (PMF.map fun (a, _, dom) => (a, dom)) <|
    runWith_simulation_of_invariant IdealCipher.answer target
      (fun uCache => (IdealCipher.complete uCache).map (·, fun μ => cacheDomains (uCache μ)))
      (fun uCache => ∀ μ, IsPartialBijection (uCache μ))
      IdealCipher.answer_preserve_isPartialBijection
      (fun q uCache hcache => by
        have hcomp := congrArg (PMF.map fun (a, πFam) =>
          (a, (πFam, recordQueryDomain (fun μ => cacheDomains (uCache μ)) q a)))
          (IdealCipher.answer_complete q uCache hcache)
        simp only [pmf_norm] at hcomp
        simpa only [target, pmf_norm, ← hcomp] using
          Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, u'⟩ hmem => by
            simp [pmf_norm, cacheDomains_of_mem_support_answer hmem])
      A (fun _ => []) (fun _ => isPartialBijection_nil)
  simp only [pmf_norm, PMF.bind_map_const, IdealCipher.complete_nil] at hsim
  refine hsim.trans (congrArg _ (funext fun πFam =>
    runWith_map_state_of_invariant target (splitPermStep πFam) Prod.snd (fun st => st.1 = πFam)
      (fun q ⟨π', dom⟩ hπ a ⟨π'', dom'⟩ hmem => by
        supp_cases hmem [target]
        exact hπ)
      (fun q ⟨π', dom⟩ hπ => by
        subst hπ
        simp [target, splitPermStep, PMF.pure_map])
      A (πFam, fun _ => (∅, ∅)) rfl))

/-! ### Games 1 and 2 agree until the flag, which in Game 2 is the overlap event -/

omit [Fintype V] in
private lemma identicalUntilBad_game1_game2 (f : U → V) :
    ProbOracleComp.IdenticalUntilBad
      (withBadFlag (game1Step (X := X) f)) (withBadFlag (game2Step (X := X) f)) FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag (game1Step f) (game2Step f)
    fun q uCache a uCache' => ?_
  dsimp only [game1Step, game2Step]
  cases hqu : cachedAnswer (uCache q.1) q.2 with
  | some b => simp [answer_eq_pure_of_cachedAnswer_eq_some hqu]
  | none =>
    cases hqv : cachedAnswer (fiberCache f uCache (f q.1)) q.2 with
    | some b => simp [PMF.pure_apply, PMF.map_apply]
    | none =>
      by_cases hu_ne : (freshAnswers (uCache q.1) q.2).Nonempty
      · rw [answer_eq_map_of_cachedAnswer_eq_none hqu hu_ne]
        simp only [hu_ne, ↓reduceDIte, pmf_norm, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ∈ freshAnswers (fiberCache f uCache (f q.1)) q.2 <;>
          simp [hc, apply_dite (DFunLike.coe · (a, uCache', false)), PMF.map_apply]
      · have hzero : freshAnswers (fiberCache f uCache (f q.1)) q.2 = ∅ :=
          Finset.eq_empty_iff_forall_notMem.2 fun c hc => hu_ne ⟨c, freshAnswers_fiber_subset hc⟩
        simp [hu_ne, hzero, PMF.map_apply]

omit [Fintype V] in
private lemma game2_bad_iff_domainOverlap_inv (f : U → V) (q : IdealCipher.Query U X)
    (st : (U → Cache X) × Bool)
    (hst : (∀ μ, IsPartialBijection (st.1 μ)) ∧
      (FlagBad st ↔ DomainOverlap f (fun μ => cacheDomains (st.1 μ))))
    (a : X) (st' : (U → Cache X) × Bool)
    (hmem : (a, st') ∈ (withBadFlag (game2Step f) q st).support) :
    (∀ μ, IsPartialBijection (st'.1 μ)) ∧
      (FlagBad st' ↔ DomainOverlap f (fun μ => cacheDomains (st'.1 μ))) := by
  supp_cases hmem [withBadFlag, game2Step] with
    ⟨⟨a₁, u₁, b₁⟩, ⟨⟨a₂, u₂⟩, hmem_ans, rfl, rfl, rfl⟩, rfl, rfl⟩
  rcases hst with ⟨hbij, hiff⟩
  refine ⟨IdealCipher.answer_preserve_isPartialBijection q st.1 hbij a₂ u₂ hmem_ans, ?_⟩
  dsimp only [Prod.map, id_eq]
  rw [cacheDomains_of_mem_support_answer hmem_ans]
  cases hhit : cachedAnswer (st.1 q.1) q.2 with
  | some b₀ =>
    supp_cases hmem_ans [answer_eq_pure_of_cachedAnswer_eq_some hhit]
    rw [recordQueryDomain_of_cacheDomains_mem (toCacheEntry_mem_of_cachedAnswer_eq_some hhit)]
    simpa [FlagBad] using hiff
  | none =>
    supp_cases hmem_ans [answer_eq_map_of_cachedAnswer_eq_none hhit
        ((hbij q.1).freshAnswers_nonempty hhit),
      PMF.mem_support_uniformOfFinset_iff] with ⟨c, hc_mem, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := lookup_and_invLookup_toCacheEntry_eq_none hhit hc_mem
    have hx₀ := fun h => mem_cacheDomains_fst_iff.mp h h1
    have hy₀ := fun h => mem_cacheDomains_snd_iff.mp h h2
    simp only [FlagBad, Bool.or_eq_true, ↓reduceIte, decide_eq_true_eq, recordQueryDomain,
      domainOverlap_insert_iff, hiff, cachedAnswer_ne_none_or_not_mem_freshAnswers_iff,
      mem_cacheDomains_fiberCache.1, mem_cacheDomains_fiberCache.2]
    grind

/-! ### Theorem 4.15 (Domain Separation Lemma) -/

omit [Fintype V] in
/-- The probability that Game 2 raises its flag is the probability of `Z` in Experiment 1. -/
private lemma game2_bad_eq_failureProb (f : U → V)
    (A : ProbOracleComp (IdealCipher.Spec U X) α) :
    (runWith (withBadFlag (game2Step f)) A (fun _ => [], false)).toOuterMeasure
        {x | FlagBad x.2} =
      (splitExperiment A).toOuterMeasure {x | DomainOverlap f x.2} := by
  rw [PMF.toOuterMeasure_congr_on_support _
      (t := {x | DomainOverlap f (fun μ => cacheDomains (x.2.1 μ))}) fun ⟨a, st'⟩ hmem =>
      (ProbOracleComp.runWith_invariant (withBadFlag (game2Step f))
        (fun st => (∀ μ, IsPartialBijection (st.1 μ)) ∧
          (FlagBad st ↔ DomainOverlap f (fun μ => cacheDomains (st.1 μ))))
        (game2_bad_iff_domainOverlap_inv f) A (fun _ => [], false)
        ⟨fun _ => isPartialBijection_nil, by simp [FlagBad, DomainOverlap, cacheDomains]⟩
        a st' hmem).2,
    ← splitExperiment_eq_answer A, PMF.toOuterMeasure_map_apply, ← game2_map_fst f A,
    PMF.toOuterMeasure_map_apply]
  rfl

omit [DecidableEq V] in
/-- **Domain Separation Lemma** ([BonehShoup2023], Theorem 4.15, p. 161). For every function
`f : U → V` and every adversary `A`, the output distributions of the coalesced experiment
(Experiment 0) and of the split experiment (Experiment 1) are close on every event, within the
domain separation failure probability: the probability of `Z` (`DomainOverlap`) in the split
experiment. -/
theorem coalescedExperiment_closeTo_splitExperiment (f : U → V)
    (A : ProbOracleComp (IdealCipher.Spec U X) α) :
    CloseTo (coalescedExperiment f A) ((splitExperiment A).map Prod.fst)
      ((splitExperiment A).toOuterMeasure {x | DomainOverlap f x.2}) := by
  classical
  have hclose := ((identicalUntilBad_game1_game2 (U := U) (V := V) (X := X) f).closeTo_run A
    (fun _ => [], false)).map Prod.fst
  rw [← coalescedExperiment_eq_game1 f A,
    (identicalUntilBad_game1_game2 (U := U) (V := V) (X := X) f).bad_eq A (fun _ => [], false),
    game2_bad_eq_failureProb f A] at hclose
  simpa only [← splitExperiment_eq_answer A, ← game2_map_fst f A, PMF.map_comp,
    Function.comp_def, Prod.map_fst, id_eq] using hclose

end Cslib.IdealCipher
