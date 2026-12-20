/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Shared two-round Feistel inner coupling and collision infrastructure

This internal helper module abstracts the two-inner-round (`f₂, f₃`) lazy-sampling coupling and
Δ-universal collision bounds shared by the 3-round chosen-plaintext (`LubyRackoff.ThreeRound`) and
4-round chosen-ciphertext (`LubyRackoff.FourRound`) random-round proofs.

## Main definitions

* `Cslib.Crypto.LubyRackoff.Coupling.hasColl`, `Cslib.Crypto.LubyRackoff.Coupling.hasUCollision`:
  Boolean duplicate-key and Round-1 `u`-collision detectors on query caches.
* `Cslib.Crypto.LubyRackoff.Coupling.TwoStepParams`: uniform description of a two-round (`f₂, f₃`)
  Feistel inner query for 3-round forward, 4-round forward, and 4-round inverse evaluation.
* `Cslib.Crypto.LubyRackoff.Coupling.RoundCacheInv`: invariant linking a deduplication cache to the
  flagged lazy inner-round cache.

## Main results

* `Cslib.Crypto.LubyRackoff.Coupling.tsum_toOuterMeasure_hasColl_delta_le`: averaged
  `Q.choose 2 * ε` collision bound for an `ε`-almost-Δ-universal hash family over a trace
  distribution of pairwise-distinct inputs.
* `Cslib.Crypto.LubyRackoff.Coupling.apply_le_both_of_twoStep`,
  `Cslib.Crypto.LubyRackoff.Coupling.twoStep_miss_bind`: shared `IdenticalUntilBad` coupling
  turning a `TwoStepParams` specification into two-sided probability bounds against a reference
  handler.

## Implementation notes

Both 3-round forward and 4-round bidirectional Feistel queries pass through two independent random
inner round functions `f₂` (tagged `false`) and `f₃` (tagged `true`). Factoring their common
lazy-sampling step into `TwoStepParams` and `apply_le_both_of_twoStep`, and their averaged
Δ-universal outer-round collision step into `tsum_toOuterMeasure_hasColl_delta_le`, avoids
duplicating the `IdenticalUntilBad` and Fubini arguments across the two security regimes.
Declarations live in the internal `Cslib.Crypto.LubyRackoff.Coupling` namespace and are imported
privately by `ThreeRound` and `FourRound` so they do not expand `Cslib.Crypto.LubyRackoff`.
-/

@[expose] public section

namespace Cslib.Crypto.LubyRackoff.Coupling

open Cslib.Probability
open scoped ENNReal NNReal

section CouplingHelpers

private theorem isSome_lookup_cons {α β : Type*} [DecidableEq α] (k k' : α) (v : β)
    (l : List (α × β)) :
    (((k, v) :: l).lookup k').isSome = (decide (k' = k) || (l.lookup k').isSome) := by
  by_cases h : k' = k
  · subst h
    simp
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, h]

/-- Union bound for a Boolean disjunction of two events under a PMF `μ`. -/
private theorem toOuterMeasure_or_le {α : Type*} (μ : PMF α) (p q : α → Bool) :
    μ.toOuterMeasure {x | (p x || q x) = true} ≤
      μ.toOuterMeasure {x | p x = true} + μ.toOuterMeasure {x | q x = true} :=
  (MeasureTheory.measure_mono (μ := μ.toOuterMeasure)
    (t := {x | p x = true} ∪ {x | q x = true}) fun _ hx => (Bool.or_eq_true _ _).mp hx).trans
    (MeasureTheory.measure_union_le _ _)

/-- Whether a list contains two entries with the same `key` value. -/
def hasColl {α β : Type*} [DecidableEq β] (key : α → β) : List α → Bool
  | [] => false
  | a :: rest => hasColl key rest || rest.any (fun e => decide (key a = key e))

/-- Couple a stateful oracle handler `idealH` on a deduplicating transformer `dedupStep` with a
direct reference handler `refH` tracking the same cache `C` and collision indicator `coll`. -/
private theorem map_bad_run_ideal_dedup {ι α C St : Type} {spec : ι → Type}
    (Inv : C → St → Prop) (flag : St → Bool) (coll : C → Bool)
    (hflag : ∀ {c s}, Inv c s → flag s = coll c)
    (dedupStep : (q : ι) → StateT C (OracleComp spec) (spec q))
    (idealH : (q : ι) → StateT St PMF (spec q))
    (refH : (q : ι) → StateT C PMF (spec q))
    (program : OracleComp spec α) {c : C} {s : St} (hcs : Inv c s)
    (hstep : ∀ q c s (k₁ : spec q → C → St → PMF ((α × C) × Bool))
      (k₂ : spec q → C → PMF ((α × C) × Bool)),
      Inv c s → (∀ a c' s', Inv c' s' → k₁ a c' s' = k₂ a c') →
      ((OracleComp.interpret idealH (dedupStep q c)).run s).bind
        (fun ((a, c'), s') => k₁ a c' s') =
      (refH q c).bind fun (a, c') => k₂ a c') :
    (((OracleComp.interpret idealH ((OracleComp.interpret dedupStep program).run c)).run s).map
      fun x => (x.1, flag x.2)) =
      ((OracleComp.interpret refH program).run c).map fun x => (x, coll x.2) := by
  induction program using OracleComp.induction generalizing c s with
  | pure a => simp [PMF.pure_map, hflag hcs]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, PMF.map_bind,
      Probability.PMF.monad_bind_eq_bind]
    exact hstep q c s
      (fun a c' s' =>
        ((OracleComp.interpret idealH ((OracleComp.interpret dedupStep (cont a)).run c')).run
          s').map fun x => (x.1, flag x.2))
      (fun a c' => ((OracleComp.interpret refH (cont a)).run c').map fun x => (x, coll x.2))
      hcs fun a _ _ hc' => ih a hc'

/-- Two-sided difference-lemma bounds combining an `IdenticalUntilBad` coupling on `St × Bool` with
a simulation equality into `refRun`. -/
private theorem apply_le_both_of_sim {ι C St : Type} {spec : ι → Type}
    {realH idealH : (q : ι) → StateT (St × Bool) PMF (spec q)}
    (hib : OracleComp.IdenticalUntilBad realH idealH OracleComp.FlagBad)
    {s₀ : St} (dedupProg : OracleComp spec (Bool × C)) (refRun : PMF (Bool × C))
    (coll : C → Bool)
    (hsim : ((OracleComp.interpret idealH dedupProg).run (s₀, false)).map
        (fun (res, (_, flag)) => (res, flag)) =
      refRun.map fun x => (x, coll x.2))
    {g : Game}
    (hg : g = ((OracleComp.interpret realH dedupProg).run (s₀, false)).map fun ((b, _), _) => b)
    (b : Bool) :
    g b ≤ (refRun.map Prod.fst) b + refRun.toOuterMeasure {x | coll x.2 = true} ∧
      (refRun.map Prod.fst) b ≤ g b + refRun.toOuterMeasure {x | coll x.2 = true} := by
  -- Transport the output marginal and bad-flag probability along `hsim`.
  have hfst :
      ((OracleComp.interpret idealH dedupProg).run (s₀, false)).map (fun ((res, _), _) => res) =
        refRun.map Prod.fst := by
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun ((res, _), _) => res) hsim
  have hbad : ((OracleComp.interpret idealH dedupProg).run (s₀, false)).toOuterMeasure
      {x | OracleComp.FlagBad x.2} = refRun.toOuterMeasure {x | coll x.2 = true} := by
    have h := congrArg (fun d => d.toOuterMeasure {x | x.2 = true}) hsim
    rwa [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at h
  rw [hg, ← hfst, ← hbad]
  refine ⟨?_, hib.symm.bind_apply_le dedupProg (s₀, false) (fun x => PMF.pure x.1.1) b⟩
  have h := hib.bind_apply_le dedupProg (s₀, false) (fun x => PMF.pure x.1.1) b
  rwa [hib.bad_eq] at h

end CouplingHelpers

section DeltaCollision

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- Round-1 intermediate collision predicate `u = l + f₁ r` over a cache of
`(plaintext, ciphertext)` pairs. -/
def hasUCollision (f₁ : G → G) (qc : List ((G × G) × (G × G))) : Bool :=
  hasColl (fun ((l, r), _) => l + f₁ r) qc

/-- Over a list with pairwise distinct `proj` coordinates, a collision in `(proj e).1 + h k
(proj e).2` under an `ε`-almost-Δ-universal family `(seed, h)` occurs with probability at most
`qc.length.choose 2 * ε`. -/
private theorem toOuterMeasure_hasColl_delta_le {K₁ β : Type*} {seed : PMF K₁}
    {h : K₁ → G → G} {ε : ℝ≥0∞} (hh : IsDeltaUniversalHash seed h ε)
    (proj : β → G × G) {qc : List β} (hnodup : qc.Pairwise (fun a b => proj a ≠ proj b)) :
    seed.toOuterMeasure {k | hasColl (fun e => (proj e).1 + h k (proj e).2) qc = true} ≤
      qc.length.choose 2 * ε := by
  induction qc with
  | nil => simp [hasColl]
  | cons a rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hnodup
    -- Bound the probability that the head `a` collides with any entry of `rest`.
    have hstep :
        seed.toOuterMeasure
          {k | rest.any (fun e =>
            decide ((proj a).1 + h k (proj a).2 = (proj e).1 + h k (proj e).2)) = true} ≤
          rest.length * ε := by
      refine PMF.toOuterMeasure_any_le seed rest
        (fun e k => decide ((proj a).1 + h k (proj a).2 = (proj e).1 + h k (proj e).2))
        fun e he => ?_
      simp only [decide_eq_true_eq]
      by_cases hr : (proj a).2 = (proj e).2
      · -- Equal right halves force distinct left halves, so the collision set is empty.
        have hemp : {k | (proj a).1 + h k (proj a).2 = (proj e).1 + h k (proj e).2} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun k hk =>
            hhead e he (Prod.ext (add_right_cancel (hr ▸ hk)) hr)
        simp [hemp]
      · -- Distinct right halves reduce directly to the Δ-universal bound `hh`.
        have hiff :
            {k | (proj a).1 + h k (proj a).2 = (proj e).1 + h k (proj e).2} =
              {k | h k (proj a).2 - h k (proj e).2 = -(proj a).1 + (proj e).1} := by
          ext k
          simp only [Set.mem_ofPred_eq]
          rw [eq_comm, ← neg_add_eq_iff_eq_add, sub_eq_iff_eq_add, add_assoc, eq_comm]
        exact hiff ▸ hh (proj a).2 (proj e).2 hr (-(proj a).1 + (proj e).1)
    -- Combine the tail collision bound with the head-vs-tail bound via Pascal's identity.
    refine ((toOuterMeasure_or_le seed _ _).trans (add_le_add (ih htail) hstep)).trans_eq ?_
    rw [List.length_cons, Nat.choose_succ_succ' rest.length 1, Nat.choose_one_right, Nat.cast_add]
    ring

/-- Averaged over `k ← seed` from an `ε`-almost-Δ-universal hash family `(seed, h)`, a trace
distribution `d` satisfies `guard x` and suffers a collision in `(proj e).1 + h k (proj e).2` on
`cache x` with probability at most `Q.choose 2 * ε`, provided every supported `x` satisfying
`guard x` has pairwise distinct `proj`-projected entries and length at most `Q`. -/
theorem tsum_toOuterMeasure_hasColl_delta_le {K₁ β γ : Type*} {seed : PMF K₁}
    {h : K₁ → G → G} {ε : ℝ≥0∞} (hh : IsDeltaUniversalHash seed h ε)
    (proj : β → G × G) (d : PMF γ) (cache : γ → List β) (guard : γ → Prop) (Q : ℕ)
    (hgood : ∀ x ∈ d.support, guard x →
      (cache x).Pairwise (fun a b => proj a ≠ proj b) ∧ (cache x).length ≤ Q) :
    (∑' k, seed k *
      d.toOuterMeasure
        {x | guard x ∧ hasColl (fun e => (proj e).1 + h k (proj e).2) (cache x) = true}) ≤
      Q.choose 2 * ε := by
  classical
  -- Exchange the outer sum over `k ← seed` with the inner indicator sum over `x ← d`.
  have hcomm :
      (∑' k, seed k * ∑' x,
        {x | guard x ∧ hasColl (fun e => (proj e).1 + h k (proj e).2) (cache x) = true}.indicator
          d x) =
        ∑' x, d x * ∑' k,
          {k | guard x ∧ hasColl (fun e => (proj e).1 + h k (proj e).2) (cache x) = true}.indicator
            seed k := by
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun x => tsum_congr fun k => ?_
    by_cases hx : guard x ∧ hasColl (fun e => (proj e).1 + h k (proj e).2) (cache x) = true <;>
      simp [Set.indicator, hx, mul_comm]
  simp only [PMF.toOuterMeasure_apply]
  rw [hcomm]
  refine Probability.PMF.tsum_mul_le_of_support d fun x hx => ?_
  rw [← PMF.toOuterMeasure_apply]
  by_cases hg : guard x
  · obtain ⟨hpair, hlen⟩ := hgood x hx hg
    simp only [hg, true_and]
    exact (toOuterMeasure_hasColl_delta_le hh proj hpair).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hlen)) zero_le)
  · simp [hg]

end DeltaCollision

section RoundCache

variable {G : Type} [DecidableEq G]

/-- Invariant linking a deduplication query cache `qc` with the internal lazy round-function cache
and bad flag `(cache, bad)` tracking collisions on `false`-key `keyF` and `true`-key `keyT`. -/
structure RoundCacheInv (keyF keyT : (G × G) × (G × G) → G)
    (qc : List ((G × G) × (G × G))) (st : List ((Bool × G) × G) × Bool) : Prop where
  /-- Every tagged lookup `(b, x)` in the internal cache matches membership in `qc`. -/
  lookup_eq (b : Bool) (x : G) :
    (st.1.lookup (b, x)).isSome = qc.any (fun e => decide (x = cond b (keyT e) (keyF e)))
  /-- The bad flag records whether `qc` has a collision on either `keyF` or `keyT`. -/
  bad_eq : st.2 = (hasColl keyF qc || hasColl keyT qc)

private theorem roundCacheInv_nil (keyF keyT : (G × G) × (G × G) → G) :
    RoundCacheInv keyF keyT [] ([], false) where
  lookup_eq _ _ := rfl
  bad_eq := rfl

private theorem RoundCacheInv.step {keyF keyT : (G × G) × (G × G) → G}
    {qc : List ((G × G) × (G × G))} {st : List ((Bool × G) × G) × Bool}
    (h : RoundCacheInv keyF keyT qc st) (b : Bool) (e : (G × G) × (G × G)) (y₁ y₂ : G) :
    RoundCacheInv keyF keyT (e :: qc)
      (((!b, cond (!b) (keyT e) (keyF e)), y₂) :: ((b, cond b (keyT e) (keyF e)), y₁) :: st.1,
        st.2 ||
          ((st.1.lookup (b, cond b (keyT e) (keyF e))).isSome ||
            (st.1.lookup (!b, cond (!b) (keyT e) (keyF e))).isSome)) where
  lookup_eq c x := by
    rw [isSome_lookup_cons, isSome_lookup_cons, h.lookup_eq c x]
    cases b <;> cases c <;> simp [List.any_cons]
  bad_eq := by
    have hF := h.lookup_eq false (keyF e)
    have hT := h.lookup_eq true (keyT e)
    cases b <;>
      simp only [Bool.cond_false, Bool.cond_true, Bool.not_false, Bool.not_true,
        h.bad_eq, hF, hT, hasColl] <;>
      ac_rfl

end RoundCache

section TwoStepCoupling

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Parameters for a single two-round (`f₂, f₃`) Feistel inner query (`3`-round forward, `4`-round
forward, or `4`-round inverse). -/
structure TwoStepParams (G : Type) where
  /-- Which inner round (`false` for `f₂`, `true` for `f₃`) is queried first. -/
  tag : Bool
  /-- Input to the first queried inner round function. -/
  key₁ : G
  /-- Bijection mapping the first inner-round output `y₁` to the second inner-round input `k₂`. -/
  inner₁ : G ≃ G
  /-- Bijection mapping the second inner-round output `y₂` to the second coordinate before
  `outer`. -/
  inner₂ : G ≃ G
  /-- Outer bijection turning `(k₂, inner₂ y₂)` into the final block response. -/
  outer : G × G ≃ G × G

/-- Two-query inner-round oracle program executing `p : TwoStepParams G` against a tagged
inner-round table `Bool × G → G`. -/
def TwoStepParams.query (p : TwoStepParams G) :
    OracleComp (fun _ : Bool × G => G) (G × G) := do
  let y₁ ← OracleComp.query (spec := fun _ : Bool × G => G) (p.tag, p.key₁)
  let y₂ ← OracleComp.query (spec := fun _ : Bool × G => G) (!p.tag, p.inner₁ y₁)
  return p.outer (p.inner₁ y₁, p.inner₂ y₂)

private noncomputable def TwoStepParams.realStep (p : TwoStepParams G)
    (cache : List ((Bool × G) × G)) : PMF ((G × G) × (List ((Bool × G) × G) × Bool)) := do
  let (y₁, c₁) ← memoize (fun _ : Bool × G => PMF.uniformOfFintype G) (p.tag, p.key₁) cache
  let k₂ := p.inner₁ y₁
  let (y₂, c₂) ← memoize (fun _ : Bool × G => PMF.uniformOfFintype G) (!p.tag, k₂) c₁
  let bad := (cache.lookup (p.tag, p.key₁)).isSome || (cache.lookup (!p.tag, k₂)).isSome
  return (p.outer (k₂, p.inner₂ y₂), (c₂, bad))

/-- Idealized two-round step sampling a uniform answer in `G × G`, back-patching the internal
round-function cache, and flagging a collision if either key was already cached. -/
noncomputable def TwoStepParams.idealStep (p : TwoStepParams G)
    (cache : List ((Bool × G) × G)) : PMF ((G × G) × (List ((Bool × G) × G) × Bool)) := do
  let ans ← PMF.uniformOfFintype (G × G)
  let x := p.outer.symm ans
  let c₂ := ((!p.tag, x.1), p.inner₂.symm x.2) :: ((p.tag, p.key₁), p.inner₁.symm x.1) :: cache
  let bad := (cache.lookup (p.tag, p.key₁)).isSome || (cache.lookup (!p.tag, x.1)).isSome
  return (ans, (c₂, bad))

private theorem TwoStepParams.realStep_map_fst (p : TwoStepParams G)
    (cache : List ((Bool × G) × G)) :
    (p.realStep cache).map (Prod.map id Prod.fst) =
      (OracleComp.interpret (memoize fun _ : Bool × G => PMF.uniformOfFintype G)
        p.query).run cache := by
  simp only [interp_norm, pmf_norm, TwoStepParams.realStep, TwoStepParams.query]
  rfl

private theorem TwoStepParams.realStep_agree_idealStep (p : TwoStepParams G)
    (cache cache' : List ((Bool × G) × G)) (ans : G × G) :
    p.realStep cache (ans, (cache', false)) = p.idealStep cache (ans, (cache', false)) := by
  cases h₁ : cache.lookup (p.tag, p.key₁) with
  | some _ =>
    -- When the first key hits the cache, both steps always set `bad = true`.
    rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => by supp_cases hm [TwoStepParams.realStep, h₁],
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => by supp_cases hm [TwoStepParams.idealStep, h₁]]
  | none =>
    -- Relabel the fresh draws `y₁` and `ans` by `p.inner₁` and `(id × p.inner₂) ∘ p.outer`.
    have hreal : p.realStep cache =
        (PMF.uniformOfFintype G).bind fun k₂ =>
          (memoize (fun _ : Bool × G => PMF.uniformOfFintype G) (!p.tag, k₂)
            (((p.tag, p.key₁), p.inner₁.symm k₂) :: cache)).bind fun x =>
              PMF.pure (p.outer (k₂, p.inner₂ x.1), (x.2, (cache.lookup (!p.tag, k₂)).isSome)) := by
      simp only [pmf_norm, TwoStepParams.realStep, memoize_of_none _ _ _ h₁, h₁,
        Option.isSome_none, Bool.false_or]
      relabel_uniform p.inner₁
      simp only [Equiv.symm_apply_apply]
    have hideal : p.idealStep cache =
        (PMF.uniformOfFintype G).bind fun k₂ =>
          (PMF.uniformOfFintype G).bind fun y₂ =>
            PMF.pure (p.outer (k₂, p.inner₂ y₂),
              (((!p.tag, k₂), y₂) :: ((p.tag, p.key₁), p.inner₁.symm k₂) :: cache,
                (cache.lookup (!p.tag, k₂)).isSome)) := by
      simp only [pmf_norm, TwoStepParams.idealStep, h₁, Option.isSome_none, Bool.false_or]
      relabel_uniform ← ((Equiv.prodCongr (.refl G) p.inner₂).trans p.outer)
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_def, Equiv.refl_apply,
        Equiv.symm_apply_apply]
    -- Compare fiberwise in `k₂`: a second-key cache hit yields `0`; a miss matches exactly.
    rw [hreal, hideal, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun k₂ => congrArg (_ * ·) ?_
    cases h₂ : cache.lookup (!p.tag, k₂) with
    | some _ =>
      rw [Option.isSome_some,
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => by supp_cases hm,
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => by supp_cases hm]
    | none =>
      have hne : ((!p.tag, k₂) == (p.tag, p.key₁)) = false := by cases p.tag <;> simp [BEq.beq]
      have h₂' : (((p.tag, p.key₁), p.inner₁.symm k₂) :: cache).lookup (!p.tag, k₂) = none := by
        simp only [List.lookup_cons, hne, h₂]
      simp only [Option.isSome_none, memoize_of_none _ _ _ h₂', pmf_norm]

/-- Rewrite a two-inner-round uniform Feistel game (`f₂, f₃ ← unif (G → G)`) as a flagged lazy
execution via `OracleComp.withBadFlag` over a deduplicated program. -/
private theorem bind_innerRounds_eq_realHandler {ι α : Type} {spec : ι → Type}
    (dedupProg : OracleComp spec (Bool × α))
    (query : (q : ι) → OracleComp (fun _ : Bool × G => G) (spec q))
    (step : (q : ι) → List ((Bool × G) × G) → PMF (spec q × (List ((Bool × G) × G) × Bool)))
    (hstep : ∀ q c, (step q c).map (Prod.map id Prod.fst) =
      (OracleComp.interpret (memoize fun _ : Bool × G => PMF.uniformOfFintype G) (query q)).run c)
    (target : (G → G) → (G → G) → Game)
    (heval : ∀ table : Bool × G → G,
      (OracleComp.interpret
        (fun q => OracleComp.interpret (fun x => PMF.pure (table x)) (query q)) dedupProg).map
          Prod.fst =
        target (fun u => table (false, u)) (fun v => table (true, v))) :
    ((PMF.uniformOfFintype (G → G)).bind fun f₂ =>
      (PMF.uniformOfFintype (G → G)).bind fun f₃ => target f₂ f₃) =
      (((OracleComp.interpret (OracleComp.withBadFlag step) dedupProg).run ([], false)).map
        fun ((b, _), _) => b) := by
  -- Forget the bad flag to relate `withBadFlag step` to plain lazy memoization of `query`.
  have hdrop := congrArg (PMF.map fun ((b, _), _) => b)
    (OracleComp.run_interpret_withBadFlag_map_fst step
      (fun q => OracleComp.interpret (memoize fun _ : Bool × G => PMF.uniformOfFintype G)
        (query q)) hstep dedupProg [] false)
  have hlazy := congrArg (PMF.map Prod.fst)
    (RandomOracle.interpret_eq_memoize (fun _ : Bool × G => PMF.uniformOfFintype G)
      (OracleComp.interpret query dedupProg)).symm
  rw [Probability.PMF.pi_uniformOfFintype, OracleComp.interpret_interpret] at hlazy
  simp only [pmf_norm, OracleComp.interpret_interpret, heval] at hdrop hlazy
  -- Split the single uniform tagged table `Bool × G → G` into independent `f₂, f₃ : G → G`.
  refine Eq.trans ?_ (hlazy.symm.trans hdrop.symm)
  relabel_uniform ← ((Equiv.curry Bool G G).trans (Equiv.boolArrowEquivProd (G → G)))

/-- Combine inner-round lazy rewriting, `IdenticalUntilBad` coupling, and cache-invariant simulation
for a family of `TwoStepParams` (handling both 3-round and 4-round Feistel games). -/
theorem apply_le_both_of_twoStep {ι : Type}
    (params : ι → TwoStepParams G)
    (keyF keyT : (G × G) × (G × G) → G)
    (dedupStep : (q : ι) → StateT (List ((G × G) × (G × G)))
      (OracleComp (fun _ : ι => G × G)) (G × G))
    (refH : (q : ι) → StateT (List ((G × G) × (G × G))) PMF (G × G))
    (program : OracleComp (fun _ : ι => G × G) Bool)
    (target : (G → G) → (G → G) → Game)
    (heval : ∀ table : Bool × G → G,
      (OracleComp.interpret
        (fun q => OracleComp.interpret (fun x => PMF.pure (table x)) (params q).query)
        ((OracleComp.interpret dedupStep program).run [])).map Prod.fst =
        target (fun u => table (false, u)) (fun v => table (true, v)))
    (hstep : ∀ q qc (k₁ : G × G → List ((G × G) × (G × G)) → List ((Bool × G) × G) × Bool →
        PMF ((Bool × List ((G × G) × (G × G))) × Bool))
      (k₂ : G × G → List ((G × G) × (G × G)) → PMF ((Bool × List ((G × G) × (G × G))) × Bool))
      (st : List ((Bool × G) × G) × Bool), RoundCacheInv keyF keyT qc st →
      (∀ a qc' st', RoundCacheInv keyF keyT qc' st' → k₁ a qc' st' = k₂ a qc') →
      ((OracleComp.interpret (OracleComp.withBadFlag (fun q => (params q).idealStep))
        (dedupStep q qc)).run st).bind (fun ((a, qc'), st') => k₁ a qc' st') =
      (refH q qc).bind fun (a, qc') => k₂ a qc')
    (b : Bool) :
    ((PMF.uniformOfFintype (G → G)).bind fun f₂ =>
        (PMF.uniformOfFintype (G → G)).bind fun f₃ => target f₂ f₃) b ≤
        (((OracleComp.interpret refH program).run []).map Prod.fst) b +
          ((OracleComp.interpret refH program).run []).toOuterMeasure
            {x | (hasColl keyF x.2 || hasColl keyT x.2) = true} ∧
      (((OracleComp.interpret refH program).run []).map Prod.fst) b ≤
        ((PMF.uniformOfFintype (G → G)).bind fun f₂ =>
            (PMF.uniformOfFintype (G → G)).bind fun f₃ => target f₂ f₃) b +
          ((OracleComp.interpret refH program).run []).toOuterMeasure
            {x | (hasColl keyF x.2 || hasColl keyT x.2) = true} := by
  have hg := bind_innerRounds_eq_realHandler ((OracleComp.interpret dedupStep program).run [])
    (fun q => (params q).query) (fun q => (params q).realStep)
    (fun q c => (params q).realStep_map_fst c) target heval
  have hib := OracleComp.identicalUntilBad_withBadFlag
    (fun q => (params q).realStep) (fun q => (params q).idealStep)
    fun q cache ans cache' => (params q).realStep_agree_idealStep cache cache' ans
  have hsim := map_bad_run_ideal_dedup (RoundCacheInv keyF keyT) Prod.snd
    (fun qc => hasColl keyF qc || hasColl keyT qc) (fun h => h.bad_eq)
    dedupStep (OracleComp.withBadFlag (fun q => (params q).idealStep)) refH
    program (roundCacheInv_nil keyF keyT) fun q qc st k₁ k₂ hst hk => hstep q qc k₁ k₂ st hst hk
  exact apply_le_both_of_sim hib ((OracleComp.interpret dedupStep program).run [])
    ((OracleComp.interpret refH program).run [])
    (fun qc => hasColl keyF qc || hasColl keyT qc) hsim hg b

/-- Couple a miss step (`dedupStep q qc` reads a fresh query and pushes `mkEntry a :: qc`) to
`PMF.uniformOfFintype (G × G)` via `RoundCacheInv.step`. -/
theorem twoStep_miss_bind {C : Type} {p : TwoStepParams G}
    {keyF keyT : (G × G) × (G × G) → G} {qc : List ((G × G) × (G × G))}
    {st : List ((Bool × G) × G) × Bool} (hst : RoundCacheInv keyF keyT qc st)
    (mkEntry : G × G → (G × G) × (G × G))
    (hk₁ : ∀ a, p.key₁ = cond p.tag (keyT (mkEntry a)) (keyF (mkEntry a)))
    (hk₂ : ∀ a, (p.outer.symm a).1 = cond (!p.tag) (keyT (mkEntry a)) (keyF (mkEntry a)))
    (k₁ : G × G → List ((G × G) × (G × G)) → List ((Bool × G) × G) × Bool → PMF C)
    (k₂ : G × G → List ((G × G) × (G × G)) → PMF C)
    (hk : ∀ a qc' st', RoundCacheInv keyF keyT qc' st' → k₁ a qc' st' = k₂ a qc') :
    ((OracleComp.withBadFlag (fun _ : Unit => p.idealStep) () st).bind
      fun x => k₁ x.1 (mkEntry x.1 :: qc) x.2) =
    (PMF.uniformOfFintype (G × G)).bind fun a => k₂ a (mkEntry a :: qc) := by
  rcases st with ⟨cache, bad⟩
  simp only [OracleComp.withBadFlag, TwoStepParams.idealStep, pmf_norm, Prod.map_apply, id_eq]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  have hnext := hst.step p.tag (mkEntry a) (p.inner₁.symm (p.outer.symm a).1)
    (p.inner₂.symm (p.outer.symm a).2)
  rw [← hk₁ a, ← hk₂ a] at hnext
  exact hk a (mkEntry a :: qc) _ hnext

end TwoStepCoupling

end Cslib.Crypto.LubyRackoff.Coupling
