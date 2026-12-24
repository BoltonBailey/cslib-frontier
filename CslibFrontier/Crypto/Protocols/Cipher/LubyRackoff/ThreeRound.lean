/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Algebraic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.HashFamily
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Coupling
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.HashFamily.Uniform
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import Mathlib.Tactic.Linarith

/-!
# Information-theoretic 3-round Luby–Rackoff bounds

This module proves the information-theoretic finite-group security bounds for the three-round
Feistel network ([BonehShoup2023], Section 4.5, Theorem 4.9; [LubyRackoff1988]):

1. **Δ-universal Round 1**: when the first round function is drawn from an `ε`-almost-Δ-universal
   family (`IsDeltaUniversalHash seed₁ h₁ ε`) and the second and third round functions are
   independent uniform random functions on `G`, any adaptive `Q`-query adversary distinguishes
   `feistel3HashIdealGame` from `randomFunctionGame` with advantage at most
   `Q.choose 2 * ε.toReal + Q.choose 2 / |G|`.
2. **Three uniform random rounds**: specializing Round 1 to a uniform random function on `G`
   (`ε = |G|⁻¹`) gives advantage at most `2 * Q.choose 2 / |G|` against `randomFunctionGame`.
3. **PRP/PRF switching**: combining with `advantage_idealPermGame_randomFunctionGame_le` yields
   the corresponding pseudorandom-permutation bounds against `idealPermGame`, plus the concrete
   `BitString n` instantiation.

## Main definitions

* `Cslib.Crypto.LubyRackoff.feistel3FixedGame`,
  `Cslib.Crypto.LubyRackoff.feistel3HashIdealGame`,
  `Cslib.Crypto.LubyRackoff.feistel3RandomRoundsGame`: 3-round Feistel games with fixed,
  Δ-universal-hashed, and uniform-random first round.
* `Cslib.Crypto.LubyRackoff.randomFunctionGame`, `Cslib.Crypto.LubyRackoff.idealPermGame`: ideal
  random-function and random-permutation games on `G × G`.

## Main results

* `Cslib.Crypto.LubyRackoff.feistel3HashIdealGame_apply_le`,
  `Cslib.Crypto.LubyRackoff.randomFunctionGame_apply_le_feistel3HashIdealGame`: two-sided `ℝ≥0∞`
  probability comparisons with Δ-universal Round 1.
* `Cslib.Crypto.LubyRackoff.advantage_feistel3HashIdealGame_randomFunctionGame_le`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3HashIdealGame_idealPermGame_le`: 3-round bounds with
  Δ-universal Round 1 against `randomFunctionGame` and `idealPermGame`.
* `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRoundsGame_randomFunctionGame_le`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRoundsGame_idealPermGame_le`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3RandomRoundsGame_bitString_le`: classical 3-round
  information-theoretic bounds with three uniform random round functions.

## Implementation notes

The core coupling `feistel3FixedGame_and_randomFunctionGame_le` instantiates the shared
`TwoStepParams` infrastructure from `LubyRackoff.Coupling` with `f₂` (tagged `false`) and `f₃`
(tagged `true`). Because the reference lazy-uniform oracle `lazyUniformRun` answers every distinct
query independently of `k₁`, the Round-1 `u`-collision event averages over `k₁ ← seed₁` via
`tsum_toOuterMeasure_hasColl_delta_le` while the Round-2 `v`-collision event is bounded directly
via `OracleComp.toOuterMeasure_bad_choose_two_le`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.5 (Theorem 4.9) and Exercise 7.8 (p. 279).
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
-/

@[expose] public section

namespace Cslib.Crypto.LubyRackoff

open Cslib.Probability Coupling
open scoped ENNReal NNReal

section IdealBlockGames

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The ideal random-function game on `G × G`: sample a uniform table `(G × G) → (G × G)` and
answer every query from it. -/
noncomputable def randomFunctionGame [Nonempty G]
    (program : OracleComp (fun _ : G × G => G × G) Bool) : Game := do
  let table ← PMF.uniformOfFintype (G × G → G × G)
  OracleComp.interpret (fun p => PMF.pure (table p)) program

/-- The ideal random-permutation game on `G × G`: sample a uniform permutation
`π ← PMF.uniformOfFintype (Equiv.Perm (G × G))` and answer every query via `π p`. -/
noncomputable def idealPermGame
    (program : OracleComp (fun _ : G × G => G × G) Bool) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm (G × G))
  OracleComp.interpret (fun p => PMF.pure (π p)) program

/-- **PRP/PRF switching bound on `G × G`**: for any `Q`-query adaptive adversary, `idealPermGame`
and `randomFunctionGame` have distinguishing advantage at most `Q.choose 2 / |G| ^ 2`. -/
theorem advantage_idealPermGame_randomFunctionGame_le [Nonempty G]
    {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (idealPermGame program) (randomFunctionGame program) : ℝ) ≤
      (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
  rw [Game.coe_advantage]
  dsimp only [Game.succProbability, idealPermGame, randomFunctionGame]
  simp only [ENNReal.coe_toNNReal_eq_toReal, Probability.PMF.monad_bind_eq_bind]
  have h := RandomPermutation.abs_sub_uniformPerm_uniformFunc_le hQ PMF.pure true
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_pure] at h
  exact h.trans_eq (by rw [Fintype.card_prod, Nat.cast_mul, mul_inv, sq])

end IdealBlockGames

section ThreeRoundHelpers

variable {G : Type} [DecidableEq G]

/-- Deduplicate queries of an adaptive program by caching the first answer to each query in an
association list. -/
private def dedup {α : Type} (program : OracleComp (fun _ : G × G => G × G) α) :
    OracleComp (fun _ : G × G => G × G) (α × List ((G × G) × (G × G))) :=
  (OracleComp.interpret (memoize OracleComp.query) program).run []

private theorem map_fst_interpret_dedup_pure {α : Type} (F : G × G → G × G)
    (program : OracleComp (fun _ : G × G => G × G) α) :
    (OracleComp.interpret (fun p => PMF.pure (F p)) (dedup program)).map Prod.fst =
      OracleComp.interpret (fun p => PMF.pure (F p)) program := by
  suffices ∀ (cache : List ((G × G) × (G × G))),
      (∀ p r, cache.lookup p = some r → r = F p) →
      (OracleComp.interpret (fun p => PMF.pure (F p))
        ((OracleComp.interpret (memoize OracleComp.query) program).run cache)).map Prod.fst =
        OracleComp.interpret (fun p => PMF.pure (F p)) program from
    this [] fun _ _ h => by simp at h
  induction program using OracleComp.induction with
  | pure a =>
    intro _ _
    simp [interp_norm, pmf_norm]
  | query_bind p cont ih =>
    intro cache hcache
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, pmf_norm]
    dsimp only [StateT.run]
    cases h : cache.lookup p with
    | some r =>
      rw [memoize_of_some _ _ _ _ h, hcache p r h]
      simp only [interp_norm, pmf_norm]
      exact ih (F p) cache hcache
    | none =>
      rw [memoize_of_none _ _ _ h]
      simp only [interp_norm, pmf_norm]
      refine ih (F p) ((p, F p) :: cache) fun q r hq => ?_
      by_cases hqp : q = p
      · subst hqp
        simpa using hq.symm
      · exact hcache q r (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqp] using hq)

/-- Round-2 intermediate collision predicate `v = vw.1` over a cache of `(plaintext, ciphertext)`
pairs. -/
private def hasVCollision (qc : List ((G × G) × (G × G))) : Bool :=
  hasColl (fun (_, (v, _)) => v) qc

/-- Every cache produced by `memoize` from `qc` on an `n`-query-bounded program has pairwise
distinct keys and length at most `qc.length + n`. -/
private theorem memoize_pairwise_and_length_le {α : Type}
    (distribution : G × G → PMF (G × G))
    {program : OracleComp (fun _ : G × G => G × G) α} {n : ℕ}
    (hn : OracleComp.IsQueryBounded program n)
    {qc : List ((G × G) × (G × G))} (hpair : qc.Pairwise (fun a b => a.1 ≠ b.1))
    {result : α} {qc' : List ((G × G) × (G × G))}
    (hmem : (result, qc') ∈
      ((OracleComp.interpret (memoize distribution) program).run qc).support) :
    qc'.Pairwise (fun a b => a.1 ≠ b.1) ∧ qc'.length ≤ qc.length + n := by
  induction hn generalizing qc with
  | pure a n =>
    simp only [interp_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2.symm ▸ ⟨hpair, Nat.le_add_right _ _⟩
  | liftBind p cont n _ ih =>
    simp only [interp_norm, pmf_norm, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨r, qc₁⟩, hstep, hcont⟩ := hmem
    have hmem' := (RandomOracle.mem_support_memoize_iff _ _ _ (r, qc₁)).mp hstep
    dsimp only at hmem' hcont
    rcases hmem' with ⟨_, rfl⟩ | ⟨hlookup, _, rfl⟩
    · obtain ⟨hp', hlen'⟩ := ih r hpair hcont
      exact ⟨hp', hlen'.trans (by omega)⟩
    · have hpair₁ : ((p, r) :: qc).Pairwise (fun a b => a.1 ≠ b.1) :=
        List.pairwise_cons.mpr
          ⟨fun e he => (RandomPermutation.lookup_eq_none_iff.mp hlookup e he).symm, hpair⟩
      obtain ⟨hp', hlen'⟩ := ih r hpair₁ hcont
      rw [List.length_cons] at hlen'
      exact ⟨hp', by omega⟩

/-- Over `n` queries from a cache `qc` with `hasVCollision qc = false`, the probability that
`memoize (fun _ => PMF.uniformOfFintype (G × G))` produces a `V`-collision is at most
`(n * qc.length + n.choose 2) * |G|⁻¹`. -/
private theorem toOuterMeasure_hasVCollision_le [Fintype G] [Nonempty G] {α : Type}
    {program : OracleComp (fun _ : G × G => G × G) α} {n : ℕ}
    (hn : OracleComp.IsQueryBounded program n)
    {qc : List ((G × G) × (G × G))} (hqc : hasVCollision qc = false) :
    ((OracleComp.interpret (memoize (fun _ : G × G => PMF.uniformOfFintype (G × G)))
      program).run qc).toOuterMeasure {x | hasVCollision x.2 = true} ≤
      (n * qc.length + n.choose 2 : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  refine OracleComp.toOuterMeasure_bad_choose_two_le
    (bad := fun s : List ((G × G) × (G × G)) => hasVCollision s = true)
    List.length (Fintype.card G : ℝ≥0∞)⁻¹
    (fun p s hs => ?_) (fun p s _ y hy _ => ?_) hn (Bool.eq_false_iff.mp hqc)
  · -- Per-query collision probability: cache hits add `0`, misses collide with `≤ |s| / |G|`.
    have hs' : hasVCollision s = false := Bool.eq_false_iff.mpr hs
    cases hlookup : s.lookup p with
    | some r => simp [memoize_of_some _ _ _ _ hlookup, PMF.toOuterMeasure_pure_apply, hs']
    | none =>
      have hpt (k : G) :
          (PMF.uniformOfFintype (G × G)).toOuterMeasure {vw : G × G | vw.1 = k} ≤
            (Fintype.card G : ℝ≥0∞)⁻¹ := by
        change (PMF.uniformOfFintype (G × G)).toOuterMeasure (Prod.fst ⁻¹' {k}) ≤ _
        rw [← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_prod_map_fst,
          PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      rw [memoize_of_none _ _ _ hlookup]
      change ((PMF.uniformOfFintype (G × G)).map fun vw => (vw, (p, vw) :: s)).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      have hset : (fun vw : G × G => (vw, (p, vw) :: s)) ⁻¹' {x | hasVCollision x.2 = true} =
          {vw : G × G | vw.1 ∈ s.map fun e => e.2.1} := by
        ext ⟨v, w⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hasVCollision, hasColl, List.mem_map]
        rw [← hasVCollision, hs']
        simp only [Bool.false_or, List.any_eq_true, decide_eq_true_eq]
        exact exists_congr fun e => and_congr_right fun _ => eq_comm
      rw [hset]
      simpa only [List.length_map] using
        Probability.PMF.toOuterMeasure_mem_list_le (PMF.uniformOfFintype (G × G)) Prod.fst hpt
          (s.map fun e => e.2.1)
  · -- Each step increases the cache length by at most one.
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ y).mp hy with ⟨_, heq⟩ | ⟨_, _, heq⟩
    · exact heq ▸ Nat.le_succ _
    · rw [heq, List.length_cons]

end ThreeRoundHelpers

section LubyRackoff3

variable {K₁ G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- The 3-round Feistel game with a fixed first round function `f₁` and independent uniform random
second and third round functions `f₂, f₃ : G → G`. -/
noncomputable def feistel3FixedGame (f₁ : G → G)
    (program : OracleComp (fun _ : G × G => G × G) Bool) : Game := do
  let f₂ ← PMF.uniformOfFintype (G → G)
  let f₃ ← PMF.uniformOfFintype (G → G)
  OracleComp.interpret (fun p => PMF.pure (feistel3 f₁ f₂ f₃ p)) program

/-- The 3-round Feistel game where the first round function is drawn from a keyed hash family
`(seed₁, h₁)` and the second and third round functions are independent uniform random functions. -/
noncomputable def feistel3HashIdealGame (seed₁ : PMF K₁) (h₁ : K₁ → G → G)
    (program : OracleComp (fun _ : G × G => G × G) Bool) : Game := do
  let k₁ ← seed₁
  feistel3FixedGame (h₁ k₁) program

/-- The 3-round Feistel game with three independent uniform random round functions
`f₁, f₂, f₃ : G → G`. -/
noncomputable def feistel3RandomRoundsGame
    (program : OracleComp (fun _ : G × G => G × G) Bool) : Game := do
  let f₁ ← PMF.uniformOfFintype (G → G)
  feistel3FixedGame f₁ program

/-- Reference lazy uniform-random-function execution returning `(output, cache)`. -/
private noncomputable def lazyUniformRun
    (program : OracleComp (fun _ : G × G => G × G) Bool) :
    PMF (Bool × List ((G × G) × (G × G))) :=
  (OracleComp.interpret (memoize fun _ : G × G => PMF.uniformOfFintype (G × G)) program).run []

private theorem feistel3FixedGame_and_randomFunctionGame_le (f₁ : G → G)
    (program : OracleComp (fun _ : G × G => G × G) Bool) (b : Bool) :
    feistel3FixedGame f₁ program b ≤
        randomFunctionGame program b +
          (lazyUniformRun program).toOuterMeasure
            {x | (hasUCollision f₁ x.2 || hasVCollision x.2) = true} ∧
      randomFunctionGame program b ≤
        feistel3FixedGame f₁ program b +
          (lazyUniformRun program).toOuterMeasure
            {x | (hasUCollision f₁ x.2 || hasVCollision x.2) = true} := by
  let params (p : G × G) : TwoStepParams G :=
    ⟨false, p.1 + f₁ p.2, Equiv.addLeft p.2, Equiv.addLeft (p.1 + f₁ p.2), Equiv.refl (G × G)⟩
  -- Identify `randomFunctionGame` with the output marginal of `lazyUniformRun`.
  have hrand : randomFunctionGame program = (lazyUniformRun program).map Prod.fst := by
    have hm := RandomOracle.interpret_eq_memoize
      (fun _ : G × G => PMF.uniformOfFintype (G × G)) program
    rwa [Probability.PMF.pi_uniformOfFintype] at hm
  rw [hrand]
  refine apply_le_both_of_twoStep params (fun ((l, r), _) => l + f₁ r) (fun (_, (v, _)) => v)
    (memoize OracleComp.query) (memoize fun _ : G × G => PMF.uniformOfFintype (G × G)) program
    (fun f₂ f₃ => OracleComp.interpret (fun p => PMF.pure (feistel3 f₁ f₂ f₃ p)) program)
    (fun table => ?_) (fun p qc k₁ k₂ st hst hk => ?_) b
  · -- Each `params p` query evaluates `feistel3 f₁ f₂ f₃ p` on the split inner table.
    have hstep :
        (fun p => OracleComp.interpret (fun x => PMF.pure (table x)) (params p).query) =
        (fun p => PMF.pure (feistel3 f₁ (fun u => table (false, u))
          (fun v => table (true, v)) p)) := by
      funext p
      simp [params, TwoStepParams.query, feistel3_apply, add_assoc]
    exact hstep ▸ map_fst_interpret_dedup_pure _ program
  · -- Match cache hits directly and couple misses via `twoStep_miss_bind`.
    cases h : qc.lookup p with
    | some r =>
      simpa only [memoize_of_some _ _ _ _ h, interp_norm, pmf_norm] using hk r qc st hst
    | none =>
      rw [memoize_of_none _ _ _ h, memoize_of_none _ _ _ h]
      simp only [interp_norm, pmf_norm]
      exact twoStep_miss_bind hst (fun vw => (p, vw)) (fun _ => rfl) (fun _ => rfl) k₁ k₂ hk

/-- Bound on the expected bad-event probability averaged over `k₁ ← seed₁`. -/
private theorem tsum_seed_toOuterMeasure_hasCollision_le {seed₁ : PMF K₁} {h₁ : K₁ → G → G}
    {ε : ℝ≥0∞} (hh₁ : IsDeltaUniversalHash seed₁ h₁ ε)
    {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (∑' k₁, seed₁ k₁ *
      (lazyUniformRun program).toOuterMeasure
        {x | (hasUCollision (h₁ k₁) x.2 || hasVCollision x.2) = true}) ≤
      Q.choose 2 * ε + Q.choose 2 * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  refine (Probability.PMF.tsum_mul_mono_support seed₁ fun k₁ _ =>
    (MeasureTheory.measure_mono (μ := (lazyUniformRun program).toOuterMeasure)
      (t := {x | hasUCollision (h₁ k₁) x.2 = true} ∪ {x | hasVCollision x.2 = true})
      fun _ hx => (Bool.or_eq_true _ _).mp hx).trans
      (MeasureTheory.measure_union_le _ _)).trans ?_
  simp only [mul_add, tsum_add]
  refine add_le_add ?_ ?_
  · -- Average Round-1 `u`-collisions over `k₁ ← seed₁` via Fubini and Δ-universality.
    simpa only [hasUCollision, true_and] using
      tsum_toOuterMeasure_hasColl_delta_le hh₁ Prod.fst (lazyUniformRun program) Prod.snd
        (fun _ => True) Q fun x hx _ => by
          simpa only [List.length_nil, zero_add] using
            memoize_pairwise_and_length_le _ hQ List.Pairwise.nil hx
  · -- Round-2 `v`-collisions do not depend on `k₁`.
    rw [Probability.PMF.tsum_mul_const]
    simpa only [lazyUniformRun, List.length_nil, mul_zero, zero_add] using
      toOuterMeasure_hasVCollision_le hQ (qc := []) rfl

/-- **Information-theoretic 3-round Feistel bound in `ℝ≥0∞` (with Δ-universal Round 1)**: for any
adaptive program making at most `Q` queries, `feistel3HashIdealGame` accepts with probability at
most `randomFunctionGame` plus `Q.choose 2 * ε + Q.choose 2 * |G|⁻¹`. -/
theorem feistel3HashIdealGame_apply_le {seed₁ : PMF K₁} {h₁ : K₁ → G → G} {ε : ℝ≥0∞}
    (hh₁ : IsDeltaUniversalHash seed₁ h₁ ε)
    {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) (b : Bool) :
    feistel3HashIdealGame seed₁ h₁ program b ≤
      randomFunctionGame program b +
        (Q.choose 2 * ε + Q.choose 2 * (Fintype.card G : ℝ≥0∞)⁻¹) := by
  rw [feistel3HashIdealGame, Probability.PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine (Probability.PMF.tsum_mul_mono_support seed₁ fun k₁ _ =>
    (feistel3FixedGame_and_randomFunctionGame_le (h₁ k₁) program b).1).trans ?_
  simp only [mul_add, tsum_add, Probability.PMF.tsum_mul_const]
  exact add_le_add le_rfl (tsum_seed_toOuterMeasure_hasCollision_le hh₁ hQ)

/-- Reverse inequality for the 3-round Luby–Rackoff bound with Δ-universal Round 1:
`randomFunctionGame` accept probability is bounded by `feistel3HashIdealGame` plus the collision
term. -/
theorem randomFunctionGame_apply_le_feistel3HashIdealGame {seed₁ : PMF K₁} {h₁ : K₁ → G → G}
    {ε : ℝ≥0∞} (hh₁ : IsDeltaUniversalHash seed₁ h₁ ε)
    {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) (b : Bool) :
    randomFunctionGame program b ≤
      feistel3HashIdealGame seed₁ h₁ program b +
        (Q.choose 2 * ε + Q.choose 2 * (Fintype.card G : ℝ≥0∞)⁻¹) := by
  rw [← Probability.PMF.tsum_mul_const seed₁ (randomFunctionGame program b),
    feistel3HashIdealGame, Probability.PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine (Probability.PMF.tsum_mul_mono_support seed₁ fun k₁ _ =>
    (feistel3FixedGame_and_randomFunctionGame_le (h₁ k₁) program b).2).trans ?_
  simp only [mul_add, tsum_add]
  exact add_le_add le_rfl (tsum_seed_toOuterMeasure_hasCollision_le hh₁ hQ)

/-- **Information-theoretic 3-round Feistel bound with Δ-universal Round 1** ([BonehShoup2023],
Section 4.5 and Exercise 7.8 (p. 279); [LubyRackoff1988]): when Round 1 is drawn from an
`ε`-almost-Δ-universal hash family and Rounds 2 and 3 are independent uniform random functions on
`G`, any `Q`-query adaptive adversary has distinguishing advantage against a uniform random
function on `G × G` at most `Q.choose 2 * ε.toReal + Q.choose 2 / |G|`. -/
theorem advantage_feistel3HashIdealGame_randomFunctionGame_le
    {seed₁ : PMF K₁} {h₁ : K₁ → G → G} {ε : ℝ≥0∞} (hh₁ : IsDeltaUniversalHash seed₁ h₁ ε)
    (hε : ε ≠ ⊤) {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel3HashIdealGame seed₁ h₁ program)
      (randomFunctionGame program) : ℝ) ≤
      (Q.choose 2 : ℝ) * ε.toReal + (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ := by
  ennreal_to_real using Game.advantage_le_of_apply_le (by finiteness)
    (feistel3HashIdealGame_apply_le hh₁ hQ true)
    (randomFunctionGame_apply_le_feistel3HashIdealGame hh₁ hQ true)

/-- **Information-theoretic 3-round random-round Luby–Rackoff bound** (information-theoretic core
of [BonehShoup2023], Section 4.5, Theorem 4.9; [LubyRackoff1988]): three Feistel rounds with
independent uniform random round functions on `G` are indistinguishable from a uniform random
function on `G × G` up to `2 * Q.choose 2 / |G| = Q * (Q - 1) / |G|` for any `Q`-query adaptive
adversary. -/
theorem advantage_feistel3RandomRoundsGame_randomFunctionGame_le
    {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel3RandomRoundsGame program)
      (randomFunctionGame program) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ := by
  have hcard : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := advantage_feistel3HashIdealGame_randomFunctionGame_le
    (isDeltaUniversalHash_uniformOfFintype (X := G) (G := G)) (ENNReal.inv_ne_top.mpr hcard) hQ
  simp only [feistel3HashIdealGame, id_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  change (Game.advantage (feistel3RandomRoundsGame program)
    (randomFunctionGame program) : ℝ) ≤ _ at h
  linarith [h]

/-- **3-round Luby–Rackoff PRP bound with Δ-universal Round 1**: against a uniform random
permutation on `G × G` (`idealPermGame`), the distinguishing advantage of a `Q`-query adversary is
at most `Q.choose 2 * ε.toReal + Q.choose 2 / |G| + Q.choose 2 / |G| ^ 2`. -/
theorem advantage_feistel3HashIdealGame_idealPermGame_le
    {seed₁ : PMF K₁} {h₁ : K₁ → G → G} {ε : ℝ≥0∞} (hh₁ : IsDeltaUniversalHash seed₁ h₁ ε)
    (hε : ε ≠ ⊤) {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel3HashIdealGame seed₁ h₁ program)
      (idealPermGame program) : ℝ) ≤
      (Q.choose 2 : ℝ) * ε.toReal + (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
        (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
  game_trans using [advantage_feistel3HashIdealGame_randomFunctionGame_le hh₁ hε hQ,
    advantage_idealPermGame_randomFunctionGame_le hQ]

/-- **Classical 3-round Luby–Rackoff PRP bound**: three Feistel rounds with independent uniform
random round functions on `G` are indistinguishable from a uniform random permutation on `G × G`
(`idealPermGame`) up to `2 * Q.choose 2 / |G| + Q.choose 2 / |G| ^ 2`. -/
theorem advantage_feistel3RandomRoundsGame_idealPermGame_le
    {program : OracleComp (fun _ : G × G => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel3RandomRoundsGame program)
      (idealPermGame program) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
        (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
  game_trans using [advantage_feistel3RandomRoundsGame_randomFunctionGame_le hQ,
    advantage_idealPermGame_randomFunctionGame_le hQ]

/-- Concrete instantiation of the information-theoretic 3-round Feistel bound on `BitString n`
(block size `2n`): the information-theoretic collision error is at most `2 * Q.choose 2 / 2 ^ n`. -/
theorem advantage_feistel3RandomRoundsGame_bitString_le (n : ℕ)
    {program : OracleComp (fun _ : BitString n × BitString n => BitString n × BitString n) Bool}
    {Q : ℕ} (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel3RandomRoundsGame program)
      (randomFunctionGame program) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat] using
    advantage_feistel3RandomRoundsGame_randomFunctionGame_le hQ

end LubyRackoff3

end Cslib.Crypto.LubyRackoff
