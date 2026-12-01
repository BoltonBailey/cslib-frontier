/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Finset.Card

/-!
# Static hiding and fixed-target preimage bounds for ideal-permutation commitments

A `PermCommitmentSpec` models committing to a message `m : Msg` with random opening `r : Opening`
by encoding `(m, r)` injectively into `State`, applying a uniformly random permutation
`π : Equiv.Perm State`, and projecting `stateEquiv (π (encode m r))` to its `Digest` component while
discarding `Tail`.

In the bidirectional ideal-permutation model (`PermOracleSpec State`, granting both forward `π` and
inverse `π⁻¹` queries), this module formalizes two information-theoretic security bounds:

1. **Static hiding (`permComHidingWorld`, `permComHiding_advantage_le`)**: for fixed messages
   `m₀, m₁` chosen in advance of any permutation queries, any `Q`-query adversary `A` distinguishes
   the commitment distributions with advantage at most `2 * Q * (|Opening|⁻¹ + |Tail|⁻¹)`.
2. **Fixed-target preimage resistance (`permComTargetPreimageGame`,
   `permComTargetPreimage_succProbability_le`)**: for a fixed target digest `cStar` and valid input
   set `Valid : Finset State` chosen in advance, any adversary making at most `Q_fwd` forward
   queries and `Q_inv` inverse queries outputs `x ∈ Valid` with `(stateEquiv (π x)).1 = cStar`
   with probability at most `((Q_fwd + 1) * |Tail| + Q_inv * |Valid|) / (|State| - (Q_fwd +
   Q_inv + 1))`.

## Scope and gaps

* **Static hiding only**: `permComHiding_advantage_le` universally quantifies `m₀, m₁` before `π`
  is sampled or queried; it does not formalize adaptive message choice after seeing `π` queries.
* **Target-preimage resistance, not collision binding**: `permComTargetPreimageGame` fixes one
  target `cStar` before `π` is sampled and asks for a single `x ∈ Valid` hitting `cStar`. It does
  not formalize commitment collision binding (producing two distinct valid openings `(m₀, r₀)` and
  `(m₁, r₁)` sharing a digest), whose classical difficulty is capped near `|Digest| ^ (1 / 2)` by
  birthday collisions regardless of `Valid.card`.
* **Ideal permutation only**: no concrete permutation (such as Keccak-p) or PPT resource model is
  assumed or certified here.

## Main definitions

* `Cslib.Crypto.Protocols.Commitment.IdealPerm.PermCommitmentSpec`: commitment encoding into
  `State` and output decomposition `State ≃ Digest × Tail`.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComHidingWorld`: bidirectional ideal-permutation
  hiding experiment for a fixed message.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permFwdCost`,
  `Cslib.Crypto.Protocols.Commitment.IdealPerm.permInvCost`: forward and inverse query counters on
  `PermQuery State`.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComTargetPreimageGame`: fixed-target preimage
  experiment on `Valid ⊆ State`.

## Main results

* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComHiding_advantage_le`: static hiding bound
  `2 * Q * (|Opening|⁻¹ + |Tail|⁻¹)`.
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.permComTargetPreimage_succProbability_le`:
  fixed-target preimage bound
  `((Q_fwd + 1) * |Tail| + Q_inv * |Valid|) / (|State| - (Q_fwd + Q_inv + 1))`.
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.IdealPerm

open Probability OracleComp RandomPermutation
open scoped ENNReal NNReal BigOperators

/-- Finite ideal-permutation commitment specification: messages `Msg` and random openings `Opening`
encode into `State`, and applying `π : Equiv.Perm State` followed by `(stateEquiv ·).1` outputs
`Digest` while discarding `Tail`. -/
structure PermCommitmentSpec (Msg Opening Digest Tail State : Type) where
  /-- Decomposition of the permutation output state into `(Digest, Tail)`. -/
  stateEquiv : State ≃ Digest × Tail
  /-- Deterministic input state encoding `encode m r ∈ State`, injective in `r` for fixed `m`. -/
  encode : Msg → Opening → State
  /-- Distinct openings map to distinct permutation states for each fixed message. -/
  encode_inj : ∀ m, Function.Injective (encode m)

section PermHiding

variable {Msg Opening Digest Tail State : Type}
variable [Fintype Opening] [Nonempty Opening] [Fintype Tail] [Nonempty Tail]
variable [Fintype State] [DecidableEq State] [Nonempty State]

/-- Bidirectional ideal-permutation hiding world for fixed message `m`: draws a uniformly random
permutation `π` and opening `r`, reveals `c* = (stateEquiv (π (encode m r))).1`, and runs `A c*`
with forward and inverse query access to `π`. -/
@[expose] noncomputable def permComHidingWorld
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m : Msg)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let r ← PMF.uniformOfFintype Opening
  let cStar := (spec.stateEquiv (π (spec.encode m r))).1
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) (A cStar)

private noncomputable def permComHidingIdeal
    (spec : PermCommitmentSpec Msg Opening Digest Tail State)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let yStar ← PMF.uniformOfFintype State
  let cStar := (spec.stateEquiv yStar).1
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) (A cStar)

omit [Fintype Tail] [Nonempty Tail] in
private theorem permComHidingWorld_eq_swap
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m : Msg)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) :
    permComHidingWorld spec m A =
      ((PMF.uniformOfFintype Opening).bind fun r =>
        (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
          (PMF.uniformOfFintype State).bind fun yStar =>
            let σ := Equiv.swap (π (spec.encode m r)) yStar * π
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm σ q)))
              (A (spec.stateEquiv yStar).1)) := by
  simp only [permComHidingWorld, Probability.PMF.monad_bind_eq_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  conv_lhs =>
    rw [← uniformPerm_swap_eq_uniform (α := State) (spec.encode m r), PMF.bind_bind]
  refine congrArg _ (funext fun π => ?_)
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  refine congrArg _ (funext fun yStar => ?_)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private abbrev PermTraceM (State : Type) := StateM (List (PermQuery State))

private def detPermStep (π : Equiv.Perm State) (q : PermQuery State) :
    PermTraceM State (PermOracleSpec State q) :=
  fun qs => (evalPerm π q, q :: qs)

private def detPermRun (π : Equiv.Perm State) {β : Type}
    (p : OracleComp (PermOracleSpec State) β) (qs : List (PermQuery State)) :
    β × List (PermQuery State) :=
  (OracleComp.interpret (detPermStep π) p).run qs

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private theorem detPermRun_bind_query (π : Equiv.Perm State) {β : Type} (q : PermQuery State)
    (cont : PermOracleSpec State q → OracleComp (PermOracleSpec State) β)
    (qs : List (PermQuery State)) :
    detPermRun π (PFunctor.FreeM.bind (OracleComp.query q) cont) qs =
      detPermRun π (cont (evalPerm π q)) (q :: qs) := by
  change (OracleComp.interpret (detPermStep π) (OracleComp.query q >>= cont)).run qs = _
  rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  rfl

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private theorem mem_detPermRun_of_mem (π : Equiv.Perm State) {β : Type} :
    ∀ (p : OracleComp (PermOracleSpec State) β) (qs : List (PermQuery State))
      {q : PermQuery State}, q ∈ qs → q ∈ (detPermRun π p qs).2 := by
  intro p
  induction p using OracleComp.induction with
  | pure _ =>
    intro qs q hq
    exact hq
  | query_bind q' cont ih =>
    intro qs q hq
    rw [detPermRun_bind_query]
    exact ih (evalPerm π q') (q' :: qs) (List.mem_cons_of_mem _ hq)

omit [Fintype State] [DecidableEq State] [Nonempty State] in
private theorem length_detPermRun_le (π : Equiv.Perm State) {β : Type}
    (p : OracleComp (PermOracleSpec State) β) {Q : ℕ} (hQ : p.IsQueryBounded Q) :
    ∀ qs, (detPermRun π p qs).2.length ≤ qs.length + Q := by
  induction hQ with
  | pure a n =>
    intro qs
    change (a, qs).2.length ≤ qs.length + n
    simp
  | liftBind q cont n _ ih =>
    intro qs
    change (detPermRun π (PFunctor.FreeM.bind (OracleComp.query q) cont) qs).2.length ≤ _
    rw [detPermRun_bind_query]
    have hsub := ih (evalPerm π q) (q :: qs)
    simp only [List.length_cons] at hsub
    omega

private def badPermQuery (π : Equiv.Perm State) (xStar yStar : State) :
    PermQuery State → Bool
  | .forward x => decide (x = xStar ∨ π x = yStar)
  | .inverse y => decide (y = π xStar ∨ y = yStar)

omit [Fintype State] [Nonempty State] in
private theorem evalPerm_swap_eq_of_not_bad (π : Equiv.Perm State) (xStar yStar : State)
    (q : PermQuery State) (hbad : badPermQuery π xStar yStar q = false) :
    evalPerm (Equiv.swap (π xStar) yStar * π) q = evalPerm π q := by
  cases q with
  | forward x =>
    simp only [badPermQuery, decide_eq_false_iff_not, not_or] at hbad
    simp only [evalPerm_forward, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hbad.1 (π.injective h)) hbad.2
  | inverse y =>
    simp only [badPermQuery, decide_eq_false_iff_not, not_or] at hbad
    rw [evalPerm_inverse, evalPerm_inverse]
    conv_lhs =>
      rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hbad.1 hbad.2]

omit [Fintype State] [Nonempty State] in
private theorem interpret_swap_eq_of_forall_not_bad (π : Equiv.Perm State) (xStar yStar : State)
    {β : Type} :
    ∀ (p : OracleComp (PermOracleSpec State) β) (qs : List (PermQuery State)),
      (∀ q ∈ (detPermRun π p qs).2, badPermQuery π xStar yStar q = false) →
      OracleComp.interpret (fun q => PMF.pure (evalPerm (Equiv.swap (π xStar) yStar * π) q)) p =
        OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) p
  | .pure _, _, _ => rfl
  | .liftBind q cont, qs, hall => by
    have hall' : ∀ q' ∈ (detPermRun π (cont (evalPerm π q)) (q :: qs)).2,
        badPermQuery π xStar yStar q' = false := by
      intro q' hq'
      exact hall q' (by
        change q' ∈ (detPermRun π (PFunctor.FreeM.bind (OracleComp.query q) cont) qs).2
        rw [detPermRun_bind_query]
        exact hq')
    have hq : badPermQuery π xStar yStar q = false :=
      hall' q (mem_detPermRun_of_mem π (cont (evalPerm π q)) (q :: qs) List.mem_cons_self)
    have hev := evalPerm_swap_eq_of_not_bad π xStar yStar q hq
    have ih := interpret_swap_eq_of_forall_not_bad π xStar yStar (cont (evalPerm π q)) (q :: qs)
      hall'
    change (PMF.pure (evalPerm (Equiv.swap (π xStar) yStar * π) q)).bind
      (fun a => OracleComp.interpret _ (cont a)) =
      (PMF.pure (evalPerm π q)).bind (fun a => OracleComp.interpret _ (cont a))
    rw [PMF.pure_bind, PMF.pure_bind, hev]
    exact ih

omit [Fintype State] [Nonempty State] in
private theorem badPermQuery_prob_le
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m : Msg)
    (π : Equiv.Perm State) (cStar : Digest) (q : PermQuery State) :
    ((PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure
      {rz | badPermQuery π (spec.encode m rz.1)
        (spec.stateEquiv.symm (cStar, rz.2)) q = true}) ≤
      (Fintype.card Opening : ℝ≥0∞)⁻¹ + (Fintype.card Tail : ℝ≥0∞)⁻¹ := by
  have hr_singleton (x₀ : State) :
      (PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure
        {rz | spec.encode m rz.1 = x₀} ≤ (Fintype.card Opening : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure
      (Prod.fst ⁻¹' {r : Opening | spec.encode m r = x₀}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_prod_map_fst]
    exact Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton
      fun _ ha _ hb => spec.encode_inj m (ha.trans hb.symm)
  have hz_singleton (y₀ : State) :
      (PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure
        {rz | spec.stateEquiv.symm (cStar, rz.2) = y₀} ≤ (Fintype.card Tail : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure
      (Prod.snd ⁻¹' {z : Tail | spec.stateEquiv.symm (cStar, z) = y₀}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_prod_map_snd]
    exact Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton
      fun _ ha _ hb => (Prod.mk.inj (spec.stateEquiv.symm.injective (ha.trans hb.symm))).2
  cases q with
  | forward x =>
    have hsplit : {rz : Opening × Tail | badPermQuery π (spec.encode m rz.1)
        (spec.stateEquiv.symm (cStar, rz.2)) (.forward x) = true} =
        {rz | spec.encode m rz.1 = x} ∪
          {rz | spec.stateEquiv.symm (cStar, rz.2) = π x} := by
      ext rz
      simp only [Set.mem_ofPred_eq, Set.mem_union, badPermQuery, Bool.decide_or, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor <;> rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm;
        exact Or.inl h.symm; exact Or.inr h.symm]
    rw [hsplit]
    exact (MeasureTheory.measure_union_le _ _).trans
      (add_le_add (hr_singleton x) (hz_singleton (π x)))
  | inverse y =>
    have hsplit : {rz : Opening × Tail | badPermQuery π (spec.encode m rz.1)
        (spec.stateEquiv.symm (cStar, rz.2)) (.inverse y) = true} =
        {rz | spec.encode m rz.1 = π.symm y} ∪
          {rz | spec.stateEquiv.symm (cStar, rz.2) = y} := by
      ext rz
      simp only [Set.mem_ofPred_eq, Set.mem_union, badPermQuery, Bool.decide_or, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor <;> rintro (h | h)
      · exact Or.inl (by rw [Equiv.eq_symm_apply]; exact h.symm)
      · exact Or.inr h.symm
      · exact Or.inl (by rw [eq_comm, ← Equiv.eq_symm_apply]; exact h)
      · exact Or.inr h.symm
    rw [hsplit]
    exact (MeasureTheory.measure_union_le _ _).trans
      (add_le_add (hr_singleton (π.symm y)) (hz_singleton y))

private theorem permComHidingWorld_closeTo_ideal
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m : Msg)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) {Q : ℕ}
    (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Probability.CloseTo (permComHidingWorld spec m A) (permComHidingIdeal spec A)
      ((Q : ℝ≥0∞) * ((Fintype.card Opening : ℝ≥0∞)⁻¹ + (Fintype.card Tail : ℝ≥0∞)⁻¹)) := by
  have : Nonempty Digest := ⟨(spec.stateEquiv (Classical.arbitrary State)).1⟩
  have : Finite Digest := Finite.of_injective
    (fun d : Digest => spec.stateEquiv.symm (d, Classical.arbitrary Tail))
    fun _ _ h => (Prod.mk.inj (spec.stateEquiv.symm.injective h)).1
  let : Fintype Digest := Fintype.ofFinite Digest
  have hy_split :
      PMF.uniformOfFintype State =
        (PMF.uniformOfFintype (Digest × Tail)).map spec.stateEquiv.symm := by
    rw [Probability.PMF.uniformOfFintype_map_equiv spec.stateEquiv.symm]
  have hideal_eq :
      permComHidingIdeal spec A =
        ((PMF.uniformOfFintype Digest).bind fun cStar =>
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
            (ProbOracleComp.coinLaw (A cStar)).bind fun ω =>
              (PMF.uniformOfFintype (Opening × Tail)).bind fun _ =>
                OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
                  (ProbOracleComp.fixCoins (A cStar) ω)) := by
    simp only [permComHidingIdeal, Probability.PMF.monad_bind_eq_bind, hy_split,
      ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun cStar => ?_)
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
      Equiv.apply_symm_apply, PMF.bind_const]
    refine congrArg _ (funext fun π => ?_)
    rw [← ProbOracleComp.bind_interpret_fixCoins (A cStar) (evalPerm π)]
  have hreal_eq :
      permComHidingWorld spec m A =
        ((PMF.uniformOfFintype Digest).bind fun cStar =>
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
            (ProbOracleComp.coinLaw (A cStar)).bind fun ω =>
              (PMF.uniformOfFintype (Opening × Tail)).bind fun rz =>
                let σ := Equiv.swap (π (spec.encode m rz.1))
                  (spec.stateEquiv.symm (cStar, rz.2)) * π
                OracleComp.interpret (fun q => PMF.pure (evalPerm σ q))
                  (ProbOracleComp.fixCoins (A cStar) ω)) := by
    rw [permComHidingWorld_eq_swap]
    conv_lhs =>
      enter [2, r, 2, π]
      rw [hy_split, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    conv_lhs =>
      enter [2, π]
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun cStar => ?_)
    refine congrArg _ (funext fun π => ?_)
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
      Equiv.apply_symm_apply]
    conv_lhs =>
      enter [2, r, 2, z]
      rw [← ProbOracleComp.bind_interpret_fixCoins (A cStar)]
    rw [PMF.bind_comm]
    conv_lhs =>
      enter [2, r]
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ω => ?_)
    rw [PMF.bind_comm, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  rw [hreal_eq, hideal_eq]
  refine Probability.CloseTo.bind_right _ fun cStar _ => ?_
  refine Probability.CloseTo.bind_right _ fun π _ => ?_
  refine Probability.CloseTo.bind_right _ fun ω _ => ?_
  let p := ProbOracleComp.fixCoins (A cStar) ω
  let qs := (detPermRun π p []).2
  let bad : Set (Opening × Tail) :=
    {rz | ∃ q ∈ qs, badPermQuery π (spec.encode m rz.1)
      (spec.stateEquiv.symm (cStar, rz.2)) q = true}
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (Opening × Tail))
    _ _ bad fun rz _ hnot => ?_).mono ?_
  · apply interpret_swap_eq_of_forall_not_bad π _ _ p []
    intro q hq
    by_contra htrue
    have ht : badPermQuery π (spec.encode m rz.1)
        (spec.stateEquiv.symm (cStar, rz.2)) q = true := Bool.eq_true_of_not_eq_false htrue
    exact hnot ⟨q, hq, ht⟩
  · have hq_len : qs.length ≤ Q := by
      have hfix := ProbOracleComp.isQueryBounded_fixCoins (hQ cStar) ω
      simpa [qs] using length_detPermRun_le π p hfix []
    have hbad_sub : bad ⊆ ⋃ q ∈ qs.toFinset,
        {rz | badPermQuery π (spec.encode m rz.1)
          (spec.stateEquiv.symm (cStar, rz.2)) q = true} := by
      rintro rz ⟨q, hq, htrue⟩
      exact Set.mem_iUnion₂.mpr ⟨q, List.mem_toFinset.mpr hq, htrue⟩
    calc (PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure bad
        ≤ ∑ q ∈ qs.toFinset, (PMF.uniformOfFintype (Opening × Tail)).toOuterMeasure
            {rz | badPermQuery π (spec.encode m rz.1)
              (spec.stateEquiv.symm (cStar, rz.2)) q = true} :=
          (MeasureTheory.measure_mono hbad_sub).trans
            (MeasureTheory.measure_biUnion_finset_le qs.toFinset _)
      _ ≤ ∑ _q ∈ qs.toFinset,
            ((Fintype.card Opening : ℝ≥0∞)⁻¹ + (Fintype.card Tail : ℝ≥0∞)⁻¹) :=
          Finset.sum_le_sum fun q _ => badPermQuery_prob_le spec m π cStar q
      _ = (qs.toFinset.card : ℝ≥0∞) *
            ((Fintype.card Opening : ℝ≥0∞)⁻¹ + (Fintype.card Tail : ℝ≥0∞)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ≥0∞) * ((Fintype.card Opening : ℝ≥0∞)⁻¹ + (Fintype.card Tail : ℝ≥0∞)⁻¹) := by
          gcongr
          exact qs.toFinset_card_le.trans hq_len

/-- Bidirectional ideal-permutation static hiding bound: any `Q`-query adaptive adversary making
forward and inverse queries to `π ← uniform (Equiv.Perm State)` has `Game.advantage` at most
`2 * Q * (|Opening|⁻¹ + |Tail|⁻¹)` between commitments to fixed messages `m₀` and `m₁`. -/
theorem permComHiding_advantage_le
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ m₁ : Msg)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) {Q : ℕ}
    (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld spec m₀ A) (permComHidingWorld spec m₁ A) ≤
      2 * (Q : ℝ≥0) * ((Fintype.card Opening : ℝ≥0)⁻¹ + (Fintype.card Tail : ℝ≥0)⁻¹) := by
  have h0 := permComHidingWorld_closeTo_ideal spec m₀ A hQ
  have h1 := permComHidingWorld_closeTo_ideal spec m₁ A hQ
  have hclose := h0.trans h1.symm
  rw [← two_mul] at hclose
  have hadv := (Game.closeTo_iff_coe_advantage_le).mp hclose
  refine ENNReal.coe_le_coe.mp ?_
  simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_ofNat,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_assoc] using hadv

end PermHiding

section PermTargetPreimage

variable {Digest Tail State : Type} [Fintype Tail] [DecidableEq Digest]
variable [Fintype State] [DecidableEq State] [Nonempty State]

/-- Query cost counting forward permutation queries. -/
@[expose] def permFwdCost (State : Type) : PermQuery State → ℕ
  | .forward _ => 1
  | .inverse _ => 0

/-- Query cost counting inverse permutation queries. -/
@[expose] def permInvCost (State : Type) : PermQuery State → ℕ
  | .forward _ => 0
  | .inverse _ => 1

/-- Fixed-target preimage game for commitment digest `cStar` and valid input set `Valid ⊆ State`:
draws `π ← uniform (Equiv.Perm State)`, runs `A` with bidirectional query access to `π`, and accepts
iff `A` outputs `x ∈ Valid` with `(stateEquiv (π x)).1 = cStar`. -/
@[expose] noncomputable def permComTargetPreimageGame
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (cStar : Digest)
    (A : ProbOracleComp (PermOracleSpec State) State) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let x ← OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A
  return decide (x ∈ Valid ∧ (stateEquiv (π x)).1 = cStar)

private def HasTargetHit (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (cStar : Digest) (cache : Cache State) : Prop :=
  ∃ e ∈ cache, e.1 ∈ Valid ∧ (stateEquiv e.2).1 = cStar

omit [DecidableEq State] [Nonempty State] in
private lemma card_digest_fiber (stateEquiv : State ≃ Digest × Tail) (cStar : Digest) :
    (Finset.univ.filter fun y : State => (stateEquiv y).1 = cStar).card = Fintype.card Tail := by
  classical
  have hset : Finset.univ.filter (fun y : State => (stateEquiv y).1 = cStar) =
      Finset.univ.image (fun z : Tail => stateEquiv.symm (cStar, z)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨(stateEquiv y).2, ?_⟩
      rw [← h, Prod.mk.eta, Equiv.symm_apply_apply]
    · rintro ⟨z, rfl⟩
      simp
  rw [hset, Finset.card_image_of_injective _ fun _ _ h => by
    simpa using congrArg stateEquiv h, Finset.card_univ]

omit [DecidableEq Digest] in
private theorem hasTargetHit_answer_prob_le (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) (cStar : Digest) {B : ℕ} {α : Type}
    (p : OracleComp (PermOracleSpec State) α) :
    ∀ (cache : Cache State) {q_f q_i : ℕ},
      IsCostBounded (permFwdCost State) p q_f →
      IsCostBounded (permInvCost State) p q_i →
      p.IsQueryBounded (B - cache.length) →
      IsPartialBijection cache →
      ¬ HasTargetHit stateEquiv Valid cStar cache →
      ((OracleComp.interpret answer p).run cache).toOuterMeasure
        {r | HasTargetHit stateEquiv Valid cStar r.2} ≤
        ((q_f : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
          (q_i : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) *
          ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction p using OracleComp.induction with
  | pure a =>
    intro cache q_f q_i _ _ _ _ hnot
    rw [OracleComp.interpret_pure, StateT.run_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply]
    simp [hnot]
  | query_bind q cont ih =>
    intro cache q_f q_i hqf hqi htot hpb hnot
    dsimp only [OracleComp.IsQueryBounded] at htot
    change IsCostBounded (permFwdCost State)
      (PFunctor.FreeM.liftBind (P := ⟨PermQuery State, PermOracleSpec State⟩) q cont) q_f at hqf
    change IsCostBounded (permInvCost State)
      (PFunctor.FreeM.liftBind (P := ⟨PermQuery State, PermOracleSpec State⟩) q cont) q_i at hqi
    change IsCostBounded (fun _ => 1)
      (PFunctor.FreeM.liftBind (P := ⟨PermQuery State, PermOracleSpec State⟩) q cont)
      (B - cache.length) at htot
    have hlt_len : cache.length < B := by
      rw [IsCostBounded.liftBind_iff] at htot
      omega
    rw [IsCostBounded.liftBind_iff] at hqf hqi htot
    change ((answer q cache).bind fun res =>
      (OracleComp.interpret answer (cont res.1)).run res.2).toOuterMeasure
      {r | HasTargetHit stateEquiv Valid cStar r.2} ≤ _
    cases hca : cachedAnswer cache q with
    | some a =>
      rw [answer_of_cachedAnswer_eq_some hca, PMF.pure_bind]
      exact ih a cache ((hqf.2 a).mono (Nat.sub_le _ _)) ((hqi.2 a).mono (Nat.sub_le _ _))
        ((htot.2 a).mono (by omega)) hpb hnot
    | none =>
      have hne := hpb.freshAnswers_nonempty hca
      rw [answer_of_cachedAnswer_eq_none hca hne, PMF.bind_map, Function.comp_def]
      let den : ℝ≥0∞ := ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹
      cases q with
      | forward x =>
        rcases q_f with _ | q_f'
        · simp [permFwdCost] at hqf
        have hstep_le :
            (PMF.uniformOfFinset (unusedRange cache) hne).toOuterMeasure
              {y | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} ≤
              (Fintype.card Tail : ℝ≥0∞) * den := by
          by_cases hx : x ∈ Valid
          · have hsub : (unusedRange cache).filter
                (fun y => HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)) ⊆
                Finset.univ.filter fun y : State => (stateEquiv y).1 = cStar := by
              intro y hy
              rw [Finset.mem_filter] at hy ⊢
              rcases hy.2 with ⟨e, he, hex, hec⟩
              rcases List.mem_cons.mp he with rfl | heold
              · exact ⟨Finset.mem_univ _, hec⟩
              · exact (hnot ⟨e, heold, hex, hec⟩).elim
            have hnum : ((unusedRange cache).filter
                (fun y => HasTargetHit stateEquiv Valid cStar ((x, y) :: cache))).card ≤
                Fintype.card Tail :=
              (Finset.card_le_card hsub).trans_eq (card_digest_fiber stateEquiv cStar)
            have hden : Fintype.card State - B ≤ (unusedRange cache).card :=
              (Nat.sub_le_sub_left hlt_len.le _).trans (card_unusedRange_ge cache)
            have hmeas := Probability.PMF.toOuterMeasure_uniformOfFinset
              (freshAnswers cache (.forward x)) hne
              {y | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)}
            dsimp only [freshAnswers] at hmeas
            rw [hmeas]
            exact mul_le_mul' (Nat.cast_le.mpr hnum)
              (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hden))
          · have hempty : {y : State | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} =
                ∅ := by
              ext y
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨e, he, hex, hec⟩
              rcases List.mem_cons.mp he with rfl | heold
              · exact hx hex
              · exact hnot ⟨e, heold, hex, hec⟩
            rw [hempty, MeasureTheory.measure_empty]
            exact zero_le
        have hfail := Probability.PMF.toOuterMeasure_bind_failure_le
          (PMF.uniformOfFinset (unusedRange cache) hne)
          (fun y => (OracleComp.interpret answer (cont y)).run ((x, y) :: cache))
          {y | ¬ HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)}
          {r | HasTargetHit stateEquiv Valid cStar r.2}
          (((q_f' : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
            (q_i : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den)
          fun y hy hnot' => ih y ((x, y) :: cache)
            (by simpa [permFwdCost] using hqf.2 y)
            (by simpa [permInvCost] using hqi.2 y)
            (by
              have ht := htot.2 y
              simp only [List.length_cons]
              exact ht.mono (by omega))
            (hpb.cons_toCacheEntry hca (by
              by_contra hy'
              exact hy (by
                change (PMF.uniformOfFinset (freshAnswers cache (PermQuery.forward x)) hne) y = 0
                rw [PMF.uniformOfFinset_apply (freshAnswers cache (PermQuery.forward x)) hne]
                simp [hy'])))
            hnot'
        have hcompl : ({y : State |
            ¬ HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} : Set State)ᶜ =
            {y | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} := by
          ext y
          simp
        rw [hcompl] at hfail
        refine hfail.trans ?_
        calc (PMF.uniformOfFinset (unusedRange cache) hne).toOuterMeasure
              {y | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} +
              ((q_f' : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
                (q_i : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den
            ≤ (Fintype.card Tail : ℝ≥0∞) * den +
              ((q_f' : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
                (q_i : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den := add_le_add hstep_le le_rfl
          _ = (((q_f' + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
                (q_i : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den := by
              push_cast
              ring
      | inverse y =>
        rcases q_i with _ | q_i'
        · simp [permInvCost] at hqi
        have hstep_le :
            (PMF.uniformOfFinset (unusedDomain cache) hne).toOuterMeasure
              {x | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} ≤
              (Valid.card : ℝ≥0∞) * den := by
          by_cases hy : (stateEquiv y).1 = cStar
          · have hsub : (unusedDomain cache).filter
                (fun x => HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)) ⊆ Valid := by
              intro x hx
              rw [Finset.mem_filter] at hx
              rcases hx.2 with ⟨e, he, hex, hec⟩
              rcases List.mem_cons.mp he with rfl | heold
              · exact hex
              · exact (hnot ⟨e, heold, hex, hec⟩).elim
            have hnum : ((unusedDomain cache).filter
                (fun x => HasTargetHit stateEquiv Valid cStar ((x, y) :: cache))).card ≤
                Valid.card :=
              Finset.card_le_card hsub
            have hden : Fintype.card State - B ≤ (unusedDomain cache).card :=
              (Nat.sub_le_sub_left hlt_len.le _).trans (card_unusedDomain_ge cache)
            have hmeas := Probability.PMF.toOuterMeasure_uniformOfFinset
              (freshAnswers cache (.inverse y)) hne
              {x | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)}
            dsimp only [freshAnswers] at hmeas
            rw [hmeas]
            exact mul_le_mul' (Nat.cast_le.mpr hnum)
              (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hden))
          · have hempty : {x : State | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} =
                ∅ := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨e, he, hex, hec⟩
              rcases List.mem_cons.mp he with rfl | heold
              · exact hy hec
              · exact hnot ⟨e, heold, hex, hec⟩
            rw [hempty, MeasureTheory.measure_empty]
            exact zero_le
        have hfail := Probability.PMF.toOuterMeasure_bind_failure_le
          (PMF.uniformOfFinset (unusedDomain cache) hne)
          (fun x => (OracleComp.interpret answer (cont x)).run ((x, y) :: cache))
          {x | ¬ HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)}
          {r | HasTargetHit stateEquiv Valid cStar r.2}
          (((q_f : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
            (q_i' : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den)
          fun x hx hnot' => ih x ((x, y) :: cache)
            (by simpa [permFwdCost] using hqf.2 x)
            (by simpa [permInvCost] using hqi.2 x)
            (by
              have ht := htot.2 x
              simp only [List.length_cons]
              exact ht.mono (by omega))
            (hpb.cons_toCacheEntry hca (by
              by_contra hx'
              exact hx (by
                change (PMF.uniformOfFinset (freshAnswers cache (PermQuery.inverse y)) hne) x = 0
                rw [PMF.uniformOfFinset_apply (freshAnswers cache (PermQuery.inverse y)) hne]
                simp [hx'])))
            hnot'
        have hcompl : ({x : State |
            ¬ HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} : Set State)ᶜ =
            {x | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} := by
          ext x
          simp
        rw [hcompl] at hfail
        refine hfail.trans ?_
        calc (PMF.uniformOfFinset (unusedDomain cache) hne).toOuterMeasure
              {x | HasTargetHit stateEquiv Valid cStar ((x, y) :: cache)} +
              ((q_f : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
                (q_i' : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den
            ≤ (Valid.card : ℝ≥0∞) * den +
              ((q_f : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
                (q_i' : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den := add_le_add hstep_le le_rfl
          _ = ((q_f : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
                ((q_i' + 1 : ℕ) : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) * den := by
              push_cast
              ring

private def checkTargetProg (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (cStar : Digest) (p : OracleComp (PermOracleSpec State) State) :
    OracleComp (PermOracleSpec State) Bool := do
  let x ← p
  let y ← OracleComp.query (.forward x)
  return decide (x ∈ Valid ∧ (stateEquiv y).1 = cStar)

omit [Fintype Tail] in
private theorem mem_support_checkTargetProg_true (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) (cStar : Digest) (p : OracleComp (PermOracleSpec State) State)
    {res : Bool × Cache State}
    (hmem : res ∈ ((OracleComp.interpret answer
      (checkTargetProg stateEquiv Valid cStar p)).run []).support)
    (htrue : res.1 = true) :
    HasTargetHit stateEquiv Valid cStar res.2 := by
  have hrun : ∀ (q : OracleComp (PermOracleSpec State) State) (cache : Cache State),
      IsPartialBijection cache →
      ∀ r ∈ ((OracleComp.interpret answer (do
        let x ← q
        let y ← OracleComp.query (.forward x)
        return decide (x ∈ Valid ∧ (stateEquiv y).1 = cStar))).run cache).support,
        r.1 = true → HasTargetHit stateEquiv Valid cStar r.2 := by
    intro q
    induction q using OracleComp.induction with
    | pure x =>
      intro cache hpb r hr hrt
      change r ∈ ((answer (.forward x) cache).map fun p =>
        (decide (x ∈ Valid ∧ (stateEquiv p.1).1 = cStar), p.2)).support at hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨⟨y, cache'⟩, hyc, rfl⟩ := hr
      simp only [decide_eq_true_eq] at hrt
      cases hca : cachedAnswer cache (.forward x) with
      | some y₀ =>
        rw [answer_of_cachedAnswer_eq_some hca, PMF.mem_support_pure_iff, Prod.mk.injEq] at hyc
        rcases hyc with ⟨hy_eq, rfl⟩
        rw [← hy_eq] at hca
        exact ⟨(x, y), mem_of_lookup_eq_some hca, hrt.1, hrt.2⟩
      | none =>
        rw [answer_of_cachedAnswer_eq_none hca (hpb.freshAnswers_nonempty hca),
          PMF.mem_support_map_iff] at hyc
        obtain ⟨y', _, hy'⟩ := hyc
        rw [Prod.mk.injEq] at hy'
        rcases hy' with ⟨hy_eq, rfl⟩
        dsimp only
        rw [PermQuery.toCacheEntry_forward, hy_eq]
        exact ⟨(x, y), List.mem_cons_self, hrt.1, hrt.2⟩
    | query_bind q' cont ih =>
      intro cache hpb r hr hrt
      rw [PFunctor.FreeM.bind_eq_bind, bind_assoc] at hr
      change r ∈ ((answer q' cache).bind fun res =>
        (OracleComp.interpret answer (do
          let x ← cont res.1
          let y ← OracleComp.query (.forward x)
          return decide (x ∈ Valid ∧ (stateEquiv y).1 = cStar))).run res.2).support at hr
      rw [PMF.mem_support_bind_iff] at hr
      obtain ⟨⟨a, cache₁⟩, ha, hr₁⟩ := hr
      exact ih a cache₁ (answer_preserve_isPartialBijection q' cache hpb a cache₁ ha) r hr₁ hrt
  exact hrun p [] isPartialBijection_nil res hmem htrue

/-- Bidirectional ideal-permutation fixed-target preimage bound: any adversary making at most
`Q_fwd` forward queries and `Q_inv` inverse queries to `π ← uniform (Equiv.Perm State)` outputs
`x ∈ Valid` mapping to `(stateEquiv (π x)).1 = cStar` with success probability at most
`((Q_fwd + 1) * |Tail| + Q_inv * |Valid|) / (|State| - (Q_fwd + Q_inv + 1))` (with `0⁻¹ = ⊤` in
`ℝ≥0∞`, nontrivial whenever `Q_fwd + Q_inv + 1 < |State|`). Does not address collision binding. -/
theorem permComTargetPreimage_succProbability_le
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (cStar : Digest)
    (A : ProbOracleComp (PermOracleSpec State) State) {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A Q_inv) :
    (Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
        (Q_inv : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) *
        ((Fintype.card State - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsum_le : ProbOracleComp.IsQueryBounded A (Q_fwd + Q_inv) := by
    have hsplit : Sum.elim (fun _ : ℕ => 0) (fun _ : PermQuery State => 1) =
        fun x => Sum.elim (fun _ => 0) (permFwdCost State) x +
          Sum.elim (fun _ => 0) (permInvCost State) x := by
      funext x
      rcases x with _ | q
      · rfl
      · cases q <;> rfl
    change IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) A (Q_fwd + Q_inv)
    rw [hsplit]
    exact hFwd.add hInv
  have hgame_eq :
      permComTargetPreimageGame stateEquiv Valid cStar A =
        (ProbOracleComp.coinLaw A).bind fun ω =>
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
            OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
              (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) := by
    have hinner (π : Equiv.Perm State) :
        (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (evalPerm π q))) A).bind
          (fun x => PMF.pure (decide (x ∈ Valid ∧ (stateEquiv (π x)).1 = cStar))) =
        (ProbOracleComp.coinLaw A).bind fun ω =>
          OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
            (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) := by
      rw [← ProbOracleComp.bind_interpret_fixCoins A (evalPerm π), PMF.bind_bind]
      refine congrArg _ (funext fun ω => ?_)
      simp only [checkTargetProg, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, evalPerm_forward, Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
    calc permComTargetPreimageGame stateEquiv Valid cStar A
        = (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
            (ProbOracleComp.coinLaw A).bind fun ω =>
              OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
                (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) := by
          simp only [permComTargetPreimageGame, Probability.PMF.monad_bind_eq_bind,
            Probability.PMF.monad_pure_eq_pure]
          exact congrArg _ (funext hinner)
      _ = _ := PMF.bind_comm _ _ _
  have hsucc :
      (Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar A) : ℝ≥0∞) =
        permComTargetPreimageGame stateEquiv Valid cStar A true := by
    simp only [Game.succProbability]
    exact ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
  rw [hsucc, hgame_eq]
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ω => ?_
  have hlazy := uniform_interpret_eq_lazy
    (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))
  simp only [Probability.PMF.monad_bind_eq_bind] at hlazy
  rw [hlazy, PMF.toOuterMeasure_map_apply]
  have hp_f : IsCostBounded (permFwdCost State)
      (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) (Q_fwd + 1) :=
    (ProbOracleComp.isCostBounded_fixCoins hFwd ω).bind fun x =>
      (IsCostBounded.query (PermQuery.forward x)).bind fun _ => IsCostBounded.pure _ 0
  have hp_i : IsCostBounded (permInvCost State)
      (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) Q_inv := by
    have hz : IsCostBounded (permInvCost State)
        (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) (Q_inv + 0) :=
      (ProbOracleComp.isCostBounded_fixCoins hInv ω).bind fun x =>
        (IsCostBounded.query (cost := permInvCost State) (PermQuery.forward x)).bind fun _ =>
          IsCostBounded.pure _ 0
    simpa only [add_zero] using hz
  have hp_tot :
      (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)).IsQueryBounded
        (Q_fwd + Q_inv + 1) := by
    have hq : IsCostBounded (fun _ => 1)
        (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))
        ((Q_fwd + Q_inv) + (1 + 0)) :=
      (ProbOracleComp.isQueryBounded_fixCoins hsum_le ω).bind fun x =>
        (IsCostBounded.query (PermQuery.forward x)).bind fun _ => IsCostBounded.pure _ 0
    simpa only [add_zero] using hq
  have hsub :
      (Prod.fst ⁻¹' ({true} : Set Bool) ∩
        ((OracleComp.interpret answer
          (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))).run []).support) ⊆
        {r | HasTargetHit stateEquiv Valid cStar r.2} := by
    rintro r ⟨htrue, hmem⟩
    exact mem_support_checkTargetProg_true stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)
      hmem htrue
  have hmono :
      ((OracleComp.interpret answer
        (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))).run
          []).toOuterMeasure (Prod.fst ⁻¹' {true}) ≤
        ((OracleComp.interpret answer
          (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))).run
            []).toOuterMeasure {r | HasTargetHit stateEquiv Valid cStar r.2} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun r => ?_
    by_cases hmem : r ∈ ((OracleComp.interpret answer
        (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))).run []).support
    · by_cases hfst : r.1 = true
      · have hhit := hsub ⟨by simpa using hfst, hmem⟩
        simp [hfst, hhit]
      · simp [hfst]
    · have hz : ((OracleComp.interpret answer
          (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))).run []) r = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hmem
      simp only [Set.indicator, hz]
      split_ifs <;> rfl
  refine hmono.trans ?_
  exact hasTargetHit_answer_prob_le stateEquiv Valid cStar
    (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) []
    hp_f hp_i (by simpa using hp_tot) isPartialBijection_nil (fun ⟨_, he, _⟩ => nomatch he)

end PermTargetPreimage

end Cslib.Crypto.Protocols.Commitment.IdealPerm
