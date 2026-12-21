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
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.SuppCases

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
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.digestFintypeOfStateEquiv`: `Fintype Digest`
  induced by `State ≃ Digest × Tail` on a finite nonempty `State`.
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
* `Cslib.Crypto.Protocols.Commitment.IdealPerm.card_digest_fiber`: cardinality `|Tail|` of each
  `stateEquiv`-fiber over a digest.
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

/-- A decomposition `State ≃ Digest × Tail` on a finite nonempty `State` yields `Fintype Digest`. -/
@[expose, instance_reducible] noncomputable def digestFintypeOfStateEquiv
    {Digest Tail State : Type} [Fintype State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) : Fintype Digest :=
  have : Nonempty Tail := ⟨(stateEquiv (Classical.arbitrary State)).2⟩
  have : Finite Digest := Finite.of_injective
    (fun d : Digest => stateEquiv.symm (d, Classical.arbitrary Tail))
    fun _ _ h => (Prod.mk.inj (stateEquiv.symm.injective h)).1
  Fintype.ofFinite Digest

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

private theorem permComHidingWorld_closeTo_ideal
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m : Msg)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) {Q : ℕ}
    (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Probability.CloseTo (permComHidingWorld spec m A) (permComHidingIdeal spec A)
      ((Q : ℝ≥0∞) * ((Fintype.card Opening : ℝ≥0∞)⁻¹ + (Fintype.card Tail : ℝ≥0∞)⁻¹)) := by
  have : Nonempty Digest := ⟨(spec.stateEquiv (Classical.arbitrary State)).1⟩
  let : Fintype Digest := digestFintypeOfStateEquiv spec.stateEquiv
  have hy : PMF.uniformOfFintype State = (PMF.uniformOfFintype Digest).bind fun cStar =>
      (PMF.uniformOfFintype Tail).map fun z => spec.stateEquiv.symm (cStar, z) := by
    rw [← Probability.PMF.uniformOfFintype_map_equiv spec.stateEquiv.symm,
      ← Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
  unfold permComHidingWorld permComHidingIdeal
  conv =>
    arg 1
    simp only [pmf_norm]
    rw [PMF.bind_comm]
    enter [2, r]
    rw [← uniformPerm_swap_eq_uniform (α := State) (spec.encode m r)]
  simp only [hy, pmf_norm, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.apply_symm_apply, PMF.bind_const]
  peel_binds π cStar
  simp_rw [← ProbOracleComp.bind_interpret_fixCoins (A cStar)]
  peel_binds ω
  have hprod := Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Opening × Tail))
    (fun rz : Opening × Tail => OracleComp.interpret (fun q => PMF.pure (evalPerm
      (Equiv.swap (π (spec.encode m rz.1)) (spec.stateEquiv.symm (cStar, rz.2)) * π) q))
      (ProbOracleComp.fixCoins (A cStar) ω))
  simp only [Equiv.refl_apply] at hprod
  rw [hprod]
  have hfix := ProbOracleComp.isQueryBounded_fixCoins (hQ cStar) ω
  clear hQ
  generalize ProbOracleComp.fixCoins (A cStar) ω = p at hfix ⊢
  induction hfix with
  | pure a n =>
    simpa only [interp_norm, pmf_norm, PMF.bind_const] using
      (Probability.CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    simp only [interp_norm, pmf_norm]
    refine (Probability.CloseTo.trans ?_ (ih (evalPerm π q))).mono
      (by rw [Nat.cast_add_one, add_mul, one_mul, add_comm])
    let x₀ : State := match q with | .forward x => x | .inverse y => π.symm y
    let y₀ : State := match q with | .forward x => π x | .inverse y => y
    until_bad ({rz : Opening × Tail | spec.encode m rz.1 = x₀} ∪
        {rz : Opening × Tail | spec.stateEquiv.symm (cStar, rz.2) = y₀})
    · intro rz _ hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
      congr 2
      cases q with
      | forward x =>
        simpa only [evalPerm_forward, Equiv.Perm.mul_apply] using Equiv.swap_apply_of_ne_of_ne
          (fun h => hnot.1 (π.injective h).symm) (fun h => hnot.2 h.symm)
      | inverse y =>
        rw [evalPerm_inverse, evalPerm_inverse, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
            (fun h => hnot.1 (π.symm_apply_eq.mpr h).symm) (fun h => hnot.2 h.symm)]
    · refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
      · have h := Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton (α := Opening)
          (s := {r | spec.encode m r = x₀}) fun _ ha _ hb => spec.encode_inj m (ha.trans hb.symm)
        rwa [← Probability.PMF.uniformOfFintype_prod_map_fst (β := Tail),
          PMF.toOuterMeasure_map_apply] at h
      · have h := Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton (α := Tail)
          (s := {z | spec.stateEquiv.symm (cStar, z) = y₀})
          fun _ ha _ hb => (Prod.mk.inj (spec.stateEquiv.symm.injective (ha.trans hb.symm))).2
        rwa [← Probability.PMF.uniformOfFintype_prod_map_snd (α := Opening),
          PMF.toOuterMeasure_map_apply] at h

/-- Bidirectional ideal-permutation static hiding bound: any `Q`-query adaptive adversary making
forward and inverse queries to `π ← uniform (Equiv.Perm State)` has `Game.advantage` at most
`2 * Q * (|Opening|⁻¹ + |Tail|⁻¹)` between commitments to fixed messages `m₀` and `m₁`. -/
theorem permComHiding_advantage_le
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ m₁ : Msg)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) {Q : ℕ}
    (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld spec m₀ A) (permComHidingWorld spec m₁ A) ≤
      2 * (Q : ℝ≥0) * ((Fintype.card Opening : ℝ≥0)⁻¹ + (Fintype.card Tail : ℝ≥0)⁻¹) := by
  have hclose := (permComHidingWorld_closeTo_ideal spec m₀ A hQ).trans
    (permComHidingWorld_closeTo_ideal spec m₁ A hQ).symm
  rw [← two_mul] at hclose
  ennreal_to_nnreal [mul_assoc] using Game.closeTo_iff_coe_advantage_le.mp hclose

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
/-- Every `stateEquiv`-fiber over a digest `cStar` has cardinality `|Tail|`. -/
theorem card_digest_fiber (stateEquiv : State ≃ Digest × Tail) (cStar : Digest) :
    (Finset.univ.filter fun y : State => (stateEquiv y).1 = cStar).card = Fintype.card Tail :=
  (Finset.card_bij (fun y _ => (stateEquiv y).2) (fun _ _ => Finset.mem_univ _)
    (fun _ ha _ hb h => stateEquiv.injective <| Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    fun z _ => ⟨stateEquiv.symm (cStar, z), by simp, by simp⟩).trans Finset.card_univ

omit [DecidableEq Digest] in
private theorem hasTargetHit_answer_prob_le (stateEquiv : State ≃ Digest × Tail)
    (Valid : Finset State) (cStar : Digest) {B : ℕ} {α : Type}
    {p : OracleComp (PermOracleSpec State) α} {n : ℕ} (htot : p.IsQueryBounded n) :
    ∀ (cache : Cache State) {q_f q_i : ℕ},
      n + cache.length ≤ B →
      IsCostBounded (permFwdCost State) p q_f →
      IsCostBounded (permInvCost State) p q_i →
      IsPartialBijection cache →
      ¬ HasTargetHit stateEquiv Valid cStar cache →
      ((OracleComp.interpret answer p).run cache).toOuterMeasure
        {r | HasTargetHit stateEquiv Valid cStar r.2} ≤
        ((q_f : ℝ≥0∞) * (Fintype.card Tail : ℝ≥0∞) +
          (q_i : ℝ≥0∞) * (Valid.card : ℝ≥0∞)) *
          ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction htot with
  | pure a n =>
    intro cache _ _ _ _ _ _ hnot
    simp [interp_norm, pmf_norm, hnot]
  | liftBind q cont n _ ih =>
    intro cache q_f q_i hlen hqf hqi hpb hnot
    obtain ⟨hqf1, hqf2⟩ := IsCostBounded.liftBind_iff.mp hqf
    obtain ⟨hqi1, hqi2⟩ := IsCostBounded.liftBind_iff.mp hqi
    simp only [interp_norm, pmf_norm]
    dsimp only [StateT.run]
    cases hca : cachedAnswer cache q with
    | some a =>
      rw [answer_of_cachedAnswer_eq_some hca, PMF.pure_bind]
      exact ih a cache (by omega) ((hqf2 a).mono (Nat.sub_le _ _))
        ((hqi2 a).mono (Nat.sub_le _ _)) hpb hnot
    | none =>
      have hne := hpb.freshAnswers_nonempty hca
      obtain ⟨q_f, rfl⟩ := Nat.exists_eq_add_of_le hqf1
      obtain ⟨q_i, rfl⟩ := Nat.exists_eq_add_of_le hqi1
      rw [answer_of_cachedAnswer_eq_none hca hne, PMF.bind_map, Function.comp_def]
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
        {a | HasTargetHit stateEquiv Valid cStar (PermQuery.toCacheEntry ⟨q, a⟩ :: cache)} _ _
        fun a ha hnot' => ih a _ (by simpa [Nat.add_assoc, Nat.add_comm 1] using hlen)
          (by simpa [PFunctor.FreeM.bind_eq_bind] using hqf2 a)
          (by simpa [PFunctor.FreeM.bind_eq_bind] using hqi2 a)
          (hpb.cons_toCacheEntry hca (by simpa using ha)) hnot').trans ?_
      refine (add_le_add (b := ((permFwdCost State q * Fintype.card Tail +
          permInvCost State q * Valid.card : ℕ) : ℝ≥0∞) *
          ((Fintype.card State - B : ℕ) : ℝ≥0∞)⁻¹) ?_ le_rfl).trans_eq (by
            push_cast
            ring)
      rw [Probability.PMF.toOuterMeasure_uniformOfFinset]
      refine mul_le_mul' (Nat.cast_le.mpr ?_)
        (ENNReal.inv_le_inv.mpr <| Nat.cast_le.mpr <|
          (Nat.sub_le_sub_left (by omega) _).trans (card_freshAnswers_ge cache q))
      have hnew {a : State} :
          HasTargetHit stateEquiv Valid cStar (PermQuery.toCacheEntry ⟨q, a⟩ :: cache) →
          (PermQuery.toCacheEntry ⟨q, a⟩).1 ∈ Valid ∧
            (stateEquiv (PermQuery.toCacheEntry ⟨q, a⟩).2).1 = cStar
        | ⟨e, he, h⟩ => (List.mem_cons.mp he).elim (· ▸ h) fun ho => (hnot ⟨e, ho, h⟩).elim
      cases q with
      | forward x =>
        simp only [permFwdCost, permInvCost, one_mul, zero_mul, add_zero]
        refine (Finset.card_le_card fun a ha => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hnew (Finset.mem_filter.mp ha).2).2⟩).trans_eq ?_
        convert card_digest_fiber stateEquiv cStar
        rfl
      | inverse y =>
        simpa [permFwdCost, permInvCost] using
          Finset.card_le_card fun a ha => (hnew (Finset.mem_filter.mp ha).2).1

private def checkTargetProg (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State)
    (cStar : Digest) (p : OracleComp (PermOracleSpec State) State) :
    OracleComp (PermOracleSpec State) Bool := do
  let x ← p
  let y ← OracleComp.query (.forward x)
  return decide (x ∈ Valid ∧ (stateEquiv y).1 = cStar)

omit [Fintype Tail] [Fintype State] [Nonempty State] in
/-- Checking the output costs one extra forward query. -/
private theorem isCostBounded_checkTargetProg {stateEquiv : State ≃ Digest × Tail}
    {Valid : Finset State} {cStar : Digest} {cost : PermQuery State → ℕ} {c : ℕ}
    (hc : ∀ x, cost (.forward x) ≤ c) {p : OracleComp (PermOracleSpec State) State} {n : ℕ}
    (hp : IsCostBounded cost p n) :
    IsCostBounded cost (checkTargetProg stateEquiv Valid cStar p) (n + c) :=
  hp.bind fun x => ((IsCostBounded.query (PermQuery.forward x)).bind fun _ => .pure _ 0).mono
    (by simpa using hc x)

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
  have hsum_le : ProbOracleComp.IsQueryBounded A (Q_fwd + Q_inv) :=
    (hFwd.add hInv).of_le fun | .inl _ => le_rfl | .inr q => by cases q <;> exact le_rfl
  rw [Game.coe_succProbability_ennreal, ← PMF.toOuterMeasure_apply_singleton,
    show permComTargetPreimageGame stateEquiv Valid cStar A =
      (ProbOracleComp.coinLaw A).bind fun ω =>
        (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
          OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
            (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω)) by
      unfold permComTargetPreimageGame
      peel_binds π
      rw [← ProbOracleComp.bind_interpret_fixCoins A (evalPerm π)]
      peel_binds ω
      simp only [checkTargetProg, interp_norm, pmf_norm, evalPerm_forward]]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ω => ?_
  have hlazy := uniform_interpret_eq_lazy
    (checkTargetProg stateEquiv Valid cStar (ProbOracleComp.fixCoins A ω))
  simp only [pmf_norm] at hlazy
  rw [hlazy, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_inter_support]
  refine le_trans (MeasureTheory.measure_mono fun r ⟨htrue, hmem⟩ => ?_)
    (hasTargetHit_answer_prob_le stateEquiv Valid cStar (B := Q_fwd + Q_inv + 1)
      (isCostBounded_checkTargetProg (c := 1) (fun _ => le_rfl)
        (ProbOracleComp.isQueryBounded_fixCoins hsum_le ω))
      [] (by simp)
      (isCostBounded_checkTargetProg (c := 1) (fun _ => le_rfl)
        (ProbOracleComp.isCostBounded_fixCoins hFwd ω))
      ((isCostBounded_checkTargetProg (c := 0) (fun _ => le_rfl)
        (ProbOracleComp.isCostBounded_fixCoins hInv ω)).mono (Nat.add_zero _).le)
      isPartialBijection_nil (fun ⟨_, he, _⟩ => nomatch he))
  simp only [checkTargetProg, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure] at hmem
  supp_cases hmem with ⟨⟨x, c₁⟩, _, ⟨y, c₂⟩, hy, rfl⟩
  exact ⟨(x, y), toCacheEntry_mem_of_mem_support_answer hy, of_decide_eq_true htrue⟩

end PermTargetPreimage

end Cslib.Crypto.Protocols.Commitment.IdealPerm
