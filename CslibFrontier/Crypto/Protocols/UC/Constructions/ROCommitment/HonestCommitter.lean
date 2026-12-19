/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.HonestIdealGame
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Probability.PMF.Marginal

/-!
# Honest-Committer Security of the Random-Oracle Commitment Protocol

When the committer is honest (`0 ∉ C`: no corruption, or a corrupted receiver), an environment
that makes at most `q` queries distinguishes the real execution of `roCommitProtocol` with the
dummy adversary from the ideal execution of `fcom` with the simulator `roCommitSim` with
advantage at most `(q - 1) / 2 ^ saltBits κ`. One proof covers both corruption sets.

The proof is a chain of games. The games and the lemmas about them are in the namespace
`Cslib.Crypto.Protocols.UC.ROCommitmentInternal`.

1. The real execution has the output distribution of the game `G₀`
   (`ROCommitmentInternal.real_to_g0`).
2. The games `G₀` and `G₁` are identical until the bad event `ROCommitmentInternal.badG`: the
   pair `(b, r)` of the honest committer is in the oracle cache before the opening is revealed
   (`ROCommitmentInternal.g1_g0_identicalUntilBad`).
3. The game `G₂` is the ideal execution (`ROCommitmentInternal.g2_to_ideal`) and simulates `G₁`
   (`ROCommitmentInternal.g2_simulates_g1`).
4. The bad event has probability at most `(q - 1) / 2 ^ saltBits κ`. This is proved in `G₂`,
   where the salt `r` is sampled only when the simulator records the opening, or by
   `ROCommitmentInternal.g2Relate` at the end of the run: the pair `(b, r)` is then in the cache
   with probability at most the number of cached queries over `2 ^ saltBits κ`. Along a run this
   number is at most a potential, the cached queries plus the queries that the environment has
   left, and the commitment itself takes one of the `q` queries.

Steps 1 and 2 are proved in `HonestGames.lean`, step 3 in `HonestIdealGame.lean`, step 4 and
the conclusion here. The statement is about this library's call-bounded execution model; see
the scope and model notes of `ROCommitment.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_roCommit_honestCommitter`: for any `C` with `0 ∉ C` and
  environment budget `pZ`, the dummy-adversary distinguishing advantage is at most
  `((pZ.eval κ - 1 : ℕ) : ℝ≥0) / 2 ^ saltBits κ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability ROCommitmentInternal
open scoped ENNReal NNReal

/-! ### Bad-event probability bound in `G₂` -/

/-- The query `(b, r)` on a fresh salt `r` has an entry in an oracle cache with probability at
most the length of the cache over `2 ^ saltBits κ`. -/
private theorem toOuterMeasure_salt_lookup_isSome_le (saltBits : ℕ → ℕ) (κ : ℕ) (b : Bool)
    (cache : List (ROCommitQuery × ℕ)) :
    (dyadicSample saltBits κ).eval.toOuterMeasure {r | (cache.lookup (b, r)).isSome} ≤
      cache.length * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  refine PMF.toOuterMeasure_lookup_isSome_le _ (fun r => (b, r)) (fun k => ?_) cache
  refine (MeasureTheory.measure_mono (t := {k.2}) fun r hr =>
    Set.mem_singleton_iff.mpr (congrArg Prod.snd hr)).trans ?_
  rw [PMF.toOuterMeasure_apply_singleton]
  exact eval_dyadicSample_le saltBits κ k.2

/-- Potential function bounding the bad-event probability of a `G₂` execution in which the
simulator has not recorded an opening, with `n` remaining environment queries. -/
private def g2Pot (s : G2State) (n : ℕ) : ℕ :=
  match s.fcomState with
  | .idle => if n = 0 then 0 else s.sim.cache.length + (n - 1)
  | .active _ _ => s.sim.cache.length + n

/-- If a `G₂` step does not grow the cache, the potential decreases as one query is consumed. -/
private theorem g2Pot_le_of_cache_le {s s' : G2State} {m : ℕ}
    (hlen : s'.sim.cache.length ≤ s.sim.cache.length) :
    g2Pot s' m ≤ g2Pot s (m + 1) := by
  cases h : s.fcomState <;> cases h' : s'.fcomState <;> cases m <;>
    simp only [g2Pot, h, h', Nat.add_one_ne_zero, ↓reduceIte] <;> omega

/-- If a `G₂` step preserves `fcomState` and grows the cache by at most one, the potential does not
increase as one query is consumed. -/
private theorem g2Pot_le_of_fcom_eq {s s' : G2State} {m : ℕ}
    (hf : s'.fcomState = s.fcomState) (hlen : s'.sim.cache.length ≤ s.sim.cache.length + 1) :
    g2Pot s' m ≤ g2Pot s (m + 1) := by
  cases h : s.fcomState <;> cases m <;>
    simp only [g2Pot, hf, h, Nat.add_one_ne_zero, ↓reduceIte] <;> omega

/-- Without a recorded opening, `g2Relate` gives a bad state of `G₁` with probability at most the
potential over `2 ^ saltBits κ`: the salt of the committer is sampled independently of the cache,
and the digest does not matter for the bad event. -/
private theorem g2Relate_badProb_le (saltBits outBits : ℕ → ℕ) (κ : ℕ) (s : G2State)
    (hso : s.sim.simOpen = none) (n : ℕ) :
    (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t} ≤
      (g2Pot s n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  cases hf : s.fcomState with
  | idle => simp [g2Relate, hf, badG, PMF.toOuterMeasure_pure_apply]
  | active b ph =>
    have hpot : s.sim.cache.length ≤ g2Pot s n := by simp [g2Pot, hf]
    have hsalt (h : ℕ) : ((dyadicSample saltBits κ).eval.map fun r =>
        ({ cache := s.sim.cache, status := .pending b h r, opened := ph.opened,
           recState := simRecToRO b s.sim.recState } : HonestState)).toOuterMeasure
          {t | badG t} ≤ (g2Pot s n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
      rw [PMF.toOuterMeasure_map_apply]
      exact (toOuterMeasure_salt_lookup_isSome_le saltBits κ b s.sim.cache).trans (by gcongr)
    cases hsc : s.sim.simCommit with
    | some h => simpa only [g2Relate, hf, hsc, hso] using hsalt h
    | none =>
      simp only [g2Relate, hf, hsc, PMF.map]
      rw [PMF.bind_comm]
      exact PMF.toOuterMeasure_bind_le _ _ _ hsalt

/-- Once the simulator has recorded an opening, `g2Relate` gives a bad state of `G₁` exactly when
the ghost bit is set. -/
private theorem g2Relate_badProb_of_revealed (saltBits outBits : ℕ → ℕ) (κ : ℕ) {s : G2State}
    (hinv : G2Inv s) {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    (g2Relate saltBits outBits κ s).toOuterMeasure {t | badG t} =
      if s.badAtReveal then 1 else 0 := by
  cases hf : s.fcomState with
  | idle => exact nomatch hso.symm.trans (hinv.idle hf).2.1
  | active b ph =>
    obtain ⟨-, h, hsc⟩ := hinv.simOpen_some hf hso
    cases hbad : s.badAtReveal <;>
      simp [g2Relate, hf, hsc, hso, hbad, badG, PMF.toOuterMeasure_pure_apply]

/-- Every step of `G₂` is of one of two kinds. Either every outcome keeps the recorded opening
and the ghost bit, and the potential does not grow. Or the state has no recorded opening, every
outcome has one, and the step sets the ghost bit with probability at most the length of the cache
over `2 ^ saltBits κ`: it has sampled the salt of the recorded opening. -/
private theorem g2Step_frame_or_reveal (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : G2State) (m : ℕ) :
    (∀ x ∈ (g2Step saltBits outBits κ C q s).support, x.2.sim.simOpen = s.sim.simOpen ∧
        x.2.badAtReveal = s.badAtReveal ∧ g2Pot x.2 m ≤ g2Pot s (m + 1)) ∨
      (s.sim.simOpen = none ∧
        (∀ x ∈ (g2Step saltBits outBits κ C q s).support, x.2.sim.simOpen.isSome) ∧
        (g2Step saltBits outBits κ C q s).toOuterMeasure {x | x.2.badAtReveal = true} ≤
          s.sim.cache.length * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) := by
  obtain ⟨⟨cache, sc, so, rs, ex⟩, fs, bad⟩ := s
  have hsalt := fun b => toOuterMeasure_salt_lookup_isSome_le saltBits κ b cache
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  -- Split the state as far as the step reads it.
  case' inl => cases x <;> cases fs
  case' inr.inr.inl => cases q
  case' readCommit => cases sc <;> cases fs
  case' readOpen => cases so <;> rcases fs with _ | ⟨b, ⟨_ | _, rd, od⟩⟩
  case' deliverCommit => cases rs <;> cases sc <;> cases fs
  case' deliverOpen => cases rs <;> cases so <;> rcases fs with _ | ⟨b, ⟨_ | _, rd, od⟩⟩
  -- `readOpen` records an opening once the committer has opened.
  case readOpen.none.active.true =>
    refine Or.inr ⟨rfl, fun y hm => ?_, ?_⟩
    · cases sc <;> supp_cases hm [g2Step, ↓reduceIte] <;> rfl
    · cases sc <;> simp only [g2Step, ↓reduceIte]
      · exact PMF.toOuterMeasure_bind_le _ _ _ fun h =>
          (PMF.toOuterMeasure_map_apply _ _ _).trans_le (hsalt b)
      · exact (PMF.toOuterMeasure_map_apply _ _ _).trans_le (hsalt b)
  -- So does `deliverOpen` to an honest receiver that holds a digest.
  case deliverOpen.committed.none.active.true =>
    by_cases h1c : (1 : Fin 2) ∈ C
    · refine Or.inl fun y hm => ?_
      supp_cases hm [g2Step, h1c]
      exact ⟨rfl, rfl, g2Pot_le_of_cache_le le_rfl⟩
    · refine Or.inr ⟨rfl, fun y hm => ?_, ?_⟩
      · supp_cases hm [g2Step, h1c, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [g2Step, h1c, ↓reduceIte, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq,
          apply_ite Prod.snd, apply_ite G2State.badAtReveal, ite_self]
        exact hsalt b
  -- Every other step keeps the recorded opening and the ghost bit; only a random-oracle query
  -- extends the cache, by at most one entry.
  all_goals
    refine Or.inl fun y hm => ?_
    supp_cases hm [g2Step, Bool.false_eq_true]
    all_goals first
      | exact ⟨rfl, rfl, g2Pot_le_of_cache_le le_rfl⟩
      | exact ⟨rfl, rfl, g2Pot_le_of_fcom_eq rfl
          (RandomOracle.length_le_of_mem_support_memoize _ _ _ ‹_›)⟩
      | (split_ifs <;> exact ⟨rfl, rfl, g2Pot_le_of_cache_le le_rfl⟩)

/-- A step of `G₂` from a state with a recorded opening keeps the opening and the ghost bit. -/
private theorem g2Step_preserves_revealed {saltBits outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    {s : G2State} {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    ∀ x ∈ (g2Step saltBits outBits κ C q s).support,
      x.2.sim.simOpen = some o ∧ x.2.badAtReveal = s.badAtReveal := by
  rcases g2Step_frame_or_reveal saltBits outBits κ C q s 0 with hframe | ⟨hnone, -⟩
  · exact fun x hx => ⟨(hframe x hx).1.trans hso, (hframe x hx).2.1⟩
  · exact nomatch hso.symm.trans hnone

/-- A run of `prog` in `G₂` from the state `s`, followed by a state of `G₁` sampled with
`g2Relate` from the final state. -/
private noncomputable abbrev g2Run {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : ProbOracleComp ROExecSpec α) (s : G2State) :
    PMF (α × HonestState) :=
  (ProbOracleComp.runWith (g2Step saltBits outBits κ C) prog s).bind
    fun (a, s') => (g2Relate saltBits outBits κ s').map (a, ·)

/-- A finished run samples a state of `G₁` from its state. -/
private theorem g2Run_pure {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (s : G2State) :
    g2Run saltBits outBits κ C (pure a) s = (g2Relate saltBits outBits κ s).map (a, ·) := by
  simp only [g2Run, ProbOracleComp.runWith_pure, PMF.pure_bind]

/-- A run that starts with a query takes a step of `G₂` and continues from its outcome. -/
private theorem g2Run_query_bind {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α) (s : G2State) :
    g2Run saltBits outBits κ C (ProbOracleComp.query q >>= k) s =
      (g2Step saltBits outBits κ C q s).bind fun x => g2Run saltBits outBits κ C (k x.1) x.2 := by
  simp only [g2Run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]

/-- A run that starts with a private sample continues from the same state. -/
private theorem g2Run_sample_bind {α β : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (u : ProbComp β) (k : β → ProbOracleComp ROExecSpec α) (s : G2State) :
    g2Run saltBits outBits κ C (ProbOracleComp.sample u >>= k) s =
      u.eval.bind fun v => g2Run saltBits outBits κ C (k v) s := by
  simp only [g2Run, ProbOracleComp.runWith_sample_bind, PMF.bind_bind]

/-- Once the simulator has recorded an opening, a run of `G₂` ends in a bad state of `G₁`
exactly when the ghost bit is set. -/
private theorem g2_badProb_of_revealed {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : ProbOracleComp ROExecSpec α) {s : G2State} (hinv : G2Inv s)
    {o : ROCommitQuery} (hso : s.sim.simOpen = some o) :
    (g2Run saltBits outBits κ C prog s).toOuterMeasure {x | badG x.2} =
      if s.badAtReveal then 1 else 0 := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    rw [g2Run_pure, PMF.toOuterMeasure_map_apply]
    exact g2Relate_badProb_of_revealed saltBits outBits κ hinv hso
  | query_bind q k ih =>
    rw [g2Run_query_bind, PMF.toOuterMeasure_bind_apply]
    refine PMF.tsum_mul_eq_const_of_support _ fun x hx => ?_
    obtain ⟨hso', hbad'⟩ := g2Step_preserves_revealed q hso x hx
    rw [← hbad']
    exact ih x.1 (g2Step_preserves_inv saltBits outBits κ C q s hinv x hx) hso'
  | sample_bind u k ih =>
    rw [g2Run_sample_bind, PMF.toOuterMeasure_bind_apply]
    exact PMF.tsum_mul_eq_const_of_support _ fun v _ => ih v hinv hso

/-- One query of a run of `G₂` from a state without a recorded opening: if the potential bounds
the bad-event probability of the rest of the run, it bounds that of the run. A step that records
no opening does not increase the potential; a step that records one sets the ghost bit, which
then decides the bad event, with probability at most the length of the cache over
`2 ^ saltBits κ`. -/
private theorem g2_step_nonReveal_bound {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (k : ROExecSpec q → ProbOracleComp ROExecSpec α)
    {s : G2State} {m : ℕ} (hinv : G2Inv s) (hso : s.sim.simOpen = none)
    (ih : ∀ a s', G2Inv s' → s'.sim.simOpen = none →
      (g2Run saltBits outBits κ C (k a) s').toOuterMeasure {x | badG x.2} ≤
        (g2Pot s' m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹) :
    (g2Run saltBits outBits κ C (ProbOracleComp.query q >>= k) s).toOuterMeasure
        {x | badG x.2} ≤ (g2Pot s (m + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  have hstep := g2Step_preserves_inv saltBits outBits κ C q s hinv
  rw [g2Run_query_bind]
  rcases g2Step_frame_or_reveal saltBits outBits κ C q s m with hframe | ⟨-, hrev, hbad⟩
  · -- No opening is recorded: the potential bounds the rest of the run from every outcome.
    rw [PMF.toOuterMeasure_bind_apply]
    refine PMF.tsum_mul_le_of_support _ fun x hx => ?_
    obtain ⟨hso', -, hpot⟩ := hframe x hx
    exact (ih x.1 x.2 (hstep x hx) (hso'.trans hso)).trans (by gcongr)
  · -- An opening is recorded: the rest of the run is bad exactly when the ghost bit is set.
    refine (PMF.toOuterMeasure_bind_failure_le _ _ {x | x.2.badAtReveal = true}ᶜ _ 0
      fun x hx (hb : ¬x.2.badAtReveal = true) => ?_).trans ?_
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hrev x hx)
      simp only [g2_badProb_of_revealed saltBits outBits κ C _ (hstep x hx) ho, hb,
        Bool.false_eq_true, ↓reduceIte, le_refl]
    · rw [compl_compl, add_zero]
      refine hbad.trans ?_
      gcongr
      cases hf : s.fcomState <;> simp [g2Pot, hf]

/-- A run of `G₂` with at most `n` queries from a state without a recorded opening ends in a bad
state of `G₁` with probability at most the potential over `2 ^ saltBits κ`. -/
private theorem g2_badProb_le {α : Type} (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {prog : ProbOracleComp ROExecSpec α} {n : ℕ}
    (hbd : ProbOracleComp.IsQueryBounded prog n) :
    ∀ (s : G2State), G2Inv s → s.sim.simOpen = none →
      (g2Run saltBits outBits κ C prog s).toOuterMeasure {x | badG x.2} ≤
        (g2Pot s n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ saltBits κ)⁻¹ := by
  induction hbd with
  | pure a m =>
    intro s _ hso
    rw [g2Run_pure, PMF.toOuterMeasure_map_apply]
    exact g2Relate_badProb_le saltBits outBits κ s hso m
  | liftBind q k m _ ih =>
    intro s hinv hso
    cases q with
    | inl u =>
      have hfree : OracleComp.query (Sum.inl u) >>= k =
          ProbOracleComp.sample (ProbComp.unifFin u) >>= k := by
        rw [ProbOracleComp.sample_unifFin]
      simp only [Sum.elim_inl, Nat.add_zero]
      rw [hfree, g2Run_sample_bind]
      exact PMF.toOuterMeasure_bind_le _ _ _ fun v => ih v s hinv hso
    | inr q => exact g2_step_nonReveal_bound saltBits outBits κ C q k hinv hso ih

/-! ### Main theorem for honest committer (`0 ∉ C`) -/

/-- When the committer is honest (`0 ∉ C`, covering both `C = ∅` and `C = {1}`), `roCommitProtocol`
realizes `fcom` via `roCommitSim` with dummy-adversary distinguishing advantage at most
`(pZ.eval κ - 1) / 2 ^ saltBits κ`. -/
theorem advantage_roCommit_honestCommitter (saltBits outBits : ℕ → ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) C Z κ z ≤
      ((pZ.eval κ - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ := by
  have hsim := g2_simulates_g1 saltBits outBits κ C (Z κ z)
  have hideal : (exec fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z).eval =
      PMF.map Prod.fst
        (ProbOracleComp.runWith (honestStep false saltBits outBits κ C) (Z κ z) {}) := by
    simpa only [← hsim, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map_const] using
      (g2_to_ideal saltBits outBits h0 Z κ z).symm
  rw [advantage, real_to_g0 saltBits outBits h0 Z κ z, hideal]
  until_bad using g1_g0_identicalUntilBad saltBits outBits κ C
  rw [← hsim, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv]
  have hle := g2_badProb_le saltBits outBits κ C
    ((hZ κ z).of_le fun | .inl _ => Nat.zero_le 1 | .inr _ => le_rfl)
    {} g2Inv_init rfl
  have hpot0 : g2Pot {} (pZ.eval κ) = pZ.eval κ - 1 := by
    simp only [g2Pot, List.length_nil, Nat.zero_add]
    split_ifs with hq <;> omega
  simpa only [hpot0] using hle

end Cslib.Crypto.Protocols.UC

end
