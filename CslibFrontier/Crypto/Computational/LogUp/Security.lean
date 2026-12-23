/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Crypto.Computational.LogUp.Scheme
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.LogUp
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Soundness, completeness, IP membership, and lazy-ROM bounds for explicit-input LogUp checks

This module builds on `Cslib.Crypto.Protocols.LogUp` and
`CslibFrontier.Crypto.Computational.LogUp.Scheme` to prove statistical completeness and soundness,
`IP` membership on explicit-list prime-modulus promise domains, and lazy random-oracle Fiat-Shamir
bounds for the **explicit-input, uncommitted, non-succinct, single-column prime-field**
multiset-product and logarithmic-derivative identity-check steps.

It **falls short of end-to-end security for Haböck's LogUp polynomial IOP** ([Habock2022], IACR
ePrint 2022/1530) and **falls short of Bayer and Groth's committed grand-product argument**
(EUROCRYPT 2012): full committed PIOP / succinct argument security remains open.

1. **Plain-model explicit-input identity-check reductions
   (`grandProdExplicitCheckReduction_complete`, `grandProdExplicitCheckReduction_sound_of_ne`,
   `logUpExplicitCheckReduction_complete`, `logUpExplicitCheckReduction_sound_of_invalid`):**
   exact `= 1` completeness and Schwartz-Zippel soundness `max a.length b.length / |F|` for the
   zero-message explicit multiset-product check, plus pole-avoidance completeness
   (`≥ 1 - |t.toFinset| / q`) and unconditional soundness `((|f.toFinset ∪ t.toFinset| - 1) / q)`
   for the explicit single-column prime-field logarithmic-derivative check over `ZMod q`.
2. **Word-level statistical completeness/soundness, asymptotic `Negligible` soundness, and `IP`
   membership (`grandProdExplicitWordVerifier_complete`, `grandProdExplicitWordVerifier_sound`,
   `grandProdExplicitWordVerifier_negligible_sound`, `grandProdExplicitCheck_mem_IP`,
   `logUpExplicitWordVerifier_complete`, `logUpExplicitWordVerifier_sound`,
   `logUpExplicitWordVerifier_negligible_sound`, `logUpExplicitCheck_mem_IP`):** proves
   completeness and unconditional statistical soundness against all stateful randomized word
   provers `Cslib.Complexity.Prover Unit`, asymptotic negligible soundness bounds, and `IP`
   membership on explicit-list prime-modulus promise domains guarded by
   `4 * max |left| |right| ≤ q` and `4 * (|witness| + |table|) ≤ q`.
3. **Explicit-input lazy-ROM Fiat-Shamir completeness and adaptive soundness
   (`fsGrandProdExplicitCheck_complete_rom`, `fsGrandProdExplicitCheck_sound_rom_le`,
   `fsLogUpExplicitCheck_complete_rom`, `fsLogUpExplicitCheck_sound_rom_le`):** in the lazy
   list-memoized random-oracle model, `Q`-query adaptive probabilistic provers win the
   explicit-input identity-check games with probability at most `(Q + 1) * (D / q)` (multiset
   product) and `(Q + 1) * ((S - 1) / q)` (logarithmic derivative).
4. **Negative refutation (`grandProdExplicitWordVerifier_le_one_rejects`):** proves that `q ≤ 1` is
   deterministically rejected with acceptance probability `0`. Concrete boundary counterexamples
   live in `CslibFrontierTests.Crypto.LogUpSecurity`.

## Scope

Carrying forward `CslibFrontier.Crypto.Protocols.LogUp` and
`CslibFrontier.Crypto.Computational.LogUp.Scheme`:

* All verifiers inspect the full witness/column and table lists in the clear (`OracleSpec.empty`,
  `witness := Unit`): polynomial commitments, PIOP oracles, post-`β` helper/reciprocal polynomials,
  multivariate sumcheck over the boolean hypercube (cf. `Cslib.Interactive.Sumcheck`),
  succinctness, zero-knowledge/hiding, multi-column batching (see
  `CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable` for algebraic batching), and extension
  fields are out of scope.
* `grandProdExplicitWordVerifier` makes zero prover queries
  (`grandProdExplicitWordVerifier_complete` holds for every prover `P`), and
  `fsGrandProdExplicitCheckROM` takes `(a, b)` with no proof argument.
* `logUpExplicitHonestWordProver` and `fsLogUpExplicitProveROM` compute the entire multiplicity
  vector `m` deterministically in polynomial time directly from the verifier's own public input
  `(f, t)`. Hence `grandProdExplicitCheck_mem_IP` and `logUpExplicitCheck_mem_IP` place
  explicit-list prime-modulus promise problems (already decidable in deterministic polynomial time)
  into `IP` via these identity-check verifiers rather than modeling committed or succinct arguments.
* No primary-source `register_result` entry is claimed.

## Main definitions

* `Cslib.Crypto.LogUp.grandProdExplicitIPVerifier`, `Cslib.Crypto.LogUp.logUpExplicitIPVerifier`:
  guarded strict oracle-PPT verifiers for `IP` membership of the explicit-list prime-modulus
  promise problems.
* `Cslib.Crypto.LogUp.fsGrandProdExplicitCheckROM`,
  `Cslib.Crypto.LogUp.fsGrandProdExplicitCheckGame`: lazy-ROM Fiat-Shamir explicit multiset-product
  checker (zero proof argument) and adaptive soundness game.
* `Cslib.Crypto.LogUp.fsLogUpExplicitCheckROM`, `Cslib.Crypto.LogUp.fsLogUpExplicitProveROM`,
  `Cslib.Crypto.LogUp.fsLogUpExplicitCheckGame`: lazy-ROM Fiat-Shamir explicit
  logarithmic-derivative multiplicity producer, checker, and adaptive soundness game.

## Main results

* `Cslib.Crypto.LogUp.grandProdExplicitCheckReduction_complete`,
  `Cslib.Crypto.LogUp.grandProdExplicitCheckReduction_sound_of_ne`,
  `Cslib.Crypto.LogUp.logUpExplicitCheckReduction_complete`,
  `Cslib.Crypto.LogUp.logUpExplicitCheckReduction_sound_of_invalid`: plain-model completeness and
  soundness for the explicit-input identity-check reductions.
* `Cslib.Crypto.LogUp.grandProdExplicitWordVerifier_complete`,
  `Cslib.Crypto.LogUp.grandProdExplicitWordVerifier_sound`,
  `Cslib.Crypto.LogUp.grandProdExplicitWordVerifier_negligible_sound`,
  `Cslib.Crypto.LogUp.grandProdExplicitCheck_mem_IP`: word-level explicit grand-product bounds and
  `IP` membership.
* `Cslib.Crypto.LogUp.logUpExplicitWordVerifier_complete`,
  `Cslib.Crypto.LogUp.logUpExplicitWordVerifier_sound`,
  `Cslib.Crypto.LogUp.logUpExplicitWordVerifier_negligible_sound`,
  `Cslib.Crypto.LogUp.logUpExplicitCheck_mem_IP`: word-level explicit LogUp bounds and `IP`
  membership.
* `Cslib.Crypto.LogUp.fsGrandProdExplicitCheck_complete_rom`,
  `Cslib.Crypto.LogUp.fsGrandProdExplicitCheck_sound_rom_le`,
  `Cslib.Crypto.LogUp.fsLogUpExplicitCheck_complete_rom`,
  `Cslib.Crypto.LogUp.fsLogUpExplicitCheck_sound_rom_le`: completeness and adaptive `Q`-query
  lazy-ROM Fiat-Shamir identity-check bounds.
* `Cslib.Crypto.LogUp.grandProdExplicitWordVerifier_le_one_rejects`: deterministic rejection for
  `q ≤ 1`.
-/

public section

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Crypto.Protocols.LogUp Cslib.Interactive
  Cslib.ProbComp Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

namespace Cslib.Crypto.LogUp

/-! ### Shared probability, sampling, and random-oracle helpers -/

private theorem acceptProb_sampleModNat_le (width q : ℕ) [NeZero q]
    (check : ℕ → Bool) (P : Complexity.Prover Unit) (S : Set (ZMod q))
    (hcheck : ∀ γ : ℕ, check γ = true → (γ : ZMod q) ∈ S) :
    acceptProb (do
      let γ ← ProbOracleComp.sample (sampleModNat width q)
      return check γ) P ≤
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure S + (q : ℝ≥0∞) / 2 ^ width := by
  rw [acceptProb_sample_bind]
  refine (tsum_le_tsum fun γ => ?_).trans
    (by rw [← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_map_apply]
        exact (closeTo_uniform_sampleModNat width q).symm S)
  by_cases hmem : (γ : ZMod q) ∈ S
  · simp only [Set.mem_preimage, hmem, Set.indicator_of_mem]
    exact mul_le_of_le_one_right zero_le (_root_.PMF.coe_le_one _ true)
  · have hc : check γ = false := Bool.eq_false_iff.mpr fun h => hmem (hcheck γ h)
    simp [hc, hmem, acceptProb, Prover.run_pure]

private theorem uniform_pole_avoidance_compl_le (q : ℕ) [NeZero q] (t : List (ZMod q)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | ∀ y ∈ t, β + y ≠ 0}ᶜ ≤
      (t.toFinset.card : ℝ≥0∞) / q := by
  classical
  refine (MeasureTheory.OuterMeasure.mono _ (s₂ := (t.toFinset.image (-·) : Set (ZMod q)))
    fun β hβ => ?_).trans ?_
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hβ
    obtain ⟨y, hy, hy0⟩ := hβ
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨y, List.mem_toFinset.mpr hy, (eq_neg_iff_add_eq_zero.mpr hy0).symm⟩)
  · change (PMF.uniformOfFintype (ZMod q)).toOuterMeasure _ ≤ _
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, ZMod.card q,
      ← div_eq_mul_inv]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr Finset.card_image_le) _

private theorem rom_query_game_sound_le {Query : Type} [BEq Query] [LawfulBEq Query]
    (q : ℕ) [NeZero q] (ε : ℝ≥0∞)
    (P : ProbOracleComp (fun _ : Query => ZMod q) Query) {Q : ℕ} (hQ : P.IsQueryBounded Q)
    (cond : Query → Prop) [DecidablePred cond]
    (check : Query → ZMod q → Bool)
    (hstep : ∀ query, cond query →
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {v | check query v = true} ≤ ε) :
    (ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
      (do
        let key ← P
        let v ← ProbOracleComp.query key
        return decide (cond key) && check key v) []).toOuterMeasure {r | r.1 = true} ≤
      (Q + 1 : ℝ≥0∞) * ε := by
  let game : ProbOracleComp (fun _ : Query => ZMod q) Bool := do
    let key ← P
    let v ← ProbOracleComp.query key
    return decide (cond key) && check key v
  let bad (cache : List (Query × ZMod q)) : Prop :=
    ∃ e ∈ cache, cond e.1 ∧ check e.1 e.2 = true
  refine le_trans (b := (ProbOracleComp.runWith
      (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q)) game []).toOuterMeasure
      {r | bad r.2}) ?_ ?_
  · refine PMF.toOuterMeasure_mono _ fun ⟨_, cache'⟩ ⟨htrue, hmem⟩ => ?_
    supp_cases hmem [game, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure] with ⟨⟨key, c1⟩, _, ⟨v, c2⟩, hqm, rfl, rfl⟩
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq] at htrue
    refine ⟨(key, v), ?_, htrue.1, htrue.2⟩
    rcases (RandomOracle.mem_support_memoize_iff _ key c1 (v, cache')).mp hqm with
      ⟨hlookup, hnext⟩ | ⟨_, _, hnext⟩
    · dsimp only at hlookup hnext
      obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlookup
      simp [hnext, hlist]
    · dsimp only at hnext
      exact hnext ▸ List.mem_cons_self
  · have hQ_game : game.IsQueryBounded (Q + 1) :=
      hQ.bind_on_support fun key _ =>
        (OracleComp.IsCostBounded.query (spec := _)
          (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr key)).bind fun _ => .pure _ 0
    simpa only [Nat.cast_add, Nat.cast_one, mul_zero, add_zero] using
      ProbOracleComp.toOuterMeasure_bad_le (bad := bad) (fun _ => 1) (fun _ => ε) 0
        (fun query cache hgood => by
          simp only [Nat.cast_one, one_mul]
          cases hlu : cache.lookup query with
          | some v =>
            rw [memoize_of_some _ _ _ _ hlu]
            simp [PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply, hgood]
          | none =>
            rw [memoize_of_none _ _ _ hlu]
            change ((PMF.uniformOfFintype (ZMod q)).map
              fun v => (v, (query, v) :: cache)).toOuterMeasure {x | bad x.2} ≤ ε
            rw [PMF.toOuterMeasure_map_apply,
              show (fun v => (v, (query, v) :: cache)) ⁻¹' {x | bad x.2} =
                {v | cond query ∧ check query v = true} from
                Set.ext fun v => by
                  simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad, List.mem_cons,
                    exists_eq_or_imp]
                  exact or_iff_left fun h => absurd h hgood]
            by_cases hc : cond query
            · simpa [hc] using hstep query hc
            · simp [hc])
        (fun _ _ _ _ _ _ => by simp) hQ_game hQ_game (s := []) (by simp [bad])

private theorem logUpMultsWord_getD_eq {q : ℕ} (hp : Nat.Prime q) {f t : List ℕ}
    (j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length) :
    (logUpMultsWord q f t).getD j.val 0 =
      (f.map (Nat.cast : ℕ → ZMod q)).count (t.map (Nat.cast : ℕ → ZMod q))[j] := by
  have hlt : j.val < t.length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ ((logUpMultsWord_length hp.pos f t).symm ▸ hlt)]
  simp only [logUpMultsWord, hp.ne_zero, ↓reduceIte, Fin.getElem_fin, List.getElem_map,
    List.count_eq_countP, List.countP_map]
  refine congrArg (List.countP · f) (funext fun z => Bool.eq_iff_iff.mpr ?_)
  simpa [Function.comp_def, beq_iff_eq] using (ZMod.natCast_eq_natCast_iff' z t[j.val] q).symm

private theorem defaultCoinWidth_err_le_one_third {a q : ℕ} (hq : 0 < q) (h : 4 * a ≤ q) :
    (a : ℝ≥0∞) / q + (q : ℝ≥0∞) / 2 ^ defaultCoinWidth q ≤ 1 / 3 := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpowR : (q : ℝ) * 2 ^ 64 ≤ (2 : ℝ) ^ defaultCoinWidth q := by
    exact_mod_cast (show q * 2 ^ 64 ≤ 2 ^ defaultCoinWidth q by
      rw [defaultCoinWidth, pow_add]
      exact Nat.mul_le_mul_right _ ((Nat.lt_size_self q).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))))
  ennreal_to_real
  have h1 : (a : ℝ) / q ≤ 1 / 4 := (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr (by
    have : (4 * a : ℝ) ≤ q := by exact_mod_cast h
    linarith)
  have h2 : (q : ℝ) / 2 ^ defaultCoinWidth q ≤ (2 : ℝ)⁻¹ ^ 64 := by
    rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hpowR
  linarith [show (2 : ℝ)⁻¹ ^ 64 ≤ 1 / 12 by norm_num]

private theorem logUpExplicitCheckCond_honest {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hnodup : t.Nodup) (hf : f.length < q) (hsub : ∀ x ∈ f, x ∈ t) {β : ZMod q}
    (htβ : ∀ y ∈ t, β + y ≠ 0) :
    logUpExplicitCheckCond q f t (t.map (fun y => f.count y)) β := by
  have hget (j : Fin t.length) : (t.map (fun y => f.count y)).getD j.val 0 = f.count t[j] := by
    rw [List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ j.isLt)]
    simp
  exact ⟨hnodup, hf, List.length_map _, fun j => hget j ▸ List.count_le_length.trans_lt hf,
    fun x hx => htβ x (hsub x hx), htβ, logUp_complete_eval hnodup hsub hget β⟩

private theorem toOuterMeasure_logUpExplicitCheckCond_le {q : ℕ} [Fact (Nat.Prime q)]
    {f t : List (ZMod q)} (hbad : ¬ (t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t)) (m : List ℕ) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | logUpExplicitCheckCond q f t m β} ≤
      ((f.toFinset ∪ t.toFinset).card - 1 : ℝ≥0∞) / q := by
  by_cases hpre : t.Nodup ∧ f.length < q ∧ m.length = t.length ∧
      ∀ j : Fin t.length, m.getD j.val 0 < q
  · rcases hpre with ⟨hnodup, hf, _, hm_lt⟩
    have hex : ∃ x ∈ f, x ∉ t := by
      by_contra h
      push Not at h
      exact hbad ⟨hnodup, hf, h⟩
    have hU := toOuterMeasure_logUp_eval_eq_le hnodup hf hm_lt (Or.inl hex)
    rw [show (((f.toFinset ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0∞) =
      ((f.toFinset ∪ t.toFinset).card : ℝ≥0∞) - 1 by
      cases (f.toFinset ∪ t.toFinset).card <;> simp] at hU
    exact (MeasureTheory.OuterMeasure.mono _
      (s₁ := {β : ZMod q | logUpExplicitCheckCond q f t m β}) fun _ h => h.2.2.2.2).trans hU
  · rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ _ (h : logUpExplicitCheckCond q f t m _) => hpre ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩]
    exact zero_le

private theorem grandProdExplicitCheckReduction_outputOn (F : Type) [CommRing F] [Fintype F]
    [DecidableEq F] (ab : List F × List F) (τ : Spec.Transcript (grandProdExplicitCheckSpec F)) :
    (grandProdExplicitCheckReduction F).verifier.outputOn ab τ =
      if (ab.1.map (τ.1 + ·)).prod = (ab.2.map (τ.1 + ·)).prod then some () else none := by
  simp only [Verifier.outputOn, grandProdExplicitCheckReduction, grandProdExplicitCheckSpec,
    Spec.Transcript.challenges, OracleComp.interpret_pure]
  rfl

private theorem logUpExplicitCheckReduction_outputOn (q : ℕ) [Fact (Nat.Prime q)]
    (ft : List (ZMod q) × List (ZMod q)) (τ : Spec.Transcript (logUpExplicitCheckSpec q)) :
    (logUpExplicitCheckReduction q).verifier.outputOn ft τ =
      open Classical in
        if logUpExplicitCheckCond q ft.1 ft.2 τ.1 τ.2.1 then some () else none := by
  classical
  change (if decide (logUpExplicitCheckCond q ft.1 ft.2 τ.1 τ.2.1) then some () else none) = _
  simp only [decide_eq_true_eq]

/-! ### Plain-model explicit-input completeness and soundness -/

/-- Completeness for the explicit-input multiset-product identity-check step
`grandProdExplicitCheckReduction F` (after Bayer-Groth; falls short of Bayer and Groth's committed
grand-product argument because both lists are public and there are zero prover messages): exact
`= 1` completeness for multiset equality over any finite commutative ring `F`. -/
theorem grandProdExplicitCheckReduction_complete (F : Type) [CommRing F] [Fintype F]
    [DecidableEq F] :
    (grandProdExplicitCheckReduction F).Complete World.plain
      (fun ab _ => Multiset.ofList ab.1 = Multiset.ofList ab.2) Accept 0 := by
  intro ab _ hab
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [grandProdExplicitCheckReduction_outputOn]
  simp only [grandProdExplicitCheckReduction, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ => le_of_eq ?_
  have hprod : (ab.1.map fun x : F => γ + x).prod = (ab.2.map fun x : F => γ + x).prod := by
    simpa only [Multiset.prod_coe, Multiset.map_coe] using
      congrArg (fun s => (Multiset.map (γ + ·) s).prod) hab
  refine (PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ⟨?_, trivial⟩)
  simp [hprod]

/-- Unconditional per-instance soundness for the explicit-input multiset-product identity-check
step `grandProdExplicitCheckReduction F` (after Bayer-Groth; falls short of a committed
grand-product argument): on any distinct multisets over a finite integral domain `F`, every prover
strategy is accepted with probability at most `max ab.1.length ab.2.length / Fintype.card F`. -/
theorem grandProdExplicitCheckReduction_sound_of_ne (F : Type) [CommRing F] [IsDomain F]
    [Fintype F] [DecidableEq F] {ab : List F × List F}
    (hne : Multiset.ofList ab.1 ≠ Multiset.ofList ab.2)
    {α : Type} (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (grandProdExplicitCheckSpec F) α)) :
    (World.plain.eval ((grandProdExplicitCheckReduction F).verifier.execute ab P)).toOuterMeasure
        {r | r.output.isSome} ≤
      (max ab.1.length ab.2.length : ℝ≥0∞) / Fintype.card F := by
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [grandProdExplicitCheckReduction_outputOn]
  simp only [grandProdExplicitCheckReduction, runStrategy, plainLaw_bind, plainLaw_sample,
    plainLaw_pure, PMF.pure_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply,
    grandProdExplicitCheckSpec]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun strat => ?_
  rw [ProbComp.eval_uniform]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine (tsum_le_tsum (g := {γ : F | (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod}.indicator
    (PMF.uniformOfFintype F)) fun γ => ?_).trans ?_
  · by_cases h : (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod
    · simp only [Set.mem_ofPred_eq, h, Set.indicator_of_mem]
      exact mul_le_of_le_one_right zero_le
        (Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => by simp)
    · simp [h]
  · rw [← PMF.toOuterMeasure_apply,
      ← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
    exact toOuterMeasure_grandProd_eval_eq_le hne

/-- Completeness for the explicit-input single-column prime-field logarithmic-derivative check
step `logUpExplicitCheckReduction q` (after Haböck; falls short of Haböck's committed LogUp PIOP):
when `t.Nodup`, `f.length < q`, and `∀ x ∈ f, x ∈ t`, the honest prover is rejected only when `β`
hits `-y` for some `y ∈ t`, giving failure probability at most `t.toFinset.card / q`. -/
theorem logUpExplicitCheckReduction_complete (q : ℕ) [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hnodup : t.Nodup) (hf : f.length < q) (hsub : ∀ x ∈ f, x ∈ t) :
    (World.plain.eval ((logUpExplicitCheckReduction q).run (f, t) ())).toOuterMeasure
        {r | ¬ r.output.isSome} ≤
      (t.toFinset.card : ℝ≥0∞) / q := by
  classical
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [logUpExplicitCheckReduction_outputOn]
  simp only [logUpExplicitCheckReduction, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_pure_apply, logUpExplicitCheckSpec, Set.mem_preimage, Set.mem_ofPred_eq,
    ProbComp.eval_uniform]
  refine (tsum_le_tsum fun β => ?_).trans
    (PMF.toOuterMeasure_apply _ _ ▸ uniform_pole_avoidance_compl_le q t)
  by_cases htβ : ∀ y ∈ t, β + y ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (logUpExplicitCheckCond_honest hnodup hf hsub htβ))]
    simp
  · exact (mul_le_of_le_one_right zero_le (by split_ifs <;> simp)).trans
      (le_of_eq (by simp [Set.mem_ofPred_eq, htβ]))

/-- Unconditional per-instance soundness for the explicit-input single-column prime-field
logarithmic-derivative check step `logUpExplicitCheckReduction q` (after Haböck; falls short of
Haböck's committed LogUp PIOP): whenever `(f, t)` fails
`t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t`, every adaptive prover strategy is accepted with
probability at most `((f.toFinset ∪ t.toFinset).card - 1) / q`. -/
theorem logUpExplicitCheckReduction_sound_of_invalid (q : ℕ) [Fact (Nat.Prime q)]
    {f t : List (ZMod q)} (hbad : ¬ (t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t))
    {α : Type} (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (logUpExplicitCheckSpec q) α)) :
    (World.plain.eval ((logUpExplicitCheckReduction q).verifier.execute (f, t) P)).toOuterMeasure
        {r | r.output.isSome} ≤
      ((f.toFinset ∪ t.toFinset).card - 1 : ℝ≥0∞) / q := by
  classical
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [logUpExplicitCheckReduction_outputOn]
  simp only [logUpExplicitCheckReduction, runStrategy, plainLaw_bind, plainLaw_sample,
    plainLaw_pure, PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_pure_apply, logUpExplicitCheckSpec, Set.mem_preimage, Set.mem_ofPred_eq,
    ProbComp.eval_uniform]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun _ =>
    Probability.PMF.tsum_mul_le_of_forall_le _ fun ⟨m, cont⟩ => ?_
  refine (tsum_le_tsum (g := {β : ZMod q | logUpExplicitCheckCond q f t m β}.indicator
    (PMF.uniformOfFintype (ZMod q))) fun β => ?_).trans
    (PMF.toOuterMeasure_apply _ _ ▸ toOuterMeasure_logUpExplicitCheckCond_le hbad m)
  by_cases h : logUpExplicitCheckCond q f t m β
  · rw [Set.indicator_of_mem h]
    exact mul_le_of_le_one_right zero_le
      (Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => by split_ifs <;> simp)
  · simp [h]

/-! ### Word-level explicit-input completeness, soundness, `Negligible`, and `IP` membership -/

/-- Exact `= 1` completeness of the zero-query explicit-input verifier
`grandProdExplicitWordVerifier` against every prover `P` (falls short of a committed grand-product
argument because both columns are public and no prover messages are read). -/
theorem grandProdExplicitWordVerifier_complete (coinWidth : ℕ) (inst : GrandProdInstance)
    (hvalid : inst.Valid) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (grandProdExplicitWordVerifier coinWidth inst) P = 1 := by
  rcases hvalid with ⟨hq, hmult⟩
  simp only [grandProdExplicitWordVerifier, decide_eq_true hq, ↓reduceIte, acceptProb_sample_bind]
  suffices ∀ γ,
      acceptProb (return grandProdCheckWord inst.modulus γ inst.left inst.right) P = 1 by
    simp only [this, mul_one]
    exact PMF.tsum_coe _
  intro γ
  have hcheck : grandProdCheckWord inst.modulus γ inst.left inst.right = true := by
    rw [grandProdCheckWord_iff hq]
    simpa only [Multiset.prod_coe, Multiset.map_coe, List.map_map, Function.comp_def] using
      congrArg (fun s => (Multiset.map ((γ : ZMod inst.modulus) + ·) s).prod) hmult
  simp [hcheck, acceptProb, Prover.run_pure]

/-- Unconditional statistical soundness of the explicit-input word verifier
`grandProdExplicitWordVerifier` against all stateful randomized word provers
`Cslib.Complexity.Prover Unit` (falls short of a committed grand-product argument). -/
theorem grandProdExplicitWordVerifier_sound (coinWidth : ℕ) (inst : GrandProdInstance)
    (hp : Nat.Prime inst.modulus) (hbad : ¬ inst.Valid) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (grandProdExplicitWordVerifier coinWidth inst) P ≤
      (max inst.left.length inst.right.length : ℝ≥0∞) / inst.modulus +
        (inst.modulus : ℝ≥0∞) / 2 ^ coinWidth := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  have hU := toOuterMeasure_grandProd_eval_eq_le
    (show Multiset.ofList (inst.left.map (Nat.cast : ℕ → ZMod inst.modulus)) ≠
      Multiset.ofList (inst.right.map (Nat.cast : ℕ → ZMod inst.modulus)) from
      fun heq => hbad ⟨hp.one_lt, heq⟩)
  simp only [grandProdExplicitWordVerifier, decide_eq_true hp.one_lt, ↓reduceIte]
  rw [← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
  refine (acceptProb_sampleModNat_le coinWidth inst.modulus
    (fun γ => grandProdCheckWord inst.modulus γ inst.left inst.right) P _ fun γ h => ?_).trans
    (by simpa only [List.length_map, ZMod.card inst.modulus] using add_le_add hU le_rfl)
  simpa only [Set.mem_ofPred_eq, List.map_map, Function.comp_def] using
    (grandProdCheckWord_iff hp.one_lt inst.left inst.right).mp h

/-- Asymptotic `Negligible` soundness error of the explicit-input word verifier
`grandProdExplicitWordVerifier` for any family of invalid prime-modulus instances with polynomially
bounded column lengths, whenever `1 / q n` and `q n / 2 ^ coinWidth n` are negligible (falls short
of committed argument security). -/
theorem grandProdExplicitWordVerifier_negligible_sound
    {coinWidth : ℕ → ℕ} {inst : ℕ → GrandProdInstance}
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hbad : ∀ n, ¬ (inst n).Valid)
    (hlen₁ : PolynomiallyBounded fun n => (inst n).left.length)
    (hlen₂ : PolynomiallyBounded fun n => (inst n).right.length)
    (hq_neg : Negligible fun n => (1 / (inst n).modulus : ℝ≥0))
    (hwidth_neg : Negligible fun n => ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n)
    (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb (grandProdExplicitWordVerifier (coinWidth n) (inst n))
        (P n)).toNNReal := by
  have hlen : PolynomiallyBounded fun n => (inst n).left.length + (inst n).right.length :=
    hlen₁.add hlen₂
  negligible using fun n => by
    have : NeZero (inst n).modulus := ⟨(hp n).ne_zero⟩
    have hmax : max ((inst n).left.length : ℝ≥0∞) (inst n).right.length ≤
        (((inst n).left.length + (inst n).right.length : ℕ) : ℝ≥0∞) := by
      rw [← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
      exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hs := (grandProdExplicitWordVerifier_sound (coinWidth n) (inst n) (hp n) (hbad n)
      (P n)).trans (add_le_add (ENNReal.div_le_div_right hmax _) le_rfl)
    refine (?_ : _ ≤ ((inst n).left.length + (inst n).right.length : ℕ) *
      (1 / (inst n).modulus : ℝ≥0) + ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n)
    rw [mul_one_div]
    ennreal_to_nnreal using hs

/-- Guarded zero-query explicit-input grand-product verifier for `IP` membership on explicit-list
prime-modulus inputs. -/
@[expose] noncomputable def grandProdExplicitIPVerifier (inst : GrandProdInstance) :
    FunctionOracleComp Unit Bool :=
  if decide (4 * max inst.left.length inst.right.length ≤ inst.modulus) then
    grandProdExplicitWordVerifier (defaultCoinWidth inst.modulus) inst
  else
    pure false

/-- `grandProdExplicitIPVerifier` runs in strict oracle polynomial time on `encGrandProdInstance`.
-/
theorem isOraclePPTOn_grandProdExplicitIPVerifier :
    IsOraclePPTOn encGrandProdInstance encBool grandProdExplicitIPVerifier := by
  unfold grandProdExplicitIPVerifier
  exact IsOraclePPTOn.cond (by polytime) isOraclePPTOn_grandProdExplicitWordVerifier_default
    ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- Explicit-input multiset-product check step (after Bayer-Groth): falls short of a committed or
succinct grand-product argument (places the explicit-list prime-modulus multiset-equality promise
problem, already decidable in deterministic polynomial time, into `Cslib.Complexity.IP` via the
zero-query verifier `grandProdExplicitIPVerifier`). -/
theorem grandProdExplicitCheck_mem_IP :
    {a : PrimeGrandProdInstance |
      4 * max a.val.left.length a.val.right.length ≤ a.val.modulus ∧ a.val.Valid} ∈
      IP encPrimeGrandProdInstance := by
  have hV : IsOraclePPTOn encPrimeGrandProdInstance encBool
      (fun a => grandProdExplicitIPVerifier a.val) :=
    isOraclePPTOn_grandProdExplicitIPVerifier.preprocess
      (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl)
  refine mem_IP_of hV ⟨fun a ⟨hm, hvalid⟩ => ?_, fun a hnot P => ?_⟩ le_rfl le_rfl
  · refine ⟨Complexity.Prover.const [], ?_⟩
    simpa [grandProdExplicitIPVerifier, hm, grandProdExplicitWordVerifier_complete _ _ hvalid] using
      (ENNReal.div_le_of_le_mul (by norm_num) : (2 / 3 : ℝ≥0∞) ≤ 1)
  · by_cases hm : 4 * max a.val.left.length a.val.right.length ≤ a.val.modulus
    · have hs := grandProdExplicitWordVerifier_sound (defaultCoinWidth a.val.modulus) a.val
        a.property (fun hv => hnot ⟨hm, hv⟩) P
      rw [← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)] at hs
      simpa [grandProdExplicitIPVerifier, hm] using
        hs.trans (defaultCoinWidth_err_le_one_third a.property.pos hm)
    · simp [grandProdExplicitIPVerifier, hm, acceptProb, Prover.run_pure]

/-- Statistical completeness of the explicit-input word verifier `logUpExplicitWordVerifier` with
the deterministic polytime honest prover `logUpExplicitHonestWordProver` (after Haböck; falls short
of Haböck's committed LogUp PIOP): failure probability is at most
`|tZ.toFinset| / q + q / 2 ^ coinWidth`. -/
theorem logUpExplicitWordVerifier_complete (coinWidth : ℕ) (inst : LogUpInstance)
    (hp : Nat.Prime inst.modulus) (hvalid : inst.Valid) :
    1 - (((inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).toFinset.card : ℝ≥0∞) /
        inst.modulus + (inst.modulus : ℝ≥0∞) / 2 ^ coinWidth) ≤
      Complexity.acceptProb (logUpExplicitWordVerifier coinWidth inst)
        (logUpExplicitHonestWordProver inst) := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  rcases hvalid with ⟨hwf, hsub⟩
  set m := logUpMultsWord inst.modulus inst.witness inst.table
  have hlen : m.length = inst.table.length := logUpMultsWord_length hp.pos _ _
  have hlim : (encList encNat m).length ≤ multListLimit inst.modulus inst.table :=
    length_encList_logUpMultsWord_le hwf.2.2 _
  have hadm : logUpMultsAdmissibleWord inst.modulus inst.table m = true := by
    simp only [logUpMultsAdmissibleWord, decide_eq_true hlen, Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
    exact logUpMultsWord_mem_lt hwf.2.2 _
  have hacc : Complexity.acceptProb (logUpExplicitWordVerifier coinWidth inst)
      (logUpExplicitHonestWordProver inst) =
      ((ProbComp.eval (sampleModNat coinWidth inst.modulus)).map
        fun β => logUpFracCheckWord inst.modulus β inst.witness inst.table m) true := by
    simp only [logUpExplicitWordVerifier, (logUpWellFormedWord_iff inst).mpr hwf, ↓reduceIte,
      acceptProb, Prover.run_bind, Prover.run_map, Prover.run_query,
      logUpExplicitHonestWordProver, Prover.const, Prover.stateless, StateT.run,
      _root_.PMF.pure_bind, _root_.PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
    rw [List.take_of_length_le hlim, decodeMultsWord_encList]
    simp only [hadm, ↓reduceIte, Prover.run_bind, Prover.run_sample, Prover.run_pure,
      _root_.PMF.bind_bind, _root_.PMF.pure_bind, PMF.map, Function.comp_def]
  rw [hacc, Probability.PMF.map_apply_eq_toOuterMeasure]
  refine (Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le _
    {β : ZMod inst.modulus | ∀ y ∈ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus), β + y ≠ 0}
    (((closeTo_uniform_sampleModNat coinWidth inst.modulus).symm _).trans
      (add_le_add (uniform_pole_avoidance_compl_le inst.modulus _) le_rfl))).trans ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact MeasureTheory.OuterMeasure.mono _ fun β hmem => (logUpFracCheckWord_iff hp hlen).mpr
      ⟨fun x hx => hmem _ (hsub x hx), fun y hy => hmem _ (List.mem_map.mpr ⟨y, hy, rfl⟩),
        logUp_complete_eval hwf.2.1 (List.forall_mem_map.mpr hsub)
          (logUpMultsWord_getD_eq hp) (β : ZMod inst.modulus)⟩

/-- Unconditional statistical soundness of the explicit-input word verifier
`logUpExplicitWordVerifier` against all stateful randomized word provers
`Cslib.Complexity.Prover Unit` (after Haböck; falls short of Haböck's committed LogUp PIOP). -/
theorem logUpExplicitWordVerifier_sound (coinWidth : ℕ) (inst : LogUpInstance)
    (hp : Nat.Prime inst.modulus) (hbad : ¬ inst.Valid) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (logUpExplicitWordVerifier coinWidth inst) P ≤
      (((inst.witness.map (Nat.cast : ℕ → ZMod inst.modulus)).toFinset ∪
        (inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).toFinset).card - 1 : ℝ≥0∞) /
        inst.modulus + (inst.modulus : ℝ≥0∞) / 2 ^ coinWidth := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  by_cases hwf : inst.WellFormed
  · have hbadZ : ¬ ((inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).Nodup ∧
        (inst.witness.map (Nat.cast : ℕ → ZMod inst.modulus)).length < inst.modulus ∧
        ∀ x ∈ inst.witness.map (Nat.cast : ℕ → ZMod inst.modulus),
          x ∈ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)) := fun ⟨_, _, hsub⟩ =>
      hbad ⟨hwf, fun x hx => hsub _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
    simp only [logUpExplicitWordVerifier, (logUpWellFormedWord_iff inst).mpr hwf, ↓reduceIte,
      acceptProb, Prover.run_bind, Prover.run_map, Prover.run_query, _root_.PMF.map_bind,
      _root_.PMF.bind_apply]
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun ⟨rawM, s'⟩ => ?_
    set m := decodeMultsWord rawM
    by_cases hadm : logUpMultsAdmissibleWord inst.modulus inst.table m = true
    · simp only [hadm, ↓reduceIte]
      have hm_parts : m.length = inst.table.length ∧ ∀ c ∈ m, c < inst.modulus := by
        simpa [logUpMultsAdmissibleWord, List.all_eq_true] using hadm
      refine (acceptProb_sampleModNat_le coinWidth inst.modulus
        (fun β => logUpFracCheckWord inst.modulus β inst.witness inst.table m)
        { P with init := s' } _ fun β h => ?_).trans
        (add_le_add (toOuterMeasure_logUpExplicitCheckCond_le hbadZ m) le_rfl)
      have hf := (logUpFracCheckWord_iff hp hm_parts.1).mp h
      refine ⟨hwf.2.1, by simpa using hwf.2.2, by simpa using hm_parts.1,
        fun j => by
          rw [List.getD_eq_getElem _ _ (hm_parts.1.symm ▸ by simpa using j.isLt)]
          exact hm_parts.2 _ (List.getElem_mem _),
        List.forall_mem_map.mpr hf.1, List.forall_mem_map.mpr hf.2.1, hf.2.2⟩
    · simp [hadm, Prover.run_pure]
  · have hwf_b : logUpWellFormedWord inst = false :=
      Bool.eq_false_iff.mpr fun h => hwf ((logUpWellFormedWord_iff inst).mp h)
    simp [logUpExplicitWordVerifier, hwf_b, acceptProb, Prover.run_pure]

/-- Asymptotic `Negligible` soundness error of the explicit-input word verifier
`logUpExplicitWordVerifier` for any family of invalid prime-modulus instances with polynomially
bounded witness and table lengths, whenever `1 / q n` and `q n / 2 ^ coinWidth n` are negligible
(falls short of committed LogUp PIOP security). -/
theorem logUpExplicitWordVerifier_negligible_sound
    {coinWidth : ℕ → ℕ} {inst : ℕ → LogUpInstance}
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hbad : ∀ n, ¬ (inst n).Valid)
    (hlen : PolynomiallyBounded fun n => (inst n).witness.length + (inst n).table.length)
    (hq_neg : Negligible fun n => (1 / (inst n).modulus : ℝ≥0))
    (hwidth_neg : Negligible fun n => ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n)
    (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb (logUpExplicitWordVerifier (coinWidth n) (inst n))
        (P n)).toNNReal := by
  negligible using fun n => by
    have : NeZero (inst n).modulus := ⟨(hp n).ne_zero⟩
    have hcard : ((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card +
        ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card ≤
        (inst n).witness.length + (inst n).table.length :=
      add_le_add ((List.toFinset_card_le _).trans (by simp))
        ((List.toFinset_card_le _).trans (by simp))
    have hhs := (logUpExplicitWordVerifier_sound (coinWidth n) (inst n) (hp n) (hbad n)
      (P n)).trans
      (add_le_add (ENNReal.div_le_div_right (tsub_le_self.trans
        (Nat.cast_le.mpr ((Finset.card_union_le _ _).trans hcard))) _) le_rfl)
    refine (?_ : _ ≤ ((inst n).witness.length + (inst n).table.length : ℕ) *
      (1 / (inst n).modulus : ℝ≥0) + ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n)
    rw [mul_one_div]
    ennreal_to_nnreal using hhs

/-- Guarded explicit-input word-level LogUp verifier for `IP` membership on explicit-list
prime-modulus inputs. -/
@[expose] noncomputable def logUpExplicitIPVerifier (inst : LogUpInstance) :
    FunctionOracleComp Unit Bool :=
  if decide (4 * (inst.witness.length + inst.table.length) ≤ inst.modulus) then
    logUpExplicitWordVerifier (defaultCoinWidth inst.modulus) inst
  else
    pure false

/-- `logUpExplicitIPVerifier` runs in strict oracle polynomial time on `encLogUpInstance`. -/
theorem isOraclePPTOn_logUpExplicitIPVerifier :
    IsOraclePPTOn encLogUpInstance encBool logUpExplicitIPVerifier := by
  unfold logUpExplicitIPVerifier
  exact IsOraclePPTOn.cond (by polytime) isOraclePPTOn_logUpExplicitWordVerifier_default
    ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- Explicit-input single-column logarithmic-derivative check step (after Haböck): falls short of
Haböck's committed LogUp PIOP (places the explicit-list prime-modulus lookup-membership promise
problem, already decidable in deterministic polynomial time, into `Cslib.Complexity.IP` via
`logUpExplicitIPVerifier`, whose honest multiplicity list is computable in polynomial time from the
public input). -/
theorem logUpExplicitCheck_mem_IP :
    {a : PrimeLogUpInstance |
      4 * (a.val.witness.length + a.val.table.length) ≤ a.val.modulus ∧ a.val.Valid} ∈
      IP encPrimeLogUpInstance := by
  have hV : IsOraclePPTOn encPrimeLogUpInstance encBool
      (fun a => logUpExplicitIPVerifier a.val) :=
    isOraclePPTOn_logUpExplicitIPVerifier.preprocess
      (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl)
  refine mem_IP_of hV ⟨fun a ⟨hm, hvalid⟩ => ?_, fun a hnot P => ?_⟩ le_rfl le_rfl
  · refine ⟨logUpExplicitHonestWordProver a.val, ?_⟩
    have htot := (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr
      ((List.toFinset_card_le _).trans (by
        simp : (a.val.table.map (Nat.cast : ℕ → ZMod a.val.modulus)).length ≤
          a.val.witness.length + a.val.table.length))) _) le_rfl).trans
      (defaultCoinWidth_err_le_one_third a.property.pos hm)
    have h23 : (2 / 3 : ℝ≥0∞) ≤ 1 - 1 / 3 := by
      ennreal_to_real
      norm_num
    simpa [logUpExplicitIPVerifier, hm] using (h23.trans (tsub_le_tsub_left htot 1)).trans
      (logUpExplicitWordVerifier_complete (defaultCoinWidth a.val.modulus) a.val a.property hvalid)
  · by_cases hm : 4 * (a.val.witness.length + a.val.table.length) ≤ a.val.modulus
    · have hcard : ((a.val.witness.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset ∪
          (a.val.table.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset).card ≤
          a.val.witness.length + a.val.table.length :=
        (Finset.card_union_le _ _).trans (add_le_add ((List.toFinset_card_le _).trans (by simp))
          ((List.toFinset_card_le _).trans (by simp)))
      simpa [logUpExplicitIPVerifier, hm] using
        (logUpExplicitWordVerifier_sound (defaultCoinWidth a.val.modulus) a.val a.property
          (fun hv => hnot ⟨hm, hv⟩) P).trans
        ((add_le_add (ENNReal.div_le_div_right (tsub_le_self.trans (Nat.cast_le.mpr hcard)) _)
          le_rfl).trans (defaultCoinWidth_err_le_one_third a.property.pos hm))
    · simp [logUpExplicitIPVerifier, hm, acceptProb, Prover.run_pure]

/-! ### Explicit-input Fiat-Shamir lazy-ROM identity checks -/

/-- Random-oracle query type for the explicit-input Fiat-Shamir multiset-product identity check:
explicit pair `(a, b)` with no proof component. -/
abbrev FSGrandProdExplicitQuery (q : ℕ) : Type :=
  List (ZMod q) × List (ZMod q)

/-- Explicit-input Fiat-Shamir multiset-product checker in the random-oracle model (after
Bayer-Groth; falls short of a committed Fiat-Shamir grand-product argument because it takes only
explicit lists `(a, b)` with zero proof argument): queries `γ := H(a, b)` and tests
`∏ (γ + x) = ∏ (γ + y)`. -/
@[expose] def fsGrandProdExplicitCheckROM (q : ℕ) (a b : List (ZMod q)) :
    ProbOracleComp (fun _ : FSGrandProdExplicitQuery q => ZMod q) Bool := do
  let γ ← ProbOracleComp.query (a, b)
  return open Classical in decide ((a.map (γ + ·)).prod = (b.map (γ + ·)).prod)

/-- Soundness experiment for an adaptive probabilistic adversary `P` against the explicit-input
Fiat-Shamir multiset-product checker with degree/length cap `D` in the lazy random-oracle model. -/
@[expose] noncomputable def fsGrandProdExplicitCheckGame (q D : ℕ)
    (P : ProbOracleComp (fun _ : FSGrandProdExplicitQuery q => ZMod q)
      (FSGrandProdExplicitQuery q)) :
    ProbOracleComp (fun _ : FSGrandProdExplicitQuery q => ZMod q) Bool := do
  let ab ← P
  let ok ← fsGrandProdExplicitCheckROM q ab.1 ab.2
  return open Classical in
    decide (Multiset.ofList ab.1 ≠ Multiset.ofList ab.2 ∧ max ab.1.length ab.2.length ≤ D) && ok

/-- Perfect completeness of the explicit-input lazy-ROM Fiat-Shamir multiset-product check
`fsGrandProdExplicitCheckROM` when `Multiset.ofList a = Multiset.ofList b` (falls short of a
committed grand-product argument; takes zero proof argument). -/
theorem fsGrandProdExplicitCheck_complete_rom (q : ℕ) [NeZero q] {a b : List (ZMod q)}
    (hm : Multiset.ofList a = Multiset.ofList b)
    (cache : List (FSGrandProdExplicitQuery q × ZMod q)) :
    ((ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype (ZMod q))
      (fsGrandProdExplicitCheckROM q a b) cache).map Prod.fst) =
      _root_.PMF.pure true := by
  simp only [fsGrandProdExplicitCheckROM, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, _root_.PMF.map_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _root_.PMF.pure true)
    fun ⟨γ, _⟩ _ => ?_).trans (PMF.bind_const _ _)
  have heq : (a.map (γ + ·)).prod = (b.map (γ + ·)).prod := by
    simpa only [Multiset.prod_coe, Multiset.map_coe] using
      congrArg (fun s => (Multiset.map (γ + ·) s).prod) hm
  simp [heq]

/-- **Explicit-input lazy-ROM Fiat-Shamir multiset-product check step (after Bayer-Groth)**: falls
short of a committed or succinct Fiat-Shamir grand-product argument (`fsGrandProdExplicitCheckROM`
inspects explicit lists `(a, b)` in the clear with zero proof argument and no commitments, helper
polynomials, or hiding). Any `Q`-query adaptive probabilistic adversary wins
`fsGrandProdExplicitCheckGame q D P` with probability at most `(Q + 1) * (D / q)`. -/
theorem fsGrandProdExplicitCheck_sound_rom_le (q D : ℕ) [Fact (Nat.Prime q)]
    {P : ProbOracleComp (fun _ : FSGrandProdExplicitQuery q => ZMod q)
      (FSGrandProdExplicitQuery q)}
    {Q : ℕ} (hQ : P.IsQueryBounded Q) :
    (ProbOracleComp.runWith
        (memoize fun _ : FSGrandProdExplicitQuery q => PMF.uniformOfFintype (ZMod q))
        (fsGrandProdExplicitCheckGame q D P) []).toOuterMeasure {r | r.1 = true} ≤
      (Q + 1 : ℝ≥0∞) * ((D : ℝ≥0∞) / q) := by
  classical
  simp only [fsGrandProdExplicitCheckGame, fsGrandProdExplicitCheckROM, bind_assoc, pure_bind]
  refine rom_query_game_sound_le q ((D : ℝ≥0∞) / q) P hQ
    (fun ab => Multiset.ofList ab.1 ≠ Multiset.ofList ab.2 ∧ max ab.1.length ab.2.length ≤ D)
    (fun ab γ => decide ((ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod))
    fun ab ⟨hne, hcap⟩ => ?_
  simp only [decide_eq_true_eq]
  exact (toOuterMeasure_grandProd_eval_eq_le hne).trans
    (by simpa only [ZMod.card q] using ENNReal.div_le_div_right (Nat.cast_le.mpr hcap) _)

/-- Random-oracle query type for the explicit-input Fiat-Shamir logarithmic-derivative identity
check: `((f, t), m)` with both lists in the clear and explicit multiplicities `m`. -/
abbrev FSLogUpExplicitQuery (q : ℕ) : Type :=
  (List (ZMod q) × List (ZMod q)) × List ℕ

/-- Explicit-input Fiat-Shamir logarithmic-derivative checker in the random-oracle model (after
Haböck; falls short of Fiat-Shamir compiled LogUp PIOP verification because `(f, t)` are explicit
uncommitted lists in prime field `ZMod q` with no helper polynomials or sumcheck): queries
`β := H((f, t), m)` and tests `logUpExplicitCheckCond`. -/
@[expose] def fsLogUpExplicitCheckROM (q : ℕ) [Fact (Nat.Prime q)] (f t : List (ZMod q))
    (m : List ℕ) :
    ProbOracleComp (fun _ : FSLogUpExplicitQuery q => ZMod q) Bool := do
  let β ← ProbOracleComp.query ((f, t), m)
  return open Classical in decide (logUpExplicitCheckCond q f t m β)

/-- Deterministic honest multiplicity producer for `fsLogUpExplicitCheckROM`: computes
`m = t.map (f.count ·)` directly from the explicit public lists `(f, t)`, queries `H((f, t), m)`
(discarding the challenge since there is no post-`β` helper polynomial or sumcheck response), and
returns `m`. -/
@[expose] def fsLogUpExplicitProveROM (q : ℕ) (f t : List (ZMod q)) :
    ProbOracleComp (fun _ : FSLogUpExplicitQuery q => ZMod q) (List ℕ) := do
  let m := t.map (fun y => f.count y)
  let _ ← ProbOracleComp.query ((f, t), m)
  return m

/-- Soundness experiment for an adaptive probabilistic adversary `P` against the explicit-input
Fiat-Shamir logarithmic-derivative checker with support-union size cap `S` in the lazy
random-oracle model. -/
@[expose] noncomputable def fsLogUpExplicitCheckGame (q S : ℕ) [Fact (Nat.Prime q)]
    (P : ProbOracleComp (fun _ : FSLogUpExplicitQuery q => ZMod q) (FSLogUpExplicitQuery q)) :
    ProbOracleComp (fun _ : FSLogUpExplicitQuery q => ZMod q) Bool := do
  let ((f, t), m) ← P
  let ok ← fsLogUpExplicitCheckROM q f t m
  return open Classical in
    decide (¬ (t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t) ∧
      (f.toFinset ∪ t.toFinset).card ≤ S) && ok

/-- Statistical completeness of the explicit-input lazy-ROM Fiat-Shamir logarithmic-derivative check
(`≥ 1 - |t.toFinset| / q`; falls short of Fiat-Shamir compiled Haböck LogUp PIOP completeness). -/
theorem fsLogUpExplicitCheck_complete_rom (q : ℕ) [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hnodup : t.Nodup) (hf : f.length < q) (hsub : ∀ x ∈ f, x ∈ t) :
    1 - (t.toFinset.card : ℝ≥0∞) / q ≤
      (ProbOracleComp.runWith
        (memoize fun _ : FSLogUpExplicitQuery q => PMF.uniformOfFintype (ZMod q))
        (do
          let m ← fsLogUpExplicitProveROM q f t
          fsLogUpExplicitCheckROM q f t m) []).toOuterMeasure {r | r.1 = true} := by
  classical
  simp only [fsLogUpExplicitProveROM, fsLogUpExplicitCheckROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, memoize, List.lookup_nil,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, _root_.PMF.bind_bind,
    _root_.PMF.pure_bind, List.lookup_cons_self]
  refine Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le _ _ ?_
  change ((PMF.uniformOfFintype (ZMod q)).map _).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (uniform_pole_avoidance_compl_le q t)
  exact MeasureTheory.OuterMeasure.mono _ fun β hβ htβ =>
    hβ (decide_eq_true (logUpExplicitCheckCond_honest hnodup hf hsub htβ))

/-- **Explicit-input lazy-ROM Fiat-Shamir logarithmic-derivative check step (after Haböck)**: falls
short of Fiat-Shamir compiled Haböck LogUp PIOP security ([Habock2022]; `fsLogUpExplicitCheckROM`
inspects explicit uncommitted lists `(f, t)` over prime field `ZMod q` with only explicit
multiplicities `m` and no commitments/PIOP oracles, post-`β` helper polynomials, sumcheck,
succinctness, hiding, or extension fields). Any `Q`-query adaptive probabilistic adversary wins
`fsLogUpExplicitCheckGame q S P` with probability at most `(Q + 1) * ((S - 1) / q)`. -/
theorem fsLogUpExplicitCheck_sound_rom_le (q S : ℕ) [Fact (Nat.Prime q)]
    {P : ProbOracleComp (fun _ : FSLogUpExplicitQuery q => ZMod q) (FSLogUpExplicitQuery q)}
    {Q : ℕ} (hQ : P.IsQueryBounded Q) :
    (ProbOracleComp.runWith
        (memoize fun _ : FSLogUpExplicitQuery q => PMF.uniformOfFintype (ZMod q))
        (fsLogUpExplicitCheckGame q S P) []).toOuterMeasure {r | r.1 = true} ≤
      (Q + 1 : ℝ≥0∞) * (((S : ℝ≥0∞) - 1) / q) := by
  classical
  simp only [fsLogUpExplicitCheckGame, fsLogUpExplicitCheckROM, bind_assoc, pure_bind]
  refine rom_query_game_sound_le q (((S : ℝ≥0∞) - 1) / q) P hQ
    (fun ftm => ¬ (ftm.1.2.Nodup ∧ ftm.1.1.length < q ∧ ∀ x ∈ ftm.1.1, x ∈ ftm.1.2) ∧
      (ftm.1.1.toFinset ∪ ftm.1.2.toFinset).card ≤ S)
    (fun ftm β => decide (logUpExplicitCheckCond q ftm.1.1 ftm.1.2 ftm.2 β))
    fun ⟨⟨f, t⟩, m⟩ ⟨hbad, hcap⟩ => ?_
  simp only [decide_eq_true_eq]
  exact (toOuterMeasure_logUpExplicitCheckCond_le hbad m).trans
    (ENNReal.div_le_div_right (tsub_le_tsub_right (Nat.cast_le.mpr hcap) 1) _)

/-! ### Negative refutation -/

/-- Modulus values `q ≤ 1` are deterministically rejected by `grandProdExplicitWordVerifier` with
acceptance probability `0`. -/
theorem grandProdExplicitWordVerifier_le_one_rejects (coinWidth : ℕ) (inst : GrandProdInstance)
    (hq : inst.modulus ≤ 1) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (grandProdExplicitWordVerifier coinWidth inst) P = 0 := by
  have hnot : ¬ (1 < inst.modulus) := by omega
  simp [grandProdExplicitWordVerifier, hnot, acceptProb, Prover.run_pure]

end Cslib.Crypto.LogUp
