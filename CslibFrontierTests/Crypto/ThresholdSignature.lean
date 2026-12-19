/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.Threshold.Signature
import CslibFrontier.Probability.PMF.Bind

/-!
# Tests for Threshold Signatures

Concrete executable witnesses, boundary checks, separations, and negative counterexamples for
`Cslib.Crypto.Protocols.Threshold.Signature`:

* `taggedThresholdScheme`: a `(2, 3)` scheme with uniform coin key generation verifying
  correctness, exact consistency, accurate blaming, robustness, executable culprit elimination,
  and explicit `StaticEUFCMA` and `ThresholdStaticEUFCMA` key-leakage breaks.
* `unverifiedCombineScheme`: refutes `ExactConsistent`, `Consistent`, and `Robust`.
* `emptyAtZeroScheme`: refutes `Consistent` and `Robust` although its message type is empty at
  index `0`, where an adversary can only abstain.
* `emptyBlameScheme` and `blameHonestScheme`: refute `AccurateBlaming` and `Robust`.
* `twoOfTwoScheme`: demonstrates why `robustCombine_eq_signature` requires `threshold ≤ H.card`
  even when only one party withholds.
* `singleShareBreakScheme` and `queryOneForger`: separate unqueried-message `eufCmaExperiment`
  (`succProbability = 0`) from gap-secure `thresholdEufCmaExperiment` (`succProbability = 1`)
  when `0 + 1 < 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdSignature

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.Threshold.Signature

private def honestShares {Party Share : Type} [DecidableEq Party] (J : Finset Party)
    (σ : Party → Share) : Party → Option Share :=
  fun i => if i ∈ J then some (σ i) else none

private def mergeShares {Party Share : Type} [DecidableEq Party] (corrupt J : Finset Party)
    (advShares : Party → Option Share) (honest : Party → Share) : Party → Option Share :=
  fun i => if i ∈ J then (if i ∈ corrupt then advShares i else some (honest i)) else none

private theorem mergeShares_apply_honest {Party Share : Type} [DecidableEq Party]
    {corrupt J : Finset Party} {advShares : Party → Option Share} {honest : Party → Share}
    {i : Party} (hiJ : i ∈ J) (hic : i ∉ corrupt) :
    mergeShares corrupt J advShares honest i = some (honest i) := by
  simp [mergeShares, hiJ, hic]

/-! ### 1. Concrete `(2, 3)` probabilistic scheme: correctness, blaming, robustness, key-leakage -/

/-- A `(2, 3)` XOR-tag threshold signature scheme whose key generation flips a uniform coin
`b ← ProbComp.unifFin 1` and leaks `decide (b = 1)` in `(vk, pkc)` (`sk _ = vk`), while
combining checks shares against `xor pkc m`, accurately blames invalid submitted parties, and
combines once at least `2` valid shares remain. -/
def taggedThresholdScheme : Scheme (Fin 3) Bool Bool Bool Bool Bool Bool where
  threshold := 2
  threshold_pos := by decide
  threshold_attainable := ⟨Finset.univ, by decide⟩
  keyGen := do
    let b ← ProbComp.unifFin 1
    let bit := decide (b = 1)
    return (bit, bit, fun _ => bit)
  signShare sk m := pure (xor sk m)
  verify vk m sig := decide (sig = xor vk m)
  combine pkc m shares :=
    let sub := submittedParties shares
    let bad := sub.filter fun i => shares i ≠ some (xor pkc m)
    if bad.Nonempty then .blame bad
    else if 2 ≤ sub.card then .signature (xor pkc m)
    else .blame ∅

private theorem mem_support_taggedThresholdScheme_keyGen {vk pkc : Bool} {sk : Fin 3 → Bool}
    (hkey : (vk, pkc, sk) ∈ (ProbComp.eval taggedThresholdScheme.keyGen).support) :
    pkc = vk ∧ sk = fun _ => vk := by
  simp only [taggedThresholdScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkey
  obtain ⟨_, _, rfl, rfl, hsk⟩ := hkey
  exact ⟨rfl, hsk⟩

-- Executable `combine`: two valid shares combine to a verifying signature.
example :
    taggedThresholdScheme.combine true false
      (honestShares ({1, 2} : Finset (Fin 3)) (fun _ => xor true false)) =
      .signature (xor true false) := by
  decide

-- Executable `combine`: one corrupted share at party `0` alongside honest `{1, 2}` blames `{0}`.
example :
    taggedThresholdScheme.combine true false
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ
        (fun _ => some false) (fun _ => xor true false)) =
      .blame {0} := by
  simp only [taggedThresholdScheme]
  decide

-- Executable `robustCombine`: strips corrupt party `{0}` in step 1 and outputs valid signature.
example :
    taggedThresholdScheme.robustCombine true false
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ
        (fun _ => some false) (fun _ => xor true false)) =
      .signature (xor true false) := by
  decide

-- Executable withholding: corrupt party `0` omits its share (`none`), leaving honest `{1, 2}`.
example :
    taggedThresholdScheme.robustCombine true false
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ
        (fun _ => none) (fun _ => xor true false)) =
      .signature (xor true false) := by
  decide

-- Executable boundary: a single share `< 2` is insufficient and blames `∅`.
example :
    taggedThresholdScheme.combine true false
      (honestShares ({1} : Finset (Fin 3)) (fun _ => xor true false)) =
      .blame ∅ := by
  decide

theorem taggedThresholdScheme_exactConsistent : taggedThresholdScheme.ExactConsistent := by
  intro vk pkc sk m shares sig hkey hcard hcomb
  obtain ⟨hpkc, _⟩ := mem_support_taggedThresholdScheme_keyGen hkey
  dsimp only [taggedThresholdScheme] at hcomb
  split_ifs at hcomb with hbad hlen
  have hsig : sig = xor pkc m := CombineResult.signature.inj hcomb.symm
  subst hsig
  simp [taggedThresholdScheme, hpkc]

theorem taggedThresholdScheme_accurateBlaming : taggedThresholdScheme.AccurateBlaming := by
  intro vk pkc sk m shares culprits hkey hcard hblame
  obtain ⟨hpkc, hsk⟩ := mem_support_taggedThresholdScheme_keyGen hkey
  subst hsk
  dsimp only [taggedThresholdScheme] at hblame
  split_ifs at hblame with hbad hlen
  · have hculp : culprits =
        (submittedParties shares).filter (fun i => shares i ≠ some (xor pkc m)) :=
      CombineResult.blame.inj hblame.symm
    subst hculp
    refine ⟨hbad, Finset.filter_subset _ _, fun i hi δ hδ hsup => ?_⟩
    rw [Finset.mem_filter] at hi
    simp only [taggedThresholdScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsup
    exact hi.right (hδ.trans (congrArg some (hsup.trans (congrArg (xor · m) hpkc.symm))))
  · exfalso
    exact hlen hcard

theorem taggedThresholdScheme_robust :
    Scheme.Robust (fun _ => taggedThresholdScheme) (fun _ => True) :=
  ⟨fun _ => taggedThresholdScheme_accurateBlaming,
    Scheme.ExactConsistent.consistent fun _ => taggedThresholdScheme_exactConsistent⟩

theorem taggedThresholdScheme_correct : taggedThresholdScheme.Correct :=
  Scheme.correct_of_accurateBlaming_of_exactConsistent
    taggedThresholdScheme_accurateBlaming taggedThresholdScheme_exactConsistent

/-- Zero-query forger exploiting `vk = sk _`: outputs `xor vk false` on message `false`. -/
def leakForger : StaticForger (Fin 3) Bool Bool Bool Bool Bool Bool Unit where
  choose := pure (∅, ())
  forge _ vk _ _ := pure (false, xor vk false)

theorem eval_eufCmaExperiment_leakForger :
    ProbComp.eval (eufCmaExperiment taggedThresholdScheme leakForger) = PMF.pure true := by
  simp only [eufCmaExperiment, unforgeableExperimentOn, leakForger, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runLogWith, ProbOracleComp.runState_pure,
    StateT.run_pure]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun keys _ => ?_).trans
    (by simp)
  rcases keys with ⟨vk, pkc, sk⟩
  have hfresh : freshUnqueriedMsg ([] : List ((Fin 3 × Bool) × Option Bool)) false :=
    fun _ h => by cases h
  simp [taggedThresholdScheme, hfresh]

/-- Excluding all forgers at just one index is enough to invalidate both notions. -/
theorem empty_class_rejected :
    ¬ StaticEUFCMA (fun _ => taggedThresholdScheme) (fun {_} _ => False) ∧
    ¬ ThresholdStaticEUFCMA (fun _ => taggedThresholdScheme) (fun {_} _ => False) := by
  constructor <;> intro h <;> obtain ⟨_, _, hfalse⟩ := h.1 <;> exact hfalse

theorem not_staticEUFCMA_taggedThresholdScheme :
    ¬ StaticEUFCMA (fun _ => taggedThresholdScheme) (fun {_} _ => True) := by
  intro hsec
  have hnegl := hsec.2 (fun _ => leakForger) trivial
  simp only [Game.advantage_pure_false] at hnegl
  have heq :
      (fun (_ : ℕ) => Game.succProbability
          (ProbComp.eval (eufCmaExperiment taggedThresholdScheme leakForger))) =
        fun _ => 1 := by
    funext _
    simp [Game.succProbability, eval_eufCmaExperiment_leakForger]
  rw [heq] at hnegl
  exact not_negligible_const one_ne_zero hnegl

theorem not_thresholdStaticEUFCMA_taggedThresholdScheme :
    ¬ ThresholdStaticEUFCMA (fun _ => taggedThresholdScheme) (fun {_} _ => True) :=
  fun hth => not_staticEUFCMA_taggedThresholdScheme (StaticEUFCMA.of_thresholdGame hth)

/-! ### 2. Consistency counterexample -/

/-- Scheme whose combiner outputs `!m` on `≥ 2` shares while `verify` expects `m`, breaking
`ExactConsistent`, `Consistent`, and `Robust`. -/
def unverifiedCombineScheme : Scheme (Fin 2) Bool Bool Bool Bool Bool Bool where
  threshold := 2
  threshold_pos := by decide
  threshold_attainable := ⟨Finset.univ, by decide⟩
  keyGen := pure (true, true, fun _ => true)
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ m _ := .signature (!m)

example :
    unverifiedCombineScheme.combine true true
        (honestShares Finset.univ (fun _ => true)) = .signature false ∧
      unverifiedCombineScheme.verify true true false = false := by
  decide

theorem not_exactConsistent_unverifiedCombineScheme :
    ¬ unverifiedCombineScheme.ExactConsistent := by
  intro hcon
  have hver := hcon true true (fun _ => true) true (honestShares Finset.univ (fun _ => true))
    false (by simp [unverifiedCombineScheme]) (by decide) (by decide)
  simp [unverifiedCombineScheme] at hver

theorem not_consistent_unverifiedCombineScheme :
    ¬ Scheme.Consistent (fun _ => unverifiedCombineScheme) (fun _ => True) := by
  intro hcon
  let A : ConsistencyAdversary (Fin 2) Bool Bool Bool Bool Bool :=
    fun _ _ _ => pure (some (true, honestShares Finset.univ (fun _ => true)))
  have hnegl := hcon (fun _ => A) trivial
  simp only [Game.advantage_pure_false] at hnegl
  have heval : ProbComp.eval (unverifiedCombineScheme.consistencyExperiment A) = PMF.pure true := by
    simp only [Scheme.consistencyExperiment, unverifiedCombineScheme, A, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg PMF.pure (by decide)
  have heq :
      (fun (_ : ℕ) => Game.succProbability
          (ProbComp.eval (unverifiedCombineScheme.consistencyExperiment A))) =
        fun _ => 1 := by
    funext _
    simp [Game.succProbability, heval]
  rw [heq] at hnegl
  exact not_negligible_const one_ne_zero hnegl

theorem not_robust_unverifiedCombineScheme :
    ¬ Scheme.Robust (fun _ => unverifiedCombineScheme) (fun _ => True) :=
  fun hrob => not_consistent_unverifiedCombineScheme hrob.right

/-- A message family with no messages at index `0` and one message at every later index. -/
abbrev EmptyAtZero : ℕ → Type
  | 0 => Empty
  | _ + 1 => Unit

/-- Scheme family over `EmptyAtZero` whose combiner always returns a signature that `verify`
rejects. -/
def emptyAtZeroScheme (κ : ℕ) : Scheme (Fin 2) Bool Bool Bool (EmptyAtZero κ) Bool Bool :=
  { unverifiedCombineScheme with
    signShare := fun _ _ => pure true
    verify := fun _ _ _ => false
    combine := fun _ _ _ => .signature true }

/-- The empty message type at index `0` does not hide the break at every later index. -/
theorem not_consistent_emptyAtZeroScheme :
    ¬ Scheme.Consistent emptyAtZeroScheme (fun _ => True) := by
  intro hcon
  let A : (κ : ℕ) → ConsistencyAdversary (Fin 2) Bool Bool Bool (EmptyAtZero κ) Bool
    | 0 => fun _ _ _ => pure none
    | _ + 1 => fun _ _ _ => pure (some ((), fun _ => some true))
  have hnegl := hcon A trivial
  simp only [Game.advantage_pure_false] at hnegl
  have heval (κ : ℕ) :
      ProbComp.eval ((emptyAtZeroScheme (κ + 1)).consistencyExperiment (A (κ + 1))) =
        PMF.pure true := by
    simp only [Scheme.consistencyExperiment, emptyAtZeroScheme, unverifiedCombineScheme, A,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  refine not_negligible_const one_ne_zero ((hnegl.shift 1).congr fun κ => ?_)
  simp [Game.succProbability, heval]

theorem not_robust_emptyAtZeroScheme :
    ¬ Scheme.Robust emptyAtZeroScheme (fun _ => True) :=
  fun hrob => not_consistent_emptyAtZeroScheme hrob.right

-- Abstention adds no power where messages exist: replacing `none` by a fixed output `d` never
-- lowers the success probability, so the game agrees with Attack Game 22.2 on such types.
example {Party VK PKC SK M Share Sig : Type} [Fintype Party]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : ConsistencyAdversary Party VK PKC SK M Share) (d : M × (Party → Option Share)) :
    (S.consistencyExperiment A).succProbability ≤
      (S.consistencyExperiment fun vk pkc sk => do
        return some ((← A vk pkc sk).getD d)).succProbability := by
  simp only [Scheme.consistencyExperiment, Experiment.succProbability, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨vk, pkc, sk⟩ _ =>
    Game.succProbability_bind_mono_on_support _ fun out _ => ?_
  cases out <;> simp [Game.succProbability]

/-! ### 3. Blaming and robustness counterexamples -/

/-- `(1, 2)` scheme whose combiner always returns `.blame ∅`. -/
def emptyBlameScheme : Scheme (Fin 2) Unit Unit Unit Bool Bool Bool where
  threshold := 1
  threshold_pos := by decide
  threshold_attainable := ⟨Finset.univ, by decide⟩
  keyGen := pure ((), (), fun _ => ())
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ _ _ := .blame ∅

example :
    emptyBlameScheme.robustCombine () true
      (honestShares Finset.univ (fun _ => true)) = .blame ∅ := by
  decide

theorem not_accurateBlaming_emptyBlameScheme : ¬ emptyBlameScheme.AccurateBlaming := by
  intro hacc
  obtain ⟨hne, _⟩ := hacc () () (fun _ => ()) true
    (honestShares Finset.univ (fun _ => true)) ∅
    (by simp [emptyBlameScheme]) (by decide) (by decide)
  simp at hne

theorem not_robust_emptyBlameScheme :
    ¬ Scheme.Robust (fun _ => emptyBlameScheme) (fun _ => True) :=
  fun hrob => not_accurateBlaming_emptyBlameScheme (hrob.left 0)

/-- `(2, 3)` scheme whose combiner over-blames `{0, 1}` whenever party `0` submits `false`,
falsely accusing honest party `1` and leaving only party `2` (`< 2` shares). -/
def blameHonestScheme : Scheme (Fin 3) Unit Unit Unit Unit Bool Unit where
  threshold := 2
  threshold_pos := by decide
  threshold_attainable := ⟨Finset.univ, by decide⟩
  keyGen := pure ((), (), fun _ => ())
  signShare _ _ := pure true
  verify _ _ _ := true
  combine _ _ shares :=
    let sub := submittedParties shares
    if (0 : Fin 3) ∈ sub ∧ shares 0 = some false then .blame {0, 1}
    else if 2 ≤ sub.card then .signature ()
    else .blame ∅

-- Executable confirmation: `robustCombine` drops `{0, 1}` and stalls with `.blame ∅` on `{2}`.
example :
    blameHonestScheme.robustCombine () ()
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ (fun _ => some false) (fun _ => true)) =
      .blame ∅ := by
  decide

theorem not_accurateBlaming_blameHonestScheme : ¬ blameHonestScheme.AccurateBlaming := by
  intro hacc
  let shares :=
    mergeShares ({0} : Finset (Fin 3)) Finset.univ (fun _ => some false) (fun _ => true)
  obtain ⟨_, _, hbad⟩ := hacc () () (fun _ => ()) () shares {0, 1}
    (by simp [blameHonestScheme]) (by decide) (by decide)
  have h1mem : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have h1eq : shares 1 = some true :=
    mergeShares_apply_honest (Finset.mem_univ (1 : Fin 3)) (by decide)
  exact hbad 1 h1mem true h1eq (by simp [blameHonestScheme])

theorem not_robust_blameHonestScheme :
    ¬ Scheme.Robust (fun _ => blameHonestScheme) (fun _ => True) :=
  fun hrob => not_accurateBlaming_blameHonestScheme (hrob.left 0)

/-! ### 4. Honest-pool cardinality boundary in `robustCombine` (`(2, 2)` withholding) -/

/-- `(2, 2)` scheme requiring both shares: when party `1` withholds (`none`), only `1 < 2` valid
share remains so `robustCombine` returns `.blame ∅`. -/
def twoOfTwoScheme : Scheme (Fin 2) Unit Unit Unit Bool Bool Bool where
  threshold := 2
  threshold_pos := by decide
  threshold_attainable := ⟨Finset.univ, by decide⟩
  keyGen := pure ((), (), fun _ => ())
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ m shares :=
    if (submittedParties shares).card < 2 then .blame ∅
    else
      let bad := (submittedParties shares).filter fun i => shares i ≠ some m
      if bad.Nonempty then .blame bad else .signature m

example :
    twoOfTwoScheme.robustCombine () true
      (mergeShares ({1} : Finset (Fin 2)) Finset.univ (fun _ => none) (fun _ => true)) =
      .blame ∅ := by
  decide

/-! ### 5. Separation between unqueried-message and gap-secure threshold unforgeability -/

/-- `(2, 2)` scheme where `verify` checks `sig = m` independently of `sk` (so a single honest share
query suffices to pass `eufCmaExperiment = 0` vs `thresholdEufCmaExperiment = 1`). -/
def singleShareBreakScheme : Scheme (Fin 2) Unit Unit Unit Bool Bool Bool where
  threshold := 2
  threshold_pos := by decide
  threshold_attainable := ⟨Finset.univ, by decide⟩
  keyGen := pure ((), (), fun _ => ())
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ m shares :=
    if 2 ≤ (submittedParties shares).card then .signature m else .blame ∅

/-- Forger corrupting `∅` (`0` parties) and querying honest party `0` once on message `true`. -/
def queryOneForger : StaticForger (Fin 2) Unit Unit Unit Bool Bool Bool Unit where
  choose := pure (∅, ())
  forge _ _ _ _ := do
    let _ ← ProbOracleComp.query ((0 : Fin 2), true)
    return (true, true)

theorem eufCma_singleShareBreak_eq_false :
    ProbComp.eval (eufCmaExperiment singleShareBreakScheme queryOneForger) = PMF.pure false := by
  simp only [eufCmaExperiment, unforgeableExperimentOn, queryOneForger, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure, ProbOracleComp.logOracle_run, signingSharePolicy,
    Finset.notMem_empty, not_false_eq_true, ↓reduceIte, singleShareBreakScheme,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind]
  have hnotfresh : ¬ freshUnqueriedMsg [(((0 : Fin 2), true), some true)] true := by
    intro h
    exact h (((0 : Fin 2), true), some true) (by simp) rfl
  simp [hnotfresh]

theorem thresholdEufCma_singleShareBreak_eq_true :
    ProbComp.eval (thresholdEufCmaExperiment singleShareBreakScheme queryOneForger) =
      PMF.pure true := by
  simp only [thresholdEufCmaExperiment, unforgeableExperimentOn, queryOneForger,
    ProbOracleComp.runLogWith, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, ProbOracleComp.logOracle_run,
    signingSharePolicy, Finset.notMem_empty, not_false_eq_true, ↓reduceIte,
    singleShareBreakScheme, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.pure_bind]
  have hcard :
      (queriedHonestParties ∅ true [(((0 : Fin 2), true), some true)]).card ≤ 1 := by
    simp only [queriedHonestParties]
    decide
  simp [freshThresholdMsg, hcard]

theorem eufCma_lt_thresholdEufCma_queryOne :
    (eufCmaExperiment singleShareBreakScheme queryOneForger).succProbability <
      (thresholdEufCmaExperiment singleShareBreakScheme queryOneForger).succProbability := by
  rw [Experiment.succProbability, eufCma_singleShareBreak_eq_false]
  rw [Experiment.succProbability, thresholdEufCma_singleShareBreak_eq_true]
  simp [Game.succProbability]

end CslibFrontierTests.ThresholdSignature
