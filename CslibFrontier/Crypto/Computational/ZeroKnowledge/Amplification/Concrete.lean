/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete security for sequential zero-knowledge amplification

This module provides **original concrete-security repackagings and Rule-2 conditional algebraic
steps** over the repository's sequential zero-knowledge amplification library
(`CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification`,
`CslibFrontier.Crypto.Computational.GMW.Sequential`,
`CslibFrontier.Crypto.Computational.GMW.Sequential.Simulator`, and
`CslibFrontier.Crypto.Computational.GMW.Soundness`):

* **Concrete `Game.SuccWithin` sequential soundness amplification** (`soundnessGame`,
  `soundness_replicate_succWithin_of_initInvariant`, `soundness_replicate_succWithin`,
  `succWithin_acceptProb_negligible`, `ZKProof.succWithin`, `GMW.gmwSeqVerifier_succWithin`):
  packages stateful `OracleComp.replicate` soundness decay (`c ^ k` and `(1 / 3) ^ (k n)`) and
  `ZKProof` bounds into `Game.SuccWithin` over arbitrary prover-resource classes `{Within}`.
* **Conditional algebraic step for concrete GMW view indistinguishability**
  (`GMW.gmwSeqView_indistinguishableWithin_of_reduction_within`): transfers any caller-supplied PRG
  bound on `GMW.gmwSeqViewReduction` to `Game.IndistinguishableWithin` between `zkRealView` and
  `GMW.gmwSeqSimulator` with separate verifier and distinguisher auxiliary inputs `z` and `z'`.
  This is a conditional intermediate step (`hMap` asks for `WithinPRG` admissibility of
  `GMW.gmwSeqViewReduction`) rather than an unconditional concrete GMW theorem; under
  computational `WithinPRG` predicates, meaningful bounds require charging adversary description
  size / runtime overhead (#4088, #5285, #5293).
* **Cheating-prover sharpness and resetting attacks** (`acceptProb_replicate_all_eq_pow_of_reset`,
  `not_soundness_replicate_succWithin_of_reset_attack`, `GMW.gmwFixedChallengeCheatProver`,
  `GMW.acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge`, `GMW.not_gmwVerifier_succWithin`,
  `GMW.not_gmwSeqVerifier_succWithin`): formalizes exact `(acceptProb verifier P) ^ k` decay for
  accepting-state-resetting provers and a concrete `1 / 8` / `(1 / 8) ^ (k n)` resetting attack
  against the library's 3-copy masked-3SAT Naor-commitment protocol (`gmwVerifier` /
  `gmwSeqVerifier`; distinct from GMW's 3-coloring `(1 - 1 / |E|) ^ k` construction).

## Main definitions

* `Cslib.Crypto.soundnessGame`: the verifier-acceptance `Game` for a prover `P` interacting with
  a verifier family `verifier n`.
* `Cslib.Crypto.GMW.gmwFixedChallengeCheatProver`: two-round state-resetting cheating prover
  targeting challenge `[false, false, false]` of `GMW.gmwVerifier` and `GMW.gmwSeqVerifier`.

## Main results

* `Cslib.Crypto.soundness_replicate_succWithin_of_initInvariant`,
  `Cslib.Crypto.soundness_replicate_succWithin`, `Cslib.Crypto.succWithin_acceptProb_negligible`,
  `Cslib.Crypto.ZKProof.succWithin`, `Cslib.Crypto.GMW.gmwSeqVerifier_succWithin`: concrete
  `Game.SuccWithin` sequential soundness amplification and concrete-to-asymptotic verifier
  acceptance recovery.
* `Cslib.Crypto.GMW.gmwSeqView_indistinguishableWithin_of_reduction_within`: conditional Rule-2
  hybrid transfer from `GMW.gmwSeqViewReduction` PRG advantage to concrete
  `Game.IndistinguishableWithin` zero knowledge.
* `Cslib.Crypto.acceptProb_replicate_all_eq_pow_of_reset`,
  `Cslib.Crypto.not_soundness_replicate_succWithin_of_reset_attack`,
  `Cslib.Crypto.GMW.acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge`,
  `Cslib.Crypto.GMW.acceptProb_gmwSeqVerifier_gmwFixedChallengeCheatProver_ge`,
  `Cslib.Crypto.GMW.not_gmwVerifier_succWithin`,
  `Cslib.Crypto.GMW.not_gmwSeqVerifier_succWithin`: `1 / 8` single-session and
  `(1 / 8) ^ (k n)` / `p ^ (k n)` resetting cheating-prover sharpness bounds refuting
  `Game.SuccWithin`.

## References

* Background context for sequential zero knowledge and the NP GMW theorem (none of the concrete
  repackagings or conditional Rule-2 helpers below is cited as an external theorem):
  * [O. Goldreich, S. Micali, A. Wigderson, *Proofs that Yield Nothing But Their Validity, or All
    Languages in NP Have Zero-Knowledge Proof Systems*][GoldreichMicaliWigderson1991]
  * [O. Goldreich, *Foundations of Cryptography (Fragments of a Book --
    Version 2.03)*][Goldreich1998Fragments],
    Definitions 4.2.6 (p. 136) and 4.3.8 (pp. 151–152) and Theorem 4.4.10 (pp. 175–176).
-/

public section

namespace Cslib.Crypto

open Probability Complexity Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `Game.SuccWithin` soundness amplification -/

/-- The verifier acceptance `Game` for a prover `P` interacting with `verifier n`. -/
@[expose] noncomputable def soundnessGame {Operation : Type}
    (verifier : ℕ → FunctionOracleComp Operation Bool) (P : Prover Operation) (n : ℕ) : Game :=
  (P.run (verifier n) P.init).map Prod.fst

@[simp] theorem succProbability_soundnessGame {Operation : Type}
    (verifier : ℕ → FunctionOracleComp Operation Bool) (P : Prover Operation) (n : ℕ) :
    Game.succProbability (soundnessGame verifier P n) = (acceptProb (verifier n) P).toNNReal := by
  simp only [Game.succProbability, soundnessGame, acceptProb]

private theorem coe_le_toNNReal_acceptProb {Operation : Type}
    {prog : FunctionOracleComp Operation Bool} {P : Prover Operation} {p : ℝ≥0}
    (hacc : (p : ℝ≥0∞) ≤ acceptProb prog P) :
    p ≤ (acceptProb prog P).toNNReal := by
  rw [acceptProb] at hacc ⊢
  ennreal_to_nnreal using hacc

private theorem acceptProb_le_coe_of_succWithin {Resource : Type*} {Operation : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → FunctionOracleComp Operation Bool} {c : ℕ → Resource → ℝ≥0}
    (hsucc : Game.SuccWithin (soundnessGame verifier) Within c)
    {n : ℕ} {r : Resource} {P : Prover Operation} (hP : Within n r P) :
    acceptProb (verifier n) P ≤ (c n r : ℝ≥0∞) := by
  rw [acceptProb]
  ennreal_to_nnreal
  simpa only [succProbability_soundnessGame, acceptProb] using hsucc n r P hP

/-- State-invariant concrete sequential soundness amplification: if single-session provers in
`WithinSingle` (closed under reachable accepting next states `(true, st)`) succeed on `verifier n`
with probability at most `c n r`, then `k n`-fold sequential repetition achieves `Game.SuccWithin`
bound `(c n r) ^ (k n)` over any `Within` contained in `WithinSingle`. -/
theorem soundness_replicate_succWithin_of_initInvariant
    {Resource : Type*} {Operation : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {WithinSingle : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → FunctionOracleComp Operation Bool}
    (k : ℕ → ℕ) {c : ℕ → Resource → ℝ≥0}
    (hInit : ∀ n r (P : Prover Operation) st, WithinSingle n r P →
      (true, st) ∈ (P.run (verifier n) P.init).support →
      WithinSingle n r { P with init := st })
    (hSub : ∀ n r P, Within n r P → WithinSingle n r P)
    (hSingle : Game.SuccWithin (soundnessGame verifier) WithinSingle c) :
    Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n))
      Within (fun n r => (c n r) ^ (k n)) := by
  have hrep_within :
      Game.SuccWithin
        (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n))
        WithinSingle (fun n r => (c n r) ^ (k n)) := by
    intro n r P hP
    have hrep := GMW.acceptProb_replicate_all_le_within (WithinSingle n r)
      (fun Q st hQ hmem => hInit n r Q st hQ hmem)
      (fun Q hQ => acceptProb_le_coe_of_succWithin hSingle hQ) (k n) P hP
    ennreal_to_nnreal [succProbability_soundnessGame] using hrep
  exact Game.SuccWithin.of_within hrep_within (fun _ r => r) hSub

/-- Unconditional-prover concrete sequential soundness amplification: if every stateful prover
succeeds on `verifier n` with probability at most `c n`, then `k n`-fold sequential repetition
satisfies `Game.SuccWithin` with bound `(c n) ^ (k n)` over arbitrary `{Within}`. -/
theorem soundness_replicate_succWithin
    {Resource : Type*} {Operation : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → FunctionOracleComp Operation Bool}
    (k : ℕ → ℕ) {c : ℕ → ℝ≥0}
    (hSingle : ∀ n (P : Prover Operation), acceptProb (verifier n) P ≤ c n) :
    Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n))
      Within (fun n _ => (c n) ^ (k n)) :=
  soundness_replicate_succWithin_of_initInvariant (WithinSingle := fun _ _ _ => True) k
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) fun n _ P _ => by
      ennreal_to_nnreal [succProbability_soundnessGame] using hSingle n P

/-- Concrete-to-asymptotic verifier acceptance recovery: concrete `Game.SuccWithin` bounded by a
negligible resource schedule `fun n => ε n (r n)` yields negligible acceptance probability against
any admissible prover family `P`. -/
theorem succWithin_acceptProb_negligible {Resource : Type*} {Operation : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → FunctionOracleComp Operation Bool} {ε : ℕ → Resource → ℝ≥0}
    (P : ℕ → Prover Operation) (r : ℕ → Resource) (hr : ∀ n, Within n (r n) (P n))
    (hsucc : Game.SuccWithin (soundnessGame verifier) Within ε)
    (hε : Negligible fun n => ε n (r n)) :
    Negligible fun n => (acceptProb (verifier n) (P n)).toNNReal :=
  negligible_of_le hε fun n => by
    simpa only [succProbability_soundnessGame] using hsucc n (r n) (P n) (hr n)

/-- Generic `Game.SuccWithin` soundness repackaging for any `ZKProof` with finite soundness bounds
on any false-instance family `∀ n, a n ∉ A` over arbitrary `{Within}`. -/
theorem ZKProof.succWithin {Resource : Type*} {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {soundness : ℕ → ENNReal} (zk : ZKProof enc A soundness)
    {Within : ℕ → Resource → Prover Unit → Prop}
    (hfin : ∀ n, soundness n ≠ ⊤) (a : ℕ → α) (hnot : ∀ n, a n ∉ A) :
    Game.SuccWithin (soundnessGame fun n => zk.verifier n (a n)) Within
      (fun n _ => (soundness n).toNNReal) := by
  intro n _ P _
  rw [succProbability_soundnessGame]
  exact ENNReal.toNNReal_mono (hfin n) (zk.sound n (a n) (hnot n) P)

namespace GMW

/-- Concrete sequential GMW soundness amplification over arbitrary `{Within}`: `k n`-fold sequential
execution of the 3-copy masked-3SAT `gmwVerifier` bounds soundness error by `(1 / 3 : ℝ≥0) ^ (k n)`
whenever `f (a n) ∉ ThreeSAT`. -/
theorem gmwSeqVerifier_succWithin {Resource : Type*} {α : Type}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (f : α → CNF ℕ) (a : ℕ → α) (hnot : ∀ n, f (a n) ∉ ThreeSAT) :
    Game.SuccWithin (soundnessGame fun n => gmwSeqVerifier generator length f k n (a n))
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  have hsingle (n : ℕ) (P : Prover Unit) :
      acceptProb (gmwVerifier generator length f n (a n)) P ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using
      GMW.acceptProb_gmwVerifier_le hlen hstretch f n (a n) (hnot n) P
  exact soundness_replicate_succWithin k hsingle

end GMW

/-! ### Concrete `Game.IndistinguishableWithin` auxiliary-input ZK hybrid transfer -/

namespace GMW

/-- Conditional algebraic step (not `[GoldreichMicaliWigderson1991]` or
`[Goldreich1998Fragments]`, Theorem 4.4.10; `#4088`, `#5285`, `#5293`): packages
`gmwSeqView_advantage_le` with separate verifier and distinguisher auxiliary inputs `z` and `z'`
into `Game.IndistinguishableWithin` over arbitrary `{WithinZK}` and `{WithinPRG}`.

This theorem stops at the class-(iv) premise `hMap`, which assumes `WithinPRG` admissibility of
the constructed reduction `gmwSeqViewReduction` directly; under computational resource predicates,
meaningful PRG bounds on `WithinPRG` must charge adversary description size and clock overhead
rather than step limits alone (#5285). -/
theorem gmwSeqView_indistinguishableWithin_of_reduction_within
    {Resource TargetResource : Type*} {α : Type} {enc : α ↪ List Bool}
    {WithinZK : ℕ → Resource → ZKDistinguisher α → Prop}
    {WithinPRG : ℕ → TargetResource → (List Bool → ProbComp Bool) → Prop}
    {mapRes : ℕ → Resource → TargetResource}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, x, aux) => Vstar n x aux))
    {a : ℕ → α} {w z z' : ℕ → List Bool} (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    {δ : ℕ → TargetResource → ℝ≥0}
    (hMap : ∀ n r D, WithinZK n r D →
      WithinPRG n (mapRes n r)
        (gmwSeqViewReduction enc generator length f k Vstar
          (fun m x _ view => D m x (z' n) view) n (a n) (w n) (z n)))
    (hPRG : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>= D))
      (fun D n => ProbComp.eval (BitString.sampleList (length (n + 7)) >>= D)) WithinPRG δ) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (D n (a n) (z' n)))
      (fun D n => distinguishingGame
        (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (D n (a n) (z' n)))
      WithinZK
      (fun n r => (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) : ℝ≥0) * δ n (mapRes n r)) := by
  intro n r D hD
  have hadv := gmwSeqView_advantage_le generator length f k hV
    (fun m x _ view => D m x (z' n) view) n (a n) (w n) (z n) (hw_sat n)
  have hprg : Game.advantage
      (ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>=
        gmwSeqViewReduction enc generator length f k Vstar
          (fun m x _ view => D m x (z' n) view) n (a n) (w n) (z n)))
      (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
        gmwSeqViewReduction enc generator length f k Vstar
          (fun m x _ view => D m x (z' n) view) n (a n) (w n) (z n))) ≤
      δ n (mapRes n r) :=
    hPRG n (mapRes n r) _ (hMap n r D hD)
  dsimp only
  exact hadv.trans (by gcongr)

end GMW

/-! ### Cheating-prover sharpness and tightness attacks -/

/-- For any prover `P` that resets to `P.init` on accepting outcomes `(true, st')` of `verifier`,
the acceptance probability of `k`-fold sequential repetition `(fun bs => bs.all id) <$>
OracleComp.replicate k verifier` equals `(acceptProb verifier P) ^ k` identically. -/
theorem acceptProb_replicate_all_eq_pow_of_reset {Operation : Type}
    {verifier : FunctionOracleComp Operation Bool} (P : Prover Operation)
    (hreset : ∀ st', (true, st') ∈ (P.run verifier P.init).support → st' = P.init)
    (k : ℕ) :
    acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier) P =
      (acceptProb verifier P) ^ k := by
  induction k with
  | zero =>
    simp [acceptProb, OracleComp.replicate, PMF.pure_map]
  | succ k ih =>
    rw [GMW.acceptProb_replicate_all_succ_eq_tsum]
    calc ∑' st : P.State, ProbOracleComp.runWith P.respond verifier P.init (true, st) *
          acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier)
            { P with init := st }
        = ∑' st : P.State,
            ProbOracleComp.runWith P.respond verifier P.init (true, st) *
              (acceptProb verifier P) ^ k := by
          refine tsum_congr fun st => ?_
          by_cases hmem : (true, st) ∈ (P.run verifier P.init).support
          · rw [hreset st hmem, ih]
          · have hzero : ProbOracleComp.runWith P.respond verifier P.init (true, st) = 0 := by
              rw [← Prover.run_eq_runWith]
              exact (PMF.apply_eq_zero_iff _ _).mpr hmem
            simp [hzero]
      _ = (∑' st : P.State, ProbOracleComp.runWith P.respond verifier P.init (true, st)) *
            (acceptProb verifier P) ^ k := ENNReal.tsum_mul_right
      _ = acceptProb verifier P * (acceptProb verifier P) ^ k := by
            rw [acceptProb_eq_tsum, Prover.run_eq_runWith]
      _ = (acceptProb verifier P) ^ (k + 1) := (pow_succ' _ k).symm

private theorem not_soundnessGame_succWithin_of_le {Resource : Type*} {Operation : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → FunctionOracleComp Operation Bool} {ε : ℕ → Resource → ℝ≥0} {p : ℝ≥0}
    {n : ℕ} {r : Resource} (P : Prover Operation)
    (hacc : (p : ℝ≥0∞) ≤ acceptProb (verifier n) P)
    (hw : Within n r P) (hlt : ε n r < p) :
    ¬ Game.SuccWithin (soundnessGame verifier) Within ε := by
  rw [← Game.indistinguishableWithin_pure_false_iff]
  refine Game.IndistinguishableWithin.not_of_lt n r P hw ?_
  simpa only [Game.advantage_pure_false, succProbability_soundnessGame] using
    hlt.trans_le (coe_le_toNNReal_acceptProb hacc)

/-- Generic cheating-prover attack against sequential repetition: if a prover `P` in `Within n r`
resets to `P.init` on accepting outcomes and fools `verifier n` with probability at least `p`, then
`P` refutes `Game.SuccWithin` for every `ε n r < p ^ (k n)` over arbitrary `{Within}`. -/
theorem not_soundness_replicate_succWithin_of_reset_attack
    {Resource : Type*} {Operation : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → FunctionOracleComp Operation Bool}
    (k : ℕ → ℕ) {ε : ℕ → Resource → ℝ≥0} {p : ℝ≥0} {n : ℕ} {r : Resource}
    (P : Prover Operation)
    (hreset : ∀ st', (true, st') ∈ (P.run (verifier n) P.init).support → st' = P.init)
    (hacc : (p : ℝ≥0∞) ≤ acceptProb (verifier n) P)
    (hw : Within n r P) (hlt : ε n r < p ^ (k n)) :
    ¬ Game.SuccWithin
        (soundnessGame fun m => (fun bs => bs.all id) <$> OracleComp.replicate (k m) (verifier m))
        Within ε :=
  not_soundnessGame_succWithin_of_le P (by
    rw [acceptProb_replicate_all_eq_pow_of_reset P hreset (k n)]
    simpa only [ENNReal.coe_pow] using pow_le_pow_left hacc (k n)) hw hlt

namespace GMW

/-- Deterministic state-resetting two-round cheating prover for the 3-copy masked-3SAT protocols
`gmwVerifier` and `gmwSeqVerifier`, targeting challenge `[false, false, false]`. On query 1
(`false`) it outputs Naor commitments to `simBits φ [false, false, false] [] [] []` using zero
seeds and transitions to `true`; on query 2 (`true`) it opens `[false, false, false]` and resets its
state back to `false = init`. -/
@[expose] noncomputable def gmwFixedChallengeCheatProver (generator : List Bool → List Bool)
    (s m : ℕ) (φ : CNF ℕ) : Prover Unit where
  State := Bool
  init := false
  respond q st :=
    let ch₀ := [false, false, false]
    let coins : ProverCoins :=
      ⟨simBits φ ch₀ [] [] [], List.replicate (totalLen φ) (List.replicate s false)⟩
    PMF.pure <|
      if st then (honestReply2 s φ coins ch₀, false)
      else (honestReply1 generator m φ coins q.2, true)

private theorem run_gmwVerifier_cheat_eq {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) :
    let φ := f a
    let s := n + 7
    let m := length s
    let P := gmwFixedChallengeCheatProver generator s m φ
    let coins : ProverCoins :=
      ⟨simBits φ [false, false, false] [] [] [],
        List.replicate (totalLen φ) (List.replicate s false)⟩
    P.run (gmwVerifier generator length f n a) P.init =
      ((BitString.uniformList m).bind fun r =>
        (BitString.uniformList 3).map fun ch =>
          (verifyTranscript generator s m φ r
            ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch
            ((honestReply2 s φ coins [false, false, false]).take (totalLen φ * (s + 1))),
            P.init)) := by
  intro φ s m P coins
  change _ = ((BitString.uniformList m).bind fun r =>
    (BitString.uniformList 3).map fun ch =>
      (verifyTranscript generator s m φ r
        ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch
        ((honestReply2 s φ coins [false, false, false]).take (totalLen φ * (s + 1))),
        false))
  simp only [P, Prover.run, gmwVerifier, gmwFixedChallengeCheatProver,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, BitString.eval_sampleList,
    PMF.bind_map, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  rfl

/-- `gmwFixedChallengeCheatProver` resets its `Bool` state to `init = false` after every execution
of `gmwVerifier`. -/
theorem run_gmwVerifier_gmwFixedChallengeCheatProver_reset {α : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) :
    let P := gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)
    ∀ b st', (b, st') ∈ (P.run (gmwVerifier generator length f n a) P.init).support →
      st' = P.init := by
  intro P b st' hmem
  dsimp only [P] at hmem
  rw [run_gmwVerifier_cheat_eq] at hmem
  rw [PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨r, _, hch⟩
  rw [PMF.mem_support_map_iff] at hch
  rcases hch with ⟨ch, _, heq⟩
  exact (Prod.ext_iff.mp heq).2.symm

private theorem verifyTranscript_cheat_true {generator : List Bool → List Bool}
    {s m : ℕ} {φ : CNF ℕ} {r : List Bool}
    (hwidth : (φ.all fun c => decide (c.length ≤ 3)) = true)
    (hgen : (generator (List.replicate s false)).length = m) :
    let ch₀ := [false, false, false]
    let coins : ProverCoins :=
      ⟨simBits φ ch₀ [] [] [], List.replicate (totalLen φ) (List.replicate s false)⟩
    verifyTranscript generator s m φ r
      ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch₀
      ((honestReply2 s φ coins ch₀).take (totalLen φ * (s + 1))) = true := by
  intro ch₀ coins
  have hbits : coins.bits.length = totalLen φ := length_simBits φ ch₀ [] [] []
  have hseeds : coins.seeds.length = totalLen φ := List.length_replicate
  have hseed_len : ∀ seed ∈ coins.seeds, seed.length = s := fun seed hs => by
    rw [List.eq_of_mem_replicate hs, List.length_replicate]
  have hgen_len : ∀ seed ∈ coins.seeds, (generator seed).length = m := fun seed hs => by
    rw [List.eq_of_mem_replicate hs]; exact hgen
  have hr1_len : (honestReply1 generator m φ coins r).length = totalLen φ * m := by
    simpa only [honestReply1, hbits] using length_proverReply1_true (r := r)
      (hseeds.trans hbits.symm) hgen_len
  have hr2_len : (honestReply2 s φ coins ch₀).length = totalLen φ * (s + 1) := by
    simpa only [honestReply2, hbits] using length_proverReply2_any s φ ch₀ coins.bits coins.seeds
  rw [List.take_of_length_le hr1_len.le, List.take_of_length_le hr2_len.le]
  have htake : (honestReply2 s φ coins ch₀).take (totalLen φ) = coins.bits := by
    rw [honestReply2, proverReply2, List.take_left' (by simp [hbits]), naorMaskBits_simBits]
  have hdrop : (honestReply2 s φ coins ch₀).drop (totalLen φ) =
      (naorSelectSeeds s (allOpenFlags φ ch₀ coins.bits) coins.bits coins.seeds).flatten := by
    rw [honestReply2, proverReply2, List.drop_left' (by simp [hbits])]
  dsimp only [verifyTranscript] at htake hdrop ⊢
  rw [htake, hdrop]
  refine (Bool.and_eq_true _ _).mpr ⟨by simp [coins, hwidth], ?_⟩
  simpa only [honestReply1, hbits] using verifyCommitments_proverReply1_true
    (r := r) (ch := ch₀) (openedBits := coins.bits) hbits hseeds hseed_len hgen_len
    fun _ _ _ => rfl

/-- Single-session `1 / 8` cheating-prover attack against the 3-copy masked-3SAT protocol
`gmwVerifier`: for every well-formed 3CNF formula `f a` (including unsatisfiable formulas) and
every generator mapping `List.replicate (n + 7) false` to length `length (n + 7)`,
`gmwFixedChallengeCheatProver` makes `gmwVerifier` accept with probability at least `1 / 8`. -/
theorem acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge {α : Type}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (f : α → CNF ℕ) (n : ℕ) (a : α)
    (hgen : (generator (List.replicate (n + 7) false)).length = length (n + 7))
    (hwidth : ((f a).all fun c => decide (c.length ≤ 3)) = true) :
    (1 / 8 : ℝ≥0∞) ≤
      acceptProb (gmwVerifier generator length f n a)
        (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)) := by
  let φ := f a
  let s := n + 7
  let m := length s
  let coins : ProverCoins :=
    ⟨simBits φ [false, false, false] [] [] [], List.replicate (totalLen φ) (List.replicate s false)⟩
  have hch_prob : BitString.uniformList 3 [false, false, false] = 1 / 8 := by
    have hcard : (Finset.univ.filter fun r : Fin 3 → Bool =>
        List.ofFn r = [false, false, false]).card = 1 := by decide
    have h := BitString.uniformList_map_apply id 3 [false, false, false]
    simp only [PMF.map_id, id_eq, hcard, Nat.cast_one] at h
    simpa [h] using show (1 / 2 ^ 3 : ℝ≥0∞) = 1 / 8 by norm_num
  let P := gmwFixedChallengeCheatProver generator s m φ
  rw [acceptProb, run_gmwVerifier_cheat_eq, PMF.map_bind, PMF.bind_apply]
  calc (1 / 8 : ℝ≥0∞)
      = ∑' r, BitString.uniformList m r * (1 / 8 : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' r, BitString.uniformList m r *
          (((BitString.uniformList 3).map fun ch =>
            (verifyTranscript generator s m φ r
              ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch
              ((honestReply2 s φ coins [false, false, false]).take (totalLen φ * (s + 1))),
              P.init)).map Prod.fst) true := by
        refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
        rw [PMF.map_comp, PMF.map_apply]
        have hvt := verifyTranscript_cheat_true (generator := generator) (s := s) (m := m)
          (φ := φ) (r := r) hwidth hgen
        refine le_trans ?_ (le_tsum _ [false, false, false])
        dsimp only [Function.comp_def, coins]
        simp [hvt, hch_prob]

/-- Sequential `(1 / 8) ^ (k n)` cheating-prover attack against `gmwSeqVerifier` for every
well-formed 3CNF formula `f a`. -/
theorem acceptProb_gmwSeqVerifier_gmwFixedChallengeCheatProver_ge {α : Type}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (f : α → CNF ℕ) (n : ℕ) (a : α)
    (hgen : (generator (List.replicate (n + 7) false)).length = length (n + 7))
    (hwidth : ((f a).all fun c => decide (c.length ≤ 3)) = true) :
    (1 / 8 : ℝ≥0∞) ^ (k n) ≤
      acceptProb (gmwSeqVerifier generator length f k n a)
        (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)) := by
  let P := gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)
  rw [gmwSeqVerifier, acceptProb_replicate_all_eq_pow_of_reset P
    (fun st' hmem => run_gmwVerifier_gmwFixedChallengeCheatProver_reset generator length f n a
      true st' hmem) (k n)]
  exact pow_le_pow_left (acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge f n a hgen hwidth)
    (k n)

/-- Unamplified `1 / 8` soundness sharpness for the 3-copy masked-3SAT `gmwVerifier`: over any
`{Within}` containing `gmwFixedChallengeCheatProver`, `gmwVerifier` cannot satisfy
`Game.SuccWithin` with error strictly below `1 / 8`. -/
theorem not_gmwVerifier_succWithin {Resource : Type*} {α : Type}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (f : α → CNF ℕ) (a : ℕ → α) {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hgen : (generator (List.replicate (n + 7) false)).length = length (n + 7))
    (hwidth : ((f (a n)).all fun c => decide (c.length ≤ 3)) = true)
    (hw : Within n r (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n))))
    (hlt : ε n r < (1 / 8 : ℝ≥0)) :
    ¬ Game.SuccWithin (soundnessGame fun m => gmwVerifier generator length f m (a m)) Within ε :=
  not_soundnessGame_succWithin_of_le
    (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n)))
    (by simpa only [ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0), ENNReal.coe_one,
          ENNReal.coe_ofNat] using
        acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge f n (a n) hgen hwidth)
    hw hlt

/-- Sequential `(1 / 8) ^ (k n)` soundness sharpness for `gmwSeqVerifier`: over any `{Within}`
containing `gmwFixedChallengeCheatProver`, `gmwSeqVerifier` cannot satisfy `Game.SuccWithin` with
error strictly below `(1 / 8 : ℝ≥0) ^ (k n)`. -/
theorem not_gmwSeqVerifier_succWithin {Resource : Type*} {α : Type}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (f : α → CNF ℕ) (a : ℕ → α) {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hgen : (generator (List.replicate (n + 7) false)).length = length (n + 7))
    (hwidth : ((f (a n)).all fun c => decide (c.length ≤ 3)) = true)
    (hw : Within n r (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n))))
    (hlt : ε n r < (1 / 8 : ℝ≥0) ^ (k n)) :
    ¬ Game.SuccWithin
        (soundnessGame fun m => gmwSeqVerifier generator length f k m (a m)) Within ε :=
  not_soundness_replicate_succWithin_of_reset_attack k
    (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n)))
    (fun st' hmem => run_gmwVerifier_gmwFixedChallengeCheatProver_reset generator length f n (a n)
      true st' hmem)
    (by simpa only [ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0), ENNReal.coe_one,
          ENNReal.coe_ofNat] using
        acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge f n (a n) hgen hwidth)
    hw hlt

end GMW

end Cslib.Crypto
