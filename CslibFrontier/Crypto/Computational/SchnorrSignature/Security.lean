/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.SchnorrSignature.StatisticalROM -- shake: keep
public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Schnorr signatures are EUF-CMA secure under discrete log

This module proves that Schnorr signatures are EUF-CMA secure in the random-oracle model under the
discrete-logarithm assumption ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]):

```
theorem DiscreteLog.eufCma_schnorrNativeROMScheme
    (hDL : F.DiscreteLog fun n => PMF.pure (description n)) … :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n))
```

`schnorrNativeROMScheme` is the scheme as its native algorithms run it, with the actual key
generator `schnorrSigKeyGen` and nonce sampler `sampleExp`. `ROMSignature.EUFCMA` says that every
uniform oracle-PPT word forger wins its EUF-CMA game `ROMSignature.wordEufCmaGame` (adaptive
signing queries, hash queries on arbitrary words, final-message freshness) with negligible
probability. The other premises fix a group family, one description per security parameter with
encoded descriptions of polynomial length, and a challenge width `w` computable in polynomial time
with `2 ^ w ≤ q` and negligible `2⁻ʷ`.

The discrete-logarithm adversary is the explicit program `schnorrForkingAdversary`. It samples the
forger's tape, `2B` strict-PPT simulated transcripts (`schnorrSimulatedTranscript`) and two banks of
`B + 1` uniform answers, where `B` is the forger's saved-coin call budget. It then runs the native
pass `schnorrForkPass` on the first bank, runs it again with the answers from the named index on
taken from the second bank, and outputs `extractNat` of the two forgeries when the fork succeeds.
`isPPTOn_schnorrForkingAdversary` certifies it as strict PPT from the forger's certificate, so
`F.DiscreteLog` applies to it.

The proof chains three direct steps, each about existing objects:

1. `exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme` moves from the actual samplers to the
   typed word game within `(B + 1) / 2 ^ n`;
2. `succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le` applies
   `succProbability_eufCmaGame_le_of_closeTo` directly to `FiatShamir.reduction`
   with the strict-PPT simulator's law (`schnorrSampledSimulate`), paying `2B / 2 ^ n` outside the
   square root;
3. `discreteLogGame_schnorrForkingAdversary` identifies that one-way game with the discrete-log game
   of the native adversary, through `map_eval_schnorrForkingAdversary` and the exact pass agreement
   `eval_schnorrForkPass`.

The group family fixes one description per security parameter.
It need not be computable: the discrete-logarithm game gives the description to the reduction, and
the saved-coin budget needs only its encoded length to be polynomial. Random setups are not
covered, because the existing game gives the forger only the public key.

## Main definitions

* `schnorrForkingAdversary`: the native two-pass forking discrete-logarithm adversary.
* `schnorrForkOutput`: its extraction step.

## Main results

* `isPPTOn_schnorrForkingAdversary`: the adversary is uniform strict PPT.
* `map_eval_schnorrForkingAdversary`: its output law is that of `FiatShamir.reduction` with the
  sampled simulator.
* `succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le`: the concrete word-ROM bound
  targeting the strict-PPT simulator's law directly.
* `discreteLogGame_schnorrForkingAdversary`: its discrete-log game is that typed one-way game.
* `DiscreteLog.eufCma_schnorrNativeROMScheme`: EUF-CMA security under `F.DiscreteLog`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.2.2 (Theorem 19.7 and Lemma 19.8).
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- The output of the forking adversary from two native passes: when the first pass names a
query `j`, the second pass on answers spliced at `j` names `j` too, and the two answers at `j`
differ, the witness `extractNat` computed from the two challenges and responses; otherwise the
empty word. -/
@[expose] def schnorrForkOutput (d : F.Desc) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × List Bool) : List Bool :=
  let (index, challenge, response) := first
  let (index', challenge', response') := second
  if index ≠ 0 ∧ index' = index ∧ answers.getD (index - 1) [] ≠ answers'.getD (index - 1) [] then
    (extractNat (F.order d) (ofBits challenge) (ofBits response) (ofBits challenge')
      (ofBits response')).bits
  else []

/-- **The native forking discrete-logarithm adversary** built from a native forger's guarded
saved-coin replay ([BonehShoup2023], Lemma 19.8; [BellareNeven2006], Lemma 1). On the group
description `d` and an encoded public key, it samples the forger's tape, `2B` simulated
transcripts and two banks of `B + 1` uniform `w n`-bit answers, where `B` is the saved-coin
budget. It runs `schnorrForkPass` once, runs it again with the answers from the named index on
replaced, and extracts a discrete logarithm from the two forgeries. -/
noncomputable def schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrForkPass machine c e keyC keyD d ⟨n, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.schnorrForkPass machine c e keyC keyD d
    ⟨n, pk, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-! ### Efficiency of the forking adversary -/

/-- The output step of the forking adversary is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkOutput :
    ComputableInPolyTime
      (fun (d, answers, answers', first, second) =>
        F.schnorrForkOutput d answers answers' first second)
      (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encProd encUnary (encProd encBits encBits))
          (encProd encUnary (encProd encBits encBits))))))
      encBits := by
  have hofBits : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold schnorrForkOutput
  realize_ppt

/-- **The forking adversary is uniform strict PPT** whenever the challenge width is computable in
polynomial time. The forger enters only through its replay machine, whose full-input certificate
`isPPTOn_schnorrForkPass` is part of the native pass. -/
theorem isPPTOn_schnorrForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.schnorrForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have hsim : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary)))
      encTranscript
      (fun x : ℕ × F.Desc × List Bool × ℕ =>
        F.schnorrSimulatedTranscript x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    F.isPPTOn_schnorrSimulatedTranscript (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpass := F.isPPTOn_schnorrForkPass machine c e keyC keyD
  have hout := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrForkingAdversary
  realize_ppt

/-! ### The adversary's law -/

section Law

variable {F}

/-- Casting `schnorrForkOutput` on native pass indices `forkIndexCode idx₁` and `forkIndexCode idx₂`
to `ZMod (F.order d)` yields `extractNat` on a matching distinct-answer fork and `0` otherwise. -/
theorem ofBits_schnorrForkOutput_eq {m B : ℕ} (d : F.Desc)
    (answers answers' : Fin (B + 1) → BitString m)
    (idx₁ idx₂ : Option (Fin (B + 1))) (ch₁ z₁ ch₂ z₂ : List Bool) :
    (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkIndexCode idx₁, ch₁, z₁)
        (forkIndexCode idx₂, ch₂, z₂)) : ZMod (F.order d)) =
      match idx₁ with
      | none => 0
      | some j =>
        if idx₂ = some j ∧ answers j ≠ answers' j then
          extractNat (F.order d) (ofBits ch₁) (ofBits z₁) (ofBits ch₂) (ofBits z₂)
        else 0 := by
  simp only [schnorrForkOutput]
  rcases idx₁ with _ | j
  · simp [forkIndexCode, ofBits]
  · have hget (a : Fin (B + 1) → BitString m) :
        ((List.ofFn a).map List.ofFn).getD (forkIndexCode (some j) - 1) [] = List.ofFn (a j) := by
      rw [forkIndexCode, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_ofFn]
      simp [Nat.lt_succ_iff.mp j.isLt]
    rcases idx₂ with _ | j'
    · simp [forkIndexCode, ofBits]
    · rw [hget, hget]
      simp only [forkIndexCode, Nat.add_right_cancel_iff, Option.some.injEq,
        List.ofFn_injective.ne_iff]
      by_cases h : j' = j ∧ answers j ≠ answers' j
      · rcases h with ⟨rfl, hne⟩
        simp [hne, ofBits_bits]
      · have hne' : ¬(j'.val = j.val ∧ answers j ≠ answers' j) :=
          fun ⟨h1, h2⟩ => h ⟨Fin.ext h1, h2⟩
        simp [h, hne', ofBits]

/-- Two-pass native-to-typed equivalence at fixed `(s, answers, answers')`: for any deterministic
forking algorithm `alg` and any native pass whose evaluation on `(List.ofFn ans).map List.ofFn` is
`forkRunWords (alg s ans)`, splicing at the first pass's returned index and reading
`schnorrForkOutput` as a scalar agrees pointwise with `Probability.Forking.onTapes alg` followed by
`extractNat`. -/
theorem eval_schnorrTwoPassFork_of_pass {m B : ℕ} {Coins M T Query : Type} (d : F.Desc)
    (alg : Coins → (Fin (B + 1) → BitString m) →
      Option (Fin (B + 1)) ×
        ((Option ℕ × ForkingReduction.Outcome M T (BitString m) (List Bool)) × List Query))
    (s : Coins) (answers answers' : Fin (B + 1) → BitString m)
    (pass : List (List Bool) → ProbComp (ℕ × List Bool × List Bool))
    (hpass : ∀ ans : Fin (B + 1) → BitString m,
      ProbComp.eval (pass ((List.ofFn ans).map List.ofFn)) = PMF.pure (forkRunWords (alg s ans))) :
    ((ProbComp.eval (pass ((List.ofFn answers).map List.ofFn))).bind fun first =>
      (ProbComp.eval (pass (((List.ofFn answers).map List.ofFn).take (first.1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop (first.1 - 1)))).bind fun second =>
      PMF.pure (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn) first second) : ZMod (F.order d))) =
      PMF.pure (match Probability.Forking.onTapes alg s answers answers' with
        | none => 0
        | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
          extractNat (F.order d) (ofBits (List.ofFn outcome.challenge)) (ofBits outcome.response)
            (ofBits (List.ofFn outcome'.challenge)) (ofBits outcome'.response)) := by
  rw [hpass answers, PMF.pure_bind, take_append_drop_forkRunWords, hpass _, PMF.pure_bind]
  congr 1
  rcases h1 : alg s answers with ⟨idx₁, ⟨pos₁, out₁⟩, q₁⟩
  rcases idx₁ with _ | j
  · simp only [Probability.Forking.onTapes, h1, forkRunWords, ofBits_schnorrForkOutput_eq]
  · simp only [Option.getD_some]
    rcases h2 : alg s (Probability.Forking.splice j answers answers') with ⟨idx₂, ⟨pos₂, out₂⟩, q₂⟩
    simp only [Probability.Forking.onTapes, h1, h2, forkRunWords, ofBits_schnorrForkOutput_eq]
    split_ifs <;> rfl

/-- Generic two-pass native forking law: sampling a `tapeLen`-bit tape, `B + B` simulated
transcripts, and two `(B + 1)`-answer banks, then running any native pass agreeing with
`forkingAlgorithm` on `FiatShamir.forkingProgram` and applying `schnorrForkOutput`, induces the
exact scalar law of `Probability.Forking.fork` with `schnorrSampledSimulate` and
`schnorrWordExtract`. -/
theorem map_eval_schnorrTwoPassAdversary {n m tapeLen B : ℕ} (d : F.Desc) (u : F.Carrier d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    (hCoins : A.Coins = List Bool) (hcoins : hCoins ▸ A.coins = BitString.uniformList tapeLen)
    (pass : List Bool → List (List Bool × List Bool × List Bool) → List (List Bool) →
      ProbComp (ℕ × List Bool × List Bool))
    (hpass : ∀ (tape : List Bool), tape.length = tapeLen →
      ∀ (trs : List (List Bool × BitString m × List Bool)), B ≤ trs.length →
      ∀ (ans : Fin (B + 1) → BitString m),
      ProbComp.eval (pass tape (trs.map transcriptWords) ((List.ofFn ans).map List.ofFn)) =
        PMF.pure (forkRunWords (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m))
          (B + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
            (F.schnorrDecodedForger d A))
          (u, hCoins.symm ▸ tape, trs) ans))) :
    (ProbComp.eval (do
        let tape ← BitString.sampleList tapeLen
        let transcripts ← OracleComp.replicate (B + B)
          (F.schnorrSimulatedTranscript n d (F.encode d u) m)
        let answers ← OracleComp.replicate (B + 1) (BitString.sampleList m)
        let answers' ← OracleComp.replicate (B + 1) (BitString.sampleList m)
        let first ← pass tape transcripts answers
        let second ← pass tape transcripts
          (answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1))
        return F.schnorrForkOutput d answers answers' first second)).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      (Probability.Forking.fork
        (FiatShamir.coins (schnorrSampledSimulate n d) (F.schnorrDecodedForger d A) (B + B) u)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (B + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
            (F.schnorrDecodedForger d A)))).map fun
        | none => 0
        | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
          F.schnorrWordExtract d u outcome.commitment outcome.challenge outcome.response
            outcome'.challenge outcome'.response := by
  rcases A with ⟨Coins, coins, forge⟩
  dsimp only [schnorrDecodedForger] at hCoins hcoins hpass ⊢
  subst hCoins
  simp only [BitString.eval_sampleList, eval_replicate_schnorrSimulatedTranscript,
    ProbComp.eval_replicate_sampleList, Probability.Forking.fork,
    FiatShamir.coins, hcoins, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hlen := BitString.length_of_mem_support_uniformList htape
  refine congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_)))
  rw [eval_schnorrTwoPassFork_of_pass d _ (u, tape, List.ofFn transcripts) answers answers'
    (pass tape ((List.ofFn transcripts).map transcriptWords))
    (fun ans => hpass tape hlen (List.ofFn transcripts) (by simp) ans)]
  cases Probability.Forking.onTapes _ (u, tape, List.ofFn transcripts) answers answers' <;> rfl

/-- **The native forking adversary realizes the typed forking reduction** with the sampled
simulator: on a canonical public key, its output read as a scalar has exactly the law of
`FiatShamir.reduction` for `schnorrWordROMScheme`, the decoded saved-coin forger and
`schnorrSampledSimulate`, with call budgets `B` and `B`. -/
theorem map_eval_schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrForkingAdversary machine c e keyC keyD width n (d, F.encode d u))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
        (F.schnorrDecodedForger d (savedCoinForger machine (encBitString (width n))
          c e keyC keyD n))
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) u := by
  rw [FiatShamir.reduction]
  refine (map_eval_schnorrTwoPassAdversary (n := n) d u
    (savedCoinForger machine (encBitString (width n)) c e keyC keyD n) rfl rfl
    (fun tape trs bank =>
      F.schnorrForkPass machine c e keyC keyD d ⟨n, F.encode d u, tape, ⟨trs, bank⟩⟩)
    (fun tape _ trs htrs ans =>
      eval_schnorrForkPass F machine c e keyC keyD n d u tape trs htrs ans
        (Classical.arbitrary _))).trans ?_
  exact congrArg (PMF.map · _) (funext fun r => by cases r <;> rfl)

/-! ### The statistical step -/

/-- The strict-PPT simulator's conversations are within `2⁻ⁿ` of the perfect simulator's. -/
theorem closeTo_simulateConversation_schnorrSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) :
    CloseTo (simulateConversation (F.schnorrWordSimulate d (m := m)) u)
      (simulateConversation (schnorrSampledSimulate n d (m := m)) u) (1 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [pmf_norm]
  refine CloseTo.bind_right _ fun c _ => CloseTo.bind_left ?_ _
  simpa only [schnorrWordSimulate, schnorrSampledSimulate, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, pmf_norm] using
    (F.closeTo_uniform_sampleExp n d).map fun z : ZMod (F.order d) =>
      (F.encode d (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u), z.val.bits)

/-- Any native discrete-log adversary whose scalar output distribution on `(d, F.encode d u)`
agrees with `R u` induces the typed `oneWayGame` of `R` on a point-mass setup at `d`. -/
theorem discreteLogGame_eq_oneWayGame_of_map_eval
    {adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    {setup : ℕ → PMF F.Desc} {n : ℕ} {d : F.Desc}
    (hsetup : setup n = PMF.pure d)
    {R : F.Carrier d → PMF (ZMod (F.order d))}
    (hmap : ∀ u : F.Carrier d,
      (ProbComp.eval (adv n (d, F.encode d u))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) = R u) :
    F.discreteLogGame setup adv n =
      oneWayGame (schnorrKeyGen (F.generator d)) (fun α u => α • F.generator d = u) R := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, hsetup, pmf_norm]
  refine congrArg _ (funext fun α => ?_)
  rw [← hmap (α • F.generator d), PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- **The native adversary's discrete-log game is the typed one-way game** of the forking
reduction with the strict-PPT simulator's law, at a deterministic group description. -/
theorem discreteLogGame_schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrForkingAdversary machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (FiatShamir.reduction (encProd encBits encBits)
          (F.schnorrWordSigma (description n) (width n))
          (schnorrSampledSimulate n (description n)) (F.schnorrWordExtract (description n)) 0
          (F.schnorrDecodedForger (description n)
            (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)) :=
  discreteLogGame_eq_oneWayGame_of_map_eval rfl
    (map_eval_schnorrForkingAdversary machine c e keyC keyD width n (description n))

/-- **Direct finite-query word-ROM bound targeting the strict-PPT simulator's law**: replaces
`schnorrWordSimulate` by `schnorrSampledSimulate` before the forking reduction, paying
`(Qs + Qro) / 2 ^ n` outside the square root. -/
theorem succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le (n : ℕ) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (F.schnorrWordROMScheme d m) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + (Qs + Qro) / 2 ^ n + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * Game.succProbability (oneWayGame (schnorrKeyGen (F.generator d))
          (fun α u => α • F.generator d = u)
          (FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d m)
            (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0 A Qs Qro))) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  simpa only [schnorrWordROMScheme, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    succProbability_eufCmaGame_le_of_closeTo (P := F.schnorrWordSigma d m)
      (δ := (F.order d : ℝ≥0)⁻¹) (δsim := (1 / 2 ^ n : ℝ≥0)) (encProd encBits encBits)
      (fun _ h => mem_support_schnorrKeyGen h)
      ((F.schnorrWordSigma_specialSoundness d hm).specialSoundOn (schnorrKeyGen (F.generator d)))
      (F.schnorrWordSigma_specialHVZK d m)
      (fun key _ => closeTo_simulateConversation_schnorrSampledSimulate n d key.2)
      (fun key _ t => by
        rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
        exact F.schnorrWordSigma_commit_map_fst_le d m key.1 key.2 t) 0 A hA

/-- Combines a statistical closeness bound `CloseTo g gWord ((B + 1) / 2 ^ n)` with a sampled-ROM
forking bound on `gWord` when `2 ^ m ≤ F.order d`, collecting the error terms into
`(3 * B + 1) / 2 ^ n + (2 * B ^ 2 + B + 1) / 2 ^ m`. -/
theorem succProbability_le_of_closeTo_sampled_bound (n : ℕ) (d : F.Desc) {m B : ℕ}
    (hm : 2 ^ m ≤ F.order d) {g gWord ow : Game}
    (hgame : CloseTo g gWord ((B + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)))
    (hforgery : (Game.succProbability gWord : ℝ) ≤
      B * (B + B) / F.order d + (B + B) / 2 ^ n + (B + 1) / 2 ^ m +
        √((B + 1) * Game.succProbability ow)) :
    (Game.succProbability g : ℝ) ≤
      √(((B + 1 : ℕ) : ℝ) * Game.succProbability ow) +
      ((3 * B + 1 : ℕ) : ℝ) / 2 ^ n + ((2 * B ^ 2 + B + 1 : ℕ) : ℝ) / 2 ^ m := by
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hgame))
  have hord : (B * (B + B) : ℝ) / F.order d ≤ (2 * (B : ℝ) ^ 2) / 2 ^ m := by
    have hnum : (B * (B + B) : ℝ) ≤ 2 * (B : ℝ) ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) (by exact_mod_cast hm)
  push_cast at hworld hforgery ⊢
  have h1 : ((B : ℝ) + B) / 2 ^ n + (B + 1) * (1 / 2 ^ n) = (3 * B + 1) / 2 ^ n := by ring
  have h2 : 2 * (B : ℝ) ^ 2 / 2 ^ m + (B + 1) / 2 ^ m = (2 * B ^ 2 + B + 1) / 2 ^ m := by ring
  linarith

end Law

/-! ### Security under the discrete-logarithm assumption -/

variable {F} in
/-- **Schnorr signatures are EUF-CMA secure in the random-oracle model under the
discrete-logarithm assumption** ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]). Fix a group family `description`, one description
per security parameter with encoded length polynomial in `n`, and a challenge width `w` computable
in polynomial time with `2 ^ w n ≤ q` and negligible `1 / 2 ^ w n`. If discrete logarithms are
hard for the setup `fun n => PMF.pure (description n)`, then the native Schnorr scheme with
`w n`-bit challenges is EUF-CMA secure in the random-oracle model: every uniform oracle-PPT word
forger wins `ROMSignature.wordEufCmaGame` with negligible probability. The game uses the actual key
generator `schnorrSigKeyGen` and nonce sampler `sampleExp`, adaptive signing queries, hash queries
on arbitrary words, and final-message freshness.

The premises are the discrete-logarithm assumption and the parameter side conditions; the
forger's certificate is part of `ROMSignature.EUFCMA`. The proof applies `F.DiscreteLog` to the
explicit two-pass adversary `schnorrForkingAdversary`, whose certificate
`isPPTOn_schnorrForkingAdversary` is derived from the forger's, using
`succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le` and
`discreteLogGame_schnorrForkingAdversary`.
The family need not be computable, because the discrete-logarithm game gives the description to the
reduction. Random setups are not covered: the game gives the forger only the public key. -/
theorem DiscreteLog.eufCma_schnorrNativeROMScheme {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme description hdescription width hprogram
  have hbreak := hDL _ (F.isPPTOn_schnorrForkingAdversary machine c e keyC keyD hwidth)
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.schnorrNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      √(((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrForkingAdversary machine c e keyC keyD width) n)) +
        ((3 * savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) / 2 ^ n +
        ((2 * (savedCoinBudget c e keyC keyD n) ^ 2 + savedCoinBudget c e keyC keyD n + 1 : ℕ) :
          ℝ) / 2 ^ width n := fun n => by
    obtain ⟨hcall, hclose⟩ := hgame n
    rw [discreteLogGame_schnorrForkingAdversary]
    exact succProbability_le_of_closeTo_sampled_bound n (description n) (hwq n) hclose
      (succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le n (description n) (hwq n)
        _ (F.callBounded_schnorrDecodedForger (description n) hcall))
  negligible using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
